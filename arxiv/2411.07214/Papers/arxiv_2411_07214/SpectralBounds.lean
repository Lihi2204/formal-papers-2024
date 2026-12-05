module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedDegree

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Unified Spectral Radius Bounds, Spanning 2-Graph, and Interlacing

Formalizes Subsection 9.1 (and the spanning induced $2$-edge subgraph definitions referenced in
Section 9) of R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph theory, I"
(`arXiv:2411.07214v1`), over `MultiHypergraph V E`:

- **Cauchy--Schwarz upper bound on $\lambda_1(H)^2$**: `sq_unifiedSpectralRadius_le` (and
  `sum_sq_unifiedEigenvalues_eq_sum_unifiedDegree_sub`).
- **Maximum-degree eigenvalue bound $|\lambda(H)| \le \Delta(H)$**:
  `degree_assocGraph_le_degree`, `abs_unifiedEigenvalues_le_maxDegree`,
  `abs_le_maxDegree_of_mem_unifiedSpectrum`, and `unifiedSpectralRadius_le_maxDegree`.
- **Rayleigh lower bound**: `minUnifiedDegree_sub_div_le_unifiedSpectralRadius`
  ($\delta^*(H) - \partial(H)/k \le \lambda_1(H)$).
- **Spanning induced $2$-edge subgraph and rank-interlacing bound**: `spanningTwoGraph`,
  `IsGraphHypergraph`, `IsSpanningSubhypergraph`, `IsInducedTwoGraph`, principal-submatrix
  identities `adjMatrix_spanningTwoGraph_eq_submatrix` and
  `adjMatrix_spanningTwoGraph_eq_submatrix_of_isSimple`, repaired block-eigenvalue bound
  `three_sub_maxRank_mul_unifiedSpectralRadius_add_le` (under the sharp hypotheses `IsLoopless H`
  and no multiple $2$-edges, allowing arbitrary multiple edges of cardinality $\ge 3$), and
  sharpness counterexamples `thm9_4_non_induced_counterexample`, `thm9_4_loop_counterexample`, and
  `thm9_4_multiedge2_counterexample`.
- **Induced-subhypergraph eigenvalue interlacing**: `unifiedEigenvalues_induce_interlace` and
  `unifiedEigenvalues_interlace_of_eq_induce`.

All results are proved under standard Lean axioms.

## Main declarations

- `sum_sq_unifiedEigenvalues_eq_sum_unifiedDegree_sub`, `sq_unifiedSpectralRadius_le`,
  `degree_assocGraph_le_degree`, `abs_unifiedEigenvalues_le_maxDegree`,
  `abs_le_maxDegree_of_mem_unifiedSpectrum`, `unifiedSpectralRadius_le_maxDegree`,
  `minUnifiedDegree_sub_div_le_unifiedSpectralRadius`, `spanningTwoGraph`, `IsGraphHypergraph`,
  `IsSpanningSubhypergraph`, `IsInducedTwoGraph`, `adjMatrix_spanningTwoGraph_eq_submatrix`,
  `adjMatrix_spanningTwoGraph_eq_submatrix_of_isSimple`,
  `three_sub_maxRank_mul_unifiedSpectralRadius_add_le`, `thm9_4_non_induced_counterexample`,
  `thm9_4_loop_counterexample`, `thm9_4_multiedge2_counterexample`,
  `unifiedEigenvalues_induce_interlace`, `unifiedEigenvalues_interlace_of_eq_induce`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 9:
  - Subsection 9.1 (`Part1.tex`, lines 876--947) and subgraph definitions (`Part1.tex`,
    lines 984--986):
    - First bound (`Part1.tex`, lines 878--900): `sq_unifiedSpectralRadius_le`
    - Degree eigenvalue bound (`Part1.tex`, lines 901--909): `abs_unifiedEigenvalues_le_maxDegree`,
      `abs_le_maxDegree_of_mem_unifiedSpectrum`, `unifiedSpectralRadius_le_maxDegree`
    - Minimum-degree bound (`\label{bound t}`, lines 910--925):
      `minUnifiedDegree_sub_div_le_unifiedSpectralRadius`
    - Spanning induced $2$-edge subgraph and rank-interlacing bound (`Part1.tex`, lines 927--938,
      984--986): `spanningTwoGraph`, `IsGraphHypergraph`, `IsSpanningSubhypergraph`,
      `IsInducedTwoGraph`, `adjMatrix_spanningTwoGraph_eq_submatrix`,
      `three_sub_maxRank_mul_unifiedSpectralRadius_add_le`, `thm9_4_non_induced_counterexample`,
      `thm9_4_loop_counterexample`, `thm9_4_multiedge2_counterexample`
    - Induced-subhypergraph interlacing (`\label{interlace}`, lines 939--946):
      `unifiedEigenvalues_induce_interlace`, `unifiedEigenvalues_interlace_of_eq_induce`

## Source notes

- **Section 9, fourth theorem (`Part1.tex`, lines 927--938)**: the stated hypothesis asks only
  that $G$ be a simple spanning subgraph of $H$, whereas the final step of the proof (`Part1.tex`,
  line 937) identifies the singleton principal block $M_{11}$ of $\mathbf{U}(H)$ with
  $\mathbf{U}(G)$, which requires $H$ to be loopless, have edge multiplicity at most $1$ on every
  unordered pair of distinct vertices (while allowing arbitrary multiple edges of size $\ge 3$),
  and take $G$ to be the spanning *induced* $2$-edge subgraph (`spanningTwoGraph H`). Three
  concrete counterexamples witness the necessity of all three conditions: non-induced
  $\overline{K_3} \subset K_3$ (`thm9_4_non_induced_counterexample`), a $2$-vertex hypergraph with
  loops and simple $2$-edges (`thm9_4_loop_counterexample`), and a loopless $2$-vertex hypergraph
  with a double $2$-edge (`thm9_4_multiedge2_counterexample`).
-/

@[expose] public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

/-! ### Private spectral and matrix helpers -/

section PrivateHelpers

private lemma isHermitian_eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB
  rfl

private lemma unifiedEigenvalues_eq_eigenvalues₀ {V E : Type*} (H : MultiHypergraph V E)
    [DecidableEq (unifiedIndex H)] (i : Fin (eIndex H)) :
    unifiedEigenvalues H i =
      (isHermitian_unifiedMatrix_real H).eigenvalues₀
        (finCongr (Fintype.card_coe (unifiedIndex H)).symm i) := by
  rw [unifiedEigenvalues_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  rfl

private lemma sum_sum_div_eIndex_le_unifiedSpectralRadius {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty) :
    (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') / (eIndex H : ℝ) ≤
      unifiedSpectralRadius H hV := by
  classical
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have hcard : Fintype.card (unifiedIndex H) = eIndex H := by
    rw [Fintype.card_coe, eIndex_def]
  have hnonempty : Nonempty (unifiedIndex H) := Fintype.card_pos_iff.mp (hcard ▸ hk_pos)
  let ones : unifiedIndex H → ℝ := fun _ ↦ 1
  have hsym : (unifiedMatrix ℝ H).IsSymm := isSymm_unifiedMatrix ℝ H
  have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hsym ones
  have hones_sq : ones ⬝ᵥ ones = (eIndex H : ℝ) := by
    simp [ones, dotProduct, eIndex_def]
  have hones_quad :
      ones ⬝ᵥ (unifiedMatrix ℝ H *ᵥ ones) =
        ∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S' := by
    simp [ones, dotProduct, Matrix.mulVec]
  have heig :
      hsym.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = unifiedSpectralRadius H hV := by
    rw [unifiedSpectralRadius_def, unifiedEigenvalues_eq_eigenvalues₀]
    rfl
  rw [hones_sq, hones_quad, heig] at hray
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr hray

private lemma unifiedSpectralRadius_nonneg_of_trace_zero {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (htr : (unifiedMatrix ℝ H).trace = 0) :
    0 ≤ unifiedSpectralRadius H hV := by
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have : NeZero (eIndex H) := ⟨Nat.ne_of_gt hk_pos⟩
  have hsum : ∑ i : Fin (eIndex H), unifiedEigenvalues H i = 0 := by
    rw [sum_unifiedEigenvalues_eq_trace, htr]
  have hle :
      ∑ i : Fin (eIndex H), unifiedEigenvalues H i ≤
        ∑ _i : Fin (eIndex H), unifiedSpectralRadius H hV := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [unifiedSpectralRadius_def]
    exact unifiedEigenvalues_antitone H (Fin.zero_le i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.mpr hk_pos)

private lemma exists_unit_eigenvector_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (k : Fin (Fintype.card ι)) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ W *ᵥ u = hW.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine ⟨(hW.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hW.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  · have h := hW.mulVec_eigenvectorBasis (e k)
    simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using h

private lemma abs_eigenvalues₀_le_of_row_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) {B : ℝ}
    (hrow : ∀ i : ι, ∑ j : ι, |W i j| ≤ B) (k : Fin (Fintype.card ι)) :
    |hW.eigenvalues₀ k| ≤ B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Fin.elim0 (Fin.cast (Fintype.card_eq_zero (α := ι)) k)
  · obtain ⟨u, _, heig⟩ := exists_unit_eigenvector_eigenvalues₀ hW k
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ |u i|)
    have hui_le : ∀ j : ι, |u j| ≤ |u i₀| := fun j ↦ by
      rw [← hi₀_max]
      exact Finset.le_sup' (fun i : ι ↦ |u i|) (Finset.mem_univ j)
    have hui₀_pos : 0 < |u i₀| := by
      by_contra hnp
      have h0 : ∀ j : ι, u j = 0 := fun j ↦
        abs_eq_zero.mp (le_antisymm ((hui_le j).trans (not_lt.mp hnp)) (abs_nonneg _))
      have : u ⬝ᵥ u = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [h0 j]
      linarith
    have hmul : |hW.eigenvalues₀ k| * |u i₀| ≤ B * |u i₀| := by
      have h1 : |hW.eigenvalues₀ k| * |u i₀| = |(W *ᵥ u) i₀| := by
        rw [← abs_mul, heig, Pi.smul_apply, smul_eq_mul]
      rw [h1, Matrix.mulVec, dotProduct]
      calc
        |∑ j : ι, W i₀ j * u j|
          ≤ ∑ j : ι, |W i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |W i₀ j| * |u j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ j : ι, |W i₀ j| * |u i₀| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hui_le j) (abs_nonneg _)
        _ = (∑ j : ι, |W i₀ j|) * |u i₀| := (Finset.sum_mul _ _ _).symm
        _ ≤ B * |u i₀| := mul_le_mul_of_nonneg_right (hrow i₀) (abs_nonneg _)
    exact le_of_mul_le_mul_right hmul hui₀_pos

/-- Mutual principal-submatrix embeddings preserve the largest eigenvalue. -/
private lemma eigenvalues₀_zero_eq_of_mutual_embedding {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : α ↪ β) (g : β ↪ α) (hf : A = B.submatrix f f) (hg : B = A.submatrix g g) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  apply le_antisymm
  · rw [isHermitian_eigenvalues₀_congr hf hA (hB.submatrix f)]
    exact hB.eigenvalues₀_submatrix_le f ⟨0, Fintype.card_pos⟩
  · rw [isHermitian_eigenvalues₀_congr hg hB (hA.submatrix g)]
    exact hA.eigenvalues₀_submatrix_le g ⟨0, Fintype.card_pos⟩

/-- Two-block Hermitian eigenvalue inequality: for any real symmetric matrix `A` partitioned into
two nonempty complementary index subsets `{i // P i}` and `{i // ¬ P i}`,
`λ_max(A) + λ_min(A) ≤ λ_max(A₁₁) + λ_max(A₂₂)`. -/
private lemma eigenvalues₀_zero_add_last_le_of_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (P : ι → Prop) [DecidablePred P]
    (h₁ : Nonempty {i : ι // P i}) (h₂ : Nonempty {i : ι // ¬ P i}) :
    let _ : Nonempty ι := ⟨h₁.some.1⟩
    let f₁ : {i : ι // P i} ↪ ι := Function.Embedding.subtype P
    let f₂ : {i : ι // ¬ P i} ↪ ι := Function.Embedding.subtype (fun i ↦ ¬ P i)
    hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
      hA.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (hA.isHermitian.submatrix f₁).eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        (hA.isHermitian.submatrix f₂).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty ι := ⟨h₁.some.1⟩
  let f₁ : {i : ι // P i} ↪ ι := Function.Embedding.subtype P
  let f₂ : {i : ι // ¬ P i} ↪ ι := Function.Embedding.subtype (fun i ↦ ¬ P i)
  obtain ⟨i₀⟩ := h₁
  obtain ⟨j₀⟩ := h₂
  obtain ⟨u, hu_norm, hu_eig⟩ :=
    exists_unit_eigenvector_eigenvalues₀ hA.isHermitian ⟨0, Fintype.card_pos⟩
  let u₁ : {i : ι // P i} → ℝ := fun i ↦ u i.1
  let u₂ : {i : ι // ¬ P i} → ℝ := fun j ↦ u j.1
  let a : ℝ := Real.sqrt (u₁ ⬝ᵥ u₁)
  let b : ℝ := Real.sqrt (u₂ ⬝ᵥ u₂)
  have hu₁_nn : 0 ≤ u₁ ⬝ᵥ u₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hu₂_nn : 0 ≤ u₂ ⬝ᵥ u₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have ha_sq : a ^ 2 = u₁ ⬝ᵥ u₁ := Real.sq_sqrt hu₁_nn
  have hb_sq : b ^ 2 = u₂ ⬝ᵥ u₂ := Real.sq_sqrt hu₂_nn
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    rw [ha_sq, hb_sq, ← hu_norm]
    simp only [dotProduct, u₁, u₂]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P
      (fun i ↦ u i * u i)
    rw [← hsplit]
    congr 1
    · exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)
        (fun i ↦ u i * u i)).symm
    · exact (Finset.sum_subtype (Finset.univ.filter (fun i ↦ ¬ P i)) (fun _ ↦ by simp)
        (fun i ↦ u i * u i)).symm
  let xhat : {i : ι // P i} → ℝ := if a = 0 then Pi.single i₀ 1 else a⁻¹ • u₁
  let yhat : {i : ι // ¬ P i} → ℝ := if b = 0 then Pi.single j₀ 1 else b⁻¹ • u₂
  have hxhat_norm : xhat ⬝ᵥ xhat = 1 := by
    dsimp only [xhat]
    split_ifs with ha0
    · simp [dotProduct, Pi.single_apply]
    · simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      have h : (∑ i : {i : ι // P i}, a⁻¹ * u₁ i * (a⁻¹ * u₁ i)) = a⁻¹ ^ 2 * (u₁ ⬝ᵥ u₁) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h, ← ha_sq]
      field_simp [ha0]
  have hyhat_norm : yhat ⬝ᵥ yhat = 1 := by
    dsimp only [yhat]
    split_ifs with hb0
    · simp [dotProduct, Pi.single_apply]
    · simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      have h : (∑ j : {i : ι // ¬ P i}, b⁻¹ * u₂ j * (b⁻¹ * u₂ j)) = b⁻¹ ^ 2 * (u₂ ⬝ᵥ u₂) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h, ← hb_sq]
      field_simp [hb0]
  have hxhat_scale : ∀ i : {i : ι // P i}, a * xhat i = u i.1 := fun i ↦ by
    dsimp only [xhat]
    split_ifs with ha0
    · rw [ha0, zero_mul]
      have hsq0 : u₁ ⬝ᵥ u₁ = 0 := by rw [← ha_sq, ha0, zero_pow two_ne_zero]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun k : {i : ι // P i} ↦ u₁ k * u₁ k)
        (fun _ _ ↦ mul_self_nonneg _)).mp hsq0 i (Finset.mem_univ i)
      exact (mul_self_eq_zero.mp hall).symm
    · simp [u₁, mul_inv_cancel_left₀ ha0]
  have hyhat_scale : ∀ j : {i : ι // ¬ P i}, b * yhat j = u j.1 := fun j ↦ by
    dsimp only [yhat]
    split_ifs with hb0
    · rw [hb0, zero_mul]
      have hsq0 : u₂ ⬝ᵥ u₂ = 0 := by rw [← hb_sq, hb0, zero_pow two_ne_zero]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun k : {i : ι // ¬ P i} ↦ u₂ k * u₂ k)
        (fun _ _ ↦ mul_self_nonneg _)).mp hsq0 j (Finset.mem_univ j)
      exact (mul_self_eq_zero.mp hall).symm
    · simp [u₂, mul_inv_cancel_left₀ hb0]
  let w : ι → ℝ := fun k ↦ if hk : P k then b * xhat ⟨k, hk⟩ else -a * yhat ⟨k, hk⟩
  have hw_norm : w ⬝ᵥ w = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P
      (fun k ↦ w k * w k)
    change ∑ k : ι, w k * w k = 1
    rw [← hsplit]
    have hP1 : (∑ k ∈ Finset.univ.filter P, w k * w k) = b ^ 2 * (xhat ⬝ᵥ xhat) := by
      have hs : (∑ k ∈ Finset.univ.filter P, w k * w k) =
          ∑ k : {x : ι // P x}, w k.1 * w k.1 :=
        Finset.sum_subtype (Finset.univ.filter P)
          (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun k ↦ w k * w k)
      rw [hs, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hwk : w k.1 = b * xhat k := by simp [w, k.2]
      rw [hwk]
      ring
    have hP2 : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ P k), w k * w k) =
        a ^ 2 * (yhat ⬝ᵥ yhat) := by
      have hs : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ P k), w k * w k) =
          ∑ k : {x : ι // ¬ P x}, w k.1 * w k.1 :=
        Finset.sum_subtype (Finset.univ.filter (fun k ↦ ¬ P k))
          (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun k ↦ w k * w k)
      rw [hs, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hwk : w k.1 = -a * yhat k := by simp [w, k.2]
      rw [hwk]
      ring
    rw [hP1, hP2, hxhat_norm, hyhat_norm, mul_one, mul_one, add_comm, hab_sq]
  have hquad_cancel :
      u ⬝ᵥ (A *ᵥ u) + w ⬝ᵥ (A *ᵥ w) =
        xhat ⬝ᵥ (A.submatrix f₁ f₁ *ᵥ xhat) + yhat ⬝ᵥ (A.submatrix f₂ f₂ *ᵥ yhat) := by
    have hexp : ∀ z : ι → ℝ, z ⬝ᵥ (A *ᵥ z) = ∑ k : ι, ∑ l : ι, z k * A k l * z l := fun z ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hexp u, hexp w, ← Finset.sum_add_distrib]
    have hinner : ∀ k : ι,
        (∑ l : ι, u k * A k l * u l) + (∑ l : ι, w k * A k l * w l) =
          if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
          else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l := fun k ↦ by
      rw [← Finset.sum_add_distrib,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P
          (fun l ↦ u k * A k l * u l + w k * A k l * w l)]
      have hs1 : (∑ l ∈ Finset.univ.filter P, (u k * A k l * u l + w k * A k l * w l)) =
          ∑ l : {i : ι // P i}, (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1) :=
        Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) _
      have hs2 :
          (∑ l ∈ Finset.univ.filter (fun l ↦ ¬ P l),
            (u k * A k l * u l + w k * A k l * w l)) =
          ∑ l : {i : ι // ¬ P i}, (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1) :=
        Finset.sum_subtype (Finset.univ.filter (fun l ↦ ¬ P l)) (fun _ ↦ by simp) _
      rw [hs1, hs2]
      by_cases hk : P k
      · rw [dite_eq_left hk]
        have h1 : (∑ l : {i : ι // P i},
            (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1)) =
            ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have huk : u k = a * xhat ⟨k, hk⟩ := (hxhat_scale ⟨k, hk⟩).symm
          have hul : u l.1 = a * xhat l := (hxhat_scale l).symm
          have hwk : w k = b * xhat ⟨k, hk⟩ := by simp [w, hk]
          have hwl : w l.1 = b * xhat l := by simp [w, l.2]
          rw [huk, hul, hwk, hwl]
          calc
            a * xhat ⟨k, hk⟩ * A k l.1 * (a * xhat l) +
                b * xhat ⟨k, hk⟩ * A k l.1 * (b * xhat l)
              = (a ^ 2 + b ^ 2) * (xhat ⟨k, hk⟩ * A k l.1 * xhat l) := by ring
            _ = xhat ⟨k, hk⟩ * A k l.1 * xhat l := by rw [hab_sq, one_mul]
        have h2 : (∑ l : {i : ι // ¬ P i},
            (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1)) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have huk : u k = a * xhat ⟨k, hk⟩ := (hxhat_scale ⟨k, hk⟩).symm
          have hul : u l.1 = b * yhat l := (hyhat_scale l).symm
          have hwk : w k = b * xhat ⟨k, hk⟩ := by simp [w, hk]
          have hwl : w l.1 = -a * yhat l := by simp [w, l.2]
          rw [huk, hul, hwk, hwl]
          ring
        rw [h1, h2, add_zero]
      · rw [dite_eq_right hk]
        have h1 : (∑ l : {i : ι // P i},
            (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1)) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have huk : u k = b * yhat ⟨k, hk⟩ := (hyhat_scale ⟨k, hk⟩).symm
          have hul : u l.1 = a * xhat l := (hxhat_scale l).symm
          have hwk : w k = -a * yhat ⟨k, hk⟩ := by simp [w, hk]
          have hwl : w l.1 = b * xhat l := by simp [w, l.2]
          rw [huk, hul, hwk, hwl]
          ring
        have h2 : (∑ l : {i : ι // ¬ P i},
            (u k * A k l.1 * u l.1 + w k * A k l.1 * w l.1)) =
            ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have huk : u k = b * yhat ⟨k, hk⟩ := (hyhat_scale ⟨k, hk⟩).symm
          have hul : u l.1 = b * yhat l := (hyhat_scale l).symm
          have hwk : w k = -a * yhat ⟨k, hk⟩ := by simp [w, hk]
          have hwl : w l.1 = -a * yhat l := by simp [w, l.2]
          rw [huk, hul, hwk, hwl]
          calc
            b * yhat ⟨k, hk⟩ * A k l.1 * (b * yhat l) +
                (-a * yhat ⟨k, hk⟩) * A k l.1 * (-a * yhat l)
              = (a ^ 2 + b ^ 2) * (yhat ⟨k, hk⟩ * A k l.1 * yhat l) := by ring
            _ = yhat ⟨k, hk⟩ * A k l.1 * yhat l := by rw [hab_sq, one_mul]
        rw [h1, zero_add, h2]
    have hsplit_k :
        (∑ k : ι,
          if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
          else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l) =
        (∑ k : {i : ι // P i}, ∑ l : {i : ι // P i}, xhat k * A k.1 l.1 * xhat l) +
          (∑ k : {i : ι // ¬ P i}, ∑ l : {i : ι // ¬ P i}, yhat k * A k.1 l.1 * yhat l) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P
          (fun k ↦ if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
            else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l)]
      have hf1 :
          (∑ k ∈ Finset.univ.filter P,
            if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
            else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l) =
          ∑ k : {i : ι // P i}, ∑ l : {i : ι // P i}, xhat k * A k.1 l.1 * xhat l := by
        rw [Finset.sum_subtype (Finset.univ.filter P) (p := P)
          (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun k ↦ if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
            else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      have hf2 :
          (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ P k),
            if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
            else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l) =
          ∑ k : {i : ι // ¬ P i}, ∑ l : {i : ι // ¬ P i}, yhat k * A k.1 l.1 * yhat l := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun k ↦ ¬ P k)) (p := fun k ↦ ¬ P k)
          (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun k ↦ if hk : P k then ∑ l : {i : ι // P i}, xhat ⟨k, hk⟩ * A k l.1 * xhat l
            else ∑ l : {i : ι // ¬ P i}, yhat ⟨k, hk⟩ * A k l.1 * yhat l)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      rw [hf1, hf2]
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k, hsplit_k]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, f₁, Finset.mul_sum, mul_assoc]
      rfl
    · simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, f₂, Finset.mul_sum, mul_assoc]
      rfl
  have hu_val : u ⬝ᵥ (A *ᵥ u) = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
  have hw_lb :
      hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        w ⬝ᵥ (A *ᵥ w) := by
    have h := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hA w
    rwa [hw_norm, mul_one] at h
  have : Nonempty {i : ι // P i} := ⟨i₀⟩
  have : Nonempty {i : ι // ¬ P i} := ⟨j₀⟩
  have hx_ub :
      xhat ⬝ᵥ (A.submatrix f₁ f₁ *ᵥ xhat) ≤
        (hA.isHermitian.submatrix f₁).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hsym₁ : (A.submatrix f₁ f₁).IsSymm := hA.submatrix f₁
    have h := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hsym₁ xhat
    rw [hxhat_norm, mul_one,
      isHermitian_eigenvalues₀_congr rfl hsym₁.isHermitian (hA.isHermitian.submatrix f₁)] at h
    exact h
  have hy_ub :
      yhat ⬝ᵥ (A.submatrix f₂ f₂ *ᵥ yhat) ≤
        (hA.isHermitian.submatrix f₂).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hsym₂ : (A.submatrix f₂ f₂).IsSymm := hA.submatrix f₂
    have h := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hsym₂ yhat
    rw [hyhat_norm, mul_one,
      isHermitian_eigenvalues₀_congr rfl hsym₂.isHermitian (hA.isHermitian.submatrix f₂)] at h
    exact h
  linarith

/-- Multi-block induction (`c : ι → ℕ` taking values in `1, ..., n + 1` with every fiber nonempty):
`λ_max(A) + n * λ_min(A) ≤ ∑_{t=1}^{n+1} λ_max(A|_{c = t})`. -/
private lemma eigenvalues₀_zero_add_mul_last_le_sum_blocks :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℕ),
      (∀ i : ι, 1 ≤ c i ∧ c i ≤ n + 1) →
      ∀ (hc_ne : ∀ t : ℕ, 1 ≤ t → t ≤ n + 1 → Nonempty {i : ι // c i = t}),
      let _ : Nonempty ι := ⟨(hc_ne 1 le_rfl (Nat.le_add_left 1 n)).some.1⟩
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        (n : ℝ) * hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        ∑ t ∈ Finset.Icc 1 (n + 1),
          if ht : 1 ≤ t ∧ t ≤ n + 1 then
            let _ : Nonempty {i : ι // c i = t} := hc_ne t ht.1 ht.2
            (hA.isHermitian.submatrix (Function.Embedding.subtype fun i ↦ c i = t)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩
          else 0
  | 0, ι, _, _, A, hA, c, hc_range, hc_ne => by
    have : Nonempty ι := ⟨(hc_ne 1 le_rfl le_rfl).some.1⟩
    have : Nonempty {i : ι // c i = 1} := hc_ne 1 le_rfl le_rfl
    simp only [Nat.zero_add, Nat.cast_zero, zero_mul, add_zero, Finset.Icc_self,
      Finset.sum_singleton, le_refl, and_self, ↓reduceDIte]
    let f : {i : ι // c i = 1} ↪ ι := Function.Embedding.subtype fun i ↦ c i = 1
    let g : ι ↪ {i : ι // c i = 1} :=
      ⟨fun i ↦ ⟨i, by have := hc_range i; omega⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
    have hhg : A = (A.submatrix f f).submatrix g g := rfl
    rw [isHermitian_eigenvalues₀_congr hhg hA.isHermitian
      ((hA.isHermitian.submatrix f).submatrix g)]
    exact (hA.isHermitian.submatrix f).eigenvalues₀_submatrix_le g ⟨0, Fintype.card_pos⟩
  | n + 1, ι, _, _, A, hA, c, hc_range, hc_ne => by
    have : Nonempty ι := ⟨(hc_ne 1 le_rfl (by omega)).some.1⟩
    let P : ι → Prop := fun i ↦ c i ≤ n + 1
    have hP₁ : Nonempty {i : ι // P i} :=
      ⟨⟨(hc_ne 1 le_rfl (by omega)).some.1,
        by have := (hc_ne 1 le_rfl (by omega)).some.2; dsimp [P]; omega⟩⟩
    have hP₂ : Nonempty {i : ι // ¬ P i} :=
      ⟨⟨(hc_ne (n + 2) (by omega) le_rfl).some.1,
        by have := (hc_ne (n + 2) (by omega) le_rfl).some.2; dsimp [P]; omega⟩⟩
    let f₁ : {i : ι // P i} ↪ ι := Function.Embedding.subtype P
    let f₂ : {i : ι // ¬ P i} ↪ ι := Function.Embedding.subtype (fun i ↦ ¬ P i)
    have h2block := eigenvalues₀_zero_add_last_le_of_compl hA P hP₁ hP₂
    let B : Matrix {i : ι // P i} {i : ι // P i} ℝ := A.submatrix f₁ f₁
    have hB : B.IsSymm := hA.submatrix f₁
    let c' : {i : ι // P i} → ℕ := fun x ↦ c x.1
    have hc'_range : ∀ x : {i : ι // P i}, 1 ≤ c' x ∧ c' x ≤ n + 1 :=
      fun x ↦ ⟨(hc_range x.1).1, x.2⟩
    have hc'_ne : ∀ t : ℕ, 1 ≤ t → t ≤ n + 1 → Nonempty {x : {i : ι // P i} // c' x = t} :=
      fun t ht1 htle ↦
        let ⟨y⟩ := hc_ne t ht1 (by omega)
        ⟨⟨⟨y.1, by dsimp [P]; omega⟩, y.2⟩⟩
    have hIH := eigenvalues₀_zero_add_mul_last_le_sum_blocks n hB c' hc'_range hc'_ne
    have hB_eig_eq :
        hB.isHermitian.eigenvalues₀ = (hA.isHermitian.submatrix f₁).eigenvalues₀ :=
      isHermitian_eigenvalues₀_congr rfl hB.isHermitian (hA.isHermitian.submatrix f₁)
    have hmin_le :
        hA.isHermitian.eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
          hB.isHermitian.eigenvalues₀
            ⟨Fintype.card {i : ι // P i} - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      have hcard_le : Fintype.card {i : ι // P i} ≤ Fintype.card ι :=
        Fintype.card_le_of_embedding f₁
      have hcard_pos : 0 < Fintype.card {i : ι // P i} := Fintype.card_pos
      let idxB : Fin (Fintype.card {i : ι // P i}) :=
        ⟨Fintype.card {i : ι // P i} - 1, Nat.sub_lt hcard_pos Nat.one_pos⟩
      have hinter := hA.isHermitian.eigenvalues₀_le_eigenvalues₀_submatrix f₁ idxB
      rw [← hB_eig_eq] at hinter
      have hidx_eq :
          Fin.cast (Nat.add_sub_of_le hcard_le)
              (idxB.addNat (Fintype.card ι - Fintype.card {i : ι // P i})) =
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        ext
        simp only [Fin.val_cast, Fin.val_addNat, idxB]
        omega
      rwa [hidx_eq] at hinter
    have hlast_block :
        (hA.isHermitian.submatrix f₂).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          let _ : Nonempty {i : ι // c i = n + 2} := hc_ne (n + 2) (by omega) le_rfl
          (hA.isHermitian.submatrix (Function.Embedding.subtype fun i ↦ c i = n + 2)).eigenvalues₀
            ⟨0, Fintype.card_pos⟩ := by
      have : Nonempty {i : ι // c i = n + 2} := hc_ne (n + 2) (by omega) le_rfl
      let e₁ : {i : ι // ¬ P i} ↪ {i : ι // c i = n + 2} :=
        ⟨fun x ↦ ⟨x.1, by have := hc_range x.1; have := x.2; dsimp [P] at this; omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : {i : ι // c i = n + 2} ↦ z.1) h)⟩
      let e₂ : {i : ι // c i = n + 2} ↪ {i : ι // ¬ P i} :=
        ⟨fun x ↦ ⟨x.1, by have := x.2; dsimp [P]; omega⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun z : {i : ι // ¬ P i} ↦ z.1) h)⟩
      exact eigenvalues₀_zero_eq_of_mutual_embedding (hA.isHermitian.submatrix f₂)
        (hA.isHermitian.submatrix (Function.Embedding.subtype fun i ↦ c i = n + 2))
        e₁ e₂ rfl rfl
    have hsum_blocks :
        (∑ t ∈ Finset.Icc 1 (n + 1),
          if ht : 1 ≤ t ∧ t ≤ n + 1 then
            let _ : Nonempty {x : {i : ι // P i} // c' x = t} := hc'_ne t ht.1 ht.2
            (hB.isHermitian.submatrix (Function.Embedding.subtype fun x ↦ c' x = t)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩
          else 0) =
        ∑ t ∈ Finset.Icc 1 (n + 1),
          if ht : 1 ≤ t ∧ t ≤ n + 2 then
            let _ : Nonempty {i : ι // c i = t} := hc_ne t ht.1 ht.2
            (hA.isHermitian.submatrix (Function.Embedding.subtype fun i ↦ c i = t)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩
          else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htle⟩
      have ht2 : 1 ≤ t ∧ t ≤ n + 2 := ⟨ht1, by omega⟩
      rw [dite_eq_left ⟨ht1, htle⟩, dite_eq_left ht2]
      have : Nonempty {x : {i : ι // P i} // c' x = t} := hc'_ne t ht1 htle
      have : Nonempty {i : ι // c i = t} := hc_ne t ht1 ht2.2
      let u₁ : {x : {i : ι // P i} // c' x = t} ↪ {i : ι // c i = t} :=
        ⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : {i : ι // c i = t} ↦ z.1) h))⟩
      let u₂ : {i : ι // c i = t} ↪ {x : {i : ι // P i} // c' x = t} :=
        ⟨fun y ↦ ⟨⟨y.1, by dsimp [P]; omega⟩, y.2⟩,
          fun a b h ↦ Subtype.ext (congrArg (fun z : {x : {i : ι // P i} // c' x = t} ↦ z.1.1) h)⟩
      exact eigenvalues₀_zero_eq_of_mutual_embedding
        (hB.isHermitian.submatrix (Function.Embedding.subtype fun x ↦ c' x = t))
        (hA.isHermitian.submatrix (Function.Embedding.subtype fun i ↦ c i = t))
        u₁ u₂ rfl rfl
    have hsplit_Icc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    rw [hsplit_Icc, Finset.sum_insert hnot_mem]
    have hdite_last :
        (if ht : 1 ≤ n + 2 ∧ n + 2 ≤ n + 2 then
          let _ : Nonempty {i : ι // c i = n + 2} := hc_ne (n + 2) ht.1 ht.2
          (hA.isHermitian.submatrix
            (Function.Embedding.subtype fun i ↦ c i = n + 2)).eigenvalues₀ ⟨0, Fintype.card_pos⟩
        else 0) = (hA.isHermitian.submatrix f₂).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [dite_eq_left ⟨by omega, le_rfl⟩, hlast_block]
    rw [hdite_last, ← hsum_blocks]
    have hmul_min :
        (n : ℝ) * hA.isHermitian.eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
          (n : ℝ) * hB.isHermitian.eigenvalues₀
            ⟨Fintype.card {i : ι // P i} - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg n)
    have hB0 :
        hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          (hA.isHermitian.submatrix f₁).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      congrFun hB_eig_eq ⟨0, Fintype.card_pos⟩
    push_cast
    linarith

end PrivateHelpers

/-! ### Subsection 9.1: Unified spectral radius bounds, spanning 2-graph, and interlacing -/

section Subsection9_1

variable {V E : Type*}

/-- Sum-of-squares eigenvalue identity in terms of unified degrees and included edges: for a
multi-hypergraph `H` with nonempty edges and no multiple edges,
`∑ i, (unifiedEigenvalues H i) ^ 2 = (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) -
includedEdgeCount H`. -/
theorem sum_sq_unifiedEigenvalues_eq_sum_unifiedDegree_sub {H : MultiHypergraph V E}
    (hH : HasNonemptyEdges H) (hmult : HasNoMultipleEdges H) :
    ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 =
      (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ) := by
  rw [sum_sq_unifiedEigenvalues_of_hasNoMultipleEdges hmult]
  have hdeg := congrArg (Nat.cast (R := ℝ)) (sum_unifiedIndex_unifiedDegree hH)
  have h1 :
      (∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S)) =
        ∑ S ∈ distinctEdges H, #(twoPartitions S) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [edgeMult_eq_one_of_mem_distinctEdges hmult hS, one_mul]
  rw [h1] at hdeg
  push_cast at hdeg ⊢
  linarith

/-- Cauchy--Schwarz upper bound on the squared unified spectral radius of a simple hypergraph `H`
with nonempty vertex set (`Part1.tex`, lines 878--900):
`(unifiedSpectralRadius H hV) ^ 2 ≤ ((eIndex H - 1 : ℝ) / eIndex H) *
((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - includedEdgeCount H)`. -/
theorem sq_unifiedSpectralRadius_le {H : MultiHypergraph V E} (hH : IsSimple H)
    (hV : H.verts.Nonempty) :
    (unifiedSpectralRadius H hV) ^ 2 ≤
      ((eIndex H - 1 : ℝ) / eIndex H) *
        ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) := by
  classical
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  let i₀ : Fin (eIndex H) := ⟨0, hk_pos⟩
  let R : Finset (Fin (eIndex H)) := Finset.univ.erase i₀
  have hcardR : #R = eIndex H - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hcastR : (#R : ℝ) = (eIndex H : ℝ) - 1 := by
    rw [hcardR, Nat.cast_sub hk_pos, Nat.cast_one]
  have hsum0 : unifiedSpectralRadius H hV + ∑ i ∈ R, unifiedEigenvalues H i = 0 := by
    rw [unifiedSpectralRadius_def, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact sum_unifiedEigenvalues_eq_zero_of_isLoopless hH.1
  have hlam1_eq : (unifiedSpectralRadius H hV) ^ 2 = (∑ i ∈ R, unifiedEigenvalues H i) ^ 2 := by
    have : unifiedSpectralRadius H hV = -(∑ i ∈ R, unifiedEigenvalues H i) := by linarith
    rw [this, neg_sq]
  have hcs :
      (∑ i ∈ R, unifiedEigenvalues H i) ^ 2 ≤
        ((eIndex H : ℝ) - 1) * ∑ i ∈ R, (unifiedEigenvalues H i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun i ↦ unifiedEigenvalues H i) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hcastR] at h
    linarith
  have hsq_split :
      (unifiedSpectralRadius H hV) ^ 2 + ∑ i ∈ R, (unifiedEigenvalues H i) ^ 2 =
        (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ) := by
    rw [unifiedSpectralRadius_def]
    change (unifiedEigenvalues H i₀) ^ 2 + ∑ i ∈ R, (unifiedEigenvalues H i) ^ 2 = _
    rw [Finset.add_sum_erase Finset.univ
      (fun i : Fin (eIndex H) ↦ (unifiedEigenvalues H i) ^ 2) (Finset.mem_univ i₀)]
    exact sum_sq_unifiedEigenvalues_eq_sum_unifiedDegree_sub hH.1.hasNonemptyEdges hH.2
  have hmul :
      (eIndex H : ℝ) * (unifiedSpectralRadius H hV) ^ 2 ≤
        ((eIndex H : ℝ) - 1) *
          ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) := by
    nlinarith
  rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hk_pos)] at hmul
  calc
    (unifiedSpectralRadius H hV) ^ 2
      ≤ ((eIndex H : ℝ) - 1) *
          ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) /
          (eIndex H : ℝ) := hmul
    _ = (((eIndex H : ℝ) - 1) / (eIndex H : ℝ)) *
          ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) := by ring

/-- In the associated graph `assocGraph H`, the degree of any part `S ∈ I(H)` never exceeds
`H.degree v` for any vertex `v ∈ S.1`. -/
theorem degree_assocGraph_le_degree (H : MultiHypergraph V E) [DecidableRel (assocGraph H).Adj]
    (S : unifiedIndex H) {v : V} (hv : v ∈ S.1) :
    (assocGraph H).degree S ≤ H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, MultiHypergraph.degree_def]
  have hex : ∀ S' : ((assocGraph H).neighborFinset S),
      ∃ e ∈ H.incEdges v, H.inc e = S.1 ∪ S'.1.1 := by
    rintro ⟨S', hS'⟩
    have hadj : PartAdj H S.1 S'.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hS'
    rcases partAdj_iff.mp hadj with ⟨_, _, _, hm⟩
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hm
    have hm_pos : 0 < edgeMult H (S.1 ∪ S'.1) := hm
    obtain ⟨e, he, hinc⟩ :=
      mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hm_pos)
    refine ⟨e, MultiHypergraph.mem_incEdges_iff.mpr
      ⟨he, hinc ▸ Finset.mem_union_left _ hv⟩, hinc⟩
  let f : ((assocGraph H).neighborFinset S) → H.incEdges v :=
    fun x ↦ ⟨Classical.choose (hex x), (Classical.choose_spec (hex x)).1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx := (Classical.choose_spec (hex x)).2
    have hy := (Classical.choose_spec (hex y)).2
    have hf_val : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    dsimp only [f] at hf_val
    have heq : S.1 ∪ x.1.1 = S.1 ∪ y.1.1 := by
      rw [← hx, ← hy, hf_val]
    have hdx : Disjoint S.1 x.1.1 :=
      (partAdj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp x.2)).2.2.1
    have hdy : Disjoint S.1 y.1.1 :=
      (partAdj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp y.2)).2.2.1
    have hx_sub : x.1.1 = (S.1 ∪ x.1.1) \ S.1 :=
      (Finset.union_sdiff_cancel_left hdx).symm
    have hy_sub : y.1.1 = (S.1 ∪ y.1.1) \ S.1 :=
      (Finset.union_sdiff_cancel_left hdy).symm
    exact Subtype.ext (Subtype.ext (by rw [hx_sub, hy_sub, heq]))
  rw [← Fintype.card_coe ((assocGraph H).neighborFinset S), ← Fintype.card_coe (H.incEdges v)]
  exact Fintype.card_le_of_injective f hf_inj

/-- For a simple hypergraph `H`, every indexed unified eigenvalue satisfies
`|unifiedEigenvalues H i| ≤ maxDegree H` (`Part1.tex`, lines 901--909). -/
theorem abs_unifiedEigenvalues_le_maxDegree {H : MultiHypergraph V E} (hH : IsSimple H)
    (i : Fin (eIndex H)) : |unifiedEigenvalues H i| ≤ (maxDegree H : ℝ) := by
  classical
  have hrow : ∀ S : unifiedIndex H, ∑ S' : unifiedIndex H, |unifiedMatrix ℝ H S S'| ≤
      (maxDegree H : ℝ) := by
    intro S
    obtain ⟨v, hv⟩ := nonempty_of_mem_unifiedIndex S.2
    have hvV : v ∈ H.verts := subset_verts_of_mem_unifiedIndex S.2 hv
    have hadj : ∀ S' : unifiedIndex H,
        |unifiedMatrix ℝ H S S'| =
          if (assocGraph H).Adj S S' then (1 : ℝ) else 0 := fun S' ↦ by
      rw [← adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH, SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    simp_rw [hadj]
    have hcard :
        (∑ S' : unifiedIndex H, if (assocGraph H).Adj S S' then (1 : ℝ) else 0) =
          (((assocGraph H).degree S : ℕ) : ℝ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        Nat.cast_one]
      have hf : ∑ _x ∈ (assocGraph H).neighborFinset S, (1 : ℝ) =
          ∑ S' : unifiedIndex H, if S' ∈ (assocGraph H).neighborFinset S then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      rw [hf]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
    exact Nat.cast_le.mpr
      ((degree_assocGraph_le_degree H S hv).trans (degree_le_maxDegree hvV))
  rw [unifiedEigenvalues_eq_eigenvalues₀]
  exact abs_eigenvalues₀_le_of_row_sum_le (isHermitian_unifiedMatrix_real H) hrow _

/-- For a simple hypergraph `H`, every eigenvalue in `unifiedSpectrum H` has absolute value at most
`maxDegree H`. -/
theorem abs_le_maxDegree_of_mem_unifiedSpectrum {H : MultiHypergraph V E} (hH : IsSimple H)
    {r : ℝ} (hr : r ∈ unifiedSpectrum H) : |r| ≤ (maxDegree H : ℝ) := by
  rw [unifiedSpectrum_def, Multiset.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  exact abs_unifiedEigenvalues_le_maxDegree hH i

/-- For a simple hypergraph `H` with nonempty vertex set, `unifiedSpectralRadius H hV ≤ maxDegree H`
(`Part1.tex`, line 909). -/
theorem unifiedSpectralRadius_le_maxDegree {H : MultiHypergraph V E} (hH : IsSimple H)
    (hV : H.verts.Nonempty) : unifiedSpectralRadius H hV ≤ (maxDegree H : ℝ) := by
  rw [unifiedSpectralRadius_def]
  exact (le_abs_self _).trans (abs_unifiedEigenvalues_le_maxDegree hH ⟨0, eIndex_pos hV⟩)

/-- Rayleigh lower bound on the unified spectral radius (`Part1.tex`, lines 910--925):
for any hypergraph `H` with nonempty vertex set and nonempty edges,
`(minUnifiedDegree H : ℝ) - (includedEdgeCount H : ℝ) / eIndex H ≤ unifiedSpectralRadius H hV`. -/
theorem minUnifiedDegree_sub_div_le_unifiedSpectralRadius {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hH : HasNonemptyEdges H) :
    (minUnifiedDegree H : ℝ) - (includedEdgeCount H : ℝ) / (eIndex H : ℝ) ≤
      unifiedSpectralRadius H hV := by
  have hk_pos : 0 < eIndex H := eIndex_pos hV
  have h1 :
      (minUnifiedDegree H : ℝ) ≤
        (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / (eIndex H : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
    have hsum :
        ∑ _S ∈ unifiedIndex H, (minUnifiedDegree H : ℝ) ≤
          ∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ) :=
      Finset.sum_le_sum fun S hS ↦ Nat.cast_le.mpr (minUnifiedDegree_le_unifiedDegree hS)
    simpa [eIndex_def, mul_comm] using hsum
  have h2 :
      ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) /
          (eIndex H : ℝ) =
        (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') /
          (eIndex H : ℝ) := by
    congr 1
    linarith [sum_sum_unifiedMatrix_eq_sum_unifiedDegree hH]
  calc
    (minUnifiedDegree H : ℝ) - (includedEdgeCount H : ℝ) / (eIndex H : ℝ)
      ≤ (∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / (eIndex H : ℝ) -
          (includedEdgeCount H : ℝ) / (eIndex H : ℝ) := by linarith
    _ = ((∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) - (includedEdgeCount H : ℝ)) /
          (eIndex H : ℝ) := by ring
    _ = (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') /
          (eIndex H : ℝ) := h2
    _ ≤ unifiedSpectralRadius H hV := sum_sum_div_eIndex_le_unifiedSpectralRadius hV

/-- The spanning induced $2$-edge subgraph $G$ of `H` on `H.verts`: two distinct vertices
`u, v : H.verts` are adjacent iff `1 ≤ edgeMult H {u.1, v.1}`. -/
def spanningTwoGraph (H : MultiHypergraph V E) : SimpleGraph H.verts where
  Adj u v := u ≠ v ∧ 1 ≤ @edgeMult V E H
    (@Insert.insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u.1 {v.1})
  symm := ⟨fun u v h ↦ by
    classical
    refine ⟨h.1.symm, ?_⟩
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at h ⊢
    change 1 ≤ edgeMult H ({v.1, u.1} : Finset V)
    rw [Finset.pair_comm]
    exact h.2⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `spanningTwoGraph H`. -/
@[simp, grind =]
lemma spanningTwoGraph_adj_iff (H : MultiHypergraph V E) (u v : H.verts) :
    (spanningTwoGraph H).Adj u v ↔
      let _ := Classical.decEq V
      u ≠ v ∧ 1 ≤ edgeMult H {u.1, v.1} := by
  classical
  change (u ≠ v ∧
      1 ≤ edgeMult H (@Insert.insert V (Finset V) (@Finset.instInsert V _) u.1 {v.1})) ↔ _
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

/-- A multi-hypergraph `H` is a *graph hypergraph* if it is $2$-uniform and simple
(`Part1.tex`, line 985). -/
def IsGraphHypergraph (H : MultiHypergraph V E) : Prop :=
  H.IsUniform 2 ∧ IsSimple H

/-- Characterization of `IsGraphHypergraph`. -/
@[simp, grind =]
lemma isGraphHypergraph_iff {H : MultiHypergraph V E} :
    IsGraphHypergraph H ↔ H.IsUniform 2 ∧ IsSimple H := Iff.rfl

/-- `H'` is a *spanning subhypergraph* of `H` if `H'.IsSubhypergraph H` and `H'.verts = H.verts`
(`Part1.tex`, line 985). -/
def IsSpanningSubhypergraph (H' H : MultiHypergraph V E) : Prop :=
  H'.IsSubhypergraph H ∧ H'.verts = H.verts

/-- Characterization of `IsSpanningSubhypergraph`. -/
@[simp, grind =]
lemma isSpanningSubhypergraph_iff {H' H : MultiHypergraph V E} :
    IsSpanningSubhypergraph H' H ↔ H'.IsSubhypergraph H ∧ H'.verts = H.verts := Iff.rfl

/-- `H'` is an *induced $2$-edge subgraph* of `H` if `H'` is a $2$-uniform subhypergraph of `H`
whose edges are all active $2$-edges of `H` contained in `H'.verts` (`Part1.tex`, line 985). -/
def IsInducedTwoGraph (H' H : MultiHypergraph V E) : Prop :=
  H'.IsSubhypergraph H ∧ H'.IsUniform 2 ∧
    H'.edges = @Finset.filter E (fun e ↦ #(H.inc e) = 2 ∧ H.inc e ⊆ H'.verts)
      (Classical.decPred _) H.edges

/-- Characterization of `IsInducedTwoGraph`. -/
@[simp, grind =]
lemma isInducedTwoGraph_iff {H' H : MultiHypergraph V E} :
    IsInducedTwoGraph H' H ↔
      H'.IsSubhypergraph H ∧ H'.IsUniform 2 ∧
        H'.edges = @Finset.filter E (fun e ↦ #(H.inc e) = 2 ∧ H.inc e ⊆ H'.verts)
          (Classical.decPred _) H.edges := Iff.rfl

/-- When `H` is loopless and every unordered pair of distinct vertices has edge multiplicity at most
`1` (in particular whenever `IsSimple H`), the adjacency matrix of `spanningTwoGraph H` over `ℝ`
coincides with the singleton principal submatrix of `unifiedMatrix ℝ H`. -/
theorem adjMatrix_spanningTwoGraph_eq_submatrix {H : MultiHypergraph V E}
    (hloop : IsLoopless H)
    (hmul2 : ∀ u v : H.verts, u ≠ v →
      let _ := Classical.decEq V
      edgeMult H {u.1, v.1} ≤ 1)
    [DecidableRel (spanningTwoGraph H).Adj] :
    (spanningTwoGraph H).adjMatrix ℝ =
      (unifiedMatrix ℝ H).submatrix (singletonEmb H) (singletonEmb H) := by
  classical
  ext u v
  rw [SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply]
  change (if (spanningTwoGraph H).Adj u v then (1 : ℝ) else 0) =
    unifiedMatrix ℝ H (singletonIndex H u.1 u.2) (singletonIndex H v.1 v.2)
  by_cases huv : u = v
  · subst huv
    have hna : ¬ (spanningTwoGraph H).Adj u u := (spanningTwoGraph H).loopless.irrefl u
    rw [ite_eq_right_iff.mpr fun h ↦ (hna h).elim,
      unifiedMatrix_apply_diag_of_isLoopless ℝ hloop]
  · have hne_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hdisj : Disjoint (singletonIndex H u.1 u.2).1 (singletonIndex H v.1 v.2).1 := by
      rw [coe_singletonIndex, coe_singletonIndex, Finset.disjoint_singleton]
      exact hne_val
    rw [unifiedMatrix_apply_of_disjoint ℝ H hdisj,
      Subsingleton.elim (Classical.decEq V) inferInstance]
    dsimp only
    have hpair : (singletonIndex H u.1 u.2).1 ∪ (singletonIndex H v.1 v.2).1 = {u.1, v.1} := by
      rw [coe_singletonIndex, coe_singletonIndex, Finset.singleton_union]
    rw [hpair]
    have hle1 : edgeMult H {u.1, v.1} ≤ 1 := by
      simpa only [Subsingleton.elim (Classical.decEq V) inferInstance] using hmul2 u v huv
    by_cases hm : 1 ≤ edgeMult H {u.1, v.1}
    · have hm1 : edgeMult H {u.1, v.1} = 1 := by omega
      have ha : (spanningTwoGraph H).Adj u v := by
        rw [spanningTwoGraph_adj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
        exact ⟨huv, hm⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim, hm1, Nat.cast_one]
    · have hm0 : edgeMult H {u.1, v.1} = 0 := by omega
      have hna : ¬ (spanningTwoGraph H).Adj u v := fun h ↦ by
        rw [spanningTwoGraph_adj_iff, Subsingleton.elim (Classical.decEq V) inferInstance] at h
        exact hm h.2
      rw [ite_eq_right_iff.mpr fun h ↦ (hna h).elim, hm0, Nat.cast_zero]

/-- Specialization of `adjMatrix_spanningTwoGraph_eq_submatrix` to simple hypergraphs. -/
theorem adjMatrix_spanningTwoGraph_eq_submatrix_of_isSimple {H : MultiHypergraph V E}
    (hH : IsSimple H) [DecidableRel (spanningTwoGraph H).Adj] :
    (spanningTwoGraph H).adjMatrix ℝ =
      (unifiedMatrix ℝ H).submatrix (singletonEmb H) (singletonEmb H) :=
  adjMatrix_spanningTwoGraph_eq_submatrix hH.1
    (fun _ _ _ ↦ hasNoMultipleEdges_iff_edgeMult_le_one.mp hH.2 _)

/-- When `H` is loopless, has edge multiplicity at most `1` on every unordered pair of distinct
vertices, and has nonempty vertex set, the largest eigenvalue of `spanningTwoGraph H` is bounded
above by `unifiedSpectralRadius H hV`. -/
lemma adjEigenvalues_zero_spanningTwoGraph_le {H : MultiHypergraph V E}
    (hloop : IsLoopless H)
    (hmul2 : ∀ u v : H.verts, u ≠ v →
      let _ := Classical.decEq V
      edgeMult H {u.1, v.1} ≤ 1)
    (hV : H.verts.Nonempty) [DecidableEq H.verts] [DecidableRel (spanningTwoGraph H).Adj] :
    let _ : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
    (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ unifiedSpectralRadius H hV := by
  classical
  have : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  rw [SimpleGraph.adjEigenvalues_def]
  have hsub : (spanningTwoGraph H).adjMatrix ℝ =
      (unifiedMatrix ℝ H).submatrix (singletonEmb H) (singletonEmb H) :=
    adjMatrix_spanningTwoGraph_eq_submatrix hloop hmul2
  rw [isHermitian_eigenvalues₀_congr hsub (spanningTwoGraph H).isHermitian_adjMatrix_real
    ((isHermitian_unifiedMatrix_real H).submatrix (singletonEmb H))]
  have hinter :=
    (isHermitian_unifiedMatrix_real H).eigenvalues₀_submatrix_le (singletonEmb H)
      ⟨0, Fintype.card_pos⟩
  rw [unifiedSpectralRadius_def, unifiedEigenvalues_eq_eigenvalues₀]
  exact hinter

/-- **Repaired Theorem 9.4 (`Part1.tex`, lines 927--938)**: for a loopless hypergraph `H` with
nonempty vertex set `hV : H.verts.Nonempty` and edge multiplicity at most `1` on every unordered
pair of distinct vertices (allowing arbitrary multiple edges of cardinality $\ge 3$), with
`m = maxRank H`, `k = eIndex H`, and spanning induced $2$-edge graph `G = spanningTwoGraph H`,
`(3 - (m : ℝ)) * unifiedSpectralRadius H hV + ((m : ℝ) - 2) * unifiedEigenvalues H ⟨k - 1, _⟩ ≤
G.adjEigenvalues ⟨0, _⟩`. -/
theorem three_sub_maxRank_mul_unifiedSpectralRadius_add_le {H : MultiHypergraph V E}
    (hloop : IsLoopless H)
    (hmul2 : ∀ u v : H.verts, u ≠ v →
      let _ := Classical.decEq V
      edgeMult H {u.1, v.1} ≤ 1)
    (hV : H.verts.Nonempty) [DecidableEq H.verts]
    [DecidableRel (spanningTwoGraph H).Adj] :
    let _ : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
    let m := maxRank H
    let k := eIndex H
    (3 - (m : ℝ)) * unifiedSpectralRadius H hV +
        ((m : ℝ) - 2) * unifiedEigenvalues H ⟨k - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ ≤
      (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  intro _ m k
  set G := spanningTwoGraph H
  classical
  suffices h : (3 - (m : ℝ)) * unifiedSpectralRadius H hV +
      ((m : ℝ) - 2) * unifiedEigenvalues H ⟨k - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ ≤
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ from h.trans_eq (by congr!)
  have hk_pos : 0 < k := eIndex_pos hV
  have hG_le : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ unifiedSpectralRadius H hV :=
    adjEigenvalues_zero_spanningTwoGraph_le hloop hmul2 hV
  have hG_nonneg : 0 ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.adjSpectralRadius_nonneg
  have hlam1_nonneg : 0 ≤ unifiedSpectralRadius H hV :=
    unifiedSpectralRadius_nonneg_of_trace_zero hV (trace_unifiedMatrix_of_isLoopless ℝ hloop)
  have hm_cases : m = 0 ∨ m = 2 ∨ 3 ≤ m := by
    by_cases he : H.edges = ∅
    · left
      exact (maxRank_eq_zero_iff hloop.hasNonemptyEdges).mpr he
    · obtain ⟨e, he_mem, hcard_e⟩ :=
        exists_card_inc_eq_maxRank (Finset.nonempty_iff_ne_empty.mpr he)
      have h2le : 2 ≤ #(H.inc e) := hloop he_mem
      have hm2 : 2 ≤ m := by dsimp only [m]; rw [← hcard_e]; exact h2le
      omega
  rcases hm_cases with hm0 | hm2 | hm3
  · have hE0 : H.edges = ∅ := (maxRank_eq_zero_iff hloop.hasNonemptyEdges).mp hm0
    have hU0 : unifiedMatrix ℝ H = 0 := by
      ext S S'
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance]
      have hedge_zero : ∀ A : Finset V, edgeMult H A = 0 := fun A ↦ by
        rw [edgeMult_def, hE0, Finset.filter_empty, Finset.card_empty]
      split_ifs <;> simp [hedge_zero]
    have hG0 : G.adjMatrix ℝ = 0 := by
      ext u v
      rw [SimpleGraph.adjMatrix_apply]
      have hnot : ¬ G.Adj u v := by
        intro hadj
        rw [spanningTwoGraph_adj_iff, Subsingleton.elim (Classical.decEq V) inferInstance] at hadj
        have h1 : 1 ≤ edgeMult H {u.1, v.1} := hadj.2
        rw [edgeMult_def, hE0, Finset.filter_empty, Finset.card_empty] at h1
        omega
      simp [hnot]
    have hU_eig0 : ∀ i : Fin k, unifiedEigenvalues H i = 0 := fun i ↦ by
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      have hz := congrFun ((isHermitian_unifiedMatrix_real H).eigenvalues_eq_zero_iff.mpr hU0)
      have hcard_k : Fintype.card (unifiedIndex H) = k := Fintype.card_coe (unifiedIndex H)
      let j := finCongr hcard_k.symm i
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (unifiedIndex H)))
      have hidx := hz (e j)
      have heq : (isHermitian_unifiedMatrix_real H).eigenvalues (e j) =
          (isHermitian_unifiedMatrix_real H).eigenvalues₀ j := by
        simp [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact heq.symm.trans hidx
    have hrad0 : unifiedSpectralRadius H hV = 0 := by
      rw [unifiedSpectralRadius_def]; exact hU_eig0 _
    have hGeig0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 0 := by
      rw [SimpleGraph.adjEigenvalues_def]
      have hz := congrFun (G.isHermitian_adjMatrix_real.eigenvalues_eq_zero_iff.mpr hG0)
      let j : Fin (Fintype.card H.verts) := ⟨0, Fintype.card_pos⟩
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card H.verts))
      have hidx := hz (e j)
      have heq : G.isHermitian_adjMatrix_real.eigenvalues (e j) =
          G.isHermitian_adjMatrix_real.eigenvalues₀ j := by
        simp [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact heq.symm.trans hidx
    rw [hm0, hrad0, hU_eig0, hGeig0]
    norm_num
  · have hG_eq : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = unifiedSpectralRadius H hV := by
      have hsubI : ∀ S ∈ unifiedIndex H, #S = 1 := fun S hS ↦ by
        rcases mem_unifiedIndex_iff.mp hS with ⟨v, _, rfl⟩ | ⟨e, he, hSne, hSsub⟩
        · exact Finset.card_singleton v
        · have hle : #(H.inc e) ≤ m := card_inc_le_maxRank he
          have hlt : #S < #(H.inc e) := Finset.card_lt_card hSsub
          have hpos : 0 < #S := Finset.card_pos.mpr hSne
          omega
      let g : unifiedIndex H ↪ H.verts :=
        ⟨fun S ↦ ⟨Classical.choose (Finset.card_eq_one.mp (hsubI S.1 S.2)), by
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp (hsubI S.1 S.2))
          exact Finset.singleton_subset_iff.mp (hspec ▸ subset_verts_of_mem_unifiedIndex S.2)⟩,
        fun S₁ S₂ h ↦ by
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (hsubI S₁.1 S₁.2))
          have h2 := Classical.choose_spec (Finset.card_eq_one.mp (hsubI S₂.1 S₂.2))
          have hv : Classical.choose (Finset.card_eq_one.mp (hsubI S₁.1 S₁.2)) =
              Classical.choose (Finset.card_eq_one.mp (hsubI S₂.1 S₂.2)) :=
            congrArg (fun z : H.verts ↦ z.1) h
          exact Subtype.ext (by rw [h1, h2, hv])⟩
      have hg_inv : ∀ S : unifiedIndex H, singletonEmb H (g S) = S := fun S ↦ by
        apply Subtype.ext
        rw [singletonEmb_apply, coe_singletonIndex]
        exact (Classical.choose_spec (Finset.card_eq_one.mp (hsubI S.1 S.2))).symm
      have hUsub : unifiedMatrix ℝ H = (G.adjMatrix ℝ).submatrix g g := by
        ext S₁ S₂
        rw [Matrix.submatrix_apply, adjMatrix_spanningTwoGraph_eq_submatrix hloop hmul2,
          Matrix.submatrix_apply, hg_inv S₁, hg_inv S₂]
      have hGsub :
          G.adjMatrix ℝ = (unifiedMatrix ℝ H).submatrix (singletonEmb H) (singletonEmb H) :=
        adjMatrix_spanningTwoGraph_eq_submatrix hloop hmul2
      have hnon : Nonempty (unifiedIndex H) :=
        Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, ← eIndex_def]; exact hk_pos)
      rw [SimpleGraph.adjEigenvalues_def, unifiedSpectralRadius_def,
        unifiedEigenvalues_eq_eigenvalues₀]
      exact (eigenvalues₀_zero_eq_of_mutual_embedding (isHermitian_unifiedMatrix_real H)
        G.isHermitian_adjMatrix_real g (singletonEmb H) hUsub hGsub).symm
    rw [hm2, hG_eq]
    norm_num
  · have hE_ne : H.edges.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have : m = 0 := (maxRank_eq_zero_iff hloop.hasNonemptyEdges).mpr he
      omega
    obtain ⟨e_max, he_max_mem, he_max_card⟩ := exists_card_inc_eq_maxRank hE_ne
    have hcard_range : ∀ S : unifiedIndex H, 1 ≤ #S.1 ∧ #S.1 ≤ m - 1 := by
      intro S
      refine ⟨Finset.card_pos.mpr (nonempty_of_mem_unifiedIndex S.2), ?_⟩
      rcases mem_unifiedIndex_iff.mp S.2 with ⟨v, _, hv_eq⟩ | ⟨e, he, _, hSsub⟩
      · rw [hv_eq, Finset.card_singleton]; omega
      · have := Finset.card_lt_card hSsub
        have := card_inc_le_maxRank he
        omega
    have hcard_ne : ∀ t : ℕ, 1 ≤ t → t ≤ m - 1 → Nonempty {S : unifiedIndex H // #S.1 = t} := by
      intro t ht1 htle
      obtain ⟨A, hAsub, hAcard⟩ :=
        Finset.exists_subset_card_eq (show t ≤ #(H.inc e_max) by omega)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAssub : A ⊂ H.inc e_max := by
        rw [Finset.ssubset_iff_of_subset hAsub]
        have hlt : #A < #(H.inc e_max) := by omega
        obtain ⟨x, hx_in, hx_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
          ⟨hAsub, fun h ↦ by rw [h] at hlt; omega⟩)
        exact ⟨x, hx_in, hx_not⟩
      exact ⟨⟨⟨A, mem_unifiedIndex_iff.mpr (Or.inr ⟨e_max, he_max_mem, hAne, hAssub⟩)⟩, hAcard⟩⟩
    have hm_sub : m - 2 + 1 = m - 1 := by omega
    have hcard_range' : ∀ S : unifiedIndex H, 1 ≤ #S.1 ∧ #S.1 ≤ (m - 2) + 1 := by
      intro S; rw [hm_sub]; exact hcard_range S
    have hcard_ne' :
        ∀ t : ℕ, 1 ≤ t → t ≤ (m - 2) + 1 → Nonempty {S : unifiedIndex H // #S.1 = t} := by
      intro t ht1 htle; rw [hm_sub] at htle; exact hcard_ne t ht1 htle
    have hblock := eigenvalues₀_zero_add_mul_last_le_sum_blocks (m - 2)
      (isSymm_unifiedMatrix ℝ H) (fun S : unifiedIndex H ↦ #S.1) hcard_range' hcard_ne'
    have hnon : Nonempty (unifiedIndex H) :=
      ⟨(hcard_ne' 1 le_rfl (Nat.le_add_left 1 (m - 2))).some.1⟩
    have hcard_k : Fintype.card (unifiedIndex H) = k := Fintype.card_coe (unifiedIndex H)
    have hlam1_eq :
        (isSymm_unifiedMatrix ℝ H).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          unifiedSpectralRadius H hV := by
      rw [unifiedSpectralRadius_def, unifiedEigenvalues_eq_eigenvalues₀]
      rfl
    have hlamk_eq :
        (isSymm_unifiedMatrix ℝ H).isHermitian.eigenvalues₀
            ⟨Fintype.card (unifiedIndex H) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ := by
      rw [unifiedEigenvalues_eq_eigenvalues₀]
      congr 1
      exact Fin.ext (congrArg (· - 1) hcard_k)
    have hblock' :
        unifiedSpectralRadius H hV +
          ((m - 2 : ℕ) : ℝ) * unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤
        ∑ t ∈ Finset.Icc 1 (m - 2 + 1),
          if ht : 1 ≤ t ∧ t ≤ m - 2 + 1 then
            let _ : Nonempty {S : unifiedIndex H // #S.1 = t} := hcard_ne' t ht.1 ht.2
            ((isSymm_unifiedMatrix ℝ H).isHermitian.submatrix
              (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = t)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩
          else 0 := by
      convert hblock using 2
      · exact hlam1_eq.symm
      · congr 1; exact hlamk_eq.symm
    have hsplit1 :
        Finset.Icc 1 (m - 2 + 1) = insert 1 (Finset.Icc 2 (m - 1)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 1 ∉ Finset.Icc 2 (m - 1) := by simp
    rw [hsplit1, Finset.sum_insert hnot1] at hblock'
    have hterm1 :
        (if ht : 1 ≤ 1 ∧ 1 ≤ m - 2 + 1 then
          let _ : Nonempty {S : unifiedIndex H // #S.1 = 1} := hcard_ne' 1 ht.1 ht.2
          ((isSymm_unifiedMatrix ℝ H).isHermitian.submatrix
            (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1)).eigenvalues₀
            ⟨0, Fintype.card_pos⟩
        else 0) = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
      rw [dite_eq_left ⟨le_rfl, by omega⟩]
      have hne_sub : Nonempty {S : unifiedIndex H // #S.1 = 1} := hcard_ne' 1 le_rfl (by omega)
      let e₁ : {S : unifiedIndex H // #S.1 = 1} ↪ H.verts :=
        ⟨fun S ↦ ⟨Classical.choose (Finset.card_eq_one.mp S.2), by
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp S.2)
          exact Finset.singleton_subset_iff.mp (hspec ▸ subset_verts_of_mem_unifiedIndex S.1.2)⟩,
        fun S₁ S₂ h ↦ by
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp S₁.2)
          have h2 := Classical.choose_spec (Finset.card_eq_one.mp S₂.2)
          have hv : Classical.choose (Finset.card_eq_one.mp S₁.2) =
              Classical.choose (Finset.card_eq_one.mp S₂.2) :=
            congrArg (fun z : H.verts ↦ z.1) h
          exact Subtype.ext (Subtype.ext (by rw [h1, h2, hv]))⟩
      let e₂ : H.verts ↪ {S : unifiedIndex H // #S.1 = 1} :=
        ⟨fun v ↦ ⟨singletonEmb H v, by simp⟩,
          fun v₁ v₂ h ↦ (singletonEmb H).injective
            (congrArg (fun z : {S : unifiedIndex H // #S.1 = 1} ↦ z.1) h)⟩
      have he₁₂ : (unifiedMatrix ℝ H).submatrix
            (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1)
            (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1) =
          (G.adjMatrix ℝ).submatrix e₁ e₁ := by
        ext S₁ S₂
        simp only [Matrix.submatrix_apply, Function.Embedding.subtype_apply]
        have h1 : S₁.1 = singletonEmb H (e₁ S₁) := by
          apply Subtype.ext
          rw [singletonEmb_apply, coe_singletonIndex]
          exact Classical.choose_spec (Finset.card_eq_one.mp S₁.2)
        have h2 : S₂.1 = singletonEmb H (e₁ S₂) := by
          apply Subtype.ext
          rw [singletonEmb_apply, coe_singletonIndex]
          exact Classical.choose_spec (Finset.card_eq_one.mp S₂.2)
        rw [adjMatrix_spanningTwoGraph_eq_submatrix hloop hmul2, Matrix.submatrix_apply]
        exact congrArg₂ (unifiedMatrix ℝ H) h1 h2
      have he₂₁ : G.adjMatrix ℝ =
          ((unifiedMatrix ℝ H).submatrix
            (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1)
            (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1)).submatrix e₂ e₂ := by
        ext v₁ v₂
        simp only [Matrix.submatrix_apply, Function.Embedding.subtype_apply]
        rw [adjMatrix_spanningTwoGraph_eq_submatrix hloop hmul2, Matrix.submatrix_apply]
        rfl
      rw [SimpleGraph.adjEigenvalues_def]
      exact eigenvalues₀_zero_eq_of_mutual_embedding
        ((isSymm_unifiedMatrix ℝ H).isHermitian.submatrix
          (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = 1))
        G.isHermitian_adjMatrix_real e₁ e₂ he₁₂ he₂₁
    have hrest_le :
        (∑ t ∈ Finset.Icc 2 (m - 1),
          if ht : 1 ≤ t ∧ t ≤ m - 2 + 1 then
            let _ : Nonempty {S : unifiedIndex H // #S.1 = t} := hcard_ne' t ht.1 ht.2
            ((isSymm_unifiedMatrix ℝ H).isHermitian.submatrix
              (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = t)).eigenvalues₀
              ⟨0, Fintype.card_pos⟩
          else 0) ≤
        ((m - 2 : ℕ) : ℝ) * unifiedSpectralRadius H hV := by
      calc
        _ ≤ ∑ _t ∈ Finset.Icc 2 (m - 1), unifiedSpectralRadius H hV := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rcases Finset.mem_Icc.mp ht with ⟨ht2, htle⟩
            have ht' : 1 ≤ t ∧ t ≤ m - 2 + 1 := ⟨by omega, by omega⟩
            rw [dite_eq_left ht']
            have hne_t : Nonempty {S : unifiedIndex H // #S.1 = t} := hcard_ne' t ht'.1 ht'.2
            have hinter := (isSymm_unifiedMatrix ℝ H).isHermitian.eigenvalues₀_submatrix_le
              (Function.Embedding.subtype fun S : unifiedIndex H ↦ #S.1 = t) ⟨0, Fintype.card_pos⟩
            exact hinter.trans (le_of_eq hlam1_eq)
        _ = ((m - 2 : ℕ) : ℝ) * unifiedSpectralRadius H hV := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show m - 1 + 1 - 2 = m - 2 by omega]
    rw [hterm1] at hblock'
    have hm_cast1 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hm_cast1] at hblock' hrest_le
    have hcomb :
        unifiedSpectralRadius H hV + ((m : ℝ) - 2) *
            unifiedEigenvalues H ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤
          G.adjEigenvalues ⟨0, Fintype.card_pos⟩ +
            ((m : ℝ) - 2) * unifiedSpectralRadius H hV :=
      hblock'.trans (add_le_add le_rfl hrest_le)
    have hcoeff : (3 - (m : ℝ)) * unifiedSpectralRadius H hV =
        unifiedSpectralRadius H hV - ((m : ℝ) - 2) * unifiedSpectralRadius H hV := by ring
    linarith [hcomb, hcoeff]

/-- **Erratum 6 counterexample (`Part1.tex`, lines 927--938)**: on `H = ofSimpleGraph (⊤ :
SimpleGraph (Fin 3))` ($K_3$, simple with `maxRank H = 2` and `unifiedSpectralRadius H = 2`),
taking the non-induced spanning edgeless subgraph `G = (⊥ : SimpleGraph (Fin 3))` gives
`(3 - maxRank H) * unifiedSpectralRadius H + (maxRank H - 2) * λ_k(H) = 2 > 0 = λ_1(G)`. -/
theorem thm9_4_non_induced_counterexample :
    let H := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let hV : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let G : SimpleGraph H.verts := ⊥
    let _ : Nonempty H.verts := ⟨⟨0, Finset.mem_univ 0⟩⟩
    IsSimple H ∧ maxRank H = 2 ∧
      (∀ u v : H.verts, G.Adj u v → (spanningTwoGraph H).Adj u v) ∧
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ <
        (3 - (maxRank H : ℝ)) * unifiedSpectralRadius H hV +
          ((maxRank H : ℝ) - 2) * unifiedEigenvalues H
            ⟨eIndex H - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ := by
  intro H hV G _
  classical
  let K₃ : SimpleGraph (Fin 3) := ⊤
  have hsimp : IsSimple H := isSimple_ofSimpleGraph K₃
  have hm2 : maxRank H = 2 := le_antisymm
    (by
      rw [maxRank_def]
      refine Finset.sup_le fun e he ↦ ?_
      have heG : e ∈ K₃.edgeSet := (mem_edges_ofSimpleGraph_iff K₃ e).mp he
      rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance]
      exact (Sym2.card_toFinset_of_not_isDiag e (K₃.not_isDiag_of_mem_edgeSet heG)).le)
    (by
      have he01 : s((0 : Fin 3), 1) ∈ H.edges := (mem_edges_ofSimpleGraph_iff K₃ _).mpr (by decide)
      have hc : #(H.inc s((0 : Fin 3), 1)) = 2 := by
        rw [inc_ofSimpleGraph_of_mem (G := K₃) (by decide),
          Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance]
        exact Sym2.card_toFinset_of_not_isDiag _ (K₃.not_isDiag_of_mem_edgeSet (by decide))
      exact hc ▸ card_inc_le_maxRank he01)
  have hG0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 0 := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]; exact SimpleGraph.adjSpectralRadius_bot
  have hrad2 : unifiedSpectralRadius H hV = 2 := by
    have hcard : Fintype.card (unifiedIndex H) = eIndex H := by rw [Fintype.card_coe, eIndex_def]
    have h0 := congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hsimp) ⟨0, eIndex_pos hV⟩
    rw [Function.comp_apply] at h0
    have h3 := (assocGraphOfSimpleGraphIso K₃).adjSpectralRadius_eq
    have hK3 : K₃.adjSpectralRadius = 2 := SimpleGraph.adjSpectralRadius_completeGraph_fin_three
    have : Nonempty (unifiedIndex H) := Fintype.card_pos_iff.mp (hcard ▸ eIndex_pos hV)
    have hfin0 : finCongr (Fintype.card_coe (unifiedIndex H)).symm ⟨0, eIndex_pos hV⟩ =
        ⟨0, Fintype.card_pos⟩ := rfl
    rw [unifiedSpectralRadius_def]
    exact h0.symm.trans
      (by rw [hfin0, ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, h3, hK3])
  refine ⟨hsimp, hm2, fun _ _ h ↦ h.elim, ?_⟩
  rw [hm2, hrad2, hG0]; norm_num

private lemma fin2_maxRank2_counterexample_core {E : Type*} {H : MultiHypergraph (Fin 2) E}
    (hverts : H.verts = Finset.univ) (hm2 : maxRank H = 2)
    (hsum4 : 4 ≤ edgeMult H {0} + edgeMult H {1} + 2 * edgeMult H {0, 1})
    [DecidableRel (spanningTwoGraph H).Adj] :
    let hV : H.verts.Nonempty := ⟨0, hverts ▸ Finset.mem_univ 0⟩
    let _ : Nonempty H.verts := ⟨⟨0, hverts ▸ Finset.mem_univ 0⟩⟩
    (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ <
      (3 - (maxRank H : ℝ)) * unifiedSpectralRadius H hV +
        ((maxRank H : ℝ) - 2) * unifiedEigenvalues H
          ⟨eIndex H - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ := by
  intro hV _; classical
  have hidx : unifiedIndex H = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    ext S; rw [mem_unifiedIndex_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨v, _, rfl⟩ | ⟨e, he, hSne, hSsub⟩)
      · fin_cases v <;> simp
      · have h1 := Finset.card_pos.mpr hSne; have h2 := Finset.card_lt_card hSsub
        have h3 : #(H.inc e) ≤ 2 := (card_inc_le_maxRank he).trans_eq hm2
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : #S = 1); fin_cases v <;> simp
    · rintro (rfl | rfl) <;> exact Or.inl ⟨_, hverts ▸ Finset.mem_univ _, rfl⟩
  have heidx : eIndex H = 2 := by rw [eIndex_def, hidx]; decide
  let s0 : unifiedIndex H := singletonIndex H 0 (hverts ▸ Finset.mem_univ 0)
  let s1 : unifiedIndex H := singletonIndex H 1 (hverts ▸ Finset.mem_univ 1)
  have hs01 : s0 ≠ s1 := fun h ↦ by
    have hv : ({(0 : Fin 2)} : Finset (Fin 2)) = {1} := by
      simpa [s0, s1] using congrArg Subtype.val h
    exact absurd hv (by decide)
  have huniv : (Finset.univ : Finset (unifiedIndex H)) = {s0, s1} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hm : S.1 ∈ ({({(0 : Fin 2)}), {(1 : Fin 2)}} : Finset (Finset (Fin 2))) := hidx ▸ S.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h0 | h1
    · exact Or.inl (Subtype.ext (h0.trans (coe_singletonIndex H 0 _).symm))
    · exact Or.inr (Subtype.ext (h1.trans (coe_singletonIndex H 1 _).symm))
  have hd01 : Disjoint s0.1 s1.1 := by simp [s0, s1, coe_singletonIndex]
  have hu01 : s0.1 ∪ s1.1 = ({0, 1} : Finset (Fin 2)) := by simp [s0, s1, coe_singletonIndex]
  have hU01 : unifiedMatrix ℝ H s0 s1 = (edgeMult H {0, 1} : ℝ) := by
    rw [unifiedMatrix_apply_of_disjoint ℝ H hd01,
      Subsingleton.elim (Classical.decEq _) inferInstance]
    change (edgeMult H (s0.1 ∪ s1.1) : ℝ) = _; rw [hu01]
  have hU10 : unifiedMatrix ℝ H s1 s0 = (edgeMult H {0, 1} : ℝ) := by
    rw [unifiedMatrix_apply_of_disjoint ℝ H hd01.symm,
      Subsingleton.elim (Classical.decEq _) inferInstance]
    change (edgeMult H (s1.1 ∪ s0.1) : ℝ) = _; rw [Finset.union_comm, hu01]
  have hrad_ge2 : (2 : ℝ) ≤ unifiedSpectralRadius H hV := by
    have hray := sum_sum_div_eIndex_le_unifiedSpectralRadius hV
    have htot : (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') =
        ((edgeMult H {0} + edgeMult H {1} + 2 * edgeMult H {0, 1} : ℕ) : ℝ) := by
      rw [huniv, Finset.sum_pair hs01, Finset.sum_pair hs01, Finset.sum_pair hs01,
        unifiedMatrix_apply_diag_singleton, unifiedMatrix_apply_diag_singleton, hU01, hU10]
      push_cast; ring
    have h4 : (4 : ℝ) ≤ ((edgeMult H {0} + edgeMult H {1} + 2 * edgeMult H {0, 1} : ℕ) : ℝ) := by
      exact_mod_cast hsum4
    rw [htot, heidx] at hray; linarith
  have hG_le1 : (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ 1 := by
    rw [SimpleGraph.adjEigenvalues_def]
    have hcard : Fintype.card H.verts = 2 := by rw [Fintype.card_coe, hverts]; decide
    have hrow : ∀ u : H.verts, ∑ v : H.verts, |(spanningTwoGraph H).adjMatrix ℝ u v| ≤ (1 : ℝ) :=
      fun u ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), SimpleGraph.adjMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ ((spanningTwoGraph H).loopless.irrefl u h).elim,
          abs_zero, zero_add]
        refine (Finset.sum_le_sum fun v _ ↦
          show |if (spanningTwoGraph H).Adj u v then (1 : ℝ) else 0| ≤ 1 by
            split_ifs <;> norm_num).trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          hcard, nsmul_eq_mul]; norm_num
    exact (le_abs_self _).trans
      (abs_eigenvalues₀_le_of_row_sum_le (spanningTwoGraph H).isHermitian_adjMatrix_real
        hrow ⟨0, Fintype.card_pos⟩)
  rw [hm2]; push_cast; linarith

/-- **Theorem 9.4 sharpness counterexample (loops, `Part1.tex`, lines 927--938)**: on the $2$-vertex
hypergraph with one $2$-edge `{0, 1}` and loops `{0}, {1}` (`HasNoMultipleEdges H`, `maxRank H = 2`,
`¬ IsLoopless H`), `G = spanningTwoGraph H` gives `λ₁(G) ≤ 1 < 2 ≤ (3 - 2) * λ₁(H) + 0`. -/
theorem thm9_4_loop_counterexample :
    let H : MultiHypergraph (Fin 2) (Fin 3) :=
      { verts := Finset.univ, edges := Finset.univ,
        inc := ![({0, 1} : Finset (Fin 2)), {0}, {1}],
        inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _,
        inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }
    let hV : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let _ : Nonempty H.verts := ⟨⟨0, Finset.mem_univ 0⟩⟩
    let _ := Classical.decRel (spanningTwoGraph H).Adj
    HasNoMultipleEdges H ∧ maxRank H = 2 ∧ ¬ IsLoopless H ∧
      (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ <
        (3 - (maxRank H : ℝ)) * unifiedSpectralRadius H hV +
          ((maxRank H : ℝ) - 2) * unifiedEigenvalues H
            ⟨eIndex H - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ := by
  intro H hV _ _
  have hmult : HasNoMultipleEdges H := fun e₁ _ e₂ _ heq ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd heq (by decide)
  have hm2 : maxRank H = 2 := le_antisymm
    (by rw [maxRank_def]; exact Finset.sup_le fun e _ ↦ by fin_cases e <;> decide)
    (le_trans (by decide : 2 ≤ #(H.inc 0)) (card_inc_le_maxRank (Finset.mem_univ 0)))
  have hnotloop : ¬ IsLoopless H := fun hl ↦ absurd (hl (Finset.mem_univ (1 : Fin 3))) (by decide)
  have he_dec : ∀ S : Finset (Fin 2),
      edgeMult H S = #(Finset.univ.filter fun e : Fin 3 ↦ H.inc e = S) := fun S ↦ by
    rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
  exact ⟨hmult, hm2, hnotloop, fin2_maxRank2_counterexample_core rfl hm2
    (by rw [he_dec, he_dec, he_dec]; decide)⟩

/-- **Theorem 9.4 sharpness counterexample (multiple $2$-edges, `Part1.tex`, lines 927--938)**: on
the loopless $2$-vertex hypergraph with parallel $2$-edges `{0, 1}` (`IsLoopless H`,
`maxRank H = 2`, `edgeMult H {0, 1} = 2`), `G = spanningTwoGraph H` gives
`λ₁(G) ≤ 1 < 2 ≤ (3 - 2) * λ₁(H)`. -/
theorem thm9_4_multiedge2_counterexample :
    let H : MultiHypergraph (Fin 2) (Fin 2) :=
      { verts := Finset.univ, edges := Finset.univ, inc := fun _ ↦ ({0, 1} : Finset (Fin 2)),
        inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _,
        inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }
    let hV : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let _ : Nonempty H.verts := ⟨⟨0, Finset.mem_univ 0⟩⟩
    let _ := Classical.decRel (spanningTwoGraph H).Adj
    IsLoopless H ∧ maxRank H = 2 ∧ edgeMult H {0, 1} = 2 ∧
      (spanningTwoGraph H).adjEigenvalues ⟨0, Fintype.card_pos⟩ <
        (3 - (maxRank H : ℝ)) * unifiedSpectralRadius H hV +
          ((maxRank H : ℝ) - 2) * unifiedEigenvalues H
            ⟨eIndex H - 1, Nat.sub_lt (eIndex_pos hV) Nat.one_pos⟩ := by
  intro H hV _ _
  have hloop : IsLoopless H := fun e _ ↦ by fin_cases e <;> decide
  have hm2 : maxRank H = 2 := le_antisymm
    (by rw [maxRank_def]; exact Finset.sup_le fun e _ ↦ by fin_cases e <;> decide)
    (le_trans (by decide : 2 ≤ #(H.inc 0)) (card_inc_le_maxRank (Finset.mem_univ 0)))
  have he_dec : ∀ S : Finset (Fin 2),
      edgeMult H S = #(Finset.univ.filter fun e : Fin 2 ↦ H.inc e = S) := fun S ↦ by
    rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
  have hm01 : edgeMult H {0, 1} = 2 := by rw [he_dec]; decide
  exact ⟨hloop, hm2, hm01, fin2_maxRank2_counterexample_core rfl hm2
    (by rw [he_dec, he_dec, hm01]; decide)⟩

/-- **Theorem 9.5 (`\label{interlace}`, `Part1.tex`, lines 939--946)**: Cauchy interlacing for the
unified eigenvalues of an induced subhypergraph `H' = H.induce S`. -/
theorem unifiedEigenvalues_induce_interlace (H : MultiHypergraph V E) (S : Finset V)
    (i : Fin (eIndex (H.induce S))) :
    let k₁ := eIndex H
    let k₂ := eIndex (H.induce S)
    unifiedEigenvalues H ⟨k₁ - k₂ + i.1, by
        have hle : eIndex (H.induce S) ≤ eIndex H :=
          Finset.card_le_card (unifiedIndex_induce_subset H S)
        omega⟩ ≤ unifiedEigenvalues (H.induce S) i ∧
      unifiedEigenvalues (H.induce S) i ≤
        unifiedEigenvalues H ⟨i.1, lt_of_lt_of_le i.isLt
          (Finset.card_le_card (unifiedIndex_induce_subset H S))⟩ := by
  classical
  dsimp only
  have hcard1 : Fintype.card (unifiedIndex H) = eIndex H := by rw [Fintype.card_coe, eIndex_def]
  have hcard2 : Fintype.card (unifiedIndex (H.induce S)) = eIndex (H.induce S) := by
    rw [Fintype.card_coe, eIndex_def]
  let j : Fin (Fintype.card (unifiedIndex (H.induce S))) := finCongr hcard2.symm i
  have hlow := (isHermitian_unifiedMatrix_real H).eigenvalues₀_le_eigenvalues₀_submatrix
    (induceIndexEmb H S) j
  have hupp := (isHermitian_unifiedMatrix_real H).eigenvalues₀_submatrix_le (induceIndexEmb H S) j
  have hcongr := isHermitian_eigenvalues₀_congr (unifiedMatrix_induce_eq_submatrix ℝ H S)
    (isHermitian_unifiedMatrix_real (H.induce S))
    ((isHermitian_unifiedMatrix_real H).submatrix (induceIndexEmb H S))
  have hle_card := Fintype.card_le_of_embedding (induceIndexEmb H S)
  rw [← hcongr] at hlow hupp
  refine ⟨?_, ?_⟩
  · rw [unifiedEigenvalues_eq_eigenvalues₀, unifiedEigenvalues_eq_eigenvalues₀]
    have hidx : finCongr hcard1.symm ⟨eIndex H - eIndex (H.induce S) + i.1, by
          have := Finset.card_le_card (unifiedIndex_induce_subset H S); omega⟩ =
        Fin.cast (Nat.add_sub_of_le hle_card)
          (j.addNat (Fintype.card (unifiedIndex H) -
            Fintype.card (unifiedIndex (H.induce S)))) := by
      ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_addNat, j, hcard1, hcard2]
      have := Finset.card_le_card (unifiedIndex_induce_subset H S); omega
    rw [← hidx] at hlow; exact hlow
  · rw [unifiedEigenvalues_eq_eigenvalues₀, unifiedEigenvalues_eq_eigenvalues₀]
    have hidx : finCongr hcard1.symm ⟨i.1, lt_of_lt_of_le i.isLt
        (Finset.card_le_card (unifiedIndex_induce_subset H S))⟩ = Fin.castLE hle_card j := by
      ext; simp [j]
    rw [← hidx] at hupp; exact hupp

/-- Cauchy interlacing for any `H'` equal to `H.induce H'.verts`. -/
theorem unifiedEigenvalues_interlace_of_eq_induce {H H' : MultiHypergraph V E}
    (hH' : H' = H.induce H'.verts) (i : Fin (eIndex H')) :
    let k₁ := eIndex H
    let k₂ := eIndex H'
    unifiedEigenvalues H ⟨k₁ - k₂ + i.1, by
        have hle : eIndex H' ≤ eIndex H := by
          rw [hH']; exact Finset.card_le_card (unifiedIndex_induce_subset H H'.verts)
        omega⟩ ≤ unifiedEigenvalues H' i ∧
      unifiedEigenvalues H' i ≤
        unifiedEigenvalues H ⟨i.1, lt_of_lt_of_le i.isLt (by
          rw [hH']; exact Finset.card_le_card (unifiedIndex_induce_subset H H'.verts))⟩ := by
  have aux : ∀ {A B : MultiHypergraph V E} (h : A = B) (hleA : eIndex A ≤ eIndex H)
      (hleB : eIndex B ≤ eIndex H) (j : Fin (eIndex A)) (j' : Fin (eIndex B)), j.1 = j'.1 →
      ((unifiedEigenvalues H ⟨eIndex H - eIndex A + j.1, by omega⟩ ≤ unifiedEigenvalues A j ∧
          unifiedEigenvalues A j ≤ unifiedEigenvalues H ⟨j.1, lt_of_lt_of_le j.isLt hleA⟩) ↔
        (unifiedEigenvalues H ⟨eIndex H - eIndex B + j'.1, by omega⟩ ≤ unifiedEigenvalues B j' ∧
          unifiedEigenvalues B j' ≤ unifiedEigenvalues H ⟨j'.1, lt_of_lt_of_le j'.isLt hleB⟩)) := by
    intro A B h _ _ j j' hj; subst h; cases Fin.ext hj; rfl
  have hleB := Finset.card_le_card (unifiedIndex_induce_subset H H'.verts)
  exact (aux hH' (hH' ▸ hleB) hleB i (Fin.cast (congrArg eIndex hH') i) rfl).mpr
    (unifiedEigenvalues_induce_interlace H H'.verts (Fin.cast (congrArg eIndex hH') i))

end Subsection9_1

end Papers.arxiv_2411_07214
