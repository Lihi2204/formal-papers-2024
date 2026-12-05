module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Misspecification
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.Nonparametric.Regression

import Mathlib.Tactic.FinCases

/-!
# General Robust Aggregation Strategy (GROS): Robust $k$-Means and Regression (Sections 4.1 & 4.3)

This module formalizes Sections 4.1 (*Classification by $k$-means*) and 4.3 (*Robust regression*)
of *GROS: A General Robust Aggregation Strategy* in Lean with standard axioms, building on
`Papers.arxiv-2402.15442.Misspecification`, `PaperLib.Statistics.Clustering.KMeans`, and
`PaperLib.Statistics.Nonparametric.Regression`:

- **Section 4.1 — Robust $k$-means (`RobustkM`) and permutation classification error**:
  - Normalized within-cluster sum of squares `normalizedPartitionWCSS` ($W_n$) and monotone Lloyd
    descent.
  - Sample-restricted GROS cluster centroid update `robustKMeansCenter` (`\eqref{eq:def_jstar}`),
    with deterministic `3 * t` robustness, Borel measurability of finite centroids
    (`measurable_finset_centroid`), callback-free sub-Gaussian concentration around true cluster
    centers (`robustKMeansCenter_concentration`), and Voronoi-assignment + GROS centroid step
    (`voronoiAssign`, `robustKMeansStep`, `dist_robustKMeansStep_le_three_mul`).
  - Permutation-invariant clustering error `permClassificationError` (`\eqref{error}`), proving
    nonnegativity, unit upper bound, symmetry, full permutation invariance, and vanishing
    characterization.
- **Section 4.3 — Robust Nadaraya--Watson regression (`RANW`)**:
  - Discrete-mesh empirical $L^2$ pseudometric (`ProbabilityTheory.empiricalL2Dist` on
    `ProbabilityTheory.EmpiricalL2 z`), Borel measurability of mesh evaluation embeddings
    (`measurable_toEmpiricalL2_of_eval_measurable`), the piecewise-group candidate class
    `piecewiseGroupModel` (`\tilde{\mathcal{M}}`), unconditional existence and canonical
    selection of the piecewise-group minimizer (`ranwPiecewiseEstimator`), deterministic `3 * t`
    stability and callback-free `6 * √(...)` sub-Gaussian concentration of `RANW`
    (`ranw_mesh_concentration`, `ranw_piecewise_concentration`), and a concrete 2-group witness
    showing strict improvement over single-group selection `m_{j*}`.
  - Bandwidth-rate specialization of the Györfi--Kohler--Krzyżak--Walk MSE bound at
    $h = c' (K / n)^{1 / (d + 2)}$ (`gyorfi_bandwidth_mse_rate`), callback-free end-to-end
    Nadaraya--Watson minimax concentration on `ProbabilityTheory.EmpiricalL2 z`
    (`ranw_nadarayaWatson_minimax_concentration`,
    `ranw_piecewise_nadarayaWatson_minimax_concentration`), and a counterexample to the omitted
    Lipschitz prefactor in line 436 (`not_gyorfi_line436_formula_when_zero_target`).

## Main declarations

- `Papers.arxiv_2402_15442.normalizedPartitionWCSS`,
  `Papers.arxiv_2402_15442.measurable_finset_centroid`,
  `Papers.arxiv_2402_15442.sampleBlockFinset`,
  `Papers.arxiv_2402_15442.robustKMeansCenter`,
  `Papers.arxiv_2402_15442.dist_robustKMeansCenter_le_three_mul`,
  `Papers.arxiv_2402_15442.robustKMeansCenter_concentration`,
  `Papers.arxiv_2402_15442.voronoiAssign`,
  `Papers.arxiv_2402_15442.robustKMeansStep`,
  `Papers.arxiv_2402_15442.dist_robustKMeansStep_le_three_mul`,
  `Papers.arxiv_2402_15442.permClassificationError`,
  `Papers.arxiv_2402_15442.permClassificationError_symm`,
  `Papers.arxiv_2402_15442.permClassificationError_eq_zero_iff`: normalized WCSS, `RobustkM`
  centroid aggregation, Voronoi + GROS step, and permutation-invariant classification error.
- `Papers.arxiv_2402_15442.piecewiseGroupModel`,
  `Papers.arxiv_2402_15442.infDist_piecewiseGroupModel_le_range`,
  `Papers.arxiv_2402_15442.exists_piecewiseGroupModel_strictly_better_than_range`,
  `Papers.arxiv_2402_15442.measurable_toEmpiricalL2_of_eval_measurable`,
  `Papers.arxiv_2402_15442.ranw_mesh_concentration`,
  `Papers.arxiv_2402_15442.ranwPiecewiseCandidate`,
  `Papers.arxiv_2402_15442.exists_isGrosRestrictedMinimizer_piecewiseGroupModel`,
  `Papers.arxiv_2402_15442.ranwPiecewiseEstimator`,
  `Papers.arxiv_2402_15442.dist_le_three_mul_of_isGrosRestrictedMinimizer_piecewiseGroupModel`,
  `Papers.arxiv_2402_15442.ranw_piecewise_concentration`,
  `Papers.arxiv_2402_15442.gyorfi_bandwidth_mse_rate`,
  `Papers.arxiv_2402_15442.gyorfi_gros_concentration_rate`,
  `Papers.arxiv_2402_15442.ranw_nadarayaWatson_minimax_concentration`,
  `Papers.arxiv_2402_15442.ranw_piecewise_nadarayaWatson_minimax_concentration`,
  `Papers.arxiv_2402_15442.not_gyorfi_line436_formula_when_zero_target`: piecewise-group `RANW`
  concentration on `ProbabilityTheory.EmpiricalL2` and Nadaraya--Watson minimax concentration.

## Source correspondence

From `manuscript.tex` (Sections 4.1 and 4.3, lines 270–325 and
387–478):

- Within-cluster sum of squares $W_n$ and Lloyd updates (lines 275–281):
  `normalizedPartitionWCSS`, `normalizedPartitionWCSS_lloydStep_le`, `voronoiAssign`.
- `RobustkM` GROS centroid update (line 287): `measurable_finset_centroid`, `sampleBlockFinset`,
  `robustKMeansCenter`, `dist_robustKMeansCenter_le_three_mul`,
  `robustKMeansCenter_concentration`, `robustKMeansStep`, `dist_robustKMeansStep_le_three_mul`.
- Permutation-invariant classification error (`\eqref{error}`, lines 312–316):
  `permClassificationError`, `permClassificationError_nonneg`, `permClassificationError_le_one`,
  `permClassificationError_symm`, `permClassificationError_comp_perm_left`,
  `permClassificationError_comp_perm_right`, `permClassificationError_eq_zero_iff`.
- Empirical $L^2$ mesh distance and piecewise-group `RANW` estimator (lines 403–423):
  `piecewiseGroupModel`, `range_subset_piecewiseGroupModel`,
  `infDist_piecewiseGroupModel_le_range`,
  `exists_piecewiseGroupModel_strictly_better_than_range`,
  `measurable_toEmpiricalL2_of_eval_measurable`, `ranw_mesh_concentration`,
  `ranwPiecewiseCandidate`, `ranwPiecewiseCandidate_mem_piecewiseGroupModel`,
  `exists_isGrosRestrictedMinimizer_piecewiseGroupModel`, `ranwPiecewiseEstimator`,
  `isGrosRestrictedMinimizer_ranwPiecewiseEstimator`,
  `dist_le_three_mul_of_isGrosRestrictedMinimizer_piecewiseGroupModel`,
  `ranw_piecewise_concentration`.
- Györfi et al. (2002, Theorem 5.2) bandwidth rate and Nadaraya--Watson concentration
  (lines 425–438): `gyorfi_bandwidth_mse_rate`, `gyorfi_gros_concentration_rate`,
  `ranw_nadarayaWatson_minimax_concentration`,
  `ranw_piecewise_nadarayaWatson_minimax_concentration`,
  `not_gyorfi_line436_formula_when_zero_target`.

## Formalization Notes

6. **Missing parentheses and Lipschitz prefactor in the regression rate display (Section 4.3,
   line 436)**: Substituting $h = c' (K / n)^{1 / (d + 2)}$ into the Györfi et al. MSE bound
   $c (\sigma^2 + \sup_x m(x)^2) / ((n / K) h^d) + \lambda^2 h^2$ yields
   $(c (c')^{-d} (\sigma^2 + \sup_x m(x)^2) + \lambda^2 (c')^2) (n / K)^{-2 / (d + 2)}$
   (`gyorfi_bandwidth_mse_rate`). Line 436 prints the exponents without parentheses as `2/d+2` and
   `-2/d+2` and omits the additive $\lambda^2 (c')^2$ bias term, which vanishes in
   $c'' (\sigma^2 + \sup_x m(x)^2)^{2 / (d + 2)} (n / K)^{-2 / (d + 2)}$ when $\sigma = 0$ and
   $m = 0$ even if $\lambda > 0$ (`not_gyorfi_line436_formula_when_zero_target`).
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_15442

/-! ### 1. Robust $k$-Means (`RobustkM`) and Permutation Classification Error (Section 4.1) -/

section RobustKMeans

/-- Normalized within-cluster sum of squared distances
$W_n = |S|^{-1} \sum_{c \in C} \sum_{k \in K(c)} \|x_k - a_c\|^2$ (`(W_n)`, line 277). -/
noncomputable def normalizedPartitionWCSS {κ α E : Type*} [NormedAddCommGroup E]
    (S : Finset κ) (C : Finset α) (K : α → Finset κ) (x : κ → E) (a : α → E) : ℝ :=
  ProbabilityTheory.partitionWCSS C K x a / (S.card : ℝ)

@[simp, grind =]
lemma normalizedPartitionWCSS_apply {κ α E : Type*} [NormedAddCommGroup E]
    (S : Finset κ) (C : Finset α) (K : α → Finset κ) (x : κ → E) (a : α → E) :
    normalizedPartitionWCSS S C K x a =
      ProbabilityTheory.partitionWCSS C K x a / (S.card : ℝ) := rfl

lemma normalizedPartitionWCSS_nonneg {κ α E : Type*} [NormedAddCommGroup E]
    (S : Finset κ) (C : Finset α) (K : α → Finset κ) (x : κ → E) (a : α → E) :
    0 ≤ normalizedPartitionWCSS S C K x a :=
  div_nonneg (ProbabilityTheory.partitionWCSS_nonneg C K x a) (Nat.cast_nonneg _)

/-- Monotone descent of normalized WCSS $W_n$ under a Lloyd Voronoi-assignment + centroid step. -/
theorem normalizedPartitionWCSS_lloydStep_le {κ α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq κ] [DecidableEq α]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : ProbabilityTheory.IsClusterPartition S C K)
    {assign : κ → α} (hassign : ∀ k ∈ S, assign k ∈ C) (x : κ → E) (a : α → E)
    (hvor : ∀ k ∈ S, ∀ c ∈ C, ‖x k - a (assign k)‖ ≤ ‖x k - a c‖) :
    normalizedPartitionWCSS S C (ProbabilityTheory.voronoiCluster S assign) x
      (fun c ↦ (ProbabilityTheory.voronoiCluster S assign c).centroid ℝ x) ≤
      normalizedPartitionWCSS S C K x a :=
  div_le_div_of_nonneg_right
    (ProbabilityTheory.partitionWCSS_lloydStep_le hK hassign x a hvor)
    (Nat.cast_nonneg _)

/-- Borel measurability of the finite-set centroid map `z ↦ s.centroid ℝ z` on `(ι → E)` for a
real normed space `E` equipped with a second-countable Borel measurable space. -/
theorem measurable_finset_centroid {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (s : Finset ι) :
    Measurable (fun z : ι → E ↦ s.centroid ℝ z) := by
  classical
  by_cases hs : s.Nonempty
  · have heq : (fun z : ι → E ↦ s.centroid ℝ z) =
        fun z ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, z i := by
      ext z
      simpa only [vsub_eq_sub, sub_zero] using s.centroid_vsub_eq_smul_sum_vsub ℝ hs (0 : E)
    rw [heq]
    have hadd : Measurable (fun p : E × E ↦ p.1 + p.2) := continuous_add.measurable
    have hsmul : Measurable (fun x : E ↦ (s.card : ℝ)⁻¹ • x) :=
      (continuous_const.smul continuous_id).measurable
    have hsum : ∀ t : Finset ι, Measurable (fun z : ι → E ↦ ∑ i ∈ t, z i) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty =>
          simpa only [Finset.sum_empty] using
            (measurable_const : Measurable (fun _ : ι → E ↦ (0 : E)))
      | @insert a u ha ih =>
          have hstep : (fun z : ι → E ↦ ∑ i ∈ insert a u, z i) =
              fun z ↦ z a + ∑ i ∈ u, z i := by
            ext z; exact Finset.sum_insert ha
          rw [hstep]
          exact hadd.comp ((measurable_pi_apply a).prodMk ih)
    exact hsmul.comp (hsum s)
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have heq : (fun z : ι → E ↦ s.centroid ℝ z) =
        fun _ ↦ (∅ : Finset ι).centroid ℝ 0 := by
      ext z
      simp only [hs0, Finset.centroid_def, Finset.affineCombination_apply,
        Finset.weightedVSubOfPoint_apply, Finset.sum_empty]
    rw [heq]
    exact measurable_const

/-- Index subset of `Fin (K * ℓ)` corresponding to the `j`-th disjoint block of size `ℓ`. -/
def sampleBlockFinset (K ℓ : ℕ) (j : Fin K) : Finset (Fin (K * ℓ)) :=
  Finset.univ.image (fun r : Fin ℓ ↦ finProdFinEquiv (j, r))

lemma sampleBlockFinset_centroid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K ℓ : ℕ} (j : Fin K) (x : Fin (K * ℓ) → E) :
    (sampleBlockFinset K ℓ j).centroid ℝ x =
      (Finset.univ : Finset (Fin ℓ)).centroid ℝ (sampleBlock x j) := by
  let e : Fin ℓ ↪ Fin (K * ℓ) :=
    ⟨fun r ↦ finProdFinEquiv (j, r),
      fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  have hmap : sampleBlockFinset K ℓ j = Finset.univ.map e := by
    ext idx
    simp only [sampleBlockFinset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    rfl
  rw [hmap, Finset.centroid_map]
  rfl

/-- **`RobustkM` cluster center update (line 287)**: given a cluster partitioned into `K`
subgroups `G : Fin K → Finset κ` of points `x : κ → E` in a real inner product space `E`,
computes the `K` subgroup centroids `G j |>.centroid ℝ x` and selects the sample-restricted GROS
center (`\eqref{eq:def_jstar}`). -/
noncomputable def robustKMeansCenter {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} [NeZero K] (G : Fin K → Finset κ) (x : κ → E) : E :=
  grosSampleEstimator (fun j : Fin K ↦ (G j).centroid ℝ x)

@[simp, grind =]
lemma robustKMeansCenter_apply {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} [NeZero K] (G : Fin K → Finset κ) (x : κ → E) :
    robustKMeansCenter G x = grosSampleEstimator (fun j : Fin K ↦ (G j).centroid ℝ x) := rfl

/-- Deterministic `3 * t` robustness of `robustKMeansCenter`: if more than `K / 2` subgroup
centroids lie within distance `t` of a target cluster center `η`, then `robustKMeansCenter G x`
lies within distance `3 * t` of `η`. -/
theorem dist_robustKMeansCenter_le_three_mul {κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} [NeZero K] (G : Fin K → Finset κ) (x : κ → E)
    {η : E} {t : ℝ} {I : Finset (Fin K)} (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, dist ((G j).centroid ℝ x) η ≤ t) :
    dist (robustKMeansCenter G x) η ≤ 3 * t :=
  dist_le_three_mul_of_isGrosSampleMinimizer (isGrosSampleMinimizer_grosSampleIndex _) hI ht

/-- Sub-Gaussian concentration of `robustKMeansCenter` around a target cluster center `η` when
aggregated across `K = ⌈8 log(δ⁻¹)⌉` independent subgroup centroids. -/
theorem robustKMeansCenter_concentration {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → E} {η : E}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt₀ : Integrable (fun ω ↦
      dist ((Finset.univ : Finset (Fin ℓ)).centroid ℝ
        (sampleBlock (fun i ↦ X i ω)
          ⟨0, Nat.ceil_pos.mpr
            (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩)) η ^ 2) P) :
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let hK_pos : 0 < K :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    let _ : NeZero K := ⟨hK_pos.ne'⟩
    P.real {ω |
      6 * Real.sqrt (∫ ω',
        dist ((Finset.univ : Finset (Fin ℓ)).centroid ℝ
          (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩)) η ^ 2 ∂P) <
        dist (robustKMeansCenter (sampleBlockFinset K ℓ) (fun i ↦ X i ω)) η} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  have hconc := gros_practical_concentration_theoretical hδ hIndep hIdent hMeas
    (measurable_finset_centroid (Finset.univ : Finset (Fin ℓ))) hInt₀
    (fun ω ↦ isGrosSampleMinimizer_grosSampleIndex _)
  simpa only [robustKMeansCenter_apply, sampleBlockFinset_centroid,
    grosSampleEstimator_apply] using hconc

/-- Nearest-center Voronoi label assignment selecting a label in a nonempty finite cluster index
set `C` minimizing `‖x k - a c‖`. -/
noncomputable def voronoiAssign {κ α E : Type*} [NormedAddCommGroup E] {C : Finset α}
    (hC : C.Nonempty) (a : α → E) (x : κ → E) (k : κ) : α :=
  (Finset.exists_mem_eq_inf' hC fun c ↦ ‖x k - a c‖).choose

lemma voronoiAssign_mem {κ α E : Type*} [NormedAddCommGroup E] {C : Finset α}
    (hC : C.Nonempty) (a : α → E) (x : κ → E) (k : κ) :
    voronoiAssign hC a x k ∈ C :=
  (Finset.exists_mem_eq_inf' hC fun c ↦ ‖x k - a c‖).choose_spec.1

lemma voronoiAssign_le {κ α E : Type*} [NormedAddCommGroup E] {C : Finset α}
    (hC : C.Nonempty) (a : α → E) (x : κ → E) (k : κ) {c : α} (hc : c ∈ C) :
    ‖x k - a (voronoiAssign hC a x k)‖ ≤ ‖x k - a c‖ := by
  have hspec := (Finset.exists_mem_eq_inf' hC fun c' ↦ ‖x k - a c'‖).choose_spec.2
  dsimp only [voronoiAssign]
  rw [← hspec]
  exact Finset.inf'_le (fun c' ↦ ‖x k - a c'‖) hc

/-- **One full `RobustkM` iteration (lines 280 & 287)**: assigns observations to nearest centers in
`C` via `voronoiAssign`, partitions each subgroup `G j` into Voronoi clusters, and updates each
cluster center `c` via `robustKMeansCenter`. -/
noncomputable def robustKMeansStep {κ α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq α] {C : Finset α} (hC : C.Nonempty) {K : ℕ} [NeZero K]
    (G : Fin K → Finset κ) (x : κ → E) (a : α → E) (c : α) : E :=
  robustKMeansCenter
    (fun j : Fin K ↦ ProbabilityTheory.voronoiCluster (G j) (voronoiAssign hC a x) c) x

@[simp, grind =]
lemma robustKMeansStep_apply {κ α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq α] {C : Finset α} (hC : C.Nonempty) {K : ℕ} [NeZero K]
    (G : Fin K → Finset κ) (x : κ → E) (a : α → E) (c : α) :
    robustKMeansStep hC G x a c =
      robustKMeansCenter
        (fun j : Fin K ↦ ProbabilityTheory.voronoiCluster (G j) (voronoiAssign hC a x) c) x := rfl

/-- Deterministic `3 * t` stability of `robustKMeansStep` for cluster `c`: if strictly more than
`K / 2` subgroups have Voronoi-cluster centroid within distance `t` of `η`, then the updated
center `robustKMeansStep hC G x a c` lies within distance `3 * t` of `η`. -/
theorem dist_robustKMeansStep_le_three_mul {κ α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq α] {C : Finset α} (hC : C.Nonempty)
    {K : ℕ} [NeZero K] (G : Fin K → Finset κ) (x : κ → E) (a : α → E) (c : α)
    {η : E} {t : ℝ} {I : Finset (Fin K)} (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I,
      dist ((ProbabilityTheory.voronoiCluster (G j) (voronoiAssign hC a x) c).centroid ℝ x) η ≤
        t) :
    dist (robustKMeansStep hC G x a c) η ≤ 3 * t :=
  dist_robustKMeansCenter_le_three_mul _ x hI ht

/-- **Permutation-invariant classification error (`\eqref{error}`, line 315)**:
`min_{perm ∈ Perm(α)} classificationErrorRate S (perm ∘ pred) truth`. -/
noncomputable def permClassificationError {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm α ↦
    ProbabilityTheory.classificationErrorRate S (perm ∘ pred) truth

lemma permClassificationError_le_classificationErrorRate {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) (perm : Equiv.Perm α) :
    permClassificationError S pred truth ≤
      ProbabilityTheory.classificationErrorRate S (perm ∘ pred) truth := by
  classical
  dsimp only [permClassificationError]
  exact Finset.inf'_le
    (fun σ : Equiv.Perm α ↦ ProbabilityTheory.classificationErrorRate S (σ ∘ pred) truth)
    (Finset.mem_univ perm)

theorem exists_perm_classificationErrorRate_eq {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) :
    ∃ perm : Equiv.Perm α,
      ProbabilityTheory.classificationErrorRate S (perm ∘ pred) truth =
        permClassificationError S pred truth := by
  classical
  dsimp only [permClassificationError]
  obtain ⟨perm, -, hperm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm α ↦ ProbabilityTheory.classificationErrorRate S (σ ∘ pred) truth)
  exact ⟨perm, hperm.symm⟩

lemma permClassificationError_nonneg {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) :
    0 ≤ permClassificationError S pred truth := by
  obtain ⟨perm, hperm⟩ := exists_perm_classificationErrorRate_eq S pred truth
  rw [← hperm]
  exact ProbabilityTheory.classificationErrorRate_nonneg S (perm ∘ pred) truth

lemma permClassificationError_le_one {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) :
    permClassificationError S pred truth ≤ 1 :=
  (permClassificationError_le_classificationErrorRate S pred truth (Equiv.refl α)).trans
    (ProbabilityTheory.classificationErrorRate_le_one S _ truth)

/-- Symmetry of `permClassificationError`: swapping predicted and true labelings preserves the
permutation-aligned error rate. -/
theorem permClassificationError_symm {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) :
    permClassificationError S pred truth = permClassificationError S truth pred := by
  have hle : ∀ f g : κ → α, permClassificationError S f g ≤ permClassificationError S g f := by
    intro f g
    obtain ⟨perm, hperm⟩ := exists_perm_classificationErrorRate_eq S g f
    refine (permClassificationError_le_classificationErrorRate S f g perm.symm).trans ?_
    rw [← hperm, ProbabilityTheory.classificationErrorRate_apply,
      ProbabilityTheory.classificationErrorRate_apply]
    have hfilt : (S.filter fun k ↦ (perm.symm ∘ f) k ≠ g k) =
        (S.filter fun k ↦ (perm ∘ g) k ≠ f k) := by
      ext k
      simp only [Finset.mem_filter, Function.comp_apply, ne_eq]
      exact and_congr_right fun _ ↦ ⟨fun h hpg ↦ h (by rw [← hpg, Equiv.symm_apply_apply]),
        fun h hpf ↦ h (by rw [← hpf, Equiv.apply_symm_apply])⟩
    rw [hfilt]
  exact le_antisymm (hle pred truth) (hle truth pred)

/-- Left relabeling invariance of `permClassificationError`. -/
theorem permClassificationError_comp_perm_left {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) (σ : Equiv.Perm α) :
    permClassificationError S (σ ∘ pred) truth = permClassificationError S pred truth := by
  refine le_antisymm ?_ ?_
  · obtain ⟨perm, hperm⟩ := exists_perm_classificationErrorRate_eq S pred truth
    refine (permClassificationError_le_classificationErrorRate S (σ ∘ pred) truth
      (σ.symm.trans perm)).trans_eq ?_
    have hcomp : ((σ.symm.trans perm) ∘ (σ ∘ pred)) = perm ∘ pred := by
      ext k; simp
    rw [hcomp, hperm]
  · obtain ⟨perm, hperm⟩ := exists_perm_classificationErrorRate_eq S (σ ∘ pred) truth
    refine (permClassificationError_le_classificationErrorRate S pred truth
      (σ.trans perm)).trans_eq ?_
    have hcomp : ((σ.trans perm) ∘ pred) = perm ∘ (σ ∘ pred) := by
      ext k; simp
    rw [hcomp, hperm]

/-- Right relabeling invariance of `permClassificationError`. -/
theorem permClassificationError_comp_perm_right {κ α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset κ) (pred truth : κ → α) (σ : Equiv.Perm α) :
    permClassificationError S pred (σ ∘ truth) = permClassificationError S pred truth := by
  rw [permClassificationError_symm, permClassificationError_comp_perm_left,
    permClassificationError_symm]

/-- On any nonempty finite sample `S`, `permClassificationError S pred truth = 0` holds if and
only if `pred` and `truth` agree on `S` up to a label permutation `perm : Equiv.Perm α`. -/
theorem permClassificationError_eq_zero_iff {κ α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset κ} (hS : S.Nonempty) (pred truth : κ → α) :
    permClassificationError S pred truth = 0 ↔
      ∃ perm : Equiv.Perm α, ∀ k ∈ S, perm (pred k) = truth k := by
  constructor
  · intro h0
    obtain ⟨perm, hperm⟩ := exists_perm_classificationErrorRate_eq S pred truth
    rw [h0] at hperm
    exact ⟨perm, (ProbabilityTheory.classificationErrorRate_eq_zero_iff hS (perm ∘ pred) truth).mp
      hperm⟩
  · rintro ⟨perm, hperm⟩
    refine le_antisymm ?_ (permClassificationError_nonneg S pred truth)
    refine (permClassificationError_le_classificationErrorRate S pred truth perm).trans_eq ?_
    exact (ProbabilityTheory.classificationErrorRate_eq_zero_iff hS (perm ∘ pred) truth).mpr hperm

end RobustKMeans

/-! ### 2. Robust Nadaraya--Watson Regression (`RANW`) and Bandwidth Rate (Section 4.3) -/

section RobustRegression

/-- Piecewise-group regression model class (`lines 417–422`):
`\tilde{\mathcal{M}} = {f | ∀ x, ∃ j : Fin K, f x = m_grp j x}` inside the empirical mesh $L^2$
space `ProbabilityTheory.EmpiricalL2 z`. -/
def piecewiseGroupModel {α : Type*} {m : ℕ} {z : Fin m → α} {K : ℕ}
    (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) :
    Set (ProbabilityTheory.EmpiricalL2 z) :=
  {f : ProbabilityTheory.EmpiricalL2 z | ∀ x : α, ∃ j : Fin K, f x = m_grp j x}

@[simp, grind =]
lemma mem_piecewiseGroupModel {α : Type*} {m : ℕ} {z : Fin m → α} {K : ℕ}
    (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z)
    (f : ProbabilityTheory.EmpiricalL2 z) :
    f ∈ piecewiseGroupModel m_grp ↔ ∀ x : α, ∃ j : Fin K, f x = m_grp j x := Iff.rfl

/-- Every group estimator `m_grp j` lies inside `piecewiseGroupModel m_grp`. -/
theorem range_subset_piecewiseGroupModel {α : Type*} {m : ℕ} {z : Fin m → α} {K : ℕ}
    (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) :
    Set.range m_grp ⊆ piecewiseGroupModel m_grp := by
  rintro _ ⟨j, rfl⟩ x
  exact ⟨j, rfl⟩

/-- The piecewise-group misspecification distance is at most the best single-group distance
(`line 423`). -/
theorem infDist_piecewiseGroupModel_le_range {α : Type*} {m : ℕ} (z : Fin m → α)
    {K : ℕ} [NeZero K] (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z)
    (target : ProbabilityTheory.EmpiricalL2 z) :
    Metric.infDist target (piecewiseGroupModel m_grp) ≤
      Metric.infDist target (Set.range m_grp) := by
  refine (Metric.le_infDist ⟨m_grp ⟨0, NeZero.pos K⟩, Set.mem_range_self _⟩).mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Metric.infDist_le_dist_of_mem
    (range_subset_piecewiseGroupModel m_grp (Set.mem_range_self j))

/-- **Strict regional advantage of `piecewiseGroupModel` over single-group selection (`line 423`)**:
on `ℝ` with mesh `![-1, 1]`, target `0`, and two group estimators where `m_grp 0` is exact on
`(-∞, 0]` and corrupted (`= 4`) on `(0, ∞)` while `m_grp 1` is corrupted (`= 4`) on `(-∞, 0]` and
exact on `(0, ∞)`, `piecewiseGroupModel m_grp` attains `0` mesh error whereas `Set.range m_grp`
has error `2 √2 > 0`. -/
theorem exists_piecewiseGroupModel_strictly_better_than_range :
    let z : Fin 2 → ℝ := ![-1, 1]
    let m_grp : Fin 2 → ProbabilityTheory.EmpiricalL2 z :=
      ![ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (0 : ℝ) else 4),
        ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (4 : ℝ) else 0)]
    let target : ProbabilityTheory.EmpiricalL2 z := ProbabilityTheory.toEmpiricalL2 z (fun _ ↦ 0)
    Metric.infDist target (piecewiseGroupModel m_grp) = 0 ∧
      0 < Metric.infDist target (Set.range m_grp) := by
  let z : Fin 2 → ℝ := ![-1, 1]
  let m_grp : Fin 2 → ProbabilityTheory.EmpiricalL2 z :=
    ![ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (0 : ℝ) else 4),
      ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (4 : ℝ) else 0)]
  let target : ProbabilityTheory.EmpiricalL2 z := ProbabilityTheory.toEmpiricalL2 z (fun _ ↦ 0)
  have hmem0 : target ∈ piecewiseGroupModel m_grp := by
    intro x
    by_cases hx : x ≤ 0
    · exact ⟨0, by simp [target, m_grp, ProbabilityTheory.toEmpiricalL2_apply, hx]⟩
    · exact ⟨1, by simp [target, m_grp, ProbabilityTheory.toEmpiricalL2_apply, hx]⟩
  have hinf0 : Metric.infDist target (piecewiseGroupModel m_grp) = 0 :=
    Metric.infDist_zero_of_mem hmem0
  have hdist_pos : ∀ j : Fin 2, 2 ≤ dist target (m_grp j) := by
    intro j
    fin_cases j
    · change 2 ≤ dist (ProbabilityTheory.toEmpiricalL2 z (fun _ ↦ 0))
        (ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (0 : ℝ) else 4))
      rw [ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.empiricalL2Dist_def,
        ProbabilityTheory.empiricalExpectation_def, Fin.sum_univ_two]
      refine Real.le_sqrt_of_sq_le ?_
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
      norm_num
    · change 2 ≤ dist (ProbabilityTheory.toEmpiricalL2 z (fun _ ↦ 0))
        (ProbabilityTheory.toEmpiricalL2 z (fun x ↦ if x ≤ 0 then (4 : ℝ) else 0))
      rw [ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.empiricalL2Dist_def,
        ProbabilityTheory.empiricalExpectation_def, Fin.sum_univ_two]
      refine Real.le_sqrt_of_sq_le ?_
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
      norm_num
  have hinf_ge : 2 ≤ Metric.infDist target (Set.range m_grp) := by
    refine (Metric.le_infDist ⟨m_grp 0, Set.mem_range_self 0⟩).mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hdist_pos j
  exact ⟨hinf0, by linarith⟩

/-- Borel measurability of the empirical-$L^2$ mesh embedding induced by a measurable vector
of mesh evaluations `g : Ω → (Fin m → ℝ)`. -/
theorem measurable_toEmpiricalL2_of_eval_measurable {Ω α : Type*} [MeasurableSpace Ω]
    {m : ℕ} (z : Fin m → α)
    {g : Ω → (Fin m → ℝ)} (hg : Measurable g) :
    @Measurable _ _ _ (borel (ProbabilityTheory.EmpiricalL2 z))
      (fun ω ↦ ProbabilityTheory.toEmpiricalL2 z
        (fun a ↦ @dite ℝ (∃ i, z i = a) (Classical.propDecidable _)
          (fun h ↦ g ω h.choose) (fun _ ↦ 0))) := by
  let embed : (Fin m → ℝ) → ProbabilityTheory.EmpiricalL2 z :=
    fun y ↦ ProbabilityTheory.toEmpiricalL2 z
      (fun a ↦ @dite ℝ (∃ i, z i = a) (Classical.propDecidable _)
        (fun h ↦ y h.choose) (fun _ ↦ 0))
  have hlip : LipschitzWith 1 embed := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul]
    change dist (ProbabilityTheory.toEmpiricalL2 z _) (ProbabilityTheory.toEmpiricalL2 z _) ≤ _
    rw [ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.empiricalL2Dist_def,
      ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
    have hsum :
        (∑ r : Fin m,
          (@dite ℝ (∃ i, z i = z r) (Classical.propDecidable _) (fun h ↦ y₁ h.choose)
              (fun _ ↦ 0) -
            @dite ℝ (∃ i, z i = z r) (Classical.propDecidable _) (fun h ↦ y₂ h.choose)
              (fun _ ↦ 0)) ^ 2) ≤
          (m : ℝ) * dist y₁ y₂ ^ 2 := by
      calc
        _ ≤ ∑ _r : Fin m, dist y₁ y₂ ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hex : ∃ i, z i = z r := ⟨r, rfl⟩
              rw [dite_eq_left hex, dite_eq_left hex]
              have hcoord : |y₁ hex.choose - y₂ hex.choose| ≤ dist y₁ y₂ := by
                simpa only [Real.dist_eq] using dist_le_pi_dist y₁ y₂ hex.choose
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg])
        _ = (m : ℝ) * dist y₁ y₂ ^ 2 := by simp
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hm_pos.ne' _)
  have hpi_eq : (inferInstance : MeasurableSpace (Fin m → ℝ)) = borel (Fin m → ℝ) :=
    BorelSpace.measurable_eq
  have hg' : @Measurable Ω (Fin m → ℝ) _ (borel (Fin m → ℝ)) g := hpi_eq ▸ hg
  exact hlip.continuous.borel_measurable.comp hg'

/-- **Sub-Gaussian concentration of the piecewise-group `RANW` estimator (`Section 4.3`)**:
combining `K` independent Nadaraya--Watson group estimators over `piecewiseGroupModel` yields
`P(d_{2, z}(\hat{m}, m) > 4 √(max_j 𝔼 d_{2, z}(m_j, m)²) + ε) ≤ δ`. -/
theorem ranw_mesh_concentration {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (z : Fin m → α) {K : ℕ} [NeZero K]
    {m_grp : Fin K → Ω → ProbabilityTheory.EmpiricalL2 z}
    {target : ProbabilityTheory.EmpiricalL2 z}
    {m_hat : Ω → ProbabilityTheory.EmpiricalL2 z} {ε δ : ℝ}
    (hmin : ∀ ω, IsGrosRestrictedMinimizer (fun j ↦ m_grp j ω)
      (piecewiseGroupModel (fun j ↦ m_grp j ω)) (m_hat ω))
    (hε : ∀ ω,
      Metric.infDist target (piecewiseGroupModel (fun j ↦ m_grp j ω)) ≤ ε)
    (hIndep : @iIndepFun _ _ _ _ (fun _ ↦ borel (ProbabilityTheory.EmpiricalL2 z)) m_grp P)
    (hMeas : ∀ j,
      @AEMeasurable Ω (ProbabilityTheory.EmpiricalL2 z)
        (borel (ProbabilityTheory.EmpiricalL2 z)) ‹MeasurableSpace Ω› (m_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (m_grp j ω) target ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω |
      4 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ ∫ ω', dist (m_grp j ω') target ^ 2 ∂P) + ε < dist (m_hat ω) target} ≤ δ := by
  let mL2 : MeasurableSpace (ProbabilityTheory.EmpiricalL2 z) :=
    borel (ProbabilityTheory.EmpiricalL2 z)
  have _ : @OpensMeasurableSpace (ProbabilityTheory.EmpiricalL2 z) _ mL2 := ⟨le_rfl⟩
  exact @gros_concentration_misspecified_unbalanced Ω _ P _
    (ProbabilityTheory.EmpiricalL2 z) _ mL2 ⟨le_rfl⟩ K _ m_grp
    (fun ω ↦ piecewiseGroupModel (fun j ↦ m_grp j ω)) target m_hat ε δ
    (fun ω ↦ ⟨m_grp ⟨0, NeZero.pos K⟩ ω,
      range_subset_piecewiseGroupModel _ (Set.mem_range_self _)⟩)
    hmin hε hIndep hMeas hInt hδ hK

/-- Piecewise candidate in `ProbabilityTheory.EmpiricalL2 z` selecting group estimator `g i` at
each mesh point `z i` (and group `0` off the mesh). -/
noncomputable def ranwPiecewiseCandidate {α : Type*} {m K : ℕ} [NeZero K] {z : Fin m → α}
    (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) (g : Fin m → Fin K) :
    ProbabilityTheory.EmpiricalL2 z := by
  classical
  exact ProbabilityTheory.toEmpiricalL2 z fun a : α ↦
    if h : ∃ i : Fin m, z i = a then m_grp (g h.choose) a
    else m_grp ⟨0, NeZero.pos K⟩ a

lemma ranwPiecewiseCandidate_mem_piecewiseGroupModel {α : Type*} {m K : ℕ} [NeZero K]
    {z : Fin m → α} (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) (g : Fin m → Fin K) :
    ranwPiecewiseCandidate m_grp g ∈ piecewiseGroupModel m_grp := by
  classical
  intro a
  dsimp only [ranwPiecewiseCandidate]
  rw [ProbabilityTheory.toEmpiricalL2_apply]
  by_cases h : ∃ i : Fin m, z i = a
  · refine ⟨g h.choose, ?_⟩
    rw [dite_eq_left h]
  · refine ⟨⟨0, NeZero.pos K⟩, ?_⟩
    rw [dite_eq_right h]

private lemma exists_ranwPiecewiseCandidate_dist_zero {α : Type*} {m K : ℕ} [NeZero K]
    {z : Fin m → α} (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z)
    {f : ProbabilityTheory.EmpiricalL2 z} (hf : f ∈ piecewiseGroupModel m_grp) :
    ∃ g : Fin m → Fin K, dist f (ranwPiecewiseCandidate m_grp g) = 0 := by
  classical
  let g : Fin m → Fin K := fun i ↦ (hf (z i)).choose
  refine ⟨g, ?_⟩
  have heq_mesh : ∀ k : Fin m, f (z k) = ranwPiecewiseCandidate m_grp g (z k) := by
    intro k
    have hex : ∃ i : Fin m, z i = z k := ⟨k, rfl⟩
    let i₀ : Fin m := hex.choose
    have hi₀ : z i₀ = z k := hex.choose_spec
    have hval : ranwPiecewiseCandidate m_grp g (z k) = m_grp (g i₀) (z k) := by
      dsimp only [ranwPiecewiseCandidate]
      rw [ProbabilityTheory.toEmpiricalL2_apply, dite_eq_left hex]
    rw [hval, ← hi₀, ← (hf (z i₀)).choose_spec]
  have heq_dist : dist f (ranwPiecewiseCandidate m_grp g) =
      dist (ProbabilityTheory.toEmpiricalL2 z ((ProbabilityTheory.toEmpiricalL2 z).symm f))
        (ProbabilityTheory.toEmpiricalL2 z
          ((ProbabilityTheory.toEmpiricalL2 z).symm (ranwPiecewiseCandidate m_grp g))) := by
    simp only [Equiv.apply_symm_apply]
  rw [heq_dist, ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.empiricalL2Dist_def,
    ProbabilityTheory.empiricalExpectation_def]
  have hsum0 :
      (∑ k : Fin m,
        (((ProbabilityTheory.toEmpiricalL2 z).symm f) (z k) -
          ((ProbabilityTheory.toEmpiricalL2 z).symm (ranwPiecewiseCandidate m_grp g))
            (z k)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp only [ProbabilityTheory.toEmpiricalL2_symm_apply]
      rw [heq_mesh k, sub_self, sq, mul_zero]
  rw [hsum0, mul_zero, Real.sqrt_zero]

/-- **Unconditional existence of a restricted GROS minimizer over `piecewiseGroupModel`**:
because `dist` on `ProbabilityTheory.EmpiricalL2 z` depends only on the `m` mesh coordinates,
every element of `piecewiseGroupModel m_grp` lies at zero distance from one of the finitely many
canonical candidates `ranwPiecewiseCandidate m_grp g` (`g : Fin m → Fin K`), so `grosDepth`
attains its minimum over `piecewiseGroupModel m_grp`. -/
theorem exists_isGrosRestrictedMinimizer_piecewiseGroupModel {α : Type*} {m K : ℕ} [NeZero K]
    {z : Fin m → α} (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) :
    ∃ m_hat : ProbabilityTheory.EmpiricalL2 z,
      IsGrosRestrictedMinimizer m_grp (piecewiseGroupModel m_grp) m_hat := by
  classical
  have hne : (Finset.univ : Finset (Fin m → Fin K)).Nonempty :=
    ⟨fun _ ↦ ⟨0, NeZero.pos K⟩, Finset.mem_univ _⟩
  obtain ⟨g₀, -, hg₀⟩ :=
    Finset.univ.exists_min_image
      (fun g : Fin m → Fin K ↦ grosDepth m_grp (ranwPiecewiseCandidate m_grp g)) hne
  refine ⟨ranwPiecewiseCandidate m_grp g₀,
    ranwPiecewiseCandidate_mem_piecewiseGroupModel m_grp g₀, fun f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ranwPiecewiseCandidate_dist_zero m_grp hf
  have hdepth_eq : grosDepth m_grp f = grosDepth m_grp (ranwPiecewiseCandidate m_grp g) := by
    have habs := abs_grosDepth_sub_le m_grp f (ranwPiecewiseCandidate m_grp g)
    rw [hg] at habs
    have h0 : |grosDepth m_grp f - grosDepth m_grp (ranwPiecewiseCandidate m_grp g)| = 0 :=
      le_antisymm habs (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [hdepth_eq]
  exact hg₀ g (Finset.mem_univ g)

/-- Canonical `RANW` piecewise-group GROS estimator (`line 417`) minimizing `grosDepth m_grp` over
`piecewiseGroupModel m_grp` in `ProbabilityTheory.EmpiricalL2 z`. -/
noncomputable def ranwPiecewiseEstimator {α : Type*} {m K : ℕ} [NeZero K] {z : Fin m → α}
    (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) : ProbabilityTheory.EmpiricalL2 z :=
  (exists_isGrosRestrictedMinimizer_piecewiseGroupModel m_grp).choose

theorem isGrosRestrictedMinimizer_ranwPiecewiseEstimator {α : Type*} {m K : ℕ} [NeZero K]
    {z : Fin m → α} (m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z) :
    IsGrosRestrictedMinimizer m_grp (piecewiseGroupModel m_grp)
      (ranwPiecewiseEstimator m_grp) :=
  (exists_isGrosRestrictedMinimizer_piecewiseGroupModel m_grp).choose_spec

/-- **Deterministic `3 * t` stability of `piecewiseGroupModel` GROS minimizers**:
since `Set.range m_grp ⊆ piecewiseGroupModel m_grp`, whenever strictly more than `K / 2` group
estimators lie within distance `t` of `target`, every restricted minimizer over
`piecewiseGroupModel m_grp` lies within distance `3 * t` of `target`. -/
theorem dist_le_three_mul_of_isGrosRestrictedMinimizer_piecewiseGroupModel {α : Type*}
    {m K : ℕ} [NeZero K] {z : Fin m → α}
    {m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z}
    {m_hat target : ProbabilityTheory.EmpiricalL2 z} {t : ℝ} {I : Finset (Fin K)}
    (hmin : IsGrosRestrictedMinimizer m_grp (piecewiseGroupModel m_grp) m_hat)
    (hI : K / 2 < I.card) (ht : ∀ j ∈ I, dist (m_grp j) target ≤ t) :
    dist m_hat target ≤ 3 * t := by
  obtain ⟨j₁, hj₁I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hdepth_j1 : grosDepth m_grp (m_grp j₁) ≤ 2 * t := by
    rw [grosDepth_le_iff]
    refine ⟨I, hI, fun i hi ↦ ?_⟩
    calc
      dist (m_grp i) (m_grp j₁) ≤ dist (m_grp i) target + dist target (m_grp j₁) :=
        dist_triangle _ _ _
      _ = dist (m_grp i) target + dist (m_grp j₁) target := by rw [dist_comm target (m_grp j₁)]
      _ ≤ t + t := add_le_add (ht i hi) (ht j₁ hj₁I)
      _ = 2 * t := by ring
  have hdepth_hat : grosDepth m_grp m_hat ≤ 2 * t :=
    (hmin.2 (m_grp j₁) (range_subset_piecewiseGroupModel m_grp (Set.mem_range_self j₁))).trans
      hdepth_j1
  obtain ⟨I₀, hI₀, hle₀⟩ := (grosDepth_le_iff m_grp m_hat (2 * t)).mp hdepth_hat
  have hunion : (I ∪ I₀).card ≤ K := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ I₀)
  have hinter_pos : 0 < (I ∩ I₀).card := by
    have hcard := Finset.card_union_add_card_inter I I₀; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hinter_pos
  rcases Finset.mem_inter.mp hj₀ with ⟨hj₀I, hj₀I₀⟩
  calc
    dist m_hat target ≤ dist m_hat (m_grp j₀) + dist (m_grp j₀) target := dist_triangle _ _ _
    _ = dist (m_grp j₀) m_hat + dist (m_grp j₀) target := by rw [dist_comm m_hat (m_grp j₀)]
    _ ≤ 2 * t + t := add_le_add (hle₀ j₀ hj₀I₀) (ht j₀ hj₀I)
    _ = 3 * t := by ring

private lemma half_succ_le_card_gt_of_lt_dist_piecewiseGroupModel {α : Type*}
    {m K : ℕ} [NeZero K] {z : Fin m → α}
    {m_grp : Fin K → ProbabilityTheory.EmpiricalL2 z}
    {m_hat target : ProbabilityTheory.EmpiricalL2 z} {t : ℝ}
    (hmin : IsGrosRestrictedMinimizer m_grp (piecewiseGroupModel m_grp) m_hat)
    (hgt : 3 * t < dist m_hat target) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j) target).card := by
  have hgood_le :
      (Finset.univ.filter fun j : Fin K ↦ dist (m_grp j) target ≤ t).card ≤ K / 2 := by
    by_contra hmaj; push Not at hmaj
    have := dist_le_three_mul_of_isGrosRestrictedMinimizer_piecewiseGroupModel hmin hmaj
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    linarith
  have hcompl :
      (Finset.univ.filter fun j : Fin K ↦ dist (m_grp j) target ≤ t).card +
        (Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j) target).card = K := by
    have hnot : (Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j) target) =
        Finset.univ.filter fun j : Fin K ↦ ¬ dist (m_grp j) target ≤ t := by
      ext j; simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun j : Fin K ↦ dist (m_grp j) target ≤ t)
  omega

/-- **Unconditional `6 * √(...)` concentration of `piecewiseGroupModel` `RANW` (`Section 4.3`)**:
because every group estimator `m_grp j` belongs to `piecewiseGroupModel m_grp`, any restricted
minimizer `m_hat` over `piecewiseGroupModel` satisfies
`P(6 √(max_j 𝔼 d_{2, z}(m_j, target)²) < d_{2, z}(m_hat, target)) ≤ δ` without an external
misspecification-error parameter `ε`. -/
theorem ranw_piecewise_concentration {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (z : Fin m → α) {K : ℕ} [NeZero K]
    {m_grp : Fin K → Ω → ProbabilityTheory.EmpiricalL2 z}
    {target : ProbabilityTheory.EmpiricalL2 z}
    {m_hat : Ω → ProbabilityTheory.EmpiricalL2 z} {δ : ℝ}
    (hmin : ∀ ω, IsGrosRestrictedMinimizer (fun j ↦ m_grp j ω)
      (piecewiseGroupModel (fun j ↦ m_grp j ω)) (m_hat ω))
    (hIndep : @iIndepFun _ _ _ _ (fun _ ↦ borel (ProbabilityTheory.EmpiricalL2 z)) m_grp P)
    (hMeas : ∀ j,
      @AEMeasurable Ω (ProbabilityTheory.EmpiricalL2 z)
        (borel (ProbabilityTheory.EmpiricalL2 z)) ‹MeasurableSpace Ω› (m_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (m_grp j ω) target ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω |
      6 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ ∫ ω', dist (m_grp j ω') target ^ 2 ∂P) < dist (m_hat ω) target} ≤ δ := by
  let mL2 : MeasurableSpace (ProbabilityTheory.EmpiricalL2 z) :=
    borel (ProbabilityTheory.EmpiricalL2 z)
  have _ : @OpensMeasurableSpace (ProbabilityTheory.EmpiricalL2 z) _ mL2 := ⟨le_rfl⟩
  let v : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (m_grp j ω') target ^ 2 ∂P
  let t : ℝ := 2 * Real.sqrt v
  have hdist_meas : Measurable (fun x : ProbabilityTheory.EmpiricalL2 z ↦ dist x target) :=
    (continuous_id.dist continuous_const).measurable
  let g : ProbabilityTheory.EmpiricalL2 z → ℝ := fun x ↦ if t < dist x target then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hdist_meas measurableSet_Ioi) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (m_grp j ω)
  have hMeas' : ∀ j, AEMeasurable (m_grp j) P := hMeas
  have hIndep' : iIndepFun m_grp P := hIndep
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas' j)
  have hZ_indep : iIndepFun Z P := hIndep'.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 4 := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | t < dist (m_grp j ω) target} := by
      have hset_eq : Z j = {ω | t < dist (m_grp j ω) target}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | t < dist (m_grp j ω) target} P :=
        (hMeas' j).nullMeasurable (hdist_meas measurableSet_Ioi)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_eq]
    have hv_j : ∫ ω, dist (m_grp j ω) target ^ 2 ∂P ≤ v :=
      Finset.le_sup' (fun i ↦ ∫ ω', dist (m_grp i ω') target ^ 2 ∂P) (Finset.mem_univ j)
    have hint_nonneg : 0 ≤ ∫ ω, dist (m_grp j ω) target ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hv_nonneg : 0 ≤ v := hint_nonneg.trans hv_j
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
    · have hint_zero : ∫ ω, dist (m_grp j ω) target ^ 2 ∂P = 0 :=
        le_antisymm (hv0 ▸ hv_j) hint_nonneg
      have hae_zero : (fun ω ↦ dist (m_grp j ω) target ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j)).mp hint_zero
      have hnull : P {ω | t < dist (m_grp j ω) target} = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.mp hae_zero)
        filter_upwards [hae_zero] with ω hω hlt
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
        have ht_eq : t = 0 := by simp [t, ← hv0]
        simp [ht_eq, hω] at hlt
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; norm_num
    · have hsub : {ω | t < dist (m_grp j ω) target} ⊆
          {ω | 4 * v ≤ dist (m_grp j ω) target ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
        have hsq : t ^ 2 < dist (m_grp j ω) target ^ 2 := by nlinarith
        have h4v : t ^ 2 = 4 * v := by
          dsimp only [t]
          calc (2 * Real.sqrt v) ^ 2 = 4 * Real.sqrt v ^ 2 := by ring
          _ = 4 * v := by rw [Real.sq_sqrt hv_pos.le]
        linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j) (4 * v)
      have hle : (4 * v) * P.real {ω | t < dist (m_grp j ω) target} ≤ v := by
        calc
          (4 * v) * P.real {ω | t < dist (m_grp j ω) target} ≤
              (4 * v) * P.real {ω | 4 * v ≤ dist (m_grp j ω) target ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by positivity)
          _ ≤ ∫ ω, dist (m_grp j ω) target ^ 2 ∂P := hmarkov
          _ ≤ v := hv_j
      nlinarith
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j) (hZ_Icc j)
  let gap : ℝ := (K : ℝ) / 4
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hgap_nonneg : 0 ≤ gap := by dsimp only [gap]; positivity
  have hsub : {ω | 6 * Real.sqrt v < dist (m_hat ω) target} ⊆
      {ω | gap ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hgt : 3 * t < dist (m_hat ω) target := by
      have h3t : 3 * t = 6 * Real.sqrt v := by dsimp only [t]; ring
      linarith
    have hcard_nat := half_succ_le_card_gt_of_lt_dist_piecewiseGroupModel (hmin ω) hgt
    have hcard : (K : ℝ) / 2 ≤
        ((Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j ω) target).card : ℝ) := by
      have hnat : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ 2 * ((K + 1) / 2))
      have hc : (((K + 1) / 2 : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j ω) target).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ t < dist (m_grp j ω) target).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]; split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * (1 / 4) :=
      (Finset.sum_le_sum fun j _ ↦ hZ_int j).trans (by simp)
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    dsimp only [gap]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG hgap_nonneg
  have hexp_eq : -gap ^ 2 /
      (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) = -(K : ℝ) / 8 := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]; norm_num
    rw [NNReal.coe_sum]; simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [gap]; field_simp [hK_pos.ne']; ring
  rw [hexp_eq] at hhoeff
  have hle_log : -(K : ℝ) / 8 ≤ Real.log δ := by rw [Real.log_inv] at hK; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hhoeff.trans ((Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hδ)))

/-- **Györfi--Kohler--Krzyżak--Walk (2002, Theorem 5.2) bandwidth-rate identity (`lines 426–438`)**:
substituting $h = c' (K / n)^{1 / (d + 2)}$ into the Nadaraya--Watson MSE bound
$c (\sigma^2 + M_\infty^2) / ((n / K) h^d) + \lambda^2 h^2$ yields
$(c (c')^{-d} (\sigma^2 + M_\infty^2) + \lambda^2 (c')^2) (n / K)^{-2 / (d + 2)}$. -/
theorem gyorfi_bandwidth_mse_rate {c c' σ M_inf lam d : ℝ} {n K : ℕ}
    (hc' : 0 < c') (hd : 0 < d) (hn : 0 < n) (hK : 0 < K) :
    let h : ℝ := c' * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
    let N : ℝ := (n : ℝ) / (K : ℝ)
    c * ((σ ^ 2 + M_inf ^ 2) / (N * h ^ d)) + lam ^ 2 * h ^ 2 =
      (c * (c') ^ (-d) * (σ ^ 2 + M_inf ^ 2) + lam ^ 2 * (c') ^ 2) *
        N ^ (-2 / (d + 2)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_pos : (0 : ℝ) < (n : ℝ) / (K : ℝ) := div_pos hn_pos hK_pos
  have hd2_ne : d + 2 ≠ 0 := by linarith
  have hKN_eq : ((K : ℝ) / (n : ℝ)) = ((n : ℝ) / (K : ℝ)) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, inv_div]
  have hhd : (c' * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))) ^ d =
      (c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (-d / (d + 2)) := by
    rw [Real.mul_rpow hc'.le (Real.rpow_nonneg (div_nonneg hK_pos.le hn_pos.le) _),
      hKN_eq, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have hh2 : (c' * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))) ^ 2 =
      (c') ^ 2 * ((n : ℝ) / (K : ℝ)) ^ (-2 / (d + 2)) := by
    have hpow2 : ∀ u : ℝ, u ^ (2 : ℕ) = u ^ (2 : ℝ) := fun u ↦ (Real.rpow_two u).symm
    rw [mul_pow, hpow2 (((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))),
      hKN_eq, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have hden : ((n : ℝ) / (K : ℝ)) * ((c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (-d / (d + 2))) =
      (c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (2 / (d + 2)) := by
    calc
      ((n : ℝ) / (K : ℝ)) * ((c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (-d / (d + 2)))
          = (c') ^ d * (((n : ℝ) / (K : ℝ)) ^ (1 : ℝ) *
              ((n : ℝ) / (K : ℝ)) ^ (-d / (d + 2))) := by
            rw [Real.rpow_one]; ring
      _ = (c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (1 + (-d / (d + 2))) := by
            rw [← Real.rpow_add hN_pos]
      _ = (c') ^ d * ((n : ℝ) / (K : ℝ)) ^ (2 / (d + 2)) := by
            congr 2; field_simp [hd2_ne]; ring
  rw [hhd, hh2, hden]
  have hc'd_ne : (c') ^ d ≠ 0 := (Real.rpow_pos_of_pos hc' d).ne'
  have hc'neg_eq : (c') ^ (-d) = ((c') ^ d)⁻¹ := Real.rpow_neg hc'.le d
  have hNneg_eq : ((n : ℝ) / (K : ℝ)) ^ (-2 / (d + 2)) =
      (((n : ℝ) / (K : ℝ)) ^ (2 / (d + 2)))⁻¹ := by
    rw [show -2 / (d + 2) = -(2 / (d + 2)) by ring, Real.rpow_neg hN_pos.le]
  rw [hc'neg_eq, hNneg_eq]
  have hNpow_ne : ((n : ℝ) / (K : ℝ)) ^ (2 / (d + 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos hN_pos _).ne'
  field_simp [hc'd_ne, hNpow_ne]

/-- **GROS nonparametric regression concentration rate (`lines 435–438`)**:
combining Györfi's MSE bound at bandwidth $h = c' (K / n)^{1 / (d + 2)}$ with Theorem 1
(`gros_concentration_theoretical`) gives sub-Gaussian concentration at rate
$(n / K)^{-1 / (d + 2)}$. -/
theorem gyorfi_gros_concentration_rate {Ω M : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {δ c c' σ M_inf lam d : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hc' : 0 < c') (hd : 0 < d)
    {μ_grp : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) → Ω → M} {μ : M} {μ_star : Ω → M}
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosMinimizer (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P)
    (hMSE : ∀ j,
      let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
      let n : ℕ := K * ℓ
      let h : ℝ := c' * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
      ∫ ω, dist (μ_grp j ω) μ ^ 2 ∂P ≤
        c * ((σ ^ 2 + M_inf ^ 2) / (((n : ℝ) / (K : ℝ)) * h ^ d)) + lam ^ 2 * h ^ 2) :
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let n : ℕ := K * ℓ
    let C_rate : ℝ := c * (c') ^ (-d) * (σ ^ 2 + M_inf ^ 2) + lam ^ 2 * (c') ^ 2
    P.real {ω |
      4 * Real.sqrt (max C_rate 0) * ((n : ℝ) / (K : ℝ)) ^ (-1 / (d + 2)) <
        dist (μ_star ω) μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K := ⟨hK_pos.ne'⟩
  let n : ℕ := K * ℓ
  have hn_pos : 0 < n := Nat.mul_pos hK_pos hℓ
  let C_rate : ℝ := c * (c') ^ (-d) * (σ ^ 2 + M_inf ^ 2) + lam ^ 2 * (c') ^ 2
  have hN_pos : (0 : ℝ) < (n : ℝ) / (K : ℝ) :=
    div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hK_pos)
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) ≤
        max C_rate 0 * ((n : ℝ) / (K : ℝ)) ^ (-2 / (d + 2)) := by
    rw [Finset.sup'_le_iff]
    intro j _
    have hj := hMSE j
    dsimp only at hj
    rw [gyorfi_bandwidth_mse_rate hc' hd hn_pos hK_pos] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
  have hrad_le :
      4 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
          fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) ≤
        4 * Real.sqrt (max C_rate 0) * ((n : ℝ) / (K : ℝ)) ^ (-1 / (d + 2)) := by
    have hsqrt_split :
        4 * Real.sqrt (max C_rate 0 * ((n : ℝ) / (K : ℝ)) ^ (-2 / (d + 2))) =
          4 * Real.sqrt (max C_rate 0) * ((n : ℝ) / (K : ℝ)) ^ (-1 / (d + 2)) := by
      rw [Real.sqrt_mul (le_max_right _ _),
        Real.sqrt_eq_rpow (((n : ℝ) / (K : ℝ)) ^ (-2 / (d + 2))),
        ← Real.rpow_mul hN_pos.le]
      have hexp : (-2 / (d + 2)) * (1 / 2 : ℝ) = -1 / (d + 2) := by ring
      rw [hexp]; ring
    rw [← hsqrt_split]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup_le) (by norm_num)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (gros_concentration_unbalanced hmin hIndep hMeas hInt hδ.1 (Nat.le_ceil _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- Single-block mesh-restricted Nadaraya--Watson regression estimator embedded into
`ProbabilityTheory.EmpiricalL2 z`. -/
noncomputable def blockNadarayaWatsonL2 {α : Type*} [PseudoMetricSpace α]
    {q ℓ : ℕ} (z : Fin (q + 1) → α) (K_ker : ℝ → ℝ) (h_bw : ℝ) (m : α → ℝ)
    (blk : Fin ℓ → α × ℝ) : ProbabilityTheory.EmpiricalL2 z := by
  classical
  exact ProbabilityTheory.toEmpiricalL2 z (fun a ↦
    if h : ∃ k : Fin (q + 1), z k = a then
      ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
        (fun s ↦ (blk s).1) (fun s ↦ m (blk s).1 + (blk s).2) (z h.choose)
    else 0)

/-- Mesh-restricted Nadaraya--Watson regression estimator evaluated on the `j`-th block of size `ℓ`
and embedded into `ProbabilityTheory.EmpiricalL2 z`. -/
noncomputable def groupNadarayaWatsonL2 {α : Type*} [PseudoMetricSpace α]
    {q K ℓ : ℕ} (z : Fin (q + 1) → α) (K_ker : ℝ → ℝ) (h_bw : ℝ) (m : α → ℝ)
    (data : Fin (K * ℓ) → α × ℝ) (j : Fin K) : ProbabilityTheory.EmpiricalL2 z :=
  blockNadarayaWatsonL2 z K_ker h_bw m (sampleBlock data j)

private lemma dist_blockNadarayaWatsonL2_sq {α : Type*} [PseudoMetricSpace α]
    {q ℓ : ℕ} (z : Fin (q + 1) → α) (K_ker : ℝ → ℝ) (h_bw : ℝ) (m : α → ℝ)
    (blk : Fin ℓ → α × ℝ) :
    dist (blockNadarayaWatsonL2 z K_ker h_bw m blk) (ProbabilityTheory.toEmpiricalL2 z m) ^ 2 =
      ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (q + 1),
        (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
          (fun s ↦ (blk s).1) (fun s ↦ m (blk s).1 + (blk s).2) (z k) - m (z k)) ^ 2 := by
  classical
  dsimp only [blockNadarayaWatsonL2]
  rw [ProbabilityTheory.dist_toEmpiricalL2, ProbabilityTheory.empiricalL2Dist_sq,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hex : ∃ k' : Fin (q + 1), z k' = z k := ⟨k, rfl⟩
  rw [dite_eq_left hex, hex.choose_spec]

private lemma integrable_and_mse_blockNadarayaWatsonL2 {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_noise : Measure ℝ) [IsProbabilityMeasure μ_noise]
    {ℓ q : ℕ} [NeZero ℓ] {K_ker : ℝ → ℝ} {r c₁ c₂ c₀ d c h_bw L M_inf v : ℝ} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K_ker)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K_ker u ∧
        K_ker u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hM : 0 ≤ M_inf)
    (hm_lip : ∀ u w, |m u - m w| ≤ L * dist w u)
    (hm_bdd : ∀ u, |m u| ≤ M_inf)
    (hc₀ : 0 < c₀) (hd : 0 < d) (hc : 0 < c)
    (hbw : h_bw = c * (ℓ : ℝ) ^ (-1 / (d + 2)))
    (hnoise_lp : MemLp id 2 μ_noise) (hnoise_mean : ∫ e, e ∂μ_noise = 0)
    (hnoise_var : Var[id; μ_noise] ≤ v)
    (z : Fin (q + 1) → α)
    (hball : ∀ k : Fin (q + 1), c₀ * h_bw ^ d ≤ P_X.real (Metric.closedBall (z k) (r * h_bw))) :
    let P_blk : Measure (Fin ℓ → α × ℝ) := Measure.pi fun _ : Fin ℓ ↦ P_X.prod μ_noise
    let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
    Integrable (fun blk ↦
      dist (blockNadarayaWatsonL2 z K_ker h_bw m blk) (ProbabilityTheory.toEmpiricalL2 z m) ^ 2)
      P_blk ∧
    ∫ blk,
      dist (blockNadarayaWatsonL2 z K_ker h_bw m blk) (ProbabilityTheory.toEmpiricalL2 z m) ^ 2
      ∂P_blk ≤ C_nw * (ℓ : ℝ) ^ (-2 / (d + 2)) := by
  let P_blk : Measure (Fin ℓ → α × ℝ) := Measure.pi fun _ : Fin ℓ ↦ P_X.prod μ_noise
  let μ_ε : Measure (Fin ℓ → ℝ) := Measure.pi fun _ : Fin ℓ ↦ μ_noise
  let eProd : (Fin ℓ → α × ℝ) ≃ᵐ (Fin ℓ → α) × (Fin ℓ → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin ℓ)
  have hmp_eProd : MeasurePreserving eProd P_blk ((Measure.pi fun _ : Fin ℓ ↦ P_X).prod μ_ε) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow α ℝ (Fin ℓ)
      (fun _ ↦ P_X) (fun _ ↦ μ_noise)
  have hbw_eq : h_bw = c * (Fintype.card (Fin ℓ) : ℝ) ^ (-1 / (2 * (1 : ℝ) + d)) := by
    rw [hbw, Fintype.card_fin]; congr 2; ring
  have hε_indep : Pairwise fun i j ↦ (fun ε : Fin ℓ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : Fin ℓ → ℝ ↦ ε j) :=
    fun i j hij ↦ (iIndepFun_pi (μ := fun _ : Fin ℓ ↦ μ_noise) fun _ ↦ aemeasurable_id).indepFun hij
  have hε_lp : ∀ s : Fin ℓ, MemLp (fun ε : Fin ℓ → ℝ ↦ ε s) 2 μ_ε := fun s ↦
    hnoise_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin ℓ ↦ μ_noise) s)
  have hε_mean : ∀ s : Fin ℓ, ∫ ε, ε s ∂μ_ε = 0 := fun s ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin ℓ ↦ μ_noise) s
    have h1 := hnoise_mean
    rw [← hmp.map_eq] at h1
    have hmap_int : ∫ y, id y ∂(μ_ε.map (Function.eval s)) = ∫ ε, ε s ∂μ_ε :=
      integral_map (measurable_pi_apply s).aemeasurable measurable_id.aestronglyMeasurable
    exact hmap_int.symm.trans h1
  have hε_var : ∀ s : Fin ℓ, Var[fun ε : Fin ℓ → ℝ ↦ ε s; μ_ε] ≤ v := fun s ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin ℓ ↦ μ_noise) s
    have h1 := hnoise_var
    rw [← hmp.map_eq, variance_map measurable_id.aemeasurable
      (measurable_pi_apply s).aemeasurable] at h1
    exact h1
  have hh_pos : 0 < h_bw := by
    rw [hbw]; exact mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos ℓ)) _)
  have hpt_int : ∀ k : Fin (q + 1),
      Integrable (fun p : (Fin ℓ → α) × (Fin ℓ → ℝ) ↦
        (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw p.1
          (fun s ↦ m (p.1 s) + p.2 s) (z k) - m (z k)) ^ 2)
        ((Measure.pi fun _ : Fin ℓ ↦ P_X).prod μ_ε) := fun k ↦
    ProbabilityTheory.integrable_nadarayaWatsonEstimator_sub_sq_prod P_X μ_ε hc₁ hc₁₂
      hK_meas hK hm_meas hL zero_lt_one (fun u ↦ by simpa using hm_lip u (z k)) hh_pos
      hε_indep hε_lp hε_mean hε_var
  let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
  have hpt_mse : ∀ k : Fin (q + 1),
      ∫ p : (Fin ℓ → α) × (Fin ℓ → ℝ),
        (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw p.1
          (fun s ↦ m (p.1 s) + p.2 s) (z k) - m (z k)) ^ 2
        ∂((Measure.pi fun _ : Fin ℓ ↦ P_X).prod μ_ε) ≤
        C_nw * (ℓ : ℝ) ^ (-2 / (d + 2)) := fun k ↦ by
    have hminimax := ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le_minimax P_X μ_ε
      hc₁ hc₁₂ hK_meas hK hm_meas hL zero_lt_one (fun u ↦ by simpa using hm_lip u (z k))
      hc₀ hd hc hbw_eq (hball k) hε_indep hε_lp hε_mean hε_var
    rw [Fintype.card_fin] at hminimax
    have hexp1 : 2 * (1 : ℝ) + d = d + 2 := by ring
    have hexp2 : -2 * (1 : ℝ) / (d + 2) = -2 / (d + 2) := by ring
    have hc2 : c ^ (2 * (1 : ℝ)) = c ^ 2 := by norm_num
    rw [hexp1, hexp2, hc2] at hminimax
    have hv_nn : 0 ≤ v := (variance_nonneg id μ_noise).trans hnoise_var
    have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₁₂
    have h1 : |m (z k)| ≤ M_inf := hm_bdd (z k)
    have hm_sq : m (z k) ^ 2 ≤ M_inf ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
    have hcoeff :
        L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + m (z k) ^ 2) / (c₀ * c ^ d) ≤ C_nw := by
      dsimp only [C_nw]; gcongr
    exact hminimax.trans (mul_le_mul_of_nonneg_right hcoeff
      (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _))
  let nwTerm : Fin (q + 1) → (Fin ℓ → α × ℝ) → ℝ := fun k blk ↦
    (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
      (fun s ↦ (blk s).1) (fun s ↦ m (blk s).1 + (blk s).2) (z k) - m (z k)) ^ 2
  have hterm_int : ∀ k : Fin (q + 1), Integrable (nwTerm k) P_blk := fun k ↦
    (hmp_eProd.integrable_comp_emb eProd.measurableEmbedding).mpr (hpt_int k)
  have hsum_int_and_eq : ∀ s : Finset (Fin (q + 1)),
      Integrable (fun blk ↦ ∑ k ∈ s, nwTerm k blk) P_blk ∧
        ∫ blk, (∑ k ∈ s, nwTerm k blk) ∂P_blk = ∑ k ∈ s, ∫ blk, nwTerm k blk ∂P_blk := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a t ha ih =>
      have hstep : (fun blk ↦ ∑ k ∈ insert a t, nwTerm k blk) =
          fun blk ↦ nwTerm a blk + ∑ k ∈ t, nwTerm k blk := funext fun blk ↦ Finset.sum_insert ha
      exact ⟨hstep ▸ (hterm_int a).add ih.1,
        by rw [hstep, integral_add (hterm_int a) ih.1, ih.2, Finset.sum_insert ha]⟩
  have hfun_eq :
      (fun blk : Fin ℓ → α × ℝ ↦
        dist (blockNadarayaWatsonL2 z K_ker h_bw m blk) (ProbabilityTheory.toEmpiricalL2 z m) ^ 2) =
      fun blk ↦ ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (q + 1), nwTerm k blk :=
    funext (dist_blockNadarayaWatsonL2_sq z K_ker h_bw m)
  refine ⟨hfun_eq ▸ (hsum_int_and_eq Finset.univ).1.const_mul _, ?_⟩
  rw [hfun_eq, integral_const_mul, (hsum_int_and_eq Finset.univ).2]
  have hsum_le :
      (∑ k : Fin (q + 1), ∫ blk, nwTerm k blk ∂P_blk) ≤
        ((q + 1 : ℕ) : ℝ) * (C_nw * (ℓ : ℝ) ^ (-2 / (d + 2))) := by
    calc
      ∑ k : Fin (q + 1), _ ≤ ∑ _k : Fin (q + 1), C_nw * (ℓ : ℝ) ^ (-2 / (d + 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        change ∫ x, (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw (eProd x).1
          (fun s ↦ m ((eProd x).1 s) + (eProd x).2 s) (z k) - m (z k)) ^ 2 ∂P_blk ≤ _
        rw [hmp_eProd.integral_comp' (fun p : (Fin ℓ → α) × (Fin ℓ → ℝ) ↦
          (ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw p.1
            (fun s ↦ m (p.1 s) + p.2 s) (z k) - m (z k)) ^ 2)]
        exact hpt_mse k
      _ = ((q + 1 : ℕ) : ℝ) * (C_nw * (ℓ : ℝ) ^ (-2 / (d + 2))) := by simp
  have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  calc
    ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (q + 1), _
        ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (((q + 1 : ℕ) : ℝ) * (C_nw * (ℓ : ℝ) ^ (-2 / (d + 2)))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hq_pos.le)
    _ = C_nw * (ℓ : ℝ) ^ (-2 / (d + 2)) := inv_mul_cancel_left₀ hq_pos.ne' _

private lemma measurable_blockNadarayaWatsonL2 {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {q ℓ : ℕ} (z : Fin (q + 1) → α)
    {K_ker : ℝ → ℝ} (hK_meas : Measurable K_ker) (h_bw : ℝ) {m : α → ℝ}
    (hm_meas : Measurable m) :
    @Measurable _ _ _ (borel (ProbabilityTheory.EmpiricalL2 z))
      (blockNadarayaWatsonL2 (α := α) (ℓ := ℓ) z K_ker h_bw m) := by
  have h_eq_meas : Measurable (MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin ℓ)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin ℓ)).measurable
  have hg_meas : Measurable (fun blk : Fin ℓ → α × ℝ ↦ fun k : Fin (q + 1) ↦
      ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
        (fun s ↦ (blk s).1) (fun s ↦ m (blk s).1 + (blk s).2) (z k)) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have heq_nw :
        (fun blk : Fin ℓ → α × ℝ ↦
          ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
            (fun s ↦ (blk s).1) (fun s ↦ m (blk s).1 + (blk s).2) (z k)) =
        (fun p : (Fin ℓ → α) × (Fin ℓ → ℝ) ↦
          ProbabilityTheory.nadarayaWatsonEstimator K_ker h_bw
            p.1 (fun s ↦ m (p.1 s) + p.2 s) (z k)) ∘
          (MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin ℓ)) := rfl
    rw [heq_nw]
    exact
      (ProbabilityTheory.measurable_nadarayaWatsonEstimator_prod hK_meas h_bw hm_meas (z k)).comp
        h_eq_meas
  convert measurable_toEmpiricalL2_of_eval_measurable z hg_meas using 1
  ext blk
  dsimp only [blockNadarayaWatsonL2]
  congr 1
  ext a
  by_cases h : ∃ k : Fin (q + 1), z k = a
  · simp [h]
  · simp [h]

private lemma ceil_eight_log_inv_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))

private lemma groupNadarayaWatsonL2_setup {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_noise : Measure ℝ) [IsProbabilityMeasure μ_noise]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ} [NeZero ℓ]
    {Z : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → α × ℝ}
    (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (P_X.prod μ_noise) P)
    {K_ker : ℝ → ℝ} {r c₁ c₂ c₀ d c L M_inf v : ℝ} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K_ker)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K_ker u ∧
        K_ker u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hM : 0 ≤ M_inf)
    (hm_lip : ∀ u w, |m u - m w| ≤ L * dist w u)
    (hm_bdd : ∀ u, |m u| ≤ M_inf)
    (hc₀ : 0 < c₀) (hd : 0 < d) (hc : 0 < c)
    (hnoise_lp : MemLp id 2 μ_noise) (hnoise_mean : ∫ e, e ∂μ_noise = 0)
    (hnoise_var : Var[id; μ_noise] ≤ v)
    {q : ℕ} (z : Fin (q + 1) → α)
    (hball : ∀ k : Fin (q + 1),
      let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
      let n : ℕ := K_grp * ℓ
      let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
      c₀ * h_bw ^ d ≤ P_X.real (Metric.closedBall (z k) (r * h_bw))) :
    let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let hK_pos : 0 < K_grp := ceil_eight_log_inv_pos hδ
    let n : ℕ := K_grp * ℓ
    let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
    let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
    @Measurable _ _ _ (borel (ProbabilityTheory.EmpiricalL2 z))
        (blockNadarayaWatsonL2 (α := α) (ℓ := ℓ) z K_ker h_bw m) ∧
      Integrable (fun ω ↦
        dist (blockNadarayaWatsonL2 z K_ker h_bw m (sampleBlock (fun i ↦ Z i ω) ⟨0, hK_pos⟩))
          (ProbabilityTheory.toEmpiricalL2 z m) ^ 2) P ∧
      6 * Real.sqrt (∫ ω',
        dist (blockNadarayaWatsonL2 z K_ker h_bw m (sampleBlock (fun i ↦ Z i ω') ⟨0, hK_pos⟩))
          (ProbabilityTheory.toEmpiricalL2 z m) ^ 2 ∂P) ≤
        6 * Real.sqrt C_nw * ((n : ℝ) / (K_grp : ℝ)) ^ (-1 / (d + 2)) := by
  dsimp only
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) := ceil_eight_log_inv_pos hδ
  let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K_grp := ⟨hK_pos.ne'⟩
  let n : ℕ := K_grp * ℓ
  let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
  let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
  have hbw_ell : h_bw = c * (ℓ : ℝ) ^ (-1 / (d + 2)) := by
    have hK_ne : (K_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    have hdiv : ((K_grp : ℝ) / (n : ℝ)) = (ℓ : ℝ) ^ (-1 : ℝ) := by
      rw [show (n : ℝ) = (K_grp : ℝ) * (ℓ : ℝ) by simp [n], div_mul_cancel_left₀ hK_ne,
        Real.rpow_neg_one]
    dsimp only [h_bw]
    rw [hdiv, ← Real.rpow_mul (Nat.cast_nonneg ℓ)]
    congr 2; ring
  have hblockEst_meas :
      @Measurable _ _ _ (borel (ProbabilityTheory.EmpiricalL2 z))
        (blockNadarayaWatsonL2 (α := α) (ℓ := ℓ) z K_ker h_bw m) :=
    measurable_blockNadarayaWatsonL2 z hK_meas h_bw hm_meas
  let j₀ : Fin K_grp := ⟨0, hK_pos⟩
  let P_blk : Measure (Fin ℓ → α × ℝ) := Measure.pi fun _ : Fin ℓ ↦ P_X.prod μ_noise
  have hlaw_j₀ : HasLaw (fun ω ↦ sampleBlock (fun i ↦ Z i ω) j₀) P_blk P := by
    have hm_j₀ : AEMeasurable (fun ω ↦ sampleBlock (fun i ↦ Z i ω) j₀) P :=
      aemeasurable_pi_iff.mpr fun s ↦ (hZ_law (finProdFinEquiv (j₀, s))).aemeasurable
    refine ⟨hm_j₀, ?_⟩
    have hind_j₀ : iIndepFun (fun (s : Fin ℓ) ω ↦ Z (finProdFinEquiv (j₀, s)) ω) P :=
      hZ_indep.precomp (fun s₁ s₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
    change P.map (fun ω (s : Fin ℓ) ↦ Z (finProdFinEquiv (j₀, s)) ω) = P_blk
    rw [hind_j₀.map_fun_eq_pi_map fun s ↦ (hZ_law (finProdFinEquiv (j₀, s))).aemeasurable]
    congr 1; ext s : 1
    exact (hZ_law (finProdFinEquiv (j₀, s))).map_eq
  obtain ⟨hblk_int, hblk_mse⟩ := integrable_and_mse_blockNadarayaWatsonL2 P_X μ_noise hc₁ hc₁₂
    hK_meas hK hm_meas hL hM hm_lip hm_bdd hc₀ hd hc hbw_ell hnoise_lp hnoise_mean hnoise_var
    z hball
  have hInt₀ : Integrable (fun ω ↦
      dist (blockNadarayaWatsonL2 z K_ker h_bw m (sampleBlock (fun i ↦ Z i ω) j₀))
        (ProbabilityTheory.toEmpiricalL2 z m) ^ 2) P :=
    hlaw_j₀.integrable_comp hblk_int
  have hC_nn : 0 ≤ C_nw := by
    have hv_nn : 0 ≤ v := (variance_nonneg id μ_noise).trans hnoise_var
    have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₁₂
    dsimp only [C_nw]; positivity
  have hrad_le :
      6 * Real.sqrt (∫ ω',
        dist (blockNadarayaWatsonL2 z K_ker h_bw m (sampleBlock (fun i ↦ Z i ω') j₀))
          (ProbabilityTheory.toEmpiricalL2 z m) ^ 2 ∂P) ≤
        6 * Real.sqrt C_nw * ((n : ℝ) / (K_grp : ℝ)) ^ (-1 / (d + 2)) := by
    have hK_ne : (K_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    have hNK : (n : ℝ) / (K_grp : ℝ) = (ℓ : ℝ) := by
      rw [show (n : ℝ) = (K_grp : ℝ) * (ℓ : ℝ) by simp [n], mul_div_cancel_left₀ _ hK_ne]
    rw [hNK]
    have hsplit :
        6 * Real.sqrt (C_nw * (ℓ : ℝ) ^ (-2 / (d + 2))) =
          6 * Real.sqrt C_nw * (ℓ : ℝ) ^ (-1 / (d + 2)) := by
      rw [Real.sqrt_mul hC_nn, Real.sqrt_eq_rpow ((ℓ : ℝ) ^ (-2 / (d + 2))),
        ← Real.rpow_mul (Nat.cast_nonneg ℓ)]
      have hexp : (-2 / (d + 2)) * (1 / 2 : ℝ) = -1 / (d + 2) := by ring
      rw [hexp]; ring
    have hint_eq := hlaw_j₀.integral_comp hblk_int.aestronglyMeasurable
    simp only [Function.comp_apply] at hint_eq
    rw [← hsplit, hint_eq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hblk_mse) (by norm_num)
  exact ⟨hblockEst_meas, hInt₀, hrad_le⟩

/-- **End-to-end callback-free Nadaraya--Watson minimax concentration on `EmpiricalL2 z`**:
instantiates `ProbabilityTheory.nadarayaWatsonEstimator` on i.i.d. `(X_i, Y_i)` blocks of size `ℓ`
(`Y_i = m(X_i) + ε_i`) at bandwidth $h = c (K / n)^{1 / (d + 2)}$, combining
`ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le_minimax` with
`gros_practical_concentration_theoretical` on `ProbabilityTheory.EmpiricalL2 z` without any
external MSE callback. -/
theorem ranw_nadarayaWatson_minimax_concentration {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_noise : Measure ℝ) [IsProbabilityMeasure μ_noise]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ} [NeZero ℓ]
    {Z : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → α × ℝ}
    (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (P_X.prod μ_noise) P)
    {K_ker : ℝ → ℝ} {r c₁ c₂ c₀ d c L M_inf v : ℝ} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K_ker)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K_ker u ∧
        K_ker u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hM : 0 ≤ M_inf)
    (hm_lip : ∀ u w, |m u - m w| ≤ L * dist w u)
    (hm_bdd : ∀ u, |m u| ≤ M_inf)
    (hc₀ : 0 < c₀) (hd : 0 < d) (hc : 0 < c)
    (hnoise_lp : MemLp id 2 μ_noise) (hnoise_mean : ∫ e, e ∂μ_noise = 0)
    (hnoise_var : Var[id; μ_noise] ≤ v)
    {q : ℕ} (z : Fin (q + 1) → α)
    (hball : ∀ k : Fin (q + 1),
      let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
      let n : ℕ := K_grp * ℓ
      let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
      c₀ * h_bw ^ d ≤ P_X.real (Metric.closedBall (z k) (r * h_bw))) :
    let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let hK_pos : 0 < K_grp :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    let _ : NeZero K_grp := ⟨hK_pos.ne'⟩
    let n : ℕ := K_grp * ℓ
    let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
    let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
    P.real {ω |
      6 * Real.sqrt C_nw * ((n : ℝ) / (K_grp : ℝ)) ^ (-1 / (d + 2)) <
        dist (grosSampleEstimator (groupNadarayaWatsonL2 z K_ker h_bw m (fun i ↦ Z i ω)))
          (ProbabilityTheory.toEmpiricalL2 z m)} ≤ δ := by
  dsimp only
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) := ceil_eight_log_inv_pos hδ
  let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K_grp := ⟨hK_pos.ne'⟩
  let h_bw : ℝ := c * ((K_grp : ℝ) / ((K_grp * ℓ : ℕ) : ℝ)) ^ (1 / (d + 2))
  let mL2 : MeasurableSpace (ProbabilityTheory.EmpiricalL2 z) :=
    borel (ProbabilityTheory.EmpiricalL2 z)
  have _ : @OpensMeasurableSpace (ProbabilityTheory.EmpiricalL2 z) _ mL2 := ⟨le_rfl⟩
  obtain ⟨hblockEst_meas, hInt₀, hrad_le⟩ := groupNadarayaWatsonL2_setup P P_X μ_noise hδ
    hZ_indep hZ_law hc₁ hc₁₂ hK_meas hK hm_meas hL hM hm_lip hm_bdd hc₀ hd hc
    hnoise_lp hnoise_mean hnoise_var z hball
  have hconc := gros_practical_concentration_theoretical hδ hZ_indep
    (fun i i' ↦ (hZ_law i).identDistrib (hZ_law i')) (fun i ↦ (hZ_law i).aemeasurable)
    hblockEst_meas hInt₀ (fun ω ↦ isGrosSampleMinimizer_grosSampleIndex _)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hconc
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [grosSampleEstimator_apply] at hω
  exact hrad_le.trans_lt hω

/-- **End-to-end callback-free piecewise `RANW` minimax concentration on `EmpiricalL2 z`**:
instantiates the canonical piecewise-group minimizer `ranwPiecewiseEstimator` over
`piecewiseGroupModel` (`\tilde{\mathcal{M}}`, line 417) on the Nadaraya--Watson block estimators
`groupNadarayaWatsonL2`, combining `ranw_piecewise_concentration` with
`ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le_minimax`. -/
theorem ranw_piecewise_nadarayaWatson_minimax_concentration {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_noise : Measure ℝ) [IsProbabilityMeasure μ_noise]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ} [NeZero ℓ]
    {Z : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → α × ℝ}
    (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (P_X.prod μ_noise) P)
    {K_ker : ℝ → ℝ} {r c₁ c₂ c₀ d c L M_inf v : ℝ} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K_ker)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K_ker u ∧
        K_ker u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hM : 0 ≤ M_inf)
    (hm_lip : ∀ u w, |m u - m w| ≤ L * dist w u)
    (hm_bdd : ∀ u, |m u| ≤ M_inf)
    (hc₀ : 0 < c₀) (hd : 0 < d) (hc : 0 < c)
    (hnoise_lp : MemLp id 2 μ_noise) (hnoise_mean : ∫ e, e ∂μ_noise = 0)
    (hnoise_var : Var[id; μ_noise] ≤ v)
    {q : ℕ} (z : Fin (q + 1) → α)
    (hball : ∀ k : Fin (q + 1),
      let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
      let n : ℕ := K_grp * ℓ
      let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
      c₀ * h_bw ^ d ≤ P_X.real (Metric.closedBall (z k) (r * h_bw))) :
    let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let hK_pos : 0 < K_grp :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    let _ : NeZero K_grp := ⟨hK_pos.ne'⟩
    let n : ℕ := K_grp * ℓ
    let h_bw : ℝ := c * ((K_grp : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
    let C_nw : ℝ := L ^ 2 * c ^ 2 + (2 * c₂ * v / c₁ + v + M_inf ^ 2) / (c₀ * c ^ d)
    P.real {ω |
      6 * Real.sqrt C_nw * ((n : ℝ) / (K_grp : ℝ)) ^ (-1 / (d + 2)) <
        dist (ranwPiecewiseEstimator (groupNadarayaWatsonL2 z K_ker h_bw m (fun i ↦ Z i ω)))
          (ProbabilityTheory.toEmpiricalL2 z m)} ≤ δ := by
  dsimp only
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) := ceil_eight_log_inv_pos hδ
  let K_grp : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K_grp := ⟨hK_pos.ne'⟩
  let h_bw : ℝ := c * ((K_grp : ℝ) / ((K_grp * ℓ : ℕ) : ℝ)) ^ (1 / (d + 2))
  let mL2 : MeasurableSpace (ProbabilityTheory.EmpiricalL2 z) :=
    borel (ProbabilityTheory.EmpiricalL2 z)
  have _ : @OpensMeasurableSpace (ProbabilityTheory.EmpiricalL2 z) _ mL2 := ⟨le_rfl⟩
  obtain ⟨hblockEst_meas, hInt₀, hrad_le⟩ := groupNadarayaWatsonL2_setup P P_X μ_noise hδ
    hZ_indep hZ_law hc₁ hc₁₂ hK_meas hK hm_meas hL hM hm_lip hm_bdd hc₀ hd hc
    hnoise_lp hnoise_mean hnoise_var z hball
  let j₀ : Fin K_grp := ⟨0, hK_pos⟩
  let m_grp : Fin K_grp → Ω → ProbabilityTheory.EmpiricalL2 z :=
    fun j ω ↦ groupNadarayaWatsonL2 z K_ker h_bw m (fun i ↦ Z i ω) j
  let target : ProbabilityTheory.EmpiricalL2 z := ProbabilityTheory.toEmpiricalL2 z m
  have hIndep_grp : iIndepFun m_grp P :=
    iIndepFun_blockEstimator hZ_indep (fun i ↦ (hZ_law i).aemeasurable) hblockEst_meas
  have hIdent_grp : ∀ j : Fin K_grp, IdentDistrib (m_grp j) (m_grp j₀) P P := fun j ↦
    identDistrib_blockEstimator hZ_indep (fun i i' ↦ (hZ_law i).identDistrib (hZ_law i'))
      (fun i ↦ (hZ_law i).aemeasurable) hblockEst_meas j j₀
  have hMeas_grp : ∀ j, AEMeasurable (m_grp j) P := fun j ↦ (hIdent_grp j).aemeasurable_fst
  have hphi_meas : Measurable (fun x : ProbabilityTheory.EmpiricalL2 z ↦ dist x target ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hIdent_sq : ∀ j,
      IdentDistrib (fun ω ↦ dist (m_grp j ω) target ^ 2)
        (fun ω ↦ dist (m_grp j₀ ω) target ^ 2) P P :=
    fun j ↦ (hIdent_grp j).comp hphi_meas
  have hInt_grp : ∀ j, Integrable (fun ω ↦ dist (m_grp j ω) target ^ 2) P :=
    fun j ↦ (hIdent_sq j).symm.integrable_snd hInt₀
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (m_grp j ω') target ^ 2 ∂P) =
        ∫ ω', dist (m_grp j₀ ω') target ^ 2 ∂P := by
    refine le_antisymm ?_
      (Finset.le_sup' (fun j ↦ ∫ ω', dist (m_grp j ω') target ^ 2 ∂P) (Finset.mem_univ j₀))
    rw [Finset.sup'_le_iff]
    exact fun j _ ↦ (hIdent_sq j).integral_eq.le
  have hconc := ranw_piecewise_concentration P z
    (m_grp := m_grp) (target := target)
    (m_hat := fun ω ↦ ranwPiecewiseEstimator (fun j ↦ m_grp j ω))
    (fun ω ↦ isGrosRestrictedMinimizer_ranwPiecewiseEstimator (fun j ↦ m_grp j ω))
    hIndep_grp hMeas_grp hInt_grp hδ.1 (Nat.le_ceil _)
  rw [hsup_eq] at hconc
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hconc
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hrad_le.trans_lt hω

/-- **Counterexample to the omitted Lipschitz prefactor in line 436 (Erratum 6)**:
when `σ = 0` and `M_inf = 0` (`m ≡ 0`) with Lipschitz constant `lam = 1 > 0` and `c' = 1`, the
true Györfi bandwidth MSE bound is `(n / K) ^ (-2 / (d + 2)) > 0`, whereas the printed expression
`c'' * (σ^2 + M_inf^2)^(2 / (d + 2)) * (n / K)^(-2 / (d + 2))` evaluates to `0` for every `c''`. -/
theorem not_gyorfi_line436_formula_when_zero_target (c'' d : ℝ) (hd : 0 < d)
    {n K : ℕ} (hn : 0 < n) (hK : 0 < K) :
    let h : ℝ := 1 * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2))
    let N : ℝ := (n : ℝ) / (K : ℝ)
    0 < 1 * (((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / (N * h ^ d)) + (1 : ℝ) ^ 2 * h ^ 2 ∧
      c'' * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ (2 / (d + 2)) * N ^ (-2 / (d + 2)) = 0 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hd2_ne : d + 2 ≠ 0 := by linarith
  have hpos_exp : 2 / (d + 2) ≠ 0 := div_ne_zero (by norm_num) hd2_ne
  refine ⟨?_, ?_⟩
  · have hh_pos : 0 < 1 * ((K : ℝ) / (n : ℝ)) ^ (1 / (d + 2)) :=
      mul_pos one_pos (Real.rpow_pos_of_pos (div_pos hK_pos hn_pos) _)
    positivity
  · simp [Real.zero_rpow hpos_exp]

end RobustRegression

end Papers.arxiv_2402_15442
