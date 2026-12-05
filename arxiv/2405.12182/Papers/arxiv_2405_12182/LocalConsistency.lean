module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Gattiglio, Lyudmila Grigoryeva,
   Massimiliano Tamborrino, "Nearest Neighbors GParareal: Improving Scalability of Gaussian
   Processes for Parallel-in-Time Solvers", arXiv:2405.12182, https://arxiv.org/abs/2405.12182,
   DOI: https://doi.org/10.1137/24m1663648. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_12182.PredictorCorrector

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Observation Density, Deduplicated Neighbor Selection, and Local GP Consistency

This module formalizes the scattered-data fill-distance geometry, index-level and deduplicated
(distinct-state) $m$-nearest-neighbor selection and previous-iterate inclusion criteria,
reproducing kernel Hilbert space (RKHS) identification, and local Gaussian process consistency
bounds from Section 4.6 of Gattiglio, Grigoryeva, and Tamborrino (`arXiv:2405.12182`). Both the
noiseless interpolation regime ($\sigma_{\mathrm{reg}}^2 = 0$) and the Tikhonov-regularized nugget
regime ($\sigma_{\mathrm{reg}}^2 \ge 0$) are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_12182.globalFillDistance`,
  `Papers.arxiv_2405_12182.localObsDensity`,
  `Papers.arxiv_2405_12182.isBounded_unitHypercube`,
  `Papers.arxiv_2405_12182.isClosed_unitHypercube`,
  `Papers.arxiv_2405_12182.isCompact_unitHypercube`,
  `Papers.arxiv_2405_12182.convex_unitHypercube`,
  `Papers.arxiv_2405_12182.localObsDensity_le_globalFillDistance`,
  `Papers.arxiv_2405_12182.localObsDensity_le_add_norm_sub`,
  `Papers.arxiv_2405_12182.infDist_range_eq_inf'_norm_sub`: scattered-data global fill distance
  $h_{\mathcal{D}}$, local observation density $d_\delta(\boldsymbol{U}')$, compactness and
  convexity of `unitHypercube d`, triangle upper bounds, and finite-dataset minimum attainment.
* `Papers.arxiv_2405_12182.mem_range_of_isNearestNeighborEmbedding`,
  `Papers.arxiv_2405_12182.prevIter_mem_range_nearestNeighborEmbedding`,
  `Papers.arxiv_2405_12182.IsDistinctNearestNeighborEmbedding`,
  `Papers.arxiv_2405_12182.distinctNearestNeighborEmbedding`,
  `Papers.arxiv_2405_12182.dedupNngpSelector`,
  `Papers.arxiv_2405_12182.isDistinctNearestNeighborEmbedding_dedupNngpSelector`,
  `Papers.arxiv_2405_12182.prevIter_mem_range_dedupNngpSelector`: index-level and deduplicated
  distinct-state $m$-nearest-neighbor selection over $\mathcal{U}_k \subseteq \mathbb{R}^d$,
  automatic pairwise distinctness `Function.Injective (x ∘ σ)`, and sufficient conditions ensuring
  an $m$-nearest-neighbor subset contains the previous iteration's state $U_i^k$.
* `Papers.arxiv_2405_12182.gpKernelOn`,
  `Papers.arxiv_2405_12182.posSemidef_gpKernelOn`,
  `Papers.arxiv_2405_12182.posDef_gpRegMatrix_of_injective`,
  `Papers.arxiv_2405_12182.gpPosteriorMean_eq_regNodalInterpolant`,
  `Papers.arxiv_2405_12182.vecRKHSNorm`,
  `Papers.arxiv_2405_12182.nngp_consistency_reg`,
  `Papers.arxiv_2405_12182.nngp_consistency_pos_reg`,
  `Papers.arxiv_2405_12182.nngp_consistency_zero_reg`,
  `Papers.arxiv_2405_12182.nngpVecPredict_eq_solverDiscrepancy_of_mem_range`,
  `Papers.arxiv_2405_12182.exists_nngp_consistency_zero_reg`: canonical Kolmogorov RKHS induced
  by `gpKernel` on $\mathcal{U} \subseteq \mathbb{R}^d$, equivalence of scalar GP posterior mean
  and `RKHS.regNodalInterpolant`, vector-valued RKHS norm, noiseless/regularized local consistency
  bounds for `nngpVecPredict`, and exact nodal interpolation at selected states when
  $\sigma_{\mathrm{reg}}^2 = 0$.

## Source correspondence

`nngpara.tex` (`arXiv:2405.12182`, Sections 3, 4.1--4.2, and 4.6):
* `\label{Dk}`, `\label{sec:nngp_algo}` (`nngpara.tex:101-105, 188-195,
  229-232`): `IsDistinctNearestNeighborEmbedding`, `distinctNearestNeighborEmbedding`,
  `dedupNngpSelector`, `isDistinctNearestNeighborEmbedding_dedupNngpSelector`.
* `\label{sec:error_analysis}` (`nngpara.tex:328-342`): `globalFillDistance`, `localObsDensity`,
  `localObsDensity_le_globalFillDistance`, `localObsDensity_le_add_norm_sub`,
  `infDist_range_eq_inf'_norm_sub`.
* Assumption 4 (`\label{ass:4}`, `nngpara.tex:375-380`):
  `mem_range_of_isNearestNeighborEmbedding`, `prevIter_mem_range_nearestNeighborEmbedding`,
  `mem_range_comp_of_isDistinctNearestNeighborEmbedding`, `prevIter_mem_range_dedupNngpSelector`.
* Definition 4.1 and Theorem 4.2 (`\label{th:gp_constistency}`, `nngpara.tex:381-394`):
  `gpKernelOn`, `posSemidef_gpKernelOn`, `gpPosteriorMean_eq_regNodalInterpolant`, `vecRKHSNorm`,
  `nngp_consistency_zero_reg`, `exists_nngp_consistency_zero_reg`, `nngp_consistency_reg`,
  `nngp_consistency_pos_reg`.

## Formalization Notes

When the Gaussian process nugget satisfies $\sigma_{\mathrm{reg}}^2 > 0$, `gpPosteriorMean`
computes Tikhonov-regularized kernel ridge regression rather than exact Gaussian RBF
interpolation, adding an irreducible $\sqrt{\sigma_{\mathrm{reg}}^2}
\|f\|_{H_{\mathcal{K}}(\mathcal{U})}$ bias term (`nngp_consistency_reg`). Both the noiseless
($\sigma_{\mathrm{reg}}^2 = 0$) statement (`nngp_consistency_zero_reg`,
`exists_nngp_consistency_zero_reg`) and the sharp regularized ($\sigma_{\mathrm{reg}}^2 \ge 0$)
repair (`nngp_consistency_reg`) are proved below; see `README.md#formalization-notes` and
`Papers.arxiv_2405_12182.Errata` for genuine-carrier counterexamples at
$\sigma_{\mathrm{reg}}^2 > 0$.
-/

public section

namespace Papers.arxiv_2405_12182

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Global Fill Distance, Local Observation Density, and Hypercube Geometry -/

/-- Global fill distance $h_{\mathcal{D}} = \sup_{u \in \mathcal{U}} \mathrm{dist}(u, D)$ of an
input dataset $D \subseteq \mathbb{R}^d$ inside a state domain
$\mathcal{U} \subseteq \mathbb{R}^d$. -/
noncomputable def globalFillDistance {d : ℕ} (D 𝒰 : Set (StateSpace d)) : ℝ :=
  Metric.fillDistance D 𝒰

theorem globalFillDistance_def {d : ℕ} (D 𝒰 : Set (StateSpace d)) :
    globalFillDistance D 𝒰 = Metric.fillDistance D 𝒰 := by rfl

@[simp, grind =]
theorem globalFillDistance_empty_left {d : ℕ} (𝒰 : Set (StateSpace d)) :
    globalFillDistance ∅ 𝒰 = 0 := by
  simp [globalFillDistance]

@[simp, grind =]
theorem globalFillDistance_empty_right {d : ℕ} (D : Set (StateSpace d)) :
    globalFillDistance D ∅ = 0 := by
  simp [globalFillDistance]

/-- Nonnegativity of `globalFillDistance`. -/
theorem globalFillDistance_nonneg {d : ℕ} (D 𝒰 : Set (StateSpace d)) :
    0 ≤ globalFillDistance D 𝒰 :=
  Metric.fillDistance_nonneg D 𝒰

/-- Local observation density (localized fill distance)
$d_\delta(u') = \sup_{u \in \mathcal{U} \cap \overline{B}(u', \delta)} \mathrm{dist}(u, D)$ around
a test state $u' \in \mathbb{R}^d$ at radius $\delta$. -/
noncomputable def localObsDensity {d : ℕ} (D 𝒰 : Set (StateSpace d)) (δ : ℝ)
    (u' : StateSpace d) : ℝ :=
  Metric.localFillDistance D 𝒰 δ u'

theorem localObsDensity_def {d : ℕ} (D 𝒰 : Set (StateSpace d)) (δ : ℝ) (u' : StateSpace d) :
    localObsDensity D 𝒰 δ u' = Metric.localFillDistance D 𝒰 δ u' := by rfl

@[simp, grind =]
theorem localObsDensity_empty_left {d : ℕ} (𝒰 : Set (StateSpace d)) (δ : ℝ)
    (u' : StateSpace d) :
    localObsDensity ∅ 𝒰 δ u' = 0 := by
  simp [localObsDensity]

@[simp, grind =]
theorem localObsDensity_empty_right {d : ℕ} (D : Set (StateSpace d)) (δ : ℝ)
    (u' : StateSpace d) :
    localObsDensity D ∅ δ u' = 0 := by
  simp [localObsDensity]

@[simp, grind =]
theorem localObsDensity_of_neg {d : ℕ} (D 𝒰 : Set (StateSpace d)) {δ : ℝ} (hδ : δ < 0)
    (u' : StateSpace d) :
    localObsDensity D 𝒰 δ u' = 0 :=
  Metric.localFillDistance_of_neg D 𝒰 hδ u'

/-- Nonnegativity of `localObsDensity`. -/
theorem localObsDensity_nonneg {d : ℕ} (D 𝒰 : Set (StateSpace d)) (δ : ℝ) (u' : StateSpace d) :
    0 ≤ localObsDensity D 𝒰 δ u' :=
  Metric.localFillDistance_nonneg D 𝒰 δ u'

/-- The normalized state hypercube $[-1, 1]^d$ is bounded in `StateSpace d`. -/
theorem isBounded_unitHypercube (d : ℕ) : Bornology.IsBounded (unitHypercube d) := by
  refine (Metric.isBounded_closedBall (x := (0 : StateSpace d)) (r := Real.sqrt d)).subset ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcoord : ∀ s : Fin d, ‖u s‖ ^ 2 ≤ (1 : ℝ) := fun s ↦ by
    have habs : |u s| ≤ 1 := abs_le.mpr ((mem_unitHypercube_iff.mp hu) s)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u s)]
  calc
    ∑ s : Fin d, ‖u s‖ ^ 2 ≤ ∑ _s : Fin d, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hcoord s
    _ = (d : ℝ) := by simp

/-- The normalized state hypercube $[-1, 1]^d$ is closed in `StateSpace d`. -/
theorem isClosed_unitHypercube (d : ℕ) : IsClosed (unitHypercube d) := by
  have heq : unitHypercube d = ⋂ s : Fin d, (fun u : StateSpace d ↦ u s) ⁻¹' Set.Icc (-1) 1 := by
    ext u
    simp [mem_unitHypercube_iff]
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_Icc.preimage
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d ↦ ℝ) s).continuous

/-- The normalized state hypercube $[-1, 1]^d$ is compact in `StateSpace d`. -/
theorem isCompact_unitHypercube (d : ℕ) : IsCompact (unitHypercube d) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unitHypercube d, isBounded_unitHypercube d⟩

/-- The normalized state hypercube $[-1, 1]^d$ is convex in `StateSpace d`. -/
theorem convex_unitHypercube (d : ℕ) : Convex ℝ (unitHypercube d) := by
  intro u hu v hv a b ha hb hab
  rw [mem_unitHypercube_iff] at hu hv ⊢
  intro s
  have hus := hu s
  have hvs := hv s
  change -1 ≤ a * u s + b * v s ∧ a * u s + b * v s ≤ 1
  exact ⟨by nlinarith [hus.1, hvs.1], by nlinarith [hus.2, hvs.2]⟩

/-- On any bounded state domain $\mathcal{U}$, the local observation density never exceeds the
global fill distance. -/
theorem localObsDensity_le_globalFillDistance {d : ℕ} (D : Set (StateSpace d))
    {𝒰 : Set (StateSpace d)} (hb : Bornology.IsBounded 𝒰) (δ : ℝ) (u' : StateSpace d) :
    localObsDensity D 𝒰 δ u' ≤ globalFillDistance D 𝒰 :=
  Metric.localFillDistance_le_fillDistance D hb δ u'

/-- On the normalized state hypercube $[-1, 1]^d$, `localObsDensity` never exceeds
`globalFillDistance`. -/
theorem localObsDensity_unitHypercube_le_globalFillDistance {d : ℕ} (D : Set (StateSpace d))
    (δ : ℝ) (u' : StateSpace d) :
    localObsDensity D (unitHypercube d) δ u' ≤ globalFillDistance D (unitHypercube d) :=
  localObsDensity_le_globalFillDistance D (isBounded_unitHypercube d) δ u'

/-- Triangle upper bound $d_\delta(u') \le \delta + \|u' - x_0\|$ for any $x_0 \in D$ and
$\delta \ge 0$. -/
theorem localObsDensity_le_add_norm_sub {d : ℕ} {D : Set (StateSpace d)} (𝒰 : Set (StateSpace d))
    {δ : ℝ} (u' : StateSpace d) {x₀ : StateSpace d} (hx₀ : x₀ ∈ D) (hδ : 0 ≤ δ) :
    localObsDensity D 𝒰 δ u' ≤ δ + ‖u' - x₀‖ := by
  simpa only [localObsDensity_def, dist_eq_norm] using
    Metric.localFillDistance_le_add_dist 𝒰 u' hx₀ hδ

/-- For any finite nonempty indexed family $z : J \to \mathbb{R}^d$, the point-to-set infimum
distance $\mathrm{infDist}(u, \mathrm{range}(z))$ equals the finite minimum
$\min_{l \in J} \|u - z_l\|$. -/
theorem infDist_range_eq_inf'_norm_sub {d : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (z : J → StateSpace d) (u : StateSpace d) :
    Metric.infDist u (Set.range z) =
      Finset.univ.inf' Finset.univ_nonempty fun l ↦ ‖u - z l‖ := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun l _ ↦ ?_
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self l)
  · refine (Metric.le_infDist (Set.range_nonempty z)).mpr ?_
    rintro _ ⟨l, rfl⟩
    rw [dist_eq_norm]
    exact Finset.inf'_le (fun l ↦ ‖u - z l‖) (Finset.mem_univ l)

/-! ### 2. Index-Level and Deduplicated $m$-Nearest-Neighbor Selection -/

/-- Any $m$-nearest-neighbor embedding $\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$ includes
an index $p_0 \in \iota$ whenever at most $m$ indices in $\iota$ lie within distance
$\mathrm{dist}(x(p_0), u')$ of the query point $u'$. -/
theorem mem_range_of_isNearestNeighborEmbedding {ι α : Type*} [Fintype ι] [PseudoMetricSpace α]
    {m : ℕ} {x : ι → α} {u' : α} {σ : Fin m ↪ ι}
    (hσ : ProbabilityTheory.IsNearestNeighborEmbedding x u' σ) {p₀ : ι}
    (hcard : (Finset.univ.filter fun p : ι ↦ dist (x p) u' ≤ dist (x p₀) u').card ≤ m) :
    p₀ ∈ Set.range σ := by
  classical
  by_contra hp₀
  let S : Finset ι := Finset.univ.filter fun p : ι ↦ dist (x p) u' ≤ dist (x p₀) u'
  have hmap_sub : Finset.univ.map σ ⊆ S := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨l, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.dist_le_of_notMem_range l hp₀⟩
  have hp₀_notMem : p₀ ∉ Finset.univ.map σ := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨l, -, hl⟩
    exact hp₀ ⟨l, hl⟩
  have hins_sub : insert p₀ (Finset.univ.map σ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hmap_sub⟩
  have hle := Finset.card_le_card hins_sub
  rw [Finset.card_insert_of_notMem hp₀_notMem, Finset.card_map, Finset.card_fin] at hle
  dsimp only [S] at hle
  omega

/-- Canonical `nearestNeighborEmbedding` specialization: the previous-iteration state $U_i^k$
belongs to the selected $m$-nearest-neighbor input subset whenever at most $m$ dataset points in
$\mathcal{D}_{k+1}$ lie at distance $\le \|U_i^k - u'\|$ from the query state $u'$. -/
theorem prevIter_mem_range_nearestNeighborEmbedding {d m N k : ℕ}
    (uIter : ℕ → ℕ → StateSpace d) (i : Fin N) (u' : StateSpace d)
    (hm : m ≤ Fintype.card (DatasetIdx N (k + 1)))
    (hcard :
      (Finset.univ.filter fun p : DatasetIdx N (k + 1) ↦
        dist (datasetInput uIter p) u' ≤ dist (uIter k i.1) u').card ≤ m) :
    uIter k i.1 ∈
      Set.range
        (datasetInput uIter (N := N) (k := k + 1) ∘
          ProbabilityTheory.nearestNeighborEmbedding hm
            (datasetInput uIter (N := N) (k := k + 1)) u') := by
  have hp₀ : (Fin.last k, i) ∈
      Set.range (ProbabilityTheory.nearestNeighborEmbedding hm
        (datasetInput uIter (N := N) (k := k + 1)) u') := by
    refine mem_range_of_isNearestNeighborEmbedding
      (ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding hm
        (datasetInput uIter (N := N) (k := k + 1)) u') ?_
    simpa [datasetInput_mk] using hcard
  rcases hp₀ with ⟨l, hl⟩
  exact ⟨l, by simp [Function.comp_apply, hl]⟩

/-- Deduplicated (distinct-state) $m$-nearest-neighbor predicate: an embedding
$\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$ selects $m$ pairwise distinct states $x \circ
\sigma$ ordered by nondecreasing distance to $u'$ such that no unselected state in
$\mathrm{range}(x)$ lies strictly closer to $u'$. -/
def IsDistinctNearestNeighborEmbedding {ι α : Type*} [PseudoMetricSpace α] {m : ℕ}
    (x : ι → α) (u' : α) (σ : Fin m ↪ ι) : Prop :=
  Function.Injective (x ∘ σ) ∧
    Monotone (fun l : Fin m ↦ dist (x (σ l)) u') ∧
    ∀ (l : Fin m) (p : ι), x p ∉ Set.range (x ∘ σ) → dist (x (σ l)) u' ≤ dist (x p) u'

theorem isDistinctNearestNeighborEmbedding_def {ι α : Type*} [PseudoMetricSpace α] {m : ℕ}
    (x : ι → α) (u' : α) (σ : Fin m ↪ ι) :
    IsDistinctNearestNeighborEmbedding x u' σ =
      (Function.Injective (x ∘ σ) ∧
        Monotone (fun l : Fin m ↦ dist (x (σ l)) u') ∧
        ∀ (l : Fin m) (p : ι), x p ∉ Set.range (x ∘ σ) → dist (x (σ l)) u' ≤ dist (x p) u') := by
  rfl

@[simp, grind =]
theorem isDistinctNearestNeighborEmbedding_iff {ι α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {x : ι → α} {u' : α} {σ : Fin m ↪ ι} :
    IsDistinctNearestNeighborEmbedding x u' σ ↔
      Function.Injective (x ∘ σ) ∧
        Monotone (fun l : Fin m ↦ dist (x (σ l)) u') ∧
        ∀ (l : Fin m) (p : ι), x p ∉ Set.range (x ∘ σ) → dist (x (σ l)) u' ≤ dist (x p) u' := by
  rfl

/-- Pairwise distinctness of the selected states $x \circ \sigma$ for any
`IsDistinctNearestNeighborEmbedding`. -/
theorem IsDistinctNearestNeighborEmbedding.injective {ι α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {x : ι → α} {u' : α} {σ : Fin m ↪ ι} (h : IsDistinctNearestNeighborEmbedding x u' σ) :
    Function.Injective (x ∘ σ) := by
  exact h.1

/-- Distance monotonicity of `IsDistinctNearestNeighborEmbedding`. -/
theorem IsDistinctNearestNeighborEmbedding.monotone_dist {ι α : Type*} [PseudoMetricSpace α]
    {m : ℕ} {x : ι → α} {u' : α} {σ : Fin m ↪ ι} (h : IsDistinctNearestNeighborEmbedding x u' σ) :
    Monotone (fun l : Fin m ↦ dist (x (σ l)) u') := by
  exact h.2.1

/-- Nearest-distinct-state optimality of `IsDistinctNearestNeighborEmbedding`. -/
theorem IsDistinctNearestNeighborEmbedding.dist_le_of_notMem_range {ι α : Type*}
    [PseudoMetricSpace α] {m : ℕ} {x : ι → α} {u' : α} {σ : Fin m ↪ ι}
    (h : IsDistinctNearestNeighborEmbedding x u' σ) (l : Fin m) {p : ι}
    (hp : x p ∉ Set.range (x ∘ σ)) :
    dist (x (σ l)) u' ≤ dist (x p) u' := by
  exact h.2.2 l p hp

/-- Canonical deduplicated $m$-nearest-neighbor embedding selecting $m$ closest distinct states
from $\mathrm{range}(x)$ whenever $m \le (\mathrm{range}(x)).\mathrm{ncard}$, lifted back to
representative indices in $\iota$. -/
noncomputable def distinctNearestNeighborEmbedding {ι α : Type*} [Finite ι] [PseudoMetricSpace α]
    {m : ℕ} {x : ι → α} (hm : m ≤ (Set.range x).ncard) (u' : α) : Fin m ↪ ι := by
  let hfin : (Set.range x).Finite := Set.finite_range x
  let _ : Fintype (Set.range x) := hfin.fintype
  have hcard : m ≤ Fintype.card (Set.range x) := by
    have heq : Fintype.card (Set.range x) = (Set.range x).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact heq ▸ hm
  let τ : Fin m ↪ Set.range x := ProbabilityTheory.nearestNeighborEmbedding hcard Subtype.val u'
  let sec : Set.range x → ι := fun z ↦ (Set.mem_range.mp z.2).choose
  have hsec : Function.Injective sec := fun z₁ z₂ h ↦ Subtype.ext <|
    (Set.mem_range.mp z₁.2).choose_spec.symm.trans
      ((congrArg x h).trans (Set.mem_range.mp z₂.2).choose_spec)
  exact τ.trans ⟨sec, hsec⟩

/-- `distinctNearestNeighborEmbedding` satisfies `IsDistinctNearestNeighborEmbedding`. -/
theorem isDistinctNearestNeighborEmbedding_distinctNearestNeighborEmbedding {ι α : Type*}
    [Finite ι] [PseudoMetricSpace α] {m : ℕ} {x : ι → α} (hm : m ≤ (Set.range x).ncard)
    (u' : α) :
    IsDistinctNearestNeighborEmbedding x u' (distinctNearestNeighborEmbedding hm u') := by
  let hfin : (Set.range x).Finite := Set.finite_range x
  let _ : Fintype (Set.range x) := hfin.fintype
  have hcard : m ≤ Fintype.card (Set.range x) := by
    have heq : Fintype.card (Set.range x) = (Set.range x).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact heq ▸ hm
  let τ : Fin m ↪ Set.range x := ProbabilityTheory.nearestNeighborEmbedding hcard Subtype.val u'
  have hτ : ProbabilityTheory.IsNearestNeighborEmbedding Subtype.val u' τ :=
    ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding hcard Subtype.val u'
  have hcomp : ∀ l : Fin m, x (distinctNearestNeighborEmbedding hm u' l) = (τ l).1 := fun l ↦
    (Set.mem_range.mp (τ l).2).choose_spec
  refine ⟨fun l₁ l₂ hl ↦ ?_, fun l₁ l₂ hl ↦ ?_, fun l p hp ↦ ?_⟩
  · apply τ.injective
    apply Subtype.ext
    simpa only [Function.comp_apply, hcomp] using hl
  · simpa only [hcomp] using hτ.monotone_dist hl
  · let zp : Set.range x := ⟨x p, ⟨p, rfl⟩⟩
    have hzp : zp ∉ Set.range τ := by
      rintro ⟨r, hr⟩
      apply hp
      refine ⟨r, ?_⟩
      simpa only [Function.comp_apply, hcomp] using congrArg Subtype.val hr
    simpa only [hcomp] using hτ.dist_le_of_notMem_range l hzp

/-- Any deduplicated $m$-nearest-neighbor embedding includes an observed state $w \in
\mathrm{range}(x)$ whenever at most $m$ distinct states in $\mathrm{range}(x)$ lie within distance
$\mathrm{dist}(w, u')$ of $u'$. -/
theorem mem_range_comp_of_isDistinctNearestNeighborEmbedding {ι α : Type*} [Finite ι]
    [PseudoMetricSpace α] {m : ℕ} {x : ι → α} {u' : α} {σ : Fin m ↪ ι}
    (hσ : IsDistinctNearestNeighborEmbedding x u' σ) {w : α} (hw : w ∈ Set.range x)
    (hcard : ({z ∈ Set.range x | dist z u' ≤ dist w u'}).ncard ≤ m) :
    w ∈ Set.range (x ∘ σ) := by
  by_contra hw_notMem
  rcases hw with ⟨p₀, rfl⟩
  let S : Set α := {z ∈ Set.range x | dist z u' ≤ dist (x p₀) u'}
  have hS_fin : S.Finite := (Set.finite_range x).subset fun _ hz ↦ hz.1
  have hsub : insert (x p₀) (Set.range (x ∘ σ)) ⊆ S := by
    rintro z (rfl | ⟨l, rfl⟩)
    · exact ⟨⟨p₀, rfl⟩, le_rfl⟩
    · exact ⟨⟨σ l, rfl⟩, hσ.dist_le_of_notMem_range l hw_notMem⟩
  have hncard_range : (Set.range (x ∘ σ)).ncard = m := by
    rw [Set.ncard_range_of_injective hσ.injective, Nat.card_fin]
  have hncard_ins : (insert (x p₀) (Set.range (x ∘ σ))).ncard = m + 1 := by
    rw [Set.ncard_insert_of_notMem hw_notMem (Set.finite_range (x ∘ σ)), hncard_range]
  have hle : (insert (x p₀) (Set.range (x ∘ σ))).ncard ≤ S.ncard :=
    Set.ncard_le_ncard hsub hS_fin
  dsimp only [S] at hle
  omega

/-- Zero-distance self-inclusion: if the query state $u'$ itself belongs to $\mathrm{range}(x)$ and
$m > 0$, every deduplicated $m$-nearest-neighbor embedding includes $u'$ in
$\mathrm{range}(x \circ \sigma)$ (provided $\alpha$ is a `MetricSpace`). -/
theorem mem_range_comp_self_of_isDistinctNearestNeighborEmbedding {ι α : Type*} [Finite ι]
    [MetricSpace α] {m : ℕ} {x : ι → α} {u' : α} {σ : Fin m ↪ ι}
    (hσ : IsDistinctNearestNeighborEmbedding x u' σ) (hm : 0 < m) (hu' : u' ∈ Set.range x) :
    u' ∈ Set.range (x ∘ σ) := by
  refine mem_range_comp_of_isDistinctNearestNeighborEmbedding hσ hu' ?_
  have hsub : {z ∈ Set.range x | dist z u' ≤ dist u' u'} ⊆ ({u'} : Set α) := by
    rintro z ⟨-, hz⟩
    rw [dist_self] at hz
    exact Set.mem_singleton_iff.mpr (dist_le_zero.mp hz)
  have hle : ({z ∈ Set.range x | dist z u' ≤ dist u' u'}).ncard ≤ ({u'} : Set α).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton u')
  rw [Set.ncard_singleton] at hle
  omega

/-- Canonical deduplicated $m$-nearest-neighbor selector for `DatasetIdx N (k + 1)` when
$m \le N$: selects the $m$ closest distinct states in $\mathrm{range}(x)$ whenever
$m \le (\mathrm{range}(x)).\mathrm{ncard}$, falling back to `canonicalNngpSelector` only on
degenerate inputs with fewer than $m$ distinct states. -/
noncomputable def dedupNngpSelector {d N k m : ℕ} (hm : m ≤ N)
    (x : DatasetIdx N (k + 1) → StateSpace d) (u' : StateSpace d) :
    Fin m ↪ DatasetIdx N (k + 1) := by
  classical
  exact
    if hdist : m ≤ (Set.range x).ncard then
      distinctNearestNeighborEmbedding hdist u'
    else
      canonicalNngpSelector (le_trans hm (Nat.le_mul_of_pos_right N (Nat.succ_pos k))) x u'

/-- Whenever $m \le (\mathrm{range}(x)).\mathrm{ncard}$, `dedupNngpSelector` satisfies
`IsDistinctNearestNeighborEmbedding` (and in particular `Function.Injective (x ∘ σ)`). -/
theorem isDistinctNearestNeighborEmbedding_dedupNngpSelector {d N k m : ℕ} (hm : m ≤ N)
    {x : DatasetIdx N (k + 1) → StateSpace d} (hdist : m ≤ (Set.range x).ncard)
    (u' : StateSpace d) :
    IsDistinctNearestNeighborEmbedding x u' (dedupNngpSelector hm x u') := by
  simp only [dedupNngpSelector, hdist, ↓reduceDIte]
  exact isDistinctNearestNeighborEmbedding_distinctNearestNeighborEmbedding hdist u'

/-- Monotonicity of distinct-state count from the initial sweep `uIter 0` ($0 \le r < N$) to every
accumulated dataset `datasetInput uIter (N := N) (k := k + 1)`. -/
theorem ncard_range_zero_le_datasetInput {d N k : ℕ} (uIter : ℕ → ℕ → StateSpace d) :
    (Set.range fun r : Fin N ↦ uIter 0 r.1).ncard ≤
      (Set.range (datasetInput uIter (N := N) (k := k + 1))).ncard := by
  refine Set.ncard_le_ncard ?_ (Set.finite_range _)
  rintro _ ⟨r, rfl⟩
  exact ⟨(0, r), datasetInput_mk uIter 0 r⟩

/-- Deduplicated counterpart of `prevIter_mem_range_nearestNeighborEmbedding`: when
$m \le (\mathrm{range}(x)).\mathrm{ncard}$, the previous-iteration state $U_i^k$ belongs to the
distinct $m$-nearest-neighbor state set selected by `dedupNngpSelector` whenever at most $m$
distinct states in $\mathcal{U}_{k+1}$ lie within distance $\|U_i^k - u'\|$ of $u'$. -/
theorem prevIter_mem_range_dedupNngpSelector {d m N k : ℕ} (hm : m ≤ N)
    (uIter : ℕ → ℕ → StateSpace d) (i : Fin N) (u' : StateSpace d)
    (hdist : m ≤ (Set.range (datasetInput uIter (N := N) (k := k + 1))).ncard)
    (hcard :
      ({z ∈ Set.range (datasetInput uIter (N := N) (k := k + 1)) |
        dist z u' ≤ dist (uIter k i.1) u'}).ncard ≤ m) :
    uIter k i.1 ∈
      Set.range
        (datasetInput uIter (N := N) (k := k + 1) ∘
          dedupNngpSelector hm (datasetInput uIter (N := N) (k := k + 1)) u') :=
  mem_range_comp_of_isDistinctNearestNeighborEmbedding
    (isDistinctNearestNeighborEmbedding_dedupNngpSelector hm hdist u')
    ⟨(Fin.last k, i), datasetInput_mk uIter (Fin.last k) i⟩
    hcard

/-! ### 3. Reproducing Kernel Hilbert Space Bridge and Local GP Consistency -/

/-- Restriction of the squared-exponential covariance kernel `gpKernel θ` to a state domain
$\mathcal{U} \subseteq \mathbb{R}^d$. -/
noncomputable def gpKernelOn {d : ℕ} (θ : GPHyperparams) (𝒰 : Set (StateSpace d))
    (a b : 𝒰) : ℝ :=
  gpKernel θ a.1 b.1

theorem gpKernelOn_def {d : ℕ} (θ : GPHyperparams) (𝒰 : Set (StateSpace d)) (a b : 𝒰) :
    gpKernelOn θ 𝒰 a b = gpKernel θ a.1 b.1 := by rfl

@[simp, grind =]
theorem gpKernelOn_apply {d : ℕ} (θ : GPHyperparams) (𝒰 : Set (StateSpace d)) (a b : 𝒰) :
    gpKernelOn θ 𝒰 a b = gpKernel θ a.1 b.1 := by rfl

/-- Positive semidefiniteness of `gpKernelOn θ 𝒰` for $\sigma_{\mathrm{o}}^2 \ge 0$ and
$\sigma_{\mathrm{i}}^2 > 0$, inducing the canonical Kolmogorov RKHS
`(posSemidef_gpKernelOn ...).rkhs` on $\mathcal{U}$. -/
theorem posSemidef_gpKernelOn {d : ℕ} {θ : GPHyperparams} (hOut : 0 ≤ θ.σOutSq)
    (hIn : 0 < θ.σInSq) (𝒰 : Set (StateSpace d)) :
    Matrix.PosSemidef (gpKernelOn θ 𝒰) := by
  have hsub := posSemidef_gpCovMatrix hOut hIn (Subtype.val : 𝒰 → StateSpace d)
  have heq : gpCovMatrix θ (Subtype.val : 𝒰 → StateSpace d) = gpKernelOn θ 𝒰 := by
    ext a b
    simp [gpCovMatrix_apply]
  exact heq ▸ hsub

/-- Strict positive definiteness of `gpRegMatrix θ z` for $\sigma_{\mathrm{o}}^2 > 0$,
$\sigma_{\mathrm{i}}^2 > 0$, $\sigma_{\mathrm{reg}}^2 \ge 0$, and injective finite inputs $z$. -/
theorem posDef_gpRegMatrix_of_injective {d : ℕ} {J : Type*} [Finite J] [DecidableEq J]
    {θ : GPHyperparams} (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 ≤ θ.σRegSq)
    {z : J → StateSpace d} (hz : Function.Injective z) :
    (gpRegMatrix θ z).PosDef := by
  rcases hReg.eq_or_lt with hReg0 | hReg_pos
  · exact posDef_gpRegMatrix_zero_reg hReg0.symm hOut hIn hz
  · exact posDef_gpRegMatrix_of_pos_reg hOut.le hIn hReg_pos z

section RKHSBridge

variable {d : ℕ} {𝒰 : Set (StateSpace d)} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]

/-- Identification of `RKHS.nodalGramMatrix` with `gpCovMatrix` on $\mathcal{U}$. -/
theorem nodalGramMatrix_eq_gpCovMatrix {J : Type*} {θ : GPHyperparams}
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1) (x : J → 𝒰) :
    RKHS.nodalGramMatrix H x = gpCovMatrix θ (Subtype.val ∘ x) := by
  ext i j
  simp [RKHS.nodalGramMatrix_apply, gpCovMatrix_apply, hK]

/-- Identification of the Tikhonov-shifted RKHS Gram matrix with `gpRegMatrix`. -/
theorem nodalGramMatrix_add_smul_eq_gpRegMatrix {J : Type*} [DecidableEq J] {θ : GPHyperparams}
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1) (x : J → 𝒰) :
    RKHS.nodalGramMatrix H x + θ.σRegSq • (1 : Matrix J J ℝ) =
      gpRegMatrix θ (Subtype.val ∘ x) := by
  rw [gpRegMatrix_def, nodalGramMatrix_eq_gpCovMatrix hK x]

/-- Identification of `RKHS.crossKernelVec` with `gpCrossCovVec` on $\mathcal{U}$. -/
theorem crossKernelVec_eq_gpCrossCovVec {J : Type*} {θ : GPHyperparams}
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1) (x : J → 𝒰) (u' : 𝒰) :
    RKHS.crossKernelVec H x u' = gpCrossCovVec θ (Subtype.val ∘ x) u'.1 := by
  ext j
  simp [RKHS.crossKernelVec_apply, gpCrossCovVec_apply, hK]

/-- Exact equivalence between scalar zero-mean Gaussian process posterior-mean regression and the
Tikhonov-regularized RKHS nodal interpolant `RKHS.regNodalInterpolant`. -/
theorem gpPosteriorMean_eq_regNodalInterpolant_data {J : Type*} [Fintype J] [DecidableEq J]
    {θ : GPHyperparams} (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    (x : J → 𝒰) (y : J → ℝ) (u' : 𝒰) :
    gpPosteriorMean θ (Subtype.val ∘ x) y u'.1 =
      RKHS.regNodalInterpolant H x θ.σRegSq y u' := by
  rw [gpPosteriorMean_def, RKHS.regNodalInterpolant_apply,
    crossKernelVec_eq_gpCrossCovVec hK x u', nodalGramMatrix_add_smul_eq_gpRegMatrix hK x]

/-- Function-evaluation specialization of `gpPosteriorMean_eq_regNodalInterpolant_data` for
$f \in H$. -/
theorem gpPosteriorMean_eq_regNodalInterpolant {J : Type*} [Fintype J] [DecidableEq J]
    {θ : GPHyperparams} (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    (x : J → 𝒰) (f : H) (u' : 𝒰) :
    gpPosteriorMean θ (Subtype.val ∘ x) (fun j ↦ f (x j)) u'.1 =
      RKHS.regNodalInterpolant H x θ.σRegSq (fun j ↦ f (x j)) u' :=
  gpPosteriorMean_eq_regNodalInterpolant_data hK x (fun j ↦ f (x j)) u'

end RKHSBridge

/-- Euclidean direct-sum RKHS norm $\|f\|_{H_{\mathcal{K}}(\mathcal{U})} =
\sqrt{\sum_{s=1}^d \|f_s\|_H^2}$ of a $d$-tuple of coordinate RKHS functions. -/
noncomputable def vecRKHSNorm {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    (fRKHS : Fin d → H) : ℝ :=
  Real.sqrt (∑ s : Fin d, ‖fRKHS s‖ ^ 2)

theorem vecRKHSNorm_def {d : ℕ} {H : Type*} [SeminormedAddCommGroup H] (fRKHS : Fin d → H) :
    vecRKHSNorm fRKHS = Real.sqrt (∑ s : Fin d, ‖fRKHS s‖ ^ 2) := by rfl

/-- Nonnegativity of `vecRKHSNorm`. -/
theorem vecRKHSNorm_nonneg {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    (fRKHS : Fin d → H) :
    0 ≤ vecRKHSNorm fRKHS :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_vecRKHSNorm {d : ℕ} {H : Type*} [SeminormedAddCommGroup H] (fRKHS : Fin d → H) :
    vecRKHSNorm fRKHS ^ 2 = ∑ s : Fin d, ‖fRKHS s‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem norm_le_mul_vecRKHSNorm {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    {v : StateSpace d} {B : ℝ} (hB : 0 ≤ B) {fRKHS : Fin d → H}
    (hcoord : ∀ s : Fin d, |v s| ≤ B * ‖fRKHS s‖) :
    ‖v‖ ≤ B * vecRKHSNorm fRKHS := by
  refine (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hB (vecRKHSNorm_nonneg fRKHS))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, sq_vecRKHSNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hs := pow_le_pow_left₀ (abs_nonneg (v s)) (hcoord s) 2
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hs

/-- Regularized ($\sigma_{\mathrm{reg}}^2 \ge 0$) local consistency bound for `nngpVecPredict` on
a state domain $\mathcal{U} \subseteq \mathbb{R}^d$: whenever `(gpRegMatrix θ (x ∘ σ)).PosDef`,
$$\|(\mathscr{F} - \mathscr{G})(u') - \widehat{f}_{\mathrm{nnGPara}}(u')\| \le
\left(\sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} \, d_\delta(u') +
\sqrt{\sigma_{\mathrm{reg}}^2}\right) \|f\|_{H_{\mathcal{K}}(\mathcal{U})}.$$ -/
theorem nngp_consistency_reg {d m : ℕ} {ι H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 ≤ θ.σRegSq) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {x y : ι → StateSpace d} {σ : Fin m ↪ ι}
    (hx_mem : ∀ p : ι, x p ∈ 𝒰) (hy : ∀ p : ι, y p = solverDiscrepancy F G (x p))
    (hPosDef : (gpRegMatrix θ (x ∘ σ)).PosDef)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {δ : ℝ} (hδ : 0 ≤ δ) (u' : 𝒰) :
    ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
      (Real.sqrt (2 * θ.σOutSq / θ.σInSq) * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 +
        Real.sqrt θ.σRegSq) * vecRKHSNorm fRKHS := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let xSub : Fin m → 𝒰 := fun l ↦ ⟨x (σ l), hx_mem (σ l)⟩
  have hxSub_val : Subtype.val ∘ xSub = x ∘ σ := rfl
  have hA : (RKHS.nodalGramMatrix H xSub + θ.σRegSq • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    rw [nodalGramMatrix_add_smul_eq_gpRegMatrix hK xSub, hxSub_val]
    exact hPosDef
  have hK' : ∀ a b : 𝒰,
      RKHS.kernel H a b 1 = RadialBasis.sqExpKernel θ.σOutSq θ.σInSq a.1 b.1 := fun a b ↦ by
    rw [hK a b, gpKernel_def]
  set B : ℝ := Real.sqrt (2 * θ.σOutSq / θ.σInSq) *
      localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 + Real.sqrt θ.σRegSq
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (localObsDensity_nonneg _ _ _ _)) (Real.sqrt_nonneg _)
  refine norm_le_mul_vecRKHSNorm hB fun s ↦ ?_
  have hy_eq : (fun l : Fin m ↦ y (σ l) s) = fun l : Fin m ↦ fRKHS s (xSub l) := by
    ext l
    rw [hy (σ l), hf (xSub l) s]
  have hcoord_eq :
      (solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1) s =
        fRKHS s u' - RKHS.regNodalInterpolant H xSub θ.σRegSq (fun l ↦ fRKHS s (xSub l)) u' := by
    change solverDiscrepancy F G u'.1 s - nngpVecPredict (fun _ ↦ θ) x y σ u'.1 s = _
    rw [hf u' s, nngpVecPredict_apply, hy_eq, ← hxSub_val,
      gpPosteriorMean_eq_regNodalInterpolant hK xSub (fRKHS s) u']
  rw [hcoord_eq]
  dsimp only [B]
  rw [localObsDensity_def]
  exact RKHS.abs_sub_regNodalInterpolant_le_of_sqExpKernel_subtype hOut hIn hReg hA hK' u' hδ
    (fRKHS s)

/-- Strictly positive nugget specialization ($\sigma_{\mathrm{reg}}^2 > 0$) of
`nngp_consistency_reg`, requiring no distinctness condition on the selected neighbor inputs
$x \circ \sigma$. -/
theorem nngp_consistency_pos_reg {d m : ℕ} {ι H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 < θ.σRegSq) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {x y : ι → StateSpace d} {σ : Fin m ↪ ι}
    (hx_mem : ∀ p : ι, x p ∈ 𝒰) (hy : ∀ p : ι, y p = solverDiscrepancy F G (x p))
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {δ : ℝ} (hδ : 0 ≤ δ) (u' : 𝒰) :
    ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
      (Real.sqrt (2 * θ.σOutSq / θ.σInSq) * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 +
        Real.sqrt θ.σRegSq) * vecRKHSNorm fRKHS :=
  nngp_consistency_reg hOut hIn hReg.le hm hK hx_mem hy
    (posDef_gpRegMatrix_of_pos_reg hOut hIn hReg (x ∘ σ)) hf hδ u'

/-- Noiseless ($\sigma_{\mathrm{reg}}^2 = 0$) local fill-distance consistency bound for
`nngpVecPredict` with explicit Wu--Schaback constant
$C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} > 0$:
$$\|(\mathscr{F} - \mathscr{G})(u') - \widehat{f}_{\mathrm{nnGPara}}(u')\| \le
\sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} \, d_\delta(u') \,
\|f\|_{H_{\mathcal{K}}(\mathcal{U})}.$$ -/
theorem nngp_consistency_zero_reg {d m : ℕ} {ι H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : θ.σRegSq = 0) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {x y : ι → StateSpace d} {σ : Fin m ↪ ι}
    (hx_mem : ∀ p : ι, x p ∈ 𝒰) (hy : ∀ p : ι, y p = solverDiscrepancy F G (x p))
    (hinj : Function.Injective (x ∘ σ))
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {δ : ℝ} (hδ : 0 ≤ δ) (u' : 𝒰) :
    ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
      Real.sqrt (2 * θ.σOutSq / θ.σInSq) * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 *
        vecRKHSNorm fRKHS := by
  have hbound := nngp_consistency_reg hOut.le hIn (le_of_eq hReg.symm) hm hK hx_mem hy
    (posDef_gpRegMatrix_of_injective hOut hIn (le_of_eq hReg.symm) hinj) hf hδ u'
  simpa [hReg] using hbound

/-- Exact nodal interpolation at any selected neighbor state when $\sigma_{\mathrm{reg}}^2 = 0$
and $x \circ \sigma$ is injective. -/
theorem nngpVecPredict_eq_solverDiscrepancy_of_mem_range {d m : ℕ} {ι H : Type*}
    {𝒰 : Set (StateSpace d)} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒰 ℝ] {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : θ.σRegSq = 0) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {x y : ι → StateSpace d} {σ : Fin m ↪ ι}
    (hx_mem : ∀ p : ι, x p ∈ 𝒰) (hy : ∀ p : ι, y p = solverDiscrepancy F G (x p))
    (hinj : Function.Injective (x ∘ σ))
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {u' : 𝒰} (hu' : u'.1 ∈ Set.range (x ∘ σ)) :
    nngpVecPredict (fun _ ↦ θ) x y σ u'.1 = solverDiscrepancy F G u'.1 := by
  have h0 := nngp_consistency_zero_reg hOut hIn hReg hm hK hx_mem hy hinj hf (δ := 0) le_rfl u'
  have hdens : localObsDensity (Set.range (x ∘ σ)) 𝒰 0 u'.1 ≤ 0 := by
    simpa using localObsDensity_le_add_norm_sub 𝒰 u'.1 hu' le_rfl
  have hdens_eq : localObsDensity (Set.range (x ∘ σ)) 𝒰 0 u'.1 = 0 :=
    le_antisymm hdens (localObsDensity_nonneg _ _ _ _)
  rw [hdens_eq, mul_zero, zero_mul] at h0
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm

/-- Existential form of the noiseless ($\sigma_{\mathrm{reg}}^2 = 0$) local consistency bound for
`nngpVecPredict`. -/
theorem exists_nngp_consistency_zero_reg {d m : ℕ} {ι H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : θ.σRegSq = 0) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {x y : ι → StateSpace d} {σ : Fin m ↪ ι}
    (hx_mem : ∀ p : ι, x p ∈ 𝒰) (hy : ∀ p : ι, y p = solverDiscrepancy F G (x p))
    (hinj : Function.Injective (x ∘ σ))
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ u' : 𝒰,
      ‖solverDiscrepancy F G u'.1 - nngpVecPredict (fun _ ↦ θ) x y σ u'.1‖ ≤
        C * localObsDensity (Set.range (x ∘ σ)) 𝒰 δ u'.1 * vecRKHSNorm fRKHS :=
  ⟨Real.sqrt (2 * θ.σOutSq / θ.σInSq), Real.sqrt_pos.mpr (div_pos (by positivity) hIn),
    fun u' ↦ nngp_consistency_zero_reg hOut hIn hReg hm hK hx_mem hy hinj hf hδ.le u'⟩

end Papers.arxiv_2405_12182
