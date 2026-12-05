module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Papers.arxiv_2405_11680.RepellerBranch

/-!
# Basin Boundaries in $\mathrm{A}$ and Basins in $S^\pm \setminus \mathrm{A}$ (`arXiv:2405.11680v1`)

This module formalizes the topological structure of the basins of attraction of
$\mathcal{A}^\pm_{\beta,\sigma}$ across the entire regions $S^\pm$:

1. **Proposition A.4 (`prop:App_bb`, Appendix A.13 / Section 3.1)** on the bistability region
   $\mathrm{A}$: strict epigraph and hypograph inclusions into the basins of
   $\mathcal{A}^+_{\beta,\sigma}$ and $\mathcal{A}^-_{\beta,\sigma}$, disjointness of the two
   basins, exact epigraph/hypograph basin characterizations away from $L^\mp$, shared basin boundary
   $\partial\mathcal{B}(\mathcal{A}^+_{\beta,\sigma}) =
   \partial\mathcal{B}(\mathcal{A}^-_{\beta,\sigma}) = \mathcal{C}_{\beta,\sigma}$ throughout all of
   $\mathrm{A}$ (including $L^\pm$ and $(\pm\beta^*, 0)$), and edge-state attraction on the
   boundary.
2. **Proposition A.5 (`prop:App_full`, Appendix A.14 / Section 3.1)** on $S^\pm \setminus
   \mathrm{A}$: in $\mathrm{C}^\pm$, inclusion of $(r_{\beta-\sigma}, \infty) \times \mathbb{S}^1$
   (resp. $(-\infty, r_{\beta+\sigma}) \times \mathbb{S}^1$) and of a measurable fiber cylinder
   $\mathbb{R} \times E$ with $\mathbb{P}(E^c) = 0$ (hence full Lebesgue measure of the basin in
   $\mathbb{R} \times \mathbb{S}^1$); and in $\mathrm{B}^\pm$, global attractivity of
   $\mathcal{A}^\pm_{\beta,\sigma}$.

## Main declarations

* `mem_basinOfAttraction_upperAttr_of_repellerGraph_lt`,
  `mem_basinOfAttraction_lowerAttr_of_lt_repellerGraph`,
  `disjoint_basinOfAttraction_upperAttr_lowerAttr`: **Proposition A.4(i)–(ii)** and basin
  disjointness on $\mathrm{A}$.
* `frontier_eq_graph_of_epigraph_subset`, `frontier_basinOfAttraction_upperAttr_eq_repellerSet`,
  `frontier_basinOfAttraction_lowerAttr_eq_repellerSet`, `basinOfAttraction_upperAttr_eq_epigraph`,
  `basinOfAttraction_lowerAttr_eq_hypograph`, `isEdgeStateOn_repellerSet`:
  **Proposition A.4(iii)** shared basin boundary $\mathcal{C}_{\beta,\sigma}$ and edge-state
  property across $\mathrm{A}$.
* `Ioi_unforcedRepeller_sub_subset_basinOfAttraction_upperAttr`,
  `exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus`,
  `prod_circleProbMeasure_compl_basinOfAttraction_upperAttr_eq_zero_of_regionCPlus`,
  `prod_volume_compl_basinOfAttraction_upperAttr_eq_zero_of_regionCPlus`,
  `isGlobalAttractor_upperAttr_of_regionBPlus`: **Proposition A.5(I)–(II)** for $S^+ \setminus
  \mathrm{A} = \mathrm{C}^+ \cup \mathrm{B}^+$.
* `Iio_unforcedRepeller_add_subset_basinOfAttraction_lowerAttr`,
  `exists_fullMeasure_prod_subset_basinOfAttraction_lowerAttr_of_regionCMinus`,
  `prod_circleProbMeasure_compl_basinOfAttraction_lowerAttr_eq_zero_of_regionCMinus`,
  `prod_volume_compl_basinOfAttraction_lowerAttr_eq_zero_of_regionCMinus`,
  `isGlobalAttractor_lowerAttr_of_regionBMinus`: mirrored **Proposition A.5** for $S^- \setminus
  \mathrm{A} = \mathrm{C}^- \cup \mathrm{B}^-$.

## Source correspondence

* Section 3.1 (p. 10) and Appendices A.13–A.14 (`sec:App_BB`, `prop:App_bb`, `sec:App_Bfull`,
  `prop:App_full`, pp. 24–25).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Basins and shared boundary $\mathcal{C}_{\beta,\sigma}$ in $\mathrm{A}$ -/

/-- **Proposition A.4(i) (`prop:App_bb`)**: for $(\beta, \sigma) \in \mathrm{A}$, every
$(x, \theta)$ with $x > r_{\beta,\sigma}(\theta)$ lies in the basin of attraction of
$\mathcal{A}^+_{\beta,\sigma}$. -/
theorem mem_basinOfAttraction_upperAttr_of_repellerGraph_lt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) {x : ℝ} {θ : Circle2Pi} (hx : repellerGraph α β σ θ < x) :
    (x, θ) ∈ basinOfAttraction (skewMap α β σ) (upperAttr α β σ) := by
  have hc : critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨by linarith [critPt_pos hα], le_rfl⟩
  obtain ⟨N, hN⟩ := ((tendsto_fiberInvIter_repellerGraph hα hp θ hc).eventually
    (Iio_mem_nhds hx)).exists
  have hge : critPt α ≤ fiberIter α β σ θ N x := by
    calc critPt α
        = fiberIter α β σ θ N (fiberInvIter α β σ θ N (critPt α)) :=
          (fiberIter_fiberInvIter hα hp θ N hc).symm
      _ ≤ fiberIter α β σ θ N x := monotone_fiberIter (by linarith) β σ θ N hN.le
  have hpS : (β, σ) ∈ regionSPlus α := (regionA_def α ▸ hp).1
  refine mem_basinOfAttraction_of_iterate_mem (N := N) ?_
  rw [skewMap_iterate]
  exact Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hpS ⟨hge, mem_univ _⟩

/-- **Proposition A.4(ii) (`prop:App_bb`)**: for $(\beta, \sigma) \in \mathrm{A}$, every
$(x, \theta)$ with $x < r_{\beta,\sigma}(\theta)$ lies in the basin of attraction of
$\mathcal{A}^-_{\beta,\sigma}$. -/
theorem mem_basinOfAttraction_lowerAttr_of_lt_repellerGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) {x : ℝ} {θ : Circle2Pi} (hx : x < repellerGraph α β σ θ) :
    (x, θ) ∈ basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) := by
  have hc : -critPt α ∈ Set.Icc (-critPt α) (critPt α) := ⟨le_rfl, by linarith [critPt_pos hα]⟩
  obtain ⟨N, hN⟩ := ((tendsto_fiberInvIter_repellerGraph hα hp θ hc).eventually
    (Ioi_mem_nhds hx)).exists
  have hle : fiberIter α β σ θ N x ≤ -critPt α := by
    calc fiberIter α β σ θ N x
        ≤ fiberIter α β σ θ N (fiberInvIter α β σ θ N (-critPt α)) :=
          monotone_fiberIter (by linarith) β σ θ N hN.le
      _ = -critPt α := fiberIter_fiberInvIter hα hp θ N hc
  have hpS : (β, σ) ∈ regionSMinus α := (regionA_def α ▸ hp).2
  refine mem_basinOfAttraction_of_iterate_mem (N := N) ?_
  rw [skewMap_iterate]
  exact Iic_neg_critPt_prod_univ_subset_basinOfAttraction_lowerAttr hα hpS ⟨hle, mem_univ _⟩

/-- On $\mathrm{A}$, the basins of attraction of $\mathcal{A}^+_{\beta,\sigma}$ and
$\mathcal{A}^-_{\beta,\sigma}$ are disjoint. -/
theorem disjoint_basinOfAttraction_upperAttr_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) :
    Disjoint (basinOfAttraction (skewMap α β σ) (upperAttr α β σ))
      (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ)) := by
  have hp' := hp
  rw [regionA_def] at hp'
  have hc_pos : 0 < critPt α := critPt_pos hα
  rw [Set.disjoint_left]
  intro p hpU hpL
  rw [mem_basinOfAttraction_iff] at hpU hpL
  obtain ⟨N, hNU, hNL⟩ := ((hpU.eventually (Iio_mem_nhds hc_pos)).and
    (hpL.eventually (Iio_mem_nhds hc_pos))).exists
  obtain ⟨u, hu_mem, hdu⟩ :=
    (Metric.infDist_lt_iff (isInvariantSet_upperAttr hα hp'.1).1).mp hNU
  obtain ⟨v, hv_mem, hdv⟩ :=
    (Metric.infDist_lt_iff (isInvariantSet_lowerAttr hα hp'.2).1).mp hNL
  have hu1 : critPt α ≤ u.1 :=
    (critPt_le_unforcedAttrPlus hα (β - σ)).trans
      (upperAttr_subset_Icc_prod_univ hα hp'.1 hu_mem).1.1
  have hv1 : v.1 ≤ -critPt α :=
    (lowerAttr_subset_Icc_prod_univ hα hp'.2 hv_mem).1.2.trans
      (unforcedAttrMinus_le_neg_critPt hα _)
  have huv_fst : u.1 - v.1 ≤ dist u v :=
    (le_abs_self _).trans (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
  have htri : dist u v ≤ dist ((skewMap α β σ)^[N] p) u + dist ((skewMap α β σ)^[N] p) v := by
    rw [dist_comm _ u]
    exact dist_triangle u _ v
  linarith

/-- No point of $\mathcal{C}_{\beta,\sigma}$ belongs simultaneously to the basins of both
$\mathcal{A}^+_{\beta,\sigma}$ and $\mathcal{A}^-_{\beta,\sigma}$. -/
theorem repellerSet_inter_basins_eq_empty {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    repellerSet α β σ ∩ basinOfAttraction (skewMap α β σ) (upperAttr α β σ) ∩
        basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun ⟨_, hpU⟩ hpL ↦
    Set.disjoint_left.mp (disjoint_basinOfAttraction_upperAttr_lowerAttr hα hp) hpU hpL

lemma basinOfAttraction_upperAttr_subset_epigraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) :
    basinOfAttraction (skewMap α β σ) (upperAttr α β σ) ⊆
      {p : ℝ × Circle2Pi | repellerGraph α β σ p.2 ≤ p.1} := by
  rintro ⟨x, θ⟩ hpU
  change repellerGraph α β σ θ ≤ x
  by_contra hlt
  exact Set.disjoint_left.mp (disjoint_basinOfAttraction_upperAttr_lowerAttr hα hp) hpU
    (mem_basinOfAttraction_lowerAttr_of_lt_repellerGraph hα hp (not_le.mp hlt))

lemma basinOfAttraction_lowerAttr_subset_hypograph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) :
    basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) ⊆
      {p : ℝ × Circle2Pi | p.1 ≤ repellerGraph α β σ p.2} := by
  rintro ⟨x, θ⟩ hpL
  change x ≤ repellerGraph α β σ θ
  by_contra hgt
  exact Set.disjoint_left.mp (disjoint_basinOfAttraction_upperAttr_lowerAttr hα hp)
    (mem_basinOfAttraction_upperAttr_of_repellerGraph_lt hα hp (not_le.mp hgt)) hpL

/-- General topological squeeze for epigraphs of continuous functions: if $r : X \to \mathbb{R}$ is
continuous and $\{x > r(\theta)\} \subseteq B \subseteq \{x \ge r(\theta)\}$, then
$\mathrm{int}(B) = \{x > r(\theta)\}$, $\overline{B} = \{x \ge r(\theta)\}$, and
$\partial B = \{(r(\theta), \theta) : \theta \in X\}$. -/
theorem interior_closure_frontier_of_epigraph_subset {X : Type*} [TopologicalSpace X] {r : X → ℝ}
    (hr : Continuous r) {B : Set (ℝ × X)}
    (hgt : {p : ℝ × X | r p.2 < p.1} ⊆ B) (hle : B ⊆ {p : ℝ × X | r p.2 ≤ p.1}) :
    interior B = {p : ℝ × X | r p.2 < p.1} ∧
      closure B = {p : ℝ × X | r p.2 ≤ p.1} ∧
      frontier B = (fun θ : X ↦ (r θ, θ)) '' Set.univ := by
  have hopen : IsOpen {p : ℝ × X | r p.2 < p.1} := isOpen_lt (hr.comp continuous_snd) continuous_fst
  have hclosed : IsClosed {p : ℝ × X | r p.2 ≤ p.1} :=
    isClosed_le (hr.comp continuous_snd) continuous_fst
  have hint_sub : {p : ℝ × X | r p.2 < p.1} ⊆ interior B := interior_maximal hgt hopen
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint : interior B = {p : ℝ × X | r p.2 < p.1} := by
    refine Subset.antisymm (fun ⟨x, θ⟩ hp ↦ ?_) hint_sub
    change r θ < x
    by_contra hnot
    have hseq : Tendsto (fun n : ℕ ↦ (x - ((n : ℝ) + 1)⁻¹, θ)) atTop (𝓝 (x, θ)) :=
      (sub_zero x ▸ (tendsto_const_nhds (x := x)).sub hinv_tendsto).prodMk_nhds
        tendsto_const_nhds
    obtain ⟨n, hn⟩ := (hseq.eventually (isOpen_interior.mem_nhds hp)).exists
    have hge : r θ ≤ x - ((n : ℝ) + 1)⁻¹ := hle (interior_subset hn)
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith [not_lt.mp hnot]
  have hcl : closure B = {p : ℝ × X | r p.2 ≤ p.1} := by
    refine Subset.antisymm (closure_minimal hle hclosed) fun ⟨x, θ⟩ hx ↦ ?_
    have hseq : Tendsto (fun n : ℕ ↦ (x + ((n : ℝ) + 1)⁻¹, θ)) atTop (𝓝 (x, θ)) :=
      (add_zero x ▸ (tendsto_const_nhds (x := x)).add hinv_tendsto).prodMk_nhds
        tendsto_const_nhds
    refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n ↦ hgt ?_)
    change r θ < x + ((n : ℝ) + 1)⁻¹
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith [show r θ ≤ x from hx]
  refine ⟨hint, hcl, ?_⟩
  rw [frontier, hcl, hint]
  ext ⟨x, θ⟩
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, mem_image, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨θ, le_antisymm h1 h2, rfl⟩,
    by rintro ⟨_, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩⟩

theorem frontier_eq_graph_of_epigraph_subset {X : Type*} [TopologicalSpace X] {r : X → ℝ}
    (hr : Continuous r) {B : Set (ℝ × X)}
    (hgt : {p : ℝ × X | r p.2 < p.1} ⊆ B) (hle : B ⊆ {p : ℝ × X | r p.2 ≤ p.1}) :
    frontier B = (fun θ : X ↦ (r θ, θ)) '' Set.univ :=
  (interior_closure_frontier_of_epigraph_subset hr hgt hle).2.2

private lemma interior_closure_frontier_of_hypograph_subset {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} (hr : Continuous r) {B : Set (ℝ × X)}
    (hlt : {p : ℝ × X | p.1 < r p.2} ⊆ B) (hle : B ⊆ {p : ℝ × X | p.1 ≤ r p.2}) :
    interior B = {p : ℝ × X | p.1 < r p.2} ∧
      closure B = {p : ℝ × X | p.1 ≤ r p.2} ∧
      frontier B = (fun θ : X ↦ (r θ, θ)) '' Set.univ := by
  let e : (ℝ × X) ≃ₜ (ℝ × X) := Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl X)
  have hes (p : ℝ × X) : e.symm p = (-p.1, p.2) := rfl
  have h1 := interior_closure_frontier_of_epigraph_subset (r := fun θ ↦ -r θ) hr.neg
    (B := e.symm ⁻¹' B)
    (fun p (hx : -r p.2 < p.1) ↦ hlt (show (e.symm p).1 < r (e.symm p).2 by rw [hes]; linarith))
    (fun p hx ↦ show -r p.2 ≤ p.1 by
      have hx' : (e.symm p).1 ≤ r (e.symm p).2 := hle hx
      rw [hes] at hx'; linarith)
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, θ⟩
    have hm := Set.ext_iff.mp h1.1 (-x, θ)
    rw [← e.symm.preimage_interior, mem_preimage, hes, neg_neg] at hm
    simpa [neg_lt] using hm
  · ext ⟨x, θ⟩
    have hm := Set.ext_iff.mp h1.2.1 (-x, θ)
    rw [← e.symm.preimage_closure, mem_preimage, hes, neg_neg] at hm
    simpa [neg_le] using hm
  · ext ⟨x, θ⟩
    have hm := Set.ext_iff.mp h1.2.2 (-x, θ)
    rw [← e.symm.preimage_frontier, mem_preimage, hes, neg_neg] at hm
    simp only [mem_image, mem_univ, true_and, Prod.mk.injEq] at hm
    rw [hm]
    simp only [mem_image, mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨φ, hφ, hθ⟩ ↦ ⟨φ, by linarith, hθ⟩, fun ⟨φ, hφ, hθ⟩ ↦ ⟨φ, by linarith, hθ⟩⟩

/-- **Proposition A.4(iii) (`prop:App_bb`)**, upper basin boundary: for ALL
$(\beta, \sigma) \in \mathrm{A}$ (including $L^\pm$ and $(\pm\beta^*, 0)$),
$\partial\mathcal{B}(\mathcal{A}^+_{\beta,\sigma}) = \mathcal{C}_{\beta,\sigma}$. -/
theorem frontier_basinOfAttraction_upperAttr_eq_repellerSet {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) :
    frontier (basinOfAttraction (skewMap α β σ) (upperAttr α β σ)) = repellerSet α β σ := by
  rw [repellerSet_def, show repellerMap α β σ = fun θ ↦ (repellerGraph α β σ θ, θ) from
    funext (repellerMap_def α β σ)]
  exact frontier_eq_graph_of_epigraph_subset (continuous_repellerGraph hα hp)
    (fun ⟨x, θ⟩ hx ↦ mem_basinOfAttraction_upperAttr_of_repellerGraph_lt hα hp hx)
    (basinOfAttraction_upperAttr_subset_epigraph hα hp)

/-- **Proposition A.4(iii) (`prop:App_bb`)**, lower basin boundary: for ALL
$(\beta, \sigma) \in \mathrm{A}$ (including $L^\pm$ and $(\pm\beta^*, 0)$),
$\partial\mathcal{B}(\mathcal{A}^-_{\beta,\sigma}) = \mathcal{C}_{\beta,\sigma}$. -/
theorem frontier_basinOfAttraction_lowerAttr_eq_repellerSet {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) :
    frontier (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ)) = repellerSet α β σ := by
  rw [repellerSet_def, show repellerMap α β σ = fun θ ↦ (repellerGraph α β σ θ, θ) from
    funext (repellerMap_def α β σ)]
  exact (interior_closure_frontier_of_hypograph_subset (continuous_repellerGraph hα hp)
    (fun ⟨x, θ⟩ hx ↦ mem_basinOfAttraction_lowerAttr_of_lt_repellerGraph hα hp hx)
    (basinOfAttraction_lowerAttr_subset_hypograph hα hp)).2.2

/-- Exact epigraph basin equality when $(\beta, \sigma) \in \mathrm{A}$ lies in the relative
interior of $S^+$ ($\beta - \sigma > -\beta^*$):
$\mathcal{B}(\mathcal{A}^+_{\beta,\sigma}) = \{(x, \theta) : x > r_{\beta,\sigma}(\theta)\}$. -/
theorem basinOfAttraction_upperAttr_eq_epigraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hrel : -critParam α < β - σ) :
    basinOfAttraction (skewMap α β σ) (upperAttr α β σ) =
      {p : ℝ × Circle2Pi | repellerGraph α β σ p.2 < p.1} := by
  have hopen : IsOpen (basinOfAttraction (skewMap α β σ) (upperAttr α β σ)) :=
    isOpen_basinOfAttraction (continuous_skewMap α β σ)
      (isLocalAttractor_upperAttr hα (mem_regionA_iff.mp hp).1 hrel)
  rw [← hopen.interior_eq]
  exact (interior_closure_frontier_of_epigraph_subset (continuous_repellerGraph hα hp)
    (fun ⟨x, θ⟩ hx ↦ mem_basinOfAttraction_upperAttr_of_repellerGraph_lt hα hp hx)
    (basinOfAttraction_upperAttr_subset_epigraph hα hp)).1

/-- Exact hypograph basin equality when $(\beta, \sigma) \in \mathrm{A}$ lies in the relative
interior of $S^-$ ($\beta + \sigma < \beta^*$):
$\mathcal{B}(\mathcal{A}^-_{\beta,\sigma}) = \{(x, \theta) : x < r_{\beta,\sigma}(\theta)\}$. -/
theorem basinOfAttraction_lowerAttr_eq_hypograph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionA α) (hrel : β + σ < critParam α) :
    basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) =
      {p : ℝ × Circle2Pi | p.1 < repellerGraph α β σ p.2} := by
  have hopen : IsOpen (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ)) :=
    isOpen_basinOfAttraction (continuous_skewMap α β σ)
      (isLocalAttractor_lowerAttr hα (mem_regionA_iff.mp hp).1 hrel)
  rw [← hopen.interior_eq]
  exact (interior_closure_frontier_of_hypograph_subset (continuous_repellerGraph hα hp)
    (fun ⟨x, θ⟩ hx ↦ mem_basinOfAttraction_lowerAttr_of_lt_repellerGraph hα hp hx)
    (basinOfAttraction_lowerAttr_subset_hypograph hα hp)).1

/-- For every $(\beta, \sigma) \in \mathrm{A}$, the chaotic saddle $\mathcal{C}_{\beta,\sigma}$ is
an edge state on the basin boundary of $\mathcal{A}^+_{\beta,\sigma}$ (Section 3.3). -/
theorem isEdgeStateOn_repellerSet {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    IsEdgeStateOn (skewMap α β σ)
      (frontier (basinOfAttraction (skewMap α β σ) (upperAttr α β σ)))
      (repellerSet α β σ) := by
  rw [frontier_basinOfAttraction_upperAttr_eq_repellerSet hα hp]
  exact isEdgeStateOn_self (isInvariantSet_repellerSet hα hp)

/-- For every $(\beta, \sigma) \in \mathrm{A}$, $\mathcal{C}_{\beta,\sigma}$ is also an edge state
on the basin boundary of $\mathcal{A}^-_{\beta,\sigma}$. -/
theorem isEdgeStateOn_repellerSet_lowerAttr {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionA α) :
    IsEdgeStateOn (skewMap α β σ)
      (frontier (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ)))
      (repellerSet α β σ) := by
  rw [frontier_basinOfAttraction_lowerAttr_eq_repellerSet hα hp]
  exact isEdgeStateOn_self (isInvariantSet_repellerSet hα hp)

/-! ### Section 2: Full-measure and global basins in $S^\pm \setminus \mathrm{A}$ -/

/-- **Proposition A.5(I) (`prop:App_full`)**, deterministic half-space inclusion on $\mathrm{C}^+$:
$(r_{\beta-\sigma}, \infty) \times \mathbb{S}^1 \subseteq
\mathcal{B}(\mathcal{A}^+_{\beta,\sigma})$. -/
theorem Ioi_unforcedRepeller_sub_subset_basinOfAttraction_upperAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionCPlus α) :
    Set.Ioi (unforcedRepeller α (β - σ)) ×ˢ Set.univ ⊆
      basinOfAttraction (skewMap α β σ) (upperAttr α β σ) := by
  obtain ⟨hσ, hsub_ge, hsub_le, _⟩ := mem_regionCPlus_iff.mp hp
  have hpS : (β, σ) ∈ regionSPlus α := mem_regionSPlus_iff.mpr ⟨hσ, hsub_ge⟩
  rintro ⟨x, θ⟩ ⟨hx, _⟩
  change unforcedRepeller α (β - σ) < x at hx
  rcases eq_or_lt_of_le hsub_ge with heq | hlt
  · rw [← heq, unforcedRepeller_neg_critParam hα] at hx
    exact Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hpS ⟨hx.le, mem_univ _⟩
  · have hlim := tendsto_iterate_unforcedMap_Ioi_repeller hα hlt hsub_le hx
    have hgt : critPt α < unforcedAttrPlus α (β - σ) := critPt_lt_unforcedAttrPlus hα hlt
    obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds hgt)).exists
    have hge : critPt α ≤ fiberIter α β σ θ N x :=
      hN.le.trans (iterate_unforcedMap_sub_le_fiberIter (by linarith) hσ θ N x)
    refine mem_basinOfAttraction_of_iterate_mem (N := N) ?_
    rw [skewMap_iterate]
    exact Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hpS ⟨hge, mem_univ _⟩

/-- **Proposition A.5(I) (`prop:App_full`)**, full-measure angle cylinder on $\mathrm{C}^+$: there
exists a Borel set $E \subseteq \mathbb{S}^1$ with $\mathbb{P}(E^c) = 0$ such that
$\mathbb{R} \times E \subseteq \mathcal{B}(\mathcal{A}^+_{\beta,\sigma})$. -/
theorem exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus {α β σ : ℝ}
    (hα : 1 < α) (hp : (β, σ) ∈ regionCPlus α) :
    ∃ E : Set Circle2Pi, MeasurableSet E ∧ circleProbMeasure Eᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ E ⊆ basinOfAttraction (skewMap α β σ) (upperAttr α β σ) := by
  obtain ⟨hσ, hsub_ge, _, hadd_gt⟩ := mem_regionCPlus_iff.mp hp
  have hpS : (β, σ) ∈ regionSPlus α := mem_regionSPlus_iff.mpr ⟨hσ, hsub_ge⟩
  have hlim0 : Tendsto (fun k : ℕ ↦ extFiberIterPos α β σ 0 k ⊥) atTop
      (𝓝 (unforcedAttrPlus α (β + σ))) := by
    refine (tendsto_iterate_unforcedMap_of_gt_critParam hα hadd_gt
      (extFiberMap α (β + σ) ⊥)).congr fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, extFiberIterPos_succ,
        iterate_fixed triplingMap_zero (k + 1), fiberMap_zero]
  have hgt : critPt α < unforcedAttrPlus α (β + σ) :=
    critPt_lt_unforcedAttrPlus hα (by linarith [critParam_pos hα])
  obtain ⟨K, hK⟩ := (hlim0.eventually (Ioi_mem_nhds hgt)).exists
  let U : Set Circle2Pi := {θ : Circle2Pi | critPt α < extFiberIterPos α β σ θ K ⊥}
  have hU_cont : Continuous (fun θ : Circle2Pi ↦ extFiberIterPos α β σ θ K ⊥) :=
    (continuous_extFiberIterPos_joint α K).comp
      ((continuous_const (y := (β, σ))).prodMk
        ((continuous_const (y := (⊥ : EReal))).prodMk continuous_id))
  have hUo : IsOpen U := isOpen_Ioi.preimage hU_cont
  have h0U : (0 : Circle2Pi) ∈ U := hK
  let E : Set Circle2Pi := ⋃ n : ℕ, (triplingMap^[n]) ⁻¹' U
  have hEo : IsOpen E := isOpen_iUnion fun n ↦ hUo.preimage (continuous_triplingMap.iterate n)
  have hE_ae : ∀ᵐ θ : Circle2Pi ∂circleProbMeasure, θ ∈ E := by
    filter_upwards [ae_denseRange_triplingMap_iterate] with θ hdense
    obtain ⟨_, hU_mem, ⟨n, rfl⟩⟩ := mem_closure_iff.mp (hdense 0) U hUo h0U
    exact mem_iUnion.mpr ⟨n, hU_mem⟩
  refine ⟨E, hEo.measurableSet, ae_iff.mp hE_ae, ?_⟩
  rintro ⟨x, θ⟩ ⟨_, hθE⟩
  obtain ⟨n, hnU⟩ := mem_iUnion.mp hθE
  have hge : critPt α ≤ fiberIter α β σ θ (n + (K + 1)) x := by
    rw [fiberIter_add]
    exact (le_of_lt hnU).trans (extFiberIterPos_bot_le_fiberIter (by linarith) β σ _ K _)
  refine mem_basinOfAttraction_of_iterate_mem (N := n + (K + 1)) ?_
  rw [skewMap_iterate]
  exact Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hpS ⟨hge, mem_univ _⟩

/-- On $\mathrm{C}^+$, the complement of $\mathcal{B}(\mathcal{A}^+_{\beta,\sigma})$ has measure $0$
under $\mathrm{Leb} \otimes \mathbb{P}$ (Section 3.1 / Proposition A.5(I)). -/
theorem prod_circleProbMeasure_compl_basinOfAttraction_upperAttr_eq_zero_of_regionCPlus
    {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionCPlus α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
      (basinOfAttraction (skewMap α β σ) (upperAttr α β σ))ᶜ = 0 := by
  obtain ⟨E, _, hE0, hsub⟩ :=
    exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus hα hp
  refine measure_mono_null (fun ⟨x, θ⟩ hx ↦ show (x, θ) ∈ (Set.univ : Set ℝ) ×ˢ Eᶜ from
    ⟨mem_univ x, fun hθ ↦ hx (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, hE0, mul_zero]

/-- On $\mathrm{C}^+$, the complement of $\mathcal{B}(\mathcal{A}^+_{\beta,\sigma})$ has Lebesgue
measure $0$ on $\mathbb{R} \times \mathbb{S}^1$ (Section 3.1 / Proposition A.5(I)). -/
theorem prod_volume_compl_basinOfAttraction_upperAttr_eq_zero_of_regionCPlus
    {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionCPlus α) :
    ((volume : Measure ℝ).prod (volume : Measure Circle2Pi))
      (basinOfAttraction (skewMap α β σ) (upperAttr α β σ))ᶜ = 0 := by
  obtain ⟨E, _, hE0, hsub⟩ :=
    exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus hα hp
  refine measure_mono_null (fun ⟨x, θ⟩ hx ↦ show (x, θ) ∈ (Set.univ : Set ℝ) ×ˢ Eᶜ from
    ⟨mem_univ x, fun hθ ↦ hx (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, circleProbMeasure_eq_zero_iff_volume.mp hE0, mul_zero]

private lemma unforced_iterate_bot_le_extFiberIterPos {α β σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ)
    (θ : Circle2Pi) (k : ℕ) :
    (unforcedMap α (β - σ))^[k] (extFiberMap α (β - σ) ⊥) ≤ extFiberIterPos α β σ θ k ⊥ := by
  induction k with
  | zero =>
    rw [iterate_zero, id_eq, extFiberIterPos_zero]
    exact extFiberMap_sub_le_extFiberMapθ hσ θ ⊥
  | succ k ih =>
    rw [iterate_succ_apply', extFiberIterPos_succ]
    exact ((strictMono_unforcedMap hα _).monotone ih).trans (unforcedMap_sub_le_fiberMap hσ _ _)

/-- On $\mathrm{B}^+$, the basin of attraction of $\mathcal{A}^+_{\beta,\sigma}$ is all of
$\mathbb{R} \times \mathbb{S}^1$. -/
theorem basinOfAttraction_upperAttr_eq_univ_of_regionBPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionBPlus α) :
    basinOfAttraction (skewMap α β σ) (upperAttr α β σ) = Set.univ := by
  obtain ⟨hσ, hgt_crit⟩ := mem_regionBPlus_iff.mp hp
  have hrel : -critParam α < β - σ := by linarith [critParam_pos hα]
  have hpS : (β, σ) ∈ regionSPlus α := mem_regionSPlus_iff.mpr ⟨hσ, hrel.le⟩
  have hlim := tendsto_iterate_unforcedMap_of_gt_critParam hα hgt_crit (extFiberMap α (β - σ) ⊥)
  obtain ⟨K, hK⟩ := (hlim.eventually (Ioi_mem_nhds (critPt_lt_unforcedAttrPlus hα hrel))).exists
  refine Set.eq_univ_of_forall fun ⟨x, θ⟩ ↦ ?_
  have hge : critPt α ≤ fiberIter α β σ θ (K + 1) x :=
    hK.le.trans ((unforced_iterate_bot_le_extFiberIterPos (by linarith) hσ θ K).trans
      (extFiberIterPos_bot_le_fiberIter (by linarith) β σ θ K x))
  refine mem_basinOfAttraction_of_iterate_mem (N := K + 1) ?_
  rw [skewMap_iterate]
  exact Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hpS ⟨hge, mem_univ _⟩

/-- **Proposition A.5(II) (`prop:App_full`)**: for every $(\beta, \sigma) \in \mathrm{B}^+$,
$\mathcal{A}^+_{\beta,\sigma}$ is a global attractor for $G_{\beta,\sigma}$. -/
theorem isGlobalAttractor_upperAttr_of_regionBPlus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionBPlus α) :
    IsGlobalAttractor (skewMap α β σ) (upperAttr α β σ) := by
  obtain ⟨hσ, hgt_crit⟩ := mem_regionBPlus_iff.mp hp
  exact ⟨isLocalAttractor_upperAttr hα hσ (by linarith [critParam_pos hα]),
    basinOfAttraction_upperAttr_eq_univ_of_regionBPlus hα hp⟩

/-- **Proposition A.5(I)** (lower branch on $\mathrm{C}^-$):
$(-\infty, r_{\beta+\sigma}) \times \mathbb{S}^1 \subseteq
\mathcal{B}(\mathcal{A}^-_{\beta,\sigma})$. -/
theorem Iio_unforcedRepeller_add_subset_basinOfAttraction_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionCMinus α) :
    Set.Iio (unforcedRepeller α (β + σ)) ×ˢ Set.univ ⊆
      basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) := by
  have hp' : (-β, σ) ∈ regionCPlus α := paramReflect_mem_regionCPlus_iff.mpr hp
  obtain ⟨_, _, hadd_ge, hadd_le⟩ := mem_regionCMinus_iff.mp hp
  rw [lowerAttr_def, basinOfAttraction_conjInvolution]
  rintro ⟨x, θ⟩ ⟨hx, _⟩
  change x < unforcedRepeller α (β + σ) at hx
  have hr_neg : unforcedRepeller α (-β - σ) < -x := by
    rw [show -β - σ = -(β + σ) by ring, unforcedRepeller_neg hα ⟨hadd_ge, hadd_le⟩]
    linarith
  exact ⟨(-x, θ + circlePi), Ioi_unforcedRepeller_sub_subset_basinOfAttraction_upperAttr hα hp'
    ⟨hr_neg, mem_univ _⟩, Prod.ext (neg_neg x) (by simp [conjInvolution_apply, add_assoc])⟩

/-- **Proposition A.5(I)** (lower branch on $\mathrm{C}^-$): there exists a Borel set
$E \subseteq \mathbb{S}^1$ with $\mathbb{P}(E^c) = 0$ such that
$\mathbb{R} \times E \subseteq \mathcal{B}(\mathcal{A}^-_{\beta,\sigma})$. -/
theorem exists_fullMeasure_prod_subset_basinOfAttraction_lowerAttr_of_regionCMinus {α β σ : ℝ}
    (hα : 1 < α) (hp : (β, σ) ∈ regionCMinus α) :
    ∃ E : Set Circle2Pi, MeasurableSet E ∧ circleProbMeasure Eᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ E ⊆ basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) := by
  have hp' : (-β, σ) ∈ regionCPlus α := paramReflect_mem_regionCPlus_iff.mpr hp
  obtain ⟨E', hE'_meas, hE'_zero, hE'_sub⟩ :=
    exists_fullMeasure_prod_subset_basinOfAttraction_upperAttr_of_regionCPlus hα hp'
  let E : Set Circle2Pi := (fun θ : Circle2Pi ↦ θ + circlePi) ⁻¹' E'
  have hE_meas : MeasurableSet E := hE'_meas.preimage (measurable_add_const circlePi)
  have hE_zero : circleProbMeasure Eᶜ = 0 := by
    change circleProbMeasure ((fun θ : Circle2Pi ↦ θ + circlePi) ⁻¹' E'ᶜ) = 0
    rw [measurePreserving_add_circlePi.measure_preimage hE'_meas.compl.nullMeasurableSet]
    exact hE'_zero
  refine ⟨E, hE_meas, hE_zero, ?_⟩
  rw [lowerAttr_def, basinOfAttraction_conjInvolution]
  rintro ⟨x, θ⟩ ⟨_, hθE⟩
  exact ⟨(-x, θ + circlePi), hE'_sub ⟨mem_univ (-x), hθE⟩,
    Prod.ext (neg_neg x) (by simp [conjInvolution_apply, add_assoc])⟩

/-- On $\mathrm{C}^-$, the complement of $\mathcal{B}(\mathcal{A}^-_{\beta,\sigma})$ has measure $0$
under $\mathrm{Leb} \otimes \mathbb{P}$ (Section 3.1 / Proposition A.5). -/
theorem prod_circleProbMeasure_compl_basinOfAttraction_lowerAttr_eq_zero_of_regionCMinus
    {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionCMinus α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
      (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ))ᶜ = 0 := by
  obtain ⟨E, _, hE0, hsub⟩ :=
    exists_fullMeasure_prod_subset_basinOfAttraction_lowerAttr_of_regionCMinus hα hp
  refine measure_mono_null (fun ⟨x, θ⟩ hx ↦ show (x, θ) ∈ (Set.univ : Set ℝ) ×ˢ Eᶜ from
    ⟨mem_univ x, fun hθ ↦ hx (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, hE0, mul_zero]

/-- On $\mathrm{C}^-$, the complement of $\mathcal{B}(\mathcal{A}^-_{\beta,\sigma})$ has Lebesgue
measure $0$ on $\mathbb{R} \times \mathbb{S}^1$ (Section 3.1 / Proposition A.5). -/
theorem prod_volume_compl_basinOfAttraction_lowerAttr_eq_zero_of_regionCMinus
    {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionCMinus α) :
    ((volume : Measure ℝ).prod (volume : Measure Circle2Pi))
      (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ))ᶜ = 0 := by
  obtain ⟨E, _, hE0, hsub⟩ :=
    exists_fullMeasure_prod_subset_basinOfAttraction_lowerAttr_of_regionCMinus hα hp
  refine measure_mono_null (fun ⟨x, θ⟩ hx ↦ show (x, θ) ∈ (Set.univ : Set ℝ) ×ˢ Eᶜ from
    ⟨mem_univ x, fun hθ ↦ hx (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, circleProbMeasure_eq_zero_iff_volume.mp hE0, mul_zero]

/-- On $\mathrm{B}^-$, the basin of attraction of $\mathcal{A}^-_{\beta,\sigma}$ is all of
$\mathbb{R} \times \mathbb{S}^1$. -/
theorem basinOfAttraction_lowerAttr_eq_univ_of_regionBMinus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionBMinus α) :
    basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) = Set.univ := by
  have hp' : (-β, σ) ∈ regionBPlus α := paramReflect_mem_regionBPlus_iff.mpr hp
  rw [lowerAttr_def, basinOfAttraction_conjInvolution,
    basinOfAttraction_upperAttr_eq_univ_of_regionBPlus hα hp', Set.image_univ,
    conjInvolution.surjective.range_eq]

/-- **Proposition A.5(II)** (lower branch): for every $(\beta, \sigma) \in \mathrm{B}^-$,
$\mathcal{A}^-_{\beta,\sigma}$ is a global attractor for $G_{\beta,\sigma}$. -/
theorem isGlobalAttractor_lowerAttr_of_regionBMinus {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionBMinus α) :
    IsGlobalAttractor (skewMap α β σ) (lowerAttr α β σ) := by
  obtain ⟨hσ, hlt_crit⟩ := mem_regionBMinus_iff.mp hp
  exact ⟨isLocalAttractor_lowerAttr hα hσ (by linarith [critParam_pos hα]),
    basinOfAttraction_lowerAttr_eq_univ_of_regionBMinus hα hp⟩

end Papers.arxiv_2405_11680
