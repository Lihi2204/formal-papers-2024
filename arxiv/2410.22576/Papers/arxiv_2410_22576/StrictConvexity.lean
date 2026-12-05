module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.MeasureTheory.Group.SteinhausWeil
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Topology.Bases
public import Papers.arxiv_2410_22576.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration
public import TauCeti.MeasureTheory.OptimalTransport.MeasurableSelection
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Section 2: The Set of Strict Convexity and Strictly Convex Costs

This module formalizes Section 2 (`main.tex` lines 212–315) of Guoxi Liu, Mattia Magnabosco, and
Yicheng Xia, *On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$*
(`arXiv:2410.22576v1`).

## Main declarations

- **Shifted disintegration kernel and correlation measure**: `shiftedCondKernel`,
  `shiftedCondKernel_apply`, `mem_support_shiftedCondKernel_iff`, `shiftedPairMeasure`, and
  `shiftedPairMeasure_prod`.
- **Lebesgue density point shift lemma**: `exists_mem_inter_densityPoints_of_volume_pos`,
  `exists_shift_mem_inter_ball_of_mem_densityPoints`, and
  `exists_densityPoint_and_shift_mem_inter_ball`.
- **Strict-convexity-set null theorem**:
  `measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero` and
  `shiftedPairMeasure_strictConvexitySet_eq_zero`.
- **Uniqueness and Monge map criteria**: `existsUnique_and_isInducedByMap_of_convex`,
  `isInducedByMap_of_ae_subsingleton_support_shiftedCondKernel`,
  `existsUnique_optimalPlans_and_isInducedByMap_of_strictConvexOn`,
  `exists_isKantorovichOptimalTransportMap_of_strictConvexOn`,
  `strictConvexOn_univ_seminorm_rpow`, `transportCost_seminorm_rpow_ne_top_of_lintegral_ne_top`,
  `transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment`,
  `existsUnique_optimalPlans_and_isInducedByMap_of_isStrictlyConvexNorm_rpow`, and
  `exists_isKantorovichOptimalTransportMap_of_isStrictlyConvexNorm_rpow`.

## Source correspondence

- **Section 2 (`main.tex` lines 231–286, Theorem 2.3 `\label{theorem: StrictlyConvexCase}`)**:
  `shiftedCondKernel`, `shiftedPairMeasure`,
  `measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero`, and
  `shiftedPairMeasure_strictConvexitySet_eq_zero`.
- **Section 2 (`main.tex` lines 290–304, Corollary 2.4 `\label{cor:strictconv}`)**:
  `existsUnique_optimalPlans_and_isInducedByMap_of_strictConvexOn` and
  `exists_isKantorovichOptimalTransportMap_of_strictConvexOn`.
- **Section 2 (`main.tex` lines 308–314, Corollary 2.5 and Remark 2.6)**:
  `strictConvexOn_univ_seminorm_rpow`, `transportCost_seminorm_rpow_ne_top_of_lintegral_ne_top`,
  `transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment`,
  `existsUnique_optimalPlans_and_isInducedByMap_of_isStrictlyConvexNorm_rpow`, and
  `exists_isKantorovichOptimalTransportMap_of_isStrictlyConvexNorm_rpow`.

## Formalization Notes

- None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_22576

/-! ### 1. Shifted Disintegration Kernel $\tilde{\pi}_z$ and Measure $\gamma$ -/

/-- The shifted disintegration probability measure $\tilde{\pi}_z$ of a finite plan $\pi$ on
$\mathbb{R}^N \times \mathbb{R}^N$, defined by $\tilde{\pi}_z(B) = \pi_z(B + z)$. -/
def shiftedCondKernel {N : ℕ} (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    (z : Euclid N) : Measure (Euclid N) :=
  (π.condKernel z).map (fun w ↦ w - z)

lemma shiftedCondKernel_def {N : ℕ} (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    (z : Euclid N) :
    shiftedCondKernel π z = (π.condKernel z).map (fun w ↦ w - z) := by
  rfl

/-- The preimage of $B \subseteq \mathbb{R}^N$ under $w \mapsto w - z$ coincides with the
translate $B + z = (w \mapsto w + z)'' B$. -/
theorem preimage_sub_const_eq_image_add_const {N : ℕ} (z : Euclid N) (B : Set (Euclid N)) :
    (fun w ↦ w - z) ⁻¹' B = (fun w ↦ w + z) '' B := by
  ext w
  simp only [mem_preimage, mem_image]
  exact ⟨fun hw ↦ ⟨w - z, hw, sub_add_cancel w z⟩,
    fun ⟨u, hu, huw⟩ ↦ huw ▸ (add_sub_cancel_right u z).symm ▸ hu⟩

/-- Evaluation of $\tilde{\pi}_z$ via preimage under $w \mapsto w - z$. -/
theorem shiftedCondKernel_apply_preimage {N : ℕ} (π : Measure (Euclid N × Euclid N))
    [IsFiniteMeasure π] (z : Euclid N) (B : Set (Euclid N)) :
    shiftedCondKernel π z B = π.condKernel z ((fun w ↦ w - z) ⁻¹' B) := by
  change ((π.condKernel z).map (Homeomorph.subRight z).toMeasurableEquiv) B = _
  exact MeasurableEquiv.map_apply _ B

/-- Evaluation of $\tilde{\pi}_z$ on any subset $B \subseteq \mathbb{R}^N$:
$\tilde{\pi}_z(B) = \pi_z(B + z)$. -/
@[simp, grind =]
theorem shiftedCondKernel_apply {N : ℕ} (π : Measure (Euclid N × Euclid N))
    [IsFiniteMeasure π] (z : Euclid N) (B : Set (Euclid N)) :
    shiftedCondKernel π z B = π.condKernel z ((fun w ↦ w + z) '' B) := by
  rw [shiftedCondKernel_apply_preimage, preimage_sub_const_eq_image_add_const]

/-- For every $z \in \mathbb{R}^N$, $\tilde{\pi}_z$ is a probability measure. -/
instance instIsProbabilityMeasureShiftedCondKernel {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π] (z : Euclid N) :
    IsProbabilityMeasure (shiftedCondKernel π z) :=
  ⟨by rw [shiftedCondKernel_apply_preimage, preimage_univ, measure_univ]⟩

/-- Evaluation of $\tilde{\pi}_z$ on an open ball $B_r(x)$:
$\tilde{\pi}_z(B_r(x)) = \pi_z(B_r(x + z))$. -/
theorem shiftedCondKernel_ball {N : ℕ} (π : Measure (Euclid N × Euclid N))
    [IsFiniteMeasure π] (z x : Euclid N) (r : ℝ) :
    shiftedCondKernel π z (Metric.ball x r) = π.condKernel z (Metric.ball (x + z) r) := by
  rw [shiftedCondKernel_apply_preimage]
  congr 1
  ext w
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_sub, add_comm z x]

/-- Characterization of the topological support of $\tilde{\pi}_z$:
$x \in \mathrm{supp}\,\tilde{\pi}_z \iff x + z \in \mathrm{supp}\,\pi_z$. -/
theorem mem_support_shiftedCondKernel_iff {N : ℕ} (π : Measure (Euclid N × Euclid N))
    [IsFiniteMeasure π] (z x : Euclid N) :
    x ∈ (shiftedCondKernel π z).support ↔ x + z ∈ (π.condKernel z).support := by
  rw [Metric.nhds_basis_ball.mem_measureSupport, Metric.nhds_basis_ball.mem_measureSupport]
  simp only [shiftedCondKernel_ball]

/-- Measurability of $z \mapsto \tilde{\pi}_z(B \cap (\Gamma_z - z))$ for Borel sets
$B \subseteq \mathbb{R}^N$ and $\Gamma \subseteq \mathbb{R}^N \times \mathbb{R}^N$. -/
theorem measurable_shiftedCondKernel_inter_section {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    {B : Set (Euclid N)} {Γ : Set (Euclid N × Euclid N)}
    (hB : MeasurableSet B) (hΓ : MeasurableSet Γ) :
    Measurable (fun z ↦ shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ})) := by
  have heq : (fun z ↦ shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ})) =
      fun z ↦ π.condKernel z
        (Prod.mk z ⁻¹' {p : Euclid N × Euclid N | p.2 - p.1 ∈ B ∧ p ∈ Γ}) := by
    ext z
    rw [shiftedCondKernel_apply_preimage]
    congr 1
    ext w
    simp [add_sub_cancel]
  rw [heq]
  exact Kernel.measurable_kernel_prodMk_left (((measurable_snd.sub measurable_fst) hB).inter hΓ)

/-- Measurability of $z \mapsto \tilde{\pi}_z(B)$ for any Borel set $B \subseteq \mathbb{R}^N$. -/
theorem measurable_shiftedCondKernel_apply {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    {B : Set (Euclid N)} (hB : MeasurableSet B) :
    Measurable (fun z ↦ shiftedCondKernel π z B) := by
  simpa using measurable_shiftedCondKernel_inter_section π hB MeasurableSet.univ

/-- The map $z \mapsto \tilde{\pi}_z$ is measurable into the Giry monad `Measure (Euclid N)`. -/
theorem measurable_shiftedCondKernel {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π] :
    Measurable (shiftedCondKernel π) :=
  Measure.measurable_of_measurable_coe _ fun _ hB ↦ measurable_shiftedCondKernel_apply π hB

/-- The map $z \mapsto \tilde{\pi}_z \times \tilde{\pi}_z$ is measurable into
`Measure (Euclid N × Euclid N)`. -/
theorem measurable_shiftedCondKernel_prod {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π] :
    Measurable (fun z ↦ (shiftedCondKernel π z).prod (shiftedCondKernel π z)) := by
  let κ : Kernel (Euclid N) (Euclid N) :=
    { toFun := shiftedCondKernel π
      measurable' := measurable_shiftedCondKernel π }
  have hκ : IsMarkovKernel κ := ⟨fun z ↦ instIsProbabilityMeasureShiftedCondKernel π z⟩
  let η : Kernel (Euclid N) (Euclid N × Euclid N) :=
    (κ ∥ₖ κ).comap (fun z ↦ (z, z)) (measurable_id.prodMk measurable_id)
  have hη : (fun z ↦ (shiftedCondKernel π z).prod (shiftedCondKernel π z)) = η := by
    ext z : 1
    simp [η, κ, Kernel.comap_apply, Kernel.parallelComp_apply]
  rw [hη]
  exact η.measurable

/-- The integrated product measure
$\gamma := \int_{\mathbb{R}^N} (\tilde{\pi}_z \times \tilde{\pi}_z) \, \mathrm{d}\mu(z)$
on $\mathbb{R}^N \times \mathbb{R}^N$. -/
def shiftedPairMeasure {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π] :
    Measure (Euclid N × Euclid N) :=
  μ.bind (fun z ↦ (shiftedCondKernel π z).prod (shiftedCondKernel π z))

lemma shiftedPairMeasure_def {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π] :
    shiftedPairMeasure μ π =
      μ.bind (fun z ↦ (shiftedCondKernel π z).prod (shiftedCondKernel π z)) := by
  rfl

/-- Evaluation of $\gamma$ on any Borel set $S \subseteq \mathbb{R}^N \times \mathbb{R}^N$. -/
theorem shiftedPairMeasure_apply {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    {S : Set (Euclid N × Euclid N)} (hS : MeasurableSet S) :
    shiftedPairMeasure μ π S =
      ∫⁻ z, ((shiftedCondKernel π z).prod (shiftedCondKernel π z)) S ∂μ :=
  Measure.bind_apply hS (measurable_shiftedCondKernel_prod π).aemeasurable

/-- Evaluation of $\gamma$ on a measurable product set $A \times B$:
$\gamma(A \times B) = \int_{\mathbb{R}^N} \tilde{\pi}_z(A) \tilde{\pi}_z(B) \,
\mathrm{d}\mu(z)$. -/
@[simp]
theorem shiftedPairMeasure_prod {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) [IsFiniteMeasure π]
    {A B : Set (Euclid N)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    shiftedPairMeasure μ π (A ×ˢ B) =
      ∫⁻ z, shiftedCondKernel π z A * shiftedCondKernel π z B ∂μ := by
  rw [shiftedPairMeasure_apply μ π (hA.prod hB)]
  simp only [Measure.prod_prod]

/-! ### 2. Lebesgue Density Point Shift Lemma -/

/-- Every subset $G \subseteq \mathbb{R}^N$ of positive Lebesgue measure contains a Lebesgue
density point of $G$. -/
theorem exists_mem_inter_densityPoints_of_volume_pos {N : ℕ} {G : Set (Euclid N)}
    (hpos : 0 < volume G) :
    ∃ zbar ∈ G, zbar ∈ MeasureTheory.densityPoints volume G := by
  have hae := MeasureTheory.ae_mem_densityPoints_of_mem (volume : Measure (Euclid N)) G
  have hnull : volume (G \ MeasureTheory.densityPoints volume G) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun z hz ↦ ?_) hae
    simp only [mem_ofPred_eq, not_imp]
    exact hz
  have hne : (G ∩ MeasureTheory.densityPoints volume G).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : G ⊆ G \ MeasureTheory.densityPoints volume G := fun z hz ↦
      ⟨hz, fun hdz ↦ Set.ext_iff.mp hemp z |>.mp ⟨hz, hdz⟩⟩
    exact hpos.ne' (measure_mono_null hsub hnull)
  rcases hne with ⟨zbar, hG, hdens⟩
  exact ⟨zbar, hG, hdens⟩

/-- Every subset $G \subseteq \mathbb{R}^N$ of positive $\mu$-measure for $\mu \ll \mathscr{L}^N$
contains a Lebesgue density point of $G$. -/
theorem exists_mem_inter_densityPoints_of_measure_pos {N : ℕ} {μ : Measure (Euclid N)}
    (hμ : μ ≪ (volume : Measure (Euclid N))) {G : Set (Euclid N)} (hpos : 0 < μ G) :
    ∃ zbar ∈ G, zbar ∈ MeasureTheory.densityPoints volume G := by
  refine exists_mem_inter_densityPoints_of_volume_pos (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
  exact hpos.ne' (hμ h0)

/-- **Lebesgue density point directional shift lemma**: if $G \subseteq \mathbb{R}^N$ is
Lebesgue null-measurable and $\bar{z}$ is a Lebesgue density point of $G$, then for every radius
$r > 0$, direction $\bar{v} \in \mathbb{R}^N$, and $\epsilon > 0$, there exist
$z \in G \cap B_r(\bar{z})$ and $\eta \in (0, \epsilon)$ such that
$z + \eta \bar{v} \in G \cap B_r(\bar{z})$. -/
theorem exists_shift_mem_inter_ball_of_mem_densityPoints {N : ℕ} {G : Set (Euclid N)}
    (hG : NullMeasurableSet G volume) {zbar : Euclid N}
    (hzbar : zbar ∈ MeasureTheory.densityPoints volume G) {r : ℝ} (hr : 0 < r)
    (vbar : Euclid N) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ G ∩ Metric.ball zbar r, ∃ η ∈ Ioo (0 : ℝ) ε,
      z + η • vbar ∈ G ∩ Metric.ball zbar r := by
  let E : Set (Euclid N) := G ∩ Metric.ball zbar r
  have hEm : NullMeasurableSet E volume :=
    hG.inter measurableSet_ball.nullMeasurableSet
  have hEpos : 0 < volume E :=
    MeasureTheory.measure_inter_ball_pos_of_mem_densityPoints hzbar hr
  have hEfin : volume E ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hnhds : E - E ∈ 𝓝 (0 : Euclid N) :=
    MeasureTheory.sub_mem_nhds_zero_of_nullMeasurableSet_addHaar_pos_ne_top
      volume hEm hEpos hEfin
  have hcont : Continuous (fun t : ℝ ↦ t • vbar) :=
    continuous_id.smul continuous_const
  have hpre : (fun t : ℝ ↦ t • vbar) ⁻¹' (E - E) ∈ 𝓝 (0 : ℝ) := by
    have h0 : (0 : ℝ) • vbar = 0 := zero_smul ℝ vbar
    exact hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hnhds)
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp hpre
  let η : ℝ := min (δ / 2) (ε / 2)
  have hη0 : 0 < η := lt_min (half_pos hδ0) (half_pos hε)
  have hηε : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hηδ : η ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
  obtain ⟨z₁, hz₁, z, hz, hdiff⟩ := Set.mem_sub.mp (hδsub hηδ)
  have hdiff' : z₁ - z = η • vbar := hdiff
  have hz₁_eq : z + η • vbar = z₁ := by
    rw [← hdiff', add_sub_cancel]
  exact ⟨z, hz, η, ⟨hη0, hηε⟩, hz₁_eq ▸ hz₁⟩

/-- Combined Lebesgue density point and shift extraction for a null-measurable set
$G \subseteq \mathbb{R}^N$ of positive Lebesgue measure. -/
theorem exists_densityPoint_and_shift_mem_inter_ball {N : ℕ} {G : Set (Euclid N)}
    (hG : NullMeasurableSet G volume) (hpos : 0 < volume G) {r : ℝ} (hr : 0 < r)
    (vbar : Euclid N) {ε : ℝ} (hε : 0 < ε) :
    ∃ zbar ∈ G ∩ MeasureTheory.densityPoints volume G,
      ∃ z ∈ G ∩ Metric.ball zbar r, ∃ η ∈ Ioo (0 : ℝ) ε,
        z + η • vbar ∈ G ∩ Metric.ball zbar r := by
  obtain ⟨zbar, hzG, hzd⟩ := exists_mem_inter_densityPoints_of_volume_pos hpos
  obtain ⟨z, hz, η, hη, hz'⟩ :=
    exists_shift_mem_inter_ball_of_mem_densityPoints hG hzd hr vbar hε
  exact ⟨zbar, ⟨hzG, hzd⟩, z, hz, η, hη, hz'⟩

/-! ### 3. Theorem 2.3 (`theorem: StrictlyConvexCase`) -/

/-- Local strict convexity neighborhood inequality: for any convex function
$h : \mathbb{R}^N \to \mathbb{R}$, any $(\bar{x}, \bar{y}) \in H_h$, and any
$\epsilon \in (0, 1)$, with $\bar{v} = \bar{x} - \bar{y}$ we have
$h(\bar{x} - \epsilon \bar{v}) - h(\bar{x}) < h(\bar{y}) - h(\bar{y} + \epsilon \bar{v})$,
and there exists $\delta > 0$ such that
$h(x - \epsilon \bar{v}) - h(x) < h(y) - h(y + \epsilon \bar{v})$
for all $(x, y) \in B_\delta(\bar{x}) \times B_\delta(\bar{y})$. -/
theorem exists_ball_sub_lt_sub_of_mem_strictConvexitySet {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) {xbar ybar : Euclid N}
    (hxy : (xbar, ybar) ∈ strictConvexitySet h) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x ∈ Metric.ball xbar δ, ∀ y ∈ Metric.ball ybar δ,
      h (x - ε • (xbar - ybar)) - h x < h y - h (y + ε • (xbar - ybar)) := by
  let vbar : Euclid N := xbar - ybar
  have hxy' := mk_mem_strictConvexitySet_iff.mp hxy
  have h1 : h (xbar - ε • vbar) < (1 - ε) * h xbar + ε * h ybar := by
    have h1' := hxy' (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hcomb : (1 - ε) • xbar + (1 - (1 - ε)) • ybar = xbar - ε • vbar := by
      simp only [vbar, sub_sub_cancel, sub_smul, smul_sub, one_smul]
      abel
    rw [hcomb, sub_sub_cancel] at h1'
    exact h1'
  have h2 : h (ybar + ε • vbar) < ε * h xbar + (1 - ε) * h ybar := by
    have h2' := hxy' ε hε
    have hcomb : ε • xbar + (1 - ε) • ybar = ybar + ε • vbar := by
      simp only [vbar, smul_sub, sub_smul, one_smul]
      abel
    rwa [hcomb] at h2'
  have hcenter : h (xbar - ε • vbar) - h xbar < h ybar - h (ybar + ε • vbar) := by
    linarith
  have hcont : Continuous h := continuous_of_convexOn_univ hh
  have hopen : IsOpen {p : Euclid N × Euclid N |
      h (p.1 - ε • vbar) - h p.1 < h p.2 - h (p.2 + ε • vbar)} :=
    isOpen_lt
      ((hcont.comp (continuous_fst.sub continuous_const)).sub (hcont.comp continuous_fst))
      ((hcont.comp continuous_snd).sub (hcont.comp (continuous_snd.add continuous_const)))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hopen (xbar, ybar) hcenter
  refine ⟨δ, hδ0, fun x hx y hy ↦ ?_⟩
  have hmem : (x, y) ∈ Metric.ball (xbar, ybar) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hx, Metric.mem_ball.mp hy⟩
  exact hδ hmem

/-- Convex rescaling from step $\epsilon > 0$ to step $\eta \in (0, \epsilon)$: if $h$ is
convex on $\mathbb{R}^N$, $0 < \eta < \epsilon$, and
$h(x - \epsilon \bar{v}) - h(x) < h(y) - h(y + \epsilon \bar{v})$, then
$h(y + \eta \bar{v}) + h(x - \eta \bar{v}) < h(x) + h(y)$. -/
theorem add_shift_lt_add_of_sub_lt_sub {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) {x y vbar : Euclid N} {ε η : ℝ}
    (hη0 : 0 < η) (hηε : η < ε)
    (hineq : h (x - ε • vbar) - h x < h y - h (y + ε • vbar)) :
    h (y + η • vbar) + h (x - η • vbar) < h x + h y := by
  have hε0 : 0 < ε := hη0.trans hηε
  let t : ℝ := η / ε
  have ht0 : 0 < t := div_pos hη0 hε0
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε0).mpr hηε.le)
  have ht_mul : t * ε = η := div_mul_cancel₀ η hε0.ne'
  have hcomb_y : t • (y + ε • vbar) + (1 - t) • y = y + η • vbar := by
    rw [smul_add, ← smul_assoc, smul_eq_mul, ht_mul, add_right_comm, ← add_smul,
      add_sub_cancel, one_smul]
  have hcomb_x : t • (x - ε • vbar) + (1 - t) • x = x - η • vbar := by
    rw [smul_sub, ← smul_assoc, smul_eq_mul, ht_mul, sub_eq_add_neg, add_right_comm,
      ← add_smul, add_sub_cancel, one_smul, ← sub_eq_add_neg]
  have hcvx_y := hh.2 (x := y + ε • vbar) (y := y) trivial trivial ht0.le ht1 (by ring)
  have hcvx_x := hh.2 (x := x - ε • vbar) (y := x) trivial trivial ht0.le ht1 (by ring)
  rw [hcomb_y, smul_eq_mul, smul_eq_mul] at hcvx_y
  rw [hcomb_x, smul_eq_mul, smul_eq_mul] at hcvx_x
  nlinarith

/-- If $\pi$ is concentrated on a Borel $c$-cyclically monotone set $\Gamma$ for
$c(x, y) = \mathrm{ENNReal.ofReal}(h(y - x))$ with $h \ge 0$ convex, and
$B_1, B_2 \subseteq \mathbb{R}^N$ are Borel sets on which
$h(x - \epsilon \bar{v}) - h(x) < h(y) - h(y + \epsilon \bar{v})$ holds for some
$\epsilon > 0$ and $\bar{v} \in \mathbb{R}^N$, then
$F = \{z \in \mathbb{R}^N \colon \tilde{\pi}_z(B_1) > 0 \wedge \tilde{\pi}_z(B_2) > 0\}$ has
$\mu(F) = 0$. -/
theorem measure_pos_shiftedCondKernel_inter_eq_zero {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : TauCeti.IsCoupling π μ ν)
    {Γ : Set (Euclid N × Euclid N)} (hΓm : MeasurableSet Γ)
    (hΓc : TauCeti.IsCyclicallyMonotone
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) Γ)
    (hπΓ : π Γᶜ = 0)
    {B₁ B₂ : Set (Euclid N)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {vbar : Euclid N} {ε : ℝ} (hε : 0 < ε)
    (hineq : ∀ x ∈ B₁, ∀ y ∈ B₂, h (x - ε • vbar) - h x < h y - h (y + ε • vbar)) :
    μ {z : Euclid N | 0 < shiftedCondKernel π z B₁ ∧ 0 < shiftedCondKernel π z B₂} = 0 := by
  let F : Set (Euclid N) :=
    {z : Euclid N | 0 < shiftedCondKernel π z B₁ ∧ 0 < shiftedCondKernel π z B₂}
  let G : Set (Euclid N) :=
    {z : Euclid N |
      0 < shiftedCondKernel π z (B₁ ∩ {u | (z, z + u) ∈ Γ}) ∧
      0 < shiftedCondKernel π z (B₂ ∩ {u | (z, z + u) ∈ Γ})}
  have hGm : MeasurableSet G :=
    (measurableSet_lt measurable_const (measurable_shiftedCondKernel_inter_section π hB₁ hΓm)).inter
      (measurableSet_lt measurable_const (measurable_shiftedCondKernel_inter_section π hB₂ hΓm))
  have haeΓ : ∀ᵐ z ∂μ, ∀ᵐ w ∂(π.condKernel z), (z, w) ∈ Γ := by
    have hπ_ae : ∀ᵐ p ∂π, p ∈ Γ := ae_iff.mpr hπΓ
    rw [← hπ.compProd_condKernel] at hπ_ae
    exact Measure.ae_ae_of_ae_compProd hπ_ae
  have hFG : F ≤ᵐ[μ] G := by
    filter_upwards [haeΓ] with z hz hFz
    have hcompl_zero : shiftedCondKernel π z {u | (z, z + u) ∈ Γ}ᶜ = 0 := by
      rw [shiftedCondKernel_apply_preimage]
      refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hz)
      simpa [add_sub_cancel] using hw
    have hinter_eq (B : Set (Euclid N)) :
        shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) = shiftedCondKernel π z B := by
      refine le_antisymm (measure_mono inter_subset_left) ?_
      calc shiftedCondKernel π z B
          ≤ shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) +
              shiftedCondKernel π z {u | (z, z + u) ∈ Γ}ᶜ := by
            refine (measure_mono fun u hu ↦ ?_).trans (measure_union_le _ _)
            by_cases huΓ : (z, z + u) ∈ Γ
            · exact Or.inl ⟨hu, huΓ⟩
            · exact Or.inr huΓ
        _ = shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) := by rw [hcompl_zero, add_zero]
    change 0 < shiftedCondKernel π z (B₁ ∩ {u | (z, z + u) ∈ Γ}) ∧
      0 < shiftedCondKernel π z (B₂ ∩ {u | (z, z + u) ∈ Γ})
    rw [hinter_eq B₁, hinter_eq B₂]
    exact hFz
  suffices hG0 : μ G = 0 from measure_mono_null_ae hFG hG0
  by_contra hGpos
  have hGvol : 0 < volume G :=
    pos_iff_ne_zero.mpr fun h0 ↦ hGpos (hμ h0)
  obtain ⟨zbar, -, z, ⟨hzG, -⟩, η, ⟨hη0, hηε⟩, hz'G, -⟩ :=
    exists_densityPoint_and_shift_mem_inter_ball hGm.nullMeasurableSet hGvol
      zero_lt_one vbar hε
  obtain ⟨x, hxB₁, hzxΓ⟩ := nonempty_of_measure_ne_zero hzG.1.ne'
  obtain ⟨y, hyB₂, hzyΓ⟩ := nonempty_of_measure_ne_zero hz'G.2.ne'
  have hlt : h (y + η • vbar) + h (x - η • vbar) < h x + h y :=
    add_shift_lt_add_of_sub_lt_sub hh hη0 hηε (hineq x hxB₁ y hyB₂)
  have hΓ_real : TauCeti.IsCyclicallyMonotone
      (fun p : Euclid N × Euclid N ↦ h (p.2 - p.1)) Γ :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff (fun p ↦ hnn (p.2 - p.1))).mp hΓc
  have hmono := hΓ_real.add_le_add_swap hzxΓ hzyΓ
  have h1 : (z + x) - z = x := add_sub_cancel_left z x
  have h2 : (z + η • vbar + y) - (z + η • vbar) = y := add_sub_cancel_left (z + η • vbar) y
  have h3 : (z + η • vbar + y) - z = y + η • vbar := by abel
  have h4 : (z + x) - (z + η • vbar) = x - η • vbar := by abel
  rw [h1, h2, h3, h4] at hmono
  linarith

/-- Let $h : \mathbb{R}^N \to [0, \infty)$ be a convex function and consider the cost function
$c(x, y) = h(y - x)$. Let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ be Borel probability measures
on $\mathbb{R}^N$ such that $\mu \ll \mathscr{L}^N$ and $\mathscr{C}(\mu, \nu) < \infty$. Let
$\pi \in \mathrm{OptPlans}_c(\mu, \nu)$ be an optimal transport plan. Then the set
$$E = \{z \in \mathbb{R}^N \colon \exists x, y \in \mathrm{supp}\,\tilde{\pi}_z
  \text{ such that } (x, y) \in H_h\}$$
has zero $\mu$-measure. -/
theorem measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero {N : ℕ}
    {h : Euclid N → ℝ} (hh : ConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : π ∈ optimalPlans
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν) :
    μ {z : Euclid N |
      ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support,
          (x, y) ∈ strictConvexitySet h} = 0 := by
  have hπ_opt : TauCeti.IsOptimalCoupling
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν :=
    mem_optimalPlans_iff.mp hπ
  let c : Euclid N × Euclid N → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (h (z.2 - z.1))
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp
      ((continuous_of_convexOn_univ hh).comp (continuous_snd.sub continuous_fst))
  obtain ⟨Γ, hΓm, hΓc, hπΓ⟩ :=
    exists_isCyclicallyMonotone_of_mem_optimalPlans hc_cont.lowerSemicontinuous hπ
      (hπ_opt.lintegral_eq ▸ hfin)
  let ε : ℝ := 1 / 4
  have hε0 : 0 < ε := by norm_num
  have hεIoo : ε ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hex_δ (p : Euclid N × Euclid N) :
      ∃ δ > 0, p ∈ strictConvexitySet h →
        ∀ x ∈ Metric.ball p.1 δ, ∀ y ∈ Metric.ball p.2 δ,
          h (x - ε • (p.1 - p.2)) - h x < h y - h (y + ε • (p.1 - p.2)) := by
    by_cases hp : p ∈ strictConvexitySet h
    · obtain ⟨δ, hδ0, hδ⟩ := exists_ball_sub_lt_sub_of_mem_strictConvexitySet hh hp hεIoo
      exact ⟨δ, hδ0, fun _ ↦ hδ⟩
    · exact ⟨1, zero_lt_one, fun hp' ↦ absurd hp' hp⟩
  choose δ hδ0 hδ_ineq using hex_δ
  let U (p : Euclid N × Euclid N) : Set (Euclid N × Euclid N) :=
    Metric.ball p.1 (δ p) ×ˢ Metric.ball p.2 (δ p)
  have hU_nhds (p : Euclid N × Euclid N) (_ : p ∈ strictConvexitySet h) :
      U p ∈ 𝓝[strictConvexitySet h] p :=
    mem_nhdsWithin_of_mem_nhds
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (hδ0 p), Metric.mem_ball_self (hδ0 p)⟩)
  obtain ⟨t, htsub, ht_count, hcov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hU_nhds
  let F (p : Euclid N × Euclid N) : Set (Euclid N) :=
    {z : Euclid N |
      0 < shiftedCondKernel π z (Metric.ball p.1 (δ p)) ∧
      0 < shiftedCondKernel π z (Metric.ball p.2 (δ p))}
  have hF_zero (p : Euclid N × Euclid N) (hp : p ∈ t) : μ (F p) = 0 :=
    measure_pos_shiftedCondKernel_inter_eq_zero hh hnn hμ hπ_opt.toIsCoupling hΓm hΓc hπΓ
      measurableSet_ball measurableSet_ball hε0 (hδ_ineq p (htsub hp))
  have hsub : {z : Euclid N |
      ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support,
          (x, y) ∈ strictConvexitySet h} ⊆ ⋃ p ∈ t, F p := by
    rintro z ⟨x, hx, y, hy, hxy⟩
    obtain ⟨p, hpt, hxp, hyp⟩ := mem_iUnion₂.mp (hcov hxy)
    refine mem_iUnion₂.mpr ⟨p, hpt, ?_, ?_⟩
    · exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.isOpen_ball.mem_nhds hxp)
    · exact (Measure.mem_support_iff_forall y).mp hy _ (Metric.isOpen_ball.mem_nhds hyp)
  exact measure_mono_null hsub ((measure_biUnion_null_iff ht_count).mpr hF_zero)

/-- Under the assumptions that $h : \mathbb{R}^N \to [0, \infty)$ is convex,
$\mu \ll \mathscr{L}^N$, $\mathscr{C}(\mu, \nu) < \infty$, and
$\pi \in \mathrm{OptPlans}_c(\mu, \nu)$ for $c(x, y) = h(y - x)$, the correlation measure
$\gamma = \int (\tilde{\pi}_z \times \tilde{\pi}_z) \, \mathrm{d}\mu(z)$ assigns zero mass
to $H_h$. -/
theorem shiftedPairMeasure_strictConvexitySet_eq_zero {N : ℕ}
    {h : Euclid N → ℝ} (hh : ConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : π ∈ optimalPlans
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν) :
    shiftedPairMeasure μ π (strictConvexitySet h) = 0 := by
  have hE :=
    measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero hh hnn hμ hfin hπ
  have hm : Measurable (fun z : Euclid N ↦
      ((shiftedCondKernel π z).prod (shiftedCondKernel π z)) (strictConvexitySet h)) :=
    (Measure.measurable_coe (isOpen_strictConvexitySet hh).measurableSet).comp
      (measurable_shiftedCondKernel_prod π)
  rw [shiftedPairMeasure_apply μ π (isOpen_strictConvexitySet hh).measurableSet,
    lintegral_eq_zero_iff hm]
  have hE_ae : ∀ᵐ z ∂μ, z ∉ {z : Euclid N |
      ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support,
          (x, y) ∈ strictConvexitySet h} :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hE)
  filter_upwards [hE_ae] with z hz
  have hdisj :
      strictConvexitySet h ⊆
        ((shiftedCondKernel π z).support ×ˢ (shiftedCondKernel π z).support)ᶜ := by
    rintro ⟨x, y⟩ hxy ⟨hx, hy⟩
    exact hz ⟨x, hx, y, hy, hxy⟩
  refine measure_mono_null hdisj ?_
  have hsub :
      ((shiftedCondKernel π z).support ×ˢ (shiftedCondKernel π z).support)ᶜ ⊆
        ((shiftedCondKernel π z).supportᶜ ×ˢ univ) ∪
          (univ ×ˢ (shiftedCondKernel π z).supportᶜ) := by
    rintro ⟨x, y⟩ hnot
    by_cases hx : x ∈ (shiftedCondKernel π z).support
    · exact Or.inr ⟨trivial, fun hy ↦ hnot ⟨hx, hy⟩⟩
    · exact Or.inl ⟨hx, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
    simp [Measure.prod_prod]

/-! ### 4. General Uniqueness & Map-Induction Criteria, Corollaries 2.4 & 2.5, and Remark 2.6 -/

/-- If for $\mu$-almost every $z \in \mathbb{R}^N$ the support of $\tilde{\pi}_z$ contains at most
one element, then for $\mu$-almost every $z \in \mathbb{R}^N$ the disintegration measure $\pi_z$ is
a Dirac delta measure. -/
theorem ae_exists_condKernel_eq_dirac_of_ae_subsingleton_support_shiftedCondKernel {N : ℕ}
    {μ : Measure (Euclid N)} {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hsub : ∀ᵐ z ∂μ, (shiftedCondKernel π z).support.Subsingleton) :
    ∀ᵐ z ∂μ, ∃ w : Euclid N, π.condKernel z = Measure.dirac w := by
  filter_upwards [hsub] with z hz
  have hne : (shiftedCondKernel π z).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero (shiftedCondKernel π z))
  obtain ⟨u, hu⟩ := hne
  refine ⟨u + z, ?_⟩
  have hsub_cond : (π.condKernel z).support ⊆ ({u + z} : Finset (Euclid N)) := by
    intro w hw
    have hw' : w - z ∈ (shiftedCondKernel π z).support := by
      rw [mem_support_shiftedCondKernel_iff, sub_add_cancel]
      exact hw
    rw [Finset.mem_coe, Finset.mem_singleton, ← hz hw' hu, sub_add_cancel]
  have hsupp_ae : ∀ᵐ w ∂(π.condKernel z), w ∈ (π.condKernel z).support :=
    Measure.support_mem_ae
  have hae : ∀ᵐ w ∂(π.condKernel z), w ∈ ({u + z} : Finset (Euclid N)) := by
    filter_upwards [hsupp_ae] with w hw
    exact hsub_cond hw
  rw [Measure.ae_mem_finset_iff, Finset.sum_singleton] at hae
  have h1 : π.condKernel z {u + z} = 1 := by
    simpa using (congrArg (fun m : Measure (Euclid N) ↦ m univ) hae).symm
  rw [hae, h1, one_smul]

/-- If $\pi \in \mathsf{Adm}(\mu, \nu)$ and for $\mu$-almost every $z \in \mathbb{R}^N$ the
support of $\tilde{\pi}_z$ is a subsingleton, then $\pi$ is induced by a measurable transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$. -/
theorem isInducedByMap_of_ae_subsingleton_support_shiftedCondKernel {N : ℕ}
    {μ ν : Measure (Euclid N)} {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : TauCeti.IsCoupling π μ ν)
    (hsub : ∀ᵐ z ∂μ, (shiftedCondKernel π z).support.Subsingleton) :
    IsInducedByMap μ π := by
  obtain ⟨T, hTm, -, hπT⟩ :=
    hπ.exists_graphPlan_of_ae_exists_condKernel_eq_dirac
      (ae_exists_condKernel_eq_dirac_of_ae_subsingleton_support_shiftedCondKernel hsub)
  exact isInducedByMap_iff.mpr ⟨T, hTm.aemeasurable, hπT⟩

/-- Midpoint uniqueness criterion: if a nonempty set $K$ of transport plans with first marginal
$\mu$ is closed under midpoints $(\pi_1 + \pi_2) / 2$ and every plan in $K$ is induced by a map
from $\mu$, then $K$ has a unique element and it is induced by a map. -/
theorem existsUnique_and_isInducedByMap_of_convex {N : ℕ}
    {μ : Measure (Euclid N)} {K : Set (Measure (Euclid N × Euclid N))}
    (hK_ne : K.Nonempty)
    (hK_mid : ∀ π₁ ∈ K, ∀ π₂ ∈ K, (1 / 2 : ℝ≥0∞) • π₁ + (1 / 2 : ℝ≥0∞) • π₂ ∈ K)
    (hK_map : ∀ π ∈ K, IsInducedByMap μ π) :
    (∃! π, π ∈ K) ∧ ∀ π ∈ K, IsInducedByMap μ π := by
  refine ⟨?_, hK_map⟩
  obtain ⟨π₀, hπ₀⟩ := hK_ne
  refine ⟨π₀, hπ₀, fun π₁ hπ₁ ↦ ?_⟩
  obtain ⟨T₁, hT₁, hπ₁_eq⟩ := isInducedByMap_iff.mp (hK_map π₁ hπ₁)
  obtain ⟨T₀, hT₀, hπ₀_eq⟩ := isInducedByMap_iff.mp (hK_map π₀ hπ₀)
  have hmid_mem : (1 / 2 : ℝ≥0∞) • π₁ + (1 / 2 : ℝ≥0∞) • π₀ ∈ K :=
    hK_mid π₁ hπ₁ π₀ hπ₀
  obtain ⟨T, hT, hmid_eq⟩ := isInducedByMap_iff.mp (hK_map _ hmid_mem)
  have hae : ∀ᵐ z ∂(TauCeti.graphPlan T μ), z.2 = T z.1 :=
    TauCeti.ae_snd_eq_graphPlan hT
  rw [← hmid_eq] at hae
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hae_add := ae_add_measure_iff.mp hae
  have hae₁ : ∀ᵐ z ∂(TauCeti.graphPlan T₁ μ), z.2 = T z.1 := by
    rw [← hπ₁_eq, ae_iff]
    have h0 := ae_iff.mp hae_add.1
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hhalf_ne
  have hae₀ : ∀ᵐ z ∂(TauCeti.graphPlan T₀ μ), z.2 = T z.1 := by
    rw [← hπ₀_eq, ae_iff]
    have h0 := ae_iff.mp hae_add.2
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hhalf_ne
  have hT₁_eq : T₁ =ᵐ[μ] T := (TauCeti.ae_snd_eq_graphPlan_iff hT₁).mp hae₁
  have hT₀_eq : T₀ =ᵐ[μ] T := (TauCeti.ae_snd_eq_graphPlan_iff hT₀).mp hae₀
  rw [hπ₁_eq, hπ₀_eq]
  exact TauCeti.graphPlan_congr (hT₁_eq.trans hT₀_eq.symm)

/-- Every optimal transport plan for a strictly convex cost $c(x, y) = h(y - x)$ is induced by a
map when $\mu \ll \mathscr{L}^N$ and $\mathscr{C}(\mu, \nu) < \infty$. -/
theorem isInducedByMap_of_strictConvexOn {N : ℕ} {h : Euclid N → ℝ}
    (hh : StrictConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ optimalPlans
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν) :
    IsInducedByMap μ π := by
  have hπ_opt : TauCeti.IsOptimalCoupling
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν :=
    mem_optimalPlans_iff.mp hπ
  have : IsProbabilityMeasure π := hπ_opt.toIsCoupling.isProbabilityMeasure
  have hE :=
    measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero
      hh.convexOn hnn hμ hfin hπ
  rw [strictConvexitySet_eq_offDiag_of_strictConvexOn hh] at hE
  have hE_ae : ∀ᵐ z ∂μ, z ∉ {z : Euclid N |
      ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support,
          (x, y) ∈ {p : Euclid N × Euclid N | p.1 ≠ p.2}} :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hE)
  refine isInducedByMap_of_ae_subsingleton_support_shiftedCondKernel hπ_opt.toIsCoupling ?_
  filter_upwards [hE_ae] with z hz x hx y hy
  by_contra hne
  exact hz ⟨x, hx, y, hy, hne⟩

/-- Let $h : \mathbb{R}^N \to [0, \infty)$ be a strictly convex function and consider
$c(x, y) = h(y - x)$. Let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ be Borel probability measures
on $\mathbb{R}^N$ such that $\mu \ll \mathscr{L}^N$ and $\mathscr{C}(\mu, \nu) < \infty$. Then
$\mathrm{OptPlans}_c(\mu, \nu)$ has a unique element and it is induced by a map. -/
theorem existsUnique_optimalPlans_and_isInducedByMap_of_strictConvexOn {N : ℕ}
    {h : Euclid N → ℝ} (hh : StrictConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))
    (∃! π, π ∈ optimalPlans c μ ν) ∧ ∀ π ∈ optimalPlans c μ ν, IsInducedByMap μ π := by
  intro c
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp
      ((continuous_of_convexOn_univ hh.convexOn).comp (continuous_snd.sub continuous_fst))
  have hne : (optimalPlans c μ ν).Nonempty := by
    obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_cont.lowerSemicontinuous
    exact ⟨π, mem_optimalPlans_iff.mpr hπ⟩
  refine existsUnique_and_isInducedByMap_of_convex hne (fun π₁ hπ₁ π₂ hπ₂ ↦ ?_)
    (fun π hπ ↦ isInducedByMap_of_strictConvexOn hh hnn hμ hfin hπ)
  have hπ₁' := mem_optimalPlans_iff.mp hπ₁
  have hπ₂' := mem_optimalPlans_iff.mp hπ₂
  have hmid := hπ₁'.smul_add_smul hπ₂' (a := (1 / 2 : ℝ≥0)) (b := (1 / 2 : ℝ≥0)) (by norm_num)
  have hsmul (σ : Measure (Euclid N × Euclid N)) :
      ((1 / 2 : ℝ≥0) • σ) = ((1 / 2 : ℝ≥0∞) • σ) := by
    ext s _
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * σ s = (1 / 2 : ℝ≥0∞) * σ s
    norm_num
  rw [hsmul π₁, hsmul π₂] at hmid
  exact mem_optimalPlans_iff.mpr hmid

/-- Existence of a Borel measurable optimal transport map solving the Monge problem for a
strictly convex translation-invariant cost $c(x, y) = h(y - x)$ when $\mu \ll \mathscr{L}^N$
and $\mathscr{C}(\mu, \nu) < \infty$. -/
theorem exists_isKantorovichOptimalTransportMap_of_strictConvexOn {N : ℕ}
    {h : Euclid N → ℝ} (hh : StrictConvexOn ℝ univ h) (hnn : ∀ x, 0 ≤ h x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (h (z.2 - z.1))
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  intro c
  have hc_meas : Measurable c :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_of_convexOn_univ hh.convexOn).comp
        (continuous_snd.sub continuous_fst))).measurable
  obtain ⟨⟨π, hπ, -⟩, hmap⟩ :=
    existsUnique_optimalPlans_and_isInducedByMap_of_strictConvexOn hh hnn hμ hfin
  obtain ⟨T, hTm, -, hTopt⟩ :=
    exists_isKantorovichOptimalTransportMap_of_isInducedByMap hc_meas hπ (hmap π hπ)
  exact ⟨T, hTm, hTopt⟩

/-- If $p_{\mathrm{norm}}$ is a strictly convex norm on $\mathbb{R}^N$ and $1 < p < \infty$,
then $z \mapsto p_{\mathrm{norm}}(z)^p$ is strictly convex on $\mathbb{R}^N$. -/
theorem strictConvexOn_univ_seminorm_rpow {N : ℕ} {p_norm : Seminorm ℝ (Euclid N)}
    (hp_norm : IsStrictlyConvexNorm p_norm) {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun z : Euclid N ↦ p_norm z ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  change p_norm (a • x + b • y) ^ p < a * p_norm x ^ p + b * p_norm y ^ p
  have hb_eq : b = 1 - a := by linarith
  have haIoo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have htri : p_norm (a • x + b • y) ≤ a * p_norm x + b * p_norm y :=
    (convexOn_univ_seminorm p_norm).2 trivial trivial ha.le hb.le hab
  by_cases heq : p_norm x = p_norm y
  · have hlt : p_norm (a • x + b • y) < p_norm x := by
      rw [hb_eq]
      exact hp_norm.strict_combo x y hxy heq a haIoo
    have hrpow : p_norm (a • x + b • y) ^ p < p_norm x ^ p :=
      Real.rpow_lt_rpow (apply_nonneg p_norm _) hlt hp0
    have hcomb : a * p_norm x ^ p + b * p_norm y ^ p = p_norm x ^ p := by
      rw [← heq, ← add_mul, hab, one_mul]
    rwa [hcomb]
  · have hle : p_norm (a • x + b • y) ^ p ≤ (a * p_norm x + b * p_norm y) ^ p :=
      Real.rpow_le_rpow (apply_nonneg p_norm _) htri hp0.le
    have hstrict :
        (a * p_norm x + b * p_norm y) ^ p < a * p_norm x ^ p + b * p_norm y ^ p :=
      (strictConvexOn_rpow hp).2 (apply_nonneg p_norm x) (apply_nonneg p_norm y) heq ha hb hab
    exact hle.trans_lt hstrict

/-- Every seminorm on $\mathbb{R}^N$ is bounded by a constant multiple of the Euclidean norm. -/
theorem exists_seminorm_le_mul_norm {N : ℕ} (p_norm : Seminorm ℝ (Euclid N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euclid N, p_norm x ≤ C * ‖x‖ := by
  have hcont : Continuous p_norm :=
    continuous_of_convexOn_univ (convexOn_univ_seminorm p_norm)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : Euclid N) 1).exists_bound_of_continuousOn hcont.continuousOn
  let C : ℝ := max C₀ 0
  refine ⟨C, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [norm_eq_zero.mp hx, map_zero, norm_zero, mul_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hmem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : Euclid N) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx]
    have hbound : p_norm (‖x‖⁻¹ • x) ≤ C := by
      have h1 := hC₀ (‖x‖⁻¹ • x) hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg p_norm _)] at h1
      exact h1.trans (le_max_left _ _)
    have hhom : p_norm x = ‖x‖ * p_norm (‖x‖⁻¹ • x) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos,
        mul_inv_cancel_left₀ hx]
    rw [hhom, mul_comm C]
    exact mul_le_mul_of_nonneg_left hbound hx_pos.le

/-- Seminorm moment bound for transport cost finiteness: for any seminorm $p_{\mathrm{norm}}$
on $\mathbb{R}^N$ and $p > 0$, if
$\int \mathrm{ENNReal.ofReal}(p_{\mathrm{norm}}(x)^p) \, \mathrm{d}\mu(x) < \infty$ and
$\int \mathrm{ENNReal.ofReal}(p_{\mathrm{norm}}(y)^p) \, \mathrm{d}\nu(y) < \infty$, then the
optimal transport cost for $c(x, y) = p_{\mathrm{norm}}(y - x)^p$ is finite:
$\mathscr{C}(\mu, \nu) < \infty$. -/
theorem transportCost_seminorm_rpow_ne_top_of_lintegral_ne_top {N : ℕ}
    (p_norm : Seminorm ℝ (Euclid N)) {p : ℝ} (hp : 0 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_fin : ∫⁻ x, ENNReal.ofReal (p_norm x ^ p) ∂μ ≠ ∞)
    (hν_fin : ∫⁻ y, ENNReal.ofReal (p_norm y ^ p) ∂ν ≠ ∞) :
    TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)) μ ν ≠ ∞ := by
  have hcont : Continuous p_norm :=
    continuous_of_convexOn_univ (convexOn_univ_seminorm p_norm)
  have hpt (x y : Euclid N) :
      p_norm (y - x) ^ p ≤ 2 ^ p * p_norm x ^ p + 2 ^ p * p_norm y ^ p := by
    have h1 : p_norm (y - x) ≤ 2 * max (p_norm x) (p_norm y) := by
      calc p_norm (y - x) ≤ p_norm y + p_norm x := map_sub_le_add p_norm y x
        _ ≤ max (p_norm x) (p_norm y) + max (p_norm x) (p_norm y) :=
          add_le_add (le_max_right _ _) (le_max_left _ _)
        _ = 2 * max (p_norm x) (p_norm y) := by ring
    have hmax_nonneg : 0 ≤ max (p_norm x) (p_norm y) :=
      (apply_nonneg p_norm x).trans (le_max_left _ _)
    calc p_norm (y - x) ^ p
        ≤ (2 * max (p_norm x) (p_norm y)) ^ p :=
          Real.rpow_le_rpow (apply_nonneg p_norm _) h1 hp.le
      _ = 2 ^ p * (max (p_norm x) (p_norm y)) ^ p :=
          Real.mul_rpow (by norm_num) hmax_nonneg
      _ ≤ 2 ^ p * (p_norm x ^ p + p_norm y ^ p) := by
          gcongr
          rcases max_cases (p_norm x) (p_norm y) with ⟨hmx, _⟩ | ⟨hmy, _⟩
          · rw [hmx]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (apply_nonneg p_norm y) p)
          · rw [hmy]
            exact le_add_of_nonneg_left (Real.rpow_nonneg (apply_nonneg p_norm x) p)
      _ = 2 ^ p * p_norm x ^ p + 2 ^ p * p_norm y ^ p := by ring
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hle_prod :
      TauCeti.transportCost
        (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)) μ ν ≤
      ENNReal.ofReal (2 ^ p) * ∫⁻ x, ENNReal.ofReal (p_norm x ^ p) ∂μ +
        ENNReal.ofReal (2 ^ p) * ∫⁻ y, ENNReal.ofReal (p_norm y ^ p) ∂ν := by
    refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
    have hbound (z : Euclid N × Euclid N) :
        ENNReal.ofReal (p_norm (z.2 - z.1) ^ p) ≤
          ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm z.1 ^ p) +
            ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm z.2 ^ p) := by
      have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
      have hx : 0 ≤ p_norm z.1 ^ p := Real.rpow_nonneg (apply_nonneg p_norm z.1) p
      have hy : 0 ≤ p_norm z.2 ^ p := Real.rpow_nonneg (apply_nonneg p_norm z.2) p
      calc ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
          ≤ ENNReal.ofReal (2 ^ p * p_norm z.1 ^ p + 2 ^ p * p_norm z.2 ^ p) :=
            ENNReal.ofReal_le_ofReal (hpt z.1 z.2)
        _ = ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm z.1 ^ p) +
              ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm z.2 ^ p) := by
            rw [ENNReal.ofReal_add (mul_nonneg h2p hx) (mul_nonneg h2p hy),
              ENNReal.ofReal_mul h2p, ENNReal.ofReal_mul h2p]
    have hm0 : Measurable (fun x : Euclid N ↦ ENNReal.ofReal (p_norm x ^ p)) :=
      (ENNReal.continuous_ofReal.comp (hcont.rpow_const fun _ ↦ Or.inr hp.le)).measurable
    have hm1 : Measurable (fun x : Euclid N ↦
        ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm x ^ p)) :=
      measurable_const.mul hm0
    refine (lintegral_mono hbound).trans (le_of_eq ?_)
    rw [lintegral_add_left (f := fun z : Euclid N × Euclid N ↦
        ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (p_norm z.1 ^ p))
        (hm1.comp measurable_fst),
      hcoup.lintegral_comp_fst hm1.aemeasurable,
      hcoup.lintegral_comp_snd hm1.aemeasurable,
      lintegral_const_mul _ hm0, lintegral_const_mul _ hm0]
  refine ne_top_of_le_ne_top ?_ hle_prod
  exact WithTop.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_fin,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_fin⟩

/-- Any probability measure $\mu$ on $\mathbb{R}^N$ with finite $p$-th moment
(`TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ`) has finite $p$-th seminorm moment
$\int \mathrm{ENNReal.ofReal}(p_{\mathrm{norm}}(x)^p) \, \mathrm{d}\mu(x) < \infty$. -/
theorem lintegral_seminorm_rpow_ne_top_of_hasFiniteMoment {N : ℕ}
    (p_norm : Seminorm ℝ (Euclid N)) {p : ℝ} (hp : 0 < p)
    {μ : Measure (Euclid N)} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    ∫⁻ x, ENNReal.ofReal (p_norm x ^ p) ∂μ ≠ ∞ := by
  obtain ⟨C, hC0, hC⟩ := exists_seminorm_le_mul_norm p_norm
  have hmem : MemLp (id : Euclid N → Euclid N) (ENNReal.ofReal p) μ := hμ.memLp_id
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hint_norm : ∫⁻ x, (‖x‖ₑ : ℝ≥0∞) ^ p ∂μ ≠ ∞ := by
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero ENNReal.ofReal_ne_top
      aestronglyMeasurable_id, ENNReal.toReal_ofReal hp.le] at hlt
    exact hlt.ne
  have hle : ∫⁻ x, ENNReal.ofReal (p_norm x ^ p) ∂μ ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ x, (‖x‖ₑ : ℝ≥0∞) ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    calc ENNReal.ofReal (p_norm x ^ p)
        ≤ ENNReal.ofReal ((C * ‖x‖) ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (apply_nonneg p_norm x) (hC x) hp.le)
      _ = ENNReal.ofReal (C ^ p) * ENNReal.ofReal (‖x‖ ^ p) := by
          rw [Real.mul_rpow hC0 (norm_nonneg x),
            ENNReal.ofReal_mul (Real.rpow_nonneg hC0 p)]
      _ = ENNReal.ofReal (C ^ p) * (‖x‖ₑ : ℝ≥0∞) ^ p := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp.le, ofReal_norm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_norm) hle

/-- Euclidean moment bound for transport cost finiteness: for any seminorm $p_{\mathrm{norm}}$
on $\mathbb{R}^N$ and $p > 0$, if $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ have finite $p$-th
order moments (`TauCeti.HasFiniteMoment (ENNReal.ofReal p)`), then the optimal transport cost
for $c(x, y) = p_{\mathrm{norm}}(y - x)^p$ satisfies $\mathscr{C}(\mu, \nu) < \infty$. -/
theorem transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment {N : ℕ}
    (p_norm : Seminorm ℝ (Euclid N)) {p : ℝ} (hp : 0 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.transportCost
      (fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)) μ ν ≠ ∞ :=
  transportCost_seminorm_rpow_ne_top_of_lintegral_ne_top p_norm hp
    (lintegral_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm hp hμ_mom)
    (lintegral_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm hp hν_mom)

/-- Let $p_{\mathrm{norm}}$ be a strictly convex norm on $\mathbb{R}^N$ and $1 < p < \infty$.
Consider $c(x, y) = p_{\mathrm{norm}}(y - x)^p$ and let
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ be Borel probability measures with finite $p$-th order
moment on $\mathbb{R}^N$ such that $\mu \ll \mathscr{L}^N$. Then
$\mathrm{OptPlans}_c(\mu, \nu)$ has a unique element and it is induced by a map. -/
theorem existsUnique_optimalPlans_and_isInducedByMap_of_isStrictlyConvexNorm_rpow {N : ℕ}
    {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsStrictlyConvexNorm p_norm)
    {p : ℝ} (hp : 1 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    (∃! π, π ∈ optimalPlans c μ ν) ∧ ∀ π ∈ optimalPlans c μ ν, IsInducedByMap μ π :=
  existsUnique_optimalPlans_and_isInducedByMap_of_strictConvexOn
    (strictConvexOn_univ_seminorm_rpow hp_norm hp)
    (fun x ↦ Real.rpow_nonneg (apply_nonneg p_norm x) p)
    hμ
    (transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm (zero_lt_one.trans hp)
      hμ_mom hν_mom)

/-- Existence of a Borel measurable Monge optimal transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$ for $c(x, y) = p_{\mathrm{norm}}(y - x)^p$ when
$p_{\mathrm{norm}}$ is a strictly convex norm, $1 < p < \infty$, $\mu \ll \mathscr{L}^N$, and
$\mu, \nu$ have finite $p$-th order moments. -/
theorem exists_isKantorovichOptimalTransportMap_of_isStrictlyConvexNorm_rpow {N : ℕ}
    {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsStrictlyConvexNorm p_norm)
    {p : ℝ} (hp : 1 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T :=
  exists_isKantorovichOptimalTransportMap_of_strictConvexOn
    (strictConvexOn_univ_seminorm_rpow hp_norm hp)
    (fun x ↦ Real.rpow_nonneg (apply_nonneg p_norm x) p)
    hμ
    (transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm (zero_lt_one.trans hp)
      hμ_mom hν_mom)

end Papers.arxiv_2410_22576
