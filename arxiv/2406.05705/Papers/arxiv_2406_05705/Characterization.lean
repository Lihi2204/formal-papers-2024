module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05705.WeightBound

import PaperLib.Topology.Compactness.CountableNetwork
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Characterization of Compact Subspaces of $S(X \times Y, Z)$

This module formalizes Section 7 of O. Maslyuchenko, V. Myronyk, and R. Ivasiuk, *Compact
subspaces of the space of separately continuous functions with the cross-uniform topology*
(`arXiv:2406.05705v1`). It constructs bump-sum topological embeddings of Tychonoff cubes
$[0, 1]^\iota$ into $S(X \times Y, \mathbb{R})$ whenever $\#\iota < \min\{\hat{c}(X), \hat{c}(Y)\}$,
characterizes compact Hausdorff spaces embedding homeomorphically into $S(X \times Y, Z)$ when $Z$
is metrizable and contains a topological copy of $\mathbb{R}$, deduces the metrizability criterion
when $X$ and $Y$ are infinite compact metrizable spaces, and supplies positive and negative
witnesses on `unitInterval`, `OnePoint (WithTopology ℕ ⊥)`, and `OnePoint (WithTopology ℝ ⊥)`,
all under standard Lean axioms.

## Main declarations

* `SeparatelyContinuousMap.exists_isEmbedding_pi_unitInterval`:
  Tychonoff-cube embedding $[0, 1]^\iota \hookrightarrow S(X \times Y, \mathbb{R})$ for
  $\#\iota < \min\{\hat{c}(X), \hat{c}(Y)\}$.
* `SeparatelyContinuousMap.nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat`:
  characterization of compact Hausdorff spaces embedding into $S(X \times Y, Z)$ by
  $w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$.
* `SeparatelyContinuousMap.nonempty_isEmbedding_iff_metrizableSpace`:
  metrizability characterization when $X$ and $Y$ are infinite compact metrizable spaces.
* `SeparatelyContinuousMap.nonempty_isEmbedding_unitInterval_iff_metrizableSpace`,
  `SeparatelyContinuousMap.exists_isEmbedding_unitInterval`,
  `SeparatelyContinuousMap.not_exists_isEmbedding_onePoint_real_unitInterval`,
  `SeparatelyContinuousMap.exists_isEmbedding_onePoint_nat_onePoint_real`,
  `SeparatelyContinuousMap.exists_isEmbedding_onePoint_real_self`:
  concrete intended-domain and sharpness witnesses.

## Source correspondence

* `main.tex`, Section 7:
  - `\label{thm:CharacterizationOfCompactSubspaceS}`:
    `SeparatelyContinuousMap.exists_isEmbedding_pi_unitInterval`,
    `SeparatelyContinuousMap.nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat`.
  - `\label{cor:CharacterizationOfCompactSubspaceS}`:
    `SeparatelyContinuousMap.nonempty_isEmbedding_iff_metrizableSpace`.

## Formalization Notes

* `main.tex`, Section 7: the proof states
  $\mathfrak{m} = \min\{\hat{c}(X), \hat{c}(Y)\}$ and $|I| = \mathfrak{m}$ before using
  $|I| < \min\{\hat{c}(X), \hat{c}(Y)\}$ (intended: $\mathfrak{m} = \max\{\aleph_0, w(K)\}$),
  and writes $u_{i_0} f_{i_0}(p) + u_{j_0} f_{j_0}(p)$ on $C = \mathrm{cr}\{c\}$, double-counting
  the summand when $i_0 = j_0$; summing over the finite active set of cardinality at most $2$ yields
  the exact restriction.
-/

public section

namespace Papers.arxiv_2406_05705

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped OnePoint unitInterval

namespace SeparatelyContinuousMap

/-! ### 1. Tychonoff-cube bump-sum embedding and characterization of compact subspaces -/

section Characterization

universe u

private lemma exists_indexed_disjoint_open_of_lt_cellularityHat
    {X ι : Type u} [TopologicalSpace X] (hι : #ι < TopologicalSpace.cellularityHat X) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧ Pairwise (Disjoint on U) := by
  obtain ⟨C, hC, hC_card⟩ :=
    TopologicalSpace.exists_isCellularFamily_card_eq_of_lt_cellularityHat hι
  obtain ⟨e⟩ := Cardinal.eq.mp hC_card.symm
  refine ⟨fun i ↦ (e i).1, fun i ↦ ⟨hC.isOpen (e i).2, hC.nonempty (e i).2⟩, ?_⟩
  intro i j hij
  exact hC.pairwiseDisjoint (e i).2 (e j).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hij))

private lemma subsingleton_mem_of_pairwise_disjoint {α ι : Type*} {U : ι → Set α}
    (hdisj : Pairwise (Disjoint on U)) (a : α) :
    {i : ι | a ∈ U i}.Subsingleton := by
  intro i hi j hj
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hi hj

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | insert j s hj ih =>
    have hfun : (fun a : α ↦ ∑ i ∈ insert j s, f i a) =
        fun a ↦ f j a + ∑ i ∈ s, f i a :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If $X$ and $Y$ are nonempty compact Hausdorff spaces and $\iota$ is an index type satisfying
$\#\iota < \min\{\hat{c}(X), \hat{c}(Y)\}$, then the Tychonoff cube $[0, 1]^\iota$
(`ι → unitInterval`) admits a topological embedding into $S(X \times Y, \mathbb{R})$. -/
theorem exists_isEmbedding_pi_unitInterval
    {X Y ι : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hι : #ι < min (TopologicalSpace.cellularityHat X) (TopologicalSpace.cellularityHat Y)) :
    ∃ Φ : (ι → unitInterval) → SeparatelyContinuousMap X Y ℝ, Topology.IsEmbedding Φ := by
  obtain ⟨hιX, hιY⟩ := lt_min_iff.mp hι
  obtain ⟨U, hU, hU_disj⟩ := exists_indexed_disjoint_open_of_lt_cellularityHat hιX
  obtain ⟨V, hV, hV_disj⟩ := exists_indexed_disjoint_open_of_lt_cellularityHat hιY
  choose a ha using fun i : ι ↦ (hU i).2
  choose b hb using fun i : ι ↦ (hV i).2
  have h_bump : ∀ i : ι, ∃ f : C(X × Y, ℝ),
      EqOn f 0 (U i ×ˢ V i)ᶜ ∧ EqOn f 1 {(a i, b i)} ∧ ∀ p : X × Y, f p ∈ unitInterval :=
    fun i ↦ exists_continuous_zero_one_of_isClosed
      ((hU i).1.prod (hV i).1).isClosed_compl isClosed_singleton
      (Set.disjoint_compl_left_iff_subset.mpr (Set.singleton_subset_iff.mpr ⟨ha i, hb i⟩))
  choose f hf0 hf1 hfrange using h_bump
  let activeSet : X × Y → Finset ι := fun c ↦
    ((subsingleton_mem_of_pairwise_disjoint hU_disj c.1).finite.union
      (subsingleton_mem_of_pairwise_disjoint hV_disj c.2).finite).toFinset
  have hf_zero_of_notMem :
      ∀ (c p : X × Y), p ∈ cross {c} → ∀ i ∉ activeSet c, f i p = 0 := by
    intro c p hp i hi
    refine hf0 i fun hpW ↦ hi ?_
    rw [Set.Finite.mem_toFinset, Set.mem_union]
    rcases mem_cross_singleton_iff.mp hp with hp1 | hp2
    · exact Or.inl (hp1 ▸ hpW.1)
    · exact Or.inr (hp2 ▸ hpW.2)
  let Φ₀ : (ι → unitInterval) → X × Y → ℝ :=
    fun u p ↦ ∑' i : ι, (u i : ℝ) * f i p
  have hΦ₀_sum : ∀ (u : ι → unitInterval) (c p : X × Y), p ∈ cross {c} →
      Φ₀ u p = ∑ i ∈ activeSet c, (u i : ℝ) * f i p := by
    intro u c p hp
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [hf_zero_of_notMem c p hp i hi, mul_zero]
  obtain ⟨a₀⟩ := ‹Nonempty X›
  obtain ⟨b₀⟩ := ‹Nonempty Y›
  have hΦ₀_sep : ∀ u : ι → unitInterval, IsSeparatelyContinuous (Φ₀ u) := by
    intro u
    refine isSeparatelyContinuous_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hslice : (fun y : Y ↦ Φ₀ u (x, y)) =
          fun y : Y ↦ ∑ i ∈ activeSet (x, b₀), (u i : ℝ) * f i (x, y) :=
        funext fun y ↦ hΦ₀_sum u (x, b₀) (x, y) (mem_cross_singleton_iff.mpr (Or.inl rfl))
      rw [hslice]
      exact continuous_finset_sum_real _ fun i _ ↦
        continuous_const.mul ((f i).continuous.comp (continuous_const.prodMk continuous_id))
    · have hslice : (fun x : X ↦ Φ₀ u (x, y)) =
          fun x : X ↦ ∑ i ∈ activeSet (a₀, y), (u i : ℝ) * f i (x, y) :=
        funext fun x ↦ hΦ₀_sum u (a₀, y) (x, y) (mem_cross_singleton_iff.mpr (Or.inr rfl))
      rw [hslice]
      exact continuous_finset_sum_real _ fun i _ ↦
        continuous_const.mul ((f i).continuous.comp (continuous_id.prodMk continuous_const))
  let Φ : (ι → unitInterval) → SeparatelyContinuousMap X Y ℝ :=
    fun u ↦ mk (Φ₀ u) (hΦ₀_sep u)
  have hΦ_cont : Continuous Φ := by
    have htop : (inferInstance : TopologicalSpace (SeparatelyContinuousMap X Y ℝ)) =
        crossUniformTopology :=
      crossUniformTopology_eq_crossOpenTopology.symm
    rw [continuous_iff_continuousAt]
    intro u
    have hnhds : 𝓝 (Φ u) = @nhds _ crossUniformTopology (Φ u) :=
      congrArg (fun t ↦ @nhds _ t (Φ u)) htop
    rw [ContinuousAt, Filter.tendsto_def]
    intro W hW
    rw [hnhds, mem_nhds_crossUniformTopology_iff] at hW
    obtain ⟨T, hTfin, hTpos, hTW⟩ := hW
    have hsub : ∀ q ∈ T,
        {v : ι → unitInterval |
          ∀ p ∈ cross {(q.1, q.2.1)}, dist (Φ u p) (Φ v p) < q.2.2} ∈ 𝓝 u := by
      rintro ⟨x, y, ε⟩ hqT
      have hε : 0 < ε := hTpos (x, y, ε) hqT
      let g : (ι → unitInterval) → ℝ :=
        fun v ↦ ∑ i ∈ activeSet (x, y), dist (u i) (v i)
      have hg_cont : Continuous g :=
        continuous_finset_sum_real _ fun i _ ↦ continuous_const.dist (continuous_apply i)
      have hgu : g u = 0 := Finset.sum_eq_zero fun i _ ↦ dist_self (u i)
      have hg_nhds : g ⁻¹' Set.Iio ε ∈ 𝓝 u :=
        hg_cont.continuousAt (hgu.symm ▸ Iio_mem_nhds hε)
      filter_upwards [hg_nhds] with v hv p hp
      have hsum_u : Φ u p = ∑ i ∈ activeSet (x, y), (u i : ℝ) * f i p :=
        hΦ₀_sum u (x, y) p hp
      have hsum_v : Φ v p = ∑ i ∈ activeSet (x, y), (v i : ℝ) * f i p :=
        hΦ₀_sum v (x, y) p hp
      rw [Real.dist_eq, hsum_u, hsum_v, ← Finset.sum_sub_distrib]
      have hle : |∑ i ∈ activeSet (x, y), ((u i : ℝ) * f i p - (v i : ℝ) * f i p)| ≤ g v := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hfrange i p).1]
        have hdist_i : |(u i : ℝ) - (v i : ℝ)| = dist (u i) (v i) := rfl
        rw [hdist_i]
        exact mul_le_of_le_one_right dist_nonneg (hfrange i p).2
      exact hle.trans_lt hv
    filter_upwards [(Filter.biInter_mem hTfin).mpr hsub] with v hv
    exact hTW (Set.mem_iInter₂.mpr fun p hp ↦ Set.mem_iInter₂.mp hv p hp)
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    ext i
    have heval : ∀ w : ι → unitInterval, Φ w (a i, b i) = (w i : ℝ) := by
      intro w
      change ∑' j : ι, (w j : ℝ) * f j (a i, b i) = (w i : ℝ)
      rw [tsum_eq_single i]
      · rw [hf1 i rfl, Pi.one_apply, mul_one]
      · intro j hj
        have hnot : (a i, b i) ∉ U j ×ˢ V j := fun hmem ↦
          Set.disjoint_left.mp (hU_disj hj.symm) (ha i) hmem.1
        rw [hf0 j hnot, Pi.zero_apply, mul_zero]
    have hval := DFunLike.congr_fun huv (a i, b i)
    rwa [heval u, heval v] at hval
  exact ⟨Φ, (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding⟩

/-- Characterization of compact subspaces of $S(X \times Y, Z)$: if $K$ is a compact Hausdorff
space, $X$ and $Y$ are infinite compact Hausdorff spaces, and $Z$ is a metrizable space containing
a homeomorphic copy of $\mathbb{R}$ (all in $\mathrm{Type}\,u$), then $K$ homeomorphically embeds
into $S(X \times Y, Z)$ if and only if $w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$. -/
theorem nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat
    {K X Y Z : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Infinite Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    (hZ : ∃ j : ℝ → Z, Topology.IsEmbedding j) :
    (∃ f : K → SeparatelyContinuousMap X Y Z, Topology.IsEmbedding f) ↔
      TopologicalSpace.topologicalWeight K <
        min (TopologicalSpace.cellularityHat X) (TopologicalSpace.cellularityHat Y) := by
  refine ⟨fun ⟨f, hf⟩ ↦ topologicalWeight_lt_min_cellularityHat_of_isEmbedding hf, fun hw ↦ ?_⟩
  obtain ⟨j, hj⟩ := hZ
  obtain ⟨ι, _, hι_le, eK, heK⟩ :=
    TopologicalSpace.exists_infinite_isEmbedding_pi_unitInterval_of_compact_t2 K
  have hι_lt : #ι < min (TopologicalSpace.cellularityHat X) (TopologicalSpace.cellularityHat Y) :=
    hι_le.trans_lt (max_lt
      (lt_min (TopologicalSpace.aleph0_lt_cellularityHat_of_t2Space X)
              (TopologicalSpace.aleph0_lt_cellularityHat_of_t2Space Y))
      hw)
  obtain ⟨Φ, hΦ⟩ := exists_isEmbedding_pi_unitInterval (X := X) (Y := Y) hι_lt
  exact ⟨postcomp X Y ⟨j, hj.continuous⟩ ∘ Φ ∘ eK,
    (isEmbedding_postcomp X Y hj).comp (hΦ.comp heK)⟩

private lemma cellularityHat_eq_succ_aleph0_of_compact_metrizable
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Infinite X] :
    TopologicalSpace.cellularityHat X = Order.succ Cardinal.aleph0 := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  have hc_le : TopologicalSpace.cellularity X ≤ Cardinal.aleph0 :=
    (TopologicalSpace.cellularity_le_piWeight X).trans
      ((TopologicalSpace.piWeight_le_topologicalWeight X).trans
        (TopologicalSpace.secondCountableTopology_iff_topologicalWeight_le_aleph0.mp
          inferInstance))
  have hc_eq : TopologicalSpace.cellularity X = Cardinal.aleph0 :=
    le_antisymm hc_le (TopologicalSpace.aleph0_le_cellularity_of_t2Space X)
  obtain ⟨C, hC, hC_card⟩ := TopologicalSpace.exists_isCellularFamily_infinite_of_t2Space X
  rw [TopologicalSpace.cellularityHat_eq_succ_of_exists_isCellularFamily
    ⟨C, hC, hC_card.trans hc_eq.symm⟩, hc_eq]

/-- Metrizable-domain characterization: if $K$ is a compact Hausdorff space, $X$ and $Y$ are
infinite compact metrizable spaces, and $Z$ is a metrizable space containing a homeomorphic copy of
$\mathbb{R}$ (all in $\mathrm{Type}\,u$), then $K$ homeomorphically embeds into $S(X \times Y, Z)$
if and only if $K$ is metrizable. -/
theorem nonempty_isEmbedding_iff_metrizableSpace
    {K X Y Z : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Infinite Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    (hZ : ∃ j : ℝ → Z, Topology.IsEmbedding j) :
    (∃ f : K → SeparatelyContinuousMap X Y Z, Topology.IsEmbedding f) ↔ MetrizableSpace K := by
  rw [nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat hZ,
    cellularityHat_eq_succ_aleph0_of_compact_metrizable X,
    cellularityHat_eq_succ_aleph0_of_compact_metrizable Y, min_self, Order.lt_succ_iff,
    ← TopologicalSpace.secondCountableTopology_iff_topologicalWeight_le_aleph0]
  refine ⟨fun hsc ↦ ?_, fun hm ↦ ?_⟩
  · exact TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  · let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    exact EMetric.secondCountable_of_sigmaCompact K

end Characterization

/-! ### 2. Concrete intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

private lemma infinite_unitInterval : Infinite unitInterval := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨((n : ℝ) + 1)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩ : unitInterval))
    fun i j hij ↦ ?_
  have hval : (((i : ℝ) + 1)⁻¹ : ℝ) = ((j : ℝ) + 1)⁻¹ := congrArg Subtype.val hij
  have heq : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective hval
  exact Nat.cast_injective (add_right_cancel heq)

/-- On $X = Y = [0, 1]$ (`unitInterval`) and $Z = \mathbb{R}$, a compact Hausdorff space
$K : \mathrm{Type}$ embeds homeomorphically into $S([0, 1] \times [0, 1], \mathbb{R})$ if and only
if $K$ is metrizable. -/
theorem nonempty_isEmbedding_unitInterval_iff_metrizableSpace
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    (∃ f : K → SeparatelyContinuousMap unitInterval unitInterval ℝ, Topology.IsEmbedding f) ↔
      MetrizableSpace K := by
  have : Infinite unitInterval := infinite_unitInterval
  exact nonempty_isEmbedding_iff_metrizableSpace ⟨id, Topology.IsEmbedding.id⟩

/-- Positive metrizable witness: the unit interval $[0, 1]$ embeds homeomorphically into
$S([0, 1] \times [0, 1], \mathbb{R})$. -/
theorem exists_isEmbedding_unitInterval :
    ∃ f : unitInterval → SeparatelyContinuousMap unitInterval unitInterval ℝ,
      Topology.IsEmbedding f :=
  nonempty_isEmbedding_unitInterval_iff_metrizableSpace.mpr inferInstance

/-- Negative witness on $S([0, 1] \times [0, 1], \mathbb{R})$: although the Alexandroff one-point
compactification `OnePoint (WithTopology ℝ ⊥)` of discrete $\mathbb{R}$ is an Eberlein compact
space, it does not embed homeomorphically into $S([0, 1] \times [0, 1], \mathbb{R})$. -/
theorem not_exists_isEmbedding_onePoint_real_unitInterval :
    TopologicalSpace.EberleinCompactSpace (OnePoint (WithTopology ℝ ⊥)) ∧
      ¬ ∃ f : OnePoint (WithTopology ℝ ⊥) → SeparatelyContinuousMap unitInterval unitInterval ℝ,
          Topology.IsEmbedding f := by
  have h_one := TopologicalSpace.eberleinCompactSpace_onePoint_real
  have : EberleinCompactSpace (OnePoint (WithTopology ℝ ⊥)) := h_one.1
  exact ⟨h_one.1, fun hex ↦
    h_one.2.1 (nonempty_isEmbedding_unitInterval_iff_metrizableSpace.mp hex)⟩

/-- Positive witness over non-metrizable domains: on
$X = Y = \mathrm{OnePoint}(\mathrm{WithTopology}\,\mathbb{R}\,\bot)$ and $Z = \mathbb{R}$, both
`OnePoint (WithTopology ℕ ⊥)` and the Hilbert cube `ℕ → unitInterval` embed homeomorphically into
$S(X \times Y, \mathbb{R})$. -/
theorem exists_isEmbedding_onePoint_nat_onePoint_real :
    (∃ f : OnePoint (WithTopology ℕ ⊥) →
        SeparatelyContinuousMap (OnePoint (WithTopology ℝ ⊥)) (OnePoint (WithTopology ℝ ⊥)) ℝ,
      Topology.IsEmbedding f) ∧
    (∃ g : (ℕ → unitInterval) →
        SeparatelyContinuousMap (OnePoint (WithTopology ℝ ⊥)) (OnePoint (WithTopology ℝ ⊥)) ℝ,
      Topology.IsEmbedding g) := by
  have : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have : DiscreteTopology (WithTopology ℕ ⊥) := ⟨rfl⟩
  have : Infinite (WithTopology ℝ ⊥) :=
    Infinite.of_injective (WithTopology.toTopology (⊥ : TopologicalSpace ℝ))
      (WithTopology.toTopology_injective (⊥ : TopologicalSpace ℝ))
  have : Infinite (OnePoint (WithTopology ℝ ⊥)) :=
    Infinite.of_injective (OnePoint.some : WithTopology ℝ ⊥ → OnePoint (WithTopology ℝ ⊥))
      OnePoint.coe_injective
  have hchat : Cardinal.aleph0 <
      TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥)) :=
    TopologicalSpace.aleph0_lt_cellularityHat_of_t2Space (OnePoint (WithTopology ℝ ⊥))
  have hw_nat_le :
      TopologicalSpace.topologicalWeight (OnePoint (WithTopology ℕ ⊥)) ≤ Cardinal.aleph0 := by
    rw [← eberleinCompactSpace_topologicalDensity_eq_topologicalWeight
      (OnePoint (WithTopology ℕ ⊥))]
    have : Countable (WithTopology ℕ ⊥) :=
      Function.Surjective.countable (f := WithTopology.toTopology (⊥ : TopologicalSpace ℕ))
        fun x ↦ ⟨WithTopology.ofTopology x, rfl⟩
    have : Countable (OnePoint (WithTopology ℕ ⊥)) :=
      Function.Surjective.countable
        (f := fun o : Option (WithTopology ℕ ⊥) ↦ o.elim OnePoint.infty OnePoint.some)
        fun z ↦ OnePoint.rec ⟨none, rfl⟩ (fun x ↦ ⟨some x, rfl⟩) z
    exact (TopologicalSpace.topologicalDensity_le_card_of_dense dense_univ).trans
      (Cardinal.mk_le_aleph0_iff.mpr Set.countable_univ)
  have hw_nat : TopologicalSpace.topologicalWeight (OnePoint (WithTopology ℕ ⊥)) <
      min (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥)))
          (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥))) := by
    rw [min_self]
    exact hw_nat_le.trans_lt hchat
  have hw_cube : TopologicalSpace.topologicalWeight (ℕ → unitInterval) <
      min (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥)))
          (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥))) := by
    rw [min_self]
    exact (TopologicalSpace.secondCountableTopology_iff_topologicalWeight_le_aleph0.mp
      inferInstance).trans_lt hchat
  exact ⟨(nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat
      ⟨id, Topology.IsEmbedding.id⟩).mpr hw_nat,
    (nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat
      ⟨id, Topology.IsEmbedding.id⟩).mpr hw_cube⟩

/-- Positive non-metrizable compact-subspace witness: the non-metrizable compact Hausdorff space
$K = \mathrm{OnePoint}(\mathrm{WithTopology}\,\mathbb{R}\,\bot)$ embeds homeomorphically into
$S(K \times K, \mathbb{R})$ since $w(K) = c(K) < \mathrm{succ}(c(K)) = \hat{c}(K)$. -/
theorem exists_isEmbedding_onePoint_real_self :
    ¬ MetrizableSpace (OnePoint (WithTopology ℝ ⊥)) ∧
      ∃ f : OnePoint (WithTopology ℝ ⊥) →
          SeparatelyContinuousMap (OnePoint (WithTopology ℝ ⊥)) (OnePoint (WithTopology ℝ ⊥)) ℝ,
        Topology.IsEmbedding f := by
  have h_one := TopologicalSpace.eberleinCompactSpace_onePoint_real
  have : EberleinCompactSpace (OnePoint (WithTopology ℝ ⊥)) := h_one.1
  have : Infinite (WithTopology ℝ ⊥) :=
    Infinite.of_injective (WithTopology.toTopology (⊥ : TopologicalSpace ℝ))
      (WithTopology.toTopology_injective (⊥ : TopologicalSpace ℝ))
  have : Infinite (OnePoint (WithTopology ℝ ⊥)) :=
    Infinite.of_injective (OnePoint.some : WithTopology ℝ ⊥ → OnePoint (WithTopology ℝ ⊥))
      OnePoint.coe_injective
  have h_eb := eberleinCompactSpace_cellularity_eq_and_cellularityHat
    (OnePoint (WithTopology ℝ ⊥))
  have hw : TopologicalSpace.topologicalWeight (OnePoint (WithTopology ℝ ⊥)) <
      min (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥)))
          (TopologicalSpace.cellularityHat (OnePoint (WithTopology ℝ ⊥))) := by
    rw [min_self, h_eb.1, ← h_eb.2.2, ← h_eb.2.1]
    exact Order.lt_succ _
  exact ⟨h_one.2.1,
    (nonempty_isEmbedding_iff_topologicalWeight_lt_min_cellularityHat
      ⟨id, Topology.IsEmbedding.id⟩).mpr hw⟩

end Witnesses

end SeparatelyContinuousMap

end Papers.arxiv_2406_05705
