module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409v1,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2408_07409.CompactnessLocal
public import Papers.arxiv_2408_07409.CuscoEquivalence
public import Papers.arxiv_2408_07409.Metrizability

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Compact

/-!
# Local and Global Topological Properties of `MC(X, Y)`

This module formalizes Section 4 of Bardyla, Novotný, and Šupina for the space `MinimalCuscoSpace`
(`MC(X, Y)`) of minimal cusco multifunctions from a locally compact Hausdorff space `X` into a
nontrivial topological vector space `Y` over `ℝ` or `ℂ`, equipped with a compatible metric `d` and
the topology `τ_uc` and uniformity `U_uc` of uniform convergence on compact subsets of `X`.

## Main declarations

- `Papers.arxiv_2408_07409.locallyCompactSpace_minimalCuscoSpace_tfae`,
  `Papers.arxiv_2408_07409.locallyCompactSpace_minimalCuscoSpace_real_tfae`: equivalence of
  local compactness, `σ`-compactness, and local `σ`-compactness of `MC(X, Y)` with
  finite-dimensionality of `Y` and finiteness of `X` when `Y` is complete.
- `Papers.arxiv_2408_07409.hasSuslinProperty_minimalCuscoSpace_tfae`: equivalence of the Suslin
  property (`HasSuslinProperty`), the local Suslin property (`IsLocallySuslin`), and discreteness
  of `X` for separable locally convex `Y`.
- `Papers.arxiv_2408_07409.tightness_eq_character_eq_uniformWeight_minimalCuscoSpace`:
  equality `t(MC(X, Y)) = χ(MC(X, Y)) = w(MC(X, Y), U_uc) = cf(K(X), ⊆)`.
- `Papers.arxiv_2408_07409.metrizableSpace_minimalCuscoSpace_tfae`: six-way equivalence of
  metrizability, first-countability, the Fréchet--Urysohn property, sequentiality, and countable
  tightness of `MC(X, Y)` with hemicompactness of `X`.
- `Papers.arxiv_2408_07409.secondCountableTopology_minimalCuscoSpace_tfae`: equivalence of
  second-countability and metrizability of `MC(X, Y)`, local second-countability of `MC(X, Y)`,
  and countable discreteness of `X`.
- Concrete intended-domain non-vacuity witnesses on `MC(ℝ, ℝ)`, `MC(ℝ, ℂ)`, `MC(ℤ, ℂ)`, and
  `MC(Fin 2, ℂ)`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 4:
  - Corollary 4.1 (lines 610--618): `locallyCompactSpace_minimalCuscoSpace_tfae`.
  - Theorem 4.3 (lines 625--646): `hasSuslinProperty_minimalCuscoSpace_tfae`.
  - Proposition 4.4 (lines 650--653): `tightness_eq_character_eq_uniformWeight_minimalCuscoSpace`.
  - Corollary 4.5 (lines 657--667): `metrizableSpace_minimalCuscoSpace_tfae`.
  - Theorem 4.6 (lines 671--678): `secondCountableTopology_minimalCuscoSpace_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter _root_.Topology TopologicalSpace
open scoped Uniformity Cardinal

/-! ### Auxiliary lemmas for topological vector spaces and local compactness -/

section Helpers

private lemma not_discreteTopology_of_nontrivial_tvs (Y : Type*) [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [ContinuousSMul ℝ Y] [Nontrivial Y] :
    ¬ DiscreteTopology Y := by
  intro hdisc
  obtain ⟨y, hy0⟩ := exists_ne (0 : Y)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • y) atTop (𝓝 (0 : Y)) := by
    rw [show (0 : Y) = (0 : ℝ) • y from (zero_smul ℝ y).symm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.smul_const y
  have hmem : ({0} : Set Y) ∈ 𝓝 (0 : Y) :=
    (discreteTopology_iff_isOpen_singleton.mp hdisc 0).mem_nhds (mem_singleton 0)
  obtain ⟨n, hn⟩ := (htend.eventually hmem).exists
  rcases smul_eq_zero.mp hn with hscalar | hy
  · exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne' hscalar
  · exact hy0 hy

private lemma isLocallySigmaCompact_of_homeomorph {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] (e : W ≃ₜ Z) (hZ : IsLocallySigmaCompact Z) :
    IsLocallySigmaCompact W := by
  rw [isLocallySigmaCompact_iff] at hZ ⊢
  intro w
  obtain ⟨U, hU_nhds, hU_sigma⟩ := hZ (e w)
  refine ⟨e ⁻¹' U, e.continuous.continuousAt hU_nhds, ?_⟩
  rw [e.isEmbedding.isSigmaCompact_iff, e.image_preimage]
  exact hU_sigma

private lemma finiteDimensional_of_isLocallySigmaCompact_complete (𝕜 Y : Type*) [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 Y] (hloc : IsLocallySigmaCompact Y) :
    FiniteDimensional 𝕜 Y := by
  obtain ⟨C, hC_nhds, -, -, ⟨K, hKc, hKC⟩⟩ :=
    hloc.exists_mem_nhds_isClosed_isSigmaCompact (z := (0 : Y)) (V := Set.univ) Filter.univ_mem
  have _ : BaireSpace (interior C) := isOpen_interior.baireSpace
  have _ : Nonempty (interior C) := ⟨⟨0, mem_interior_iff_mem_nhds.mpr hC_nhds⟩⟩
  let f : ℕ → Set (interior C) := fun n ↦ Subtype.val ⁻¹' K n
  have hf_closed : ∀ n, IsClosed (f n) := fun n ↦
    (hKc n).isClosed.preimage continuous_subtype_val
  have hf_union : ⋃ n, f n = Set.univ := by
    ext ⟨y, hyO⟩
    simpa only [f, mem_iUnion, mem_preimage, mem_univ, iff_true] using
      mem_iUnion.mp (hKC.symm ▸ interior_subset hyO)
  obtain ⟨n, ⟨u₀, hu₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hf_closed hf_union
  have hWo : IsOpen (Subtype.val '' interior (f n) : Set Y) :=
    isOpen_interior.isOpenMap_subtype_val _ isOpen_interior
  have hKn_nhds : K n ∈ 𝓝 u₀.1 := Filter.mem_of_superset
    (hWo.mem_nhds ⟨u₀, hu₀, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; exact interior_subset (s := f n) hu)
  have _ : WeaklyLocallyCompactSpace Y := ⟨fun x ↦ by
    let τ : Y ≃ₜ Y := Homeomorph.addRight (x - u₀.1)
    exact ⟨τ '' K n, (hKc n).image τ.continuous,
      by simpa [τ] using τ.isOpenMap.image_mem_nhds hKn_nhds⟩⟩
  exact FiniteDimensional.of_locallyCompactSpace 𝕜

private lemma finite_of_isLocallySigmaCompact_pi_tvs (X Y : Type*)
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [Nontrivial Y] (hloc : IsLocallySigmaCompact (X → Y)) :
    Finite X := by
  classical
  by_contra hnotfin
  have _ : Infinite X := not_finite_iff_infinite.mp hnotfin
  rw [isLocallySigmaCompact_iff] at hloc
  obtain ⟨U, hU_nhds, K, hKc, hKU⟩ := hloc (0 : X → Y)
  obtain ⟨W, hWU, hWo, h0W⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨F, V, hFV, hFW⟩ := isOpen_pi_iff.mp hWo 0 h0W
  let _ : Infinite ↥(Set.univ \ (F : Set X)) := (infinite_univ.sdiff F.finite_toSet).to_subtype
  let emb : ℕ ↪ ↥(Set.univ \ (F : Set X)) := Infinite.natEmbedding _
  let xseq : ℕ → X := fun n ↦ (emb n).1
  have hx_inj : Function.Injective xseq := fun _ _ hmn ↦ emb.injective (Subtype.ext hmn)
  obtain ⟨y, hy0⟩ := exists_ne (0 : Y)
  have heY : _root_.Topology.IsClosedEmbedding (fun r : ℝ ↦ r • y) :=
    isClosedEmbedding_smul_left (𝕜 := ℝ) hy0
  let C : ℕ → Set ℝ := fun n ↦
    (fun r : ℝ ↦ r • y) ⁻¹' ((fun f : X → Y ↦ f (xseq n)) '' K n)
  have hCc : ∀ n, IsCompact (C n) := fun n ↦
    heY.isCompact_preimage ((hKc n).image (continuous_apply (xseq n)))
  let c : ℕ → ℝ := fun n ↦ if (C n).Nonempty then sSup (C n) + 1 else 0
  have hc_notMem : ∀ n, c n ∉ C n := fun n hc ↦ by
    dsimp only [c] at hc
    split_ifs at hc with hne
    · linarith [le_csSup (hCc n).bddAbove hc]
    · exact hne ⟨0, hc⟩
  let g : X → Y := fun x ↦ if h : ∃ n : ℕ, xseq n = x then (c h.choose) • y else 0
  have hgF : g ∈ (F : Set X).pi V := fun x hxF ↦ by
    dsimp only [g]
    split_ifs with h
    · exfalso; obtain ⟨n, rfl⟩ := h; exact (emb n).2.2 hxF
    · exact (hFV x hxF).2
  obtain ⟨n, hgKn⟩ := mem_iUnion.mp (hKU.symm ▸ hWU (hFW hgF))
  have hgn : g (xseq n) = (c n) • y := by
    by_cases h : ∃ m : ℕ, xseq m = xseq n
    · simp only [g, dite_eq_left h, hx_inj h.choose_spec]
    · exact (h ⟨n, rfl⟩).elim
  exact hc_notMem n (show (c n) • y ∈ (fun f : X → Y ↦ f (xseq n)) '' K n from
    hgn ▸ mem_image_of_mem _ hgKn)

end Helpers

/-! ### Local compactness, `σ`-compactness, and local `σ`-compactness (Corollary 4.1) -/

section LocalCompactnessCorollary

/-- **Corollary 4.1**: Let `X` be a nonempty locally compact Hausdorff space and `Y` a nontrivial
locally convex topological vector space over `𝕜 ∈ {ℝ, ℂ}` equipped with a complete compatible
metric `d`. The following are equivalent:
1. `MC(X, Y)` is locally compact;
2. `MC(X, Y)` is `σ`-compact;
3. `MC(X, Y)` is locally `σ`-compact;
4. `Y` is finite-dimensional over `𝕜` and `X` is finite. -/
theorem locallyCompactSpace_minimalCuscoSpace_tfae
    (𝕜 X Y : Type*) [RCLike 𝕜] [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 Y] [LocallyConvexSpace ℝ Y] [Nontrivial Y] :
    List.TFAE [
      LocallyCompactSpace (MinimalCuscoSpace X Y),
      SigmaCompactSpace (MinimalCuscoSpace X Y),
      IsLocallySigmaCompact (MinimalCuscoSpace X Y),
      FiniteDimensional 𝕜 Y ∧ Finite X] := by
  let _ : ContinuousSMul ℝ Y := IsScalarTower.continuousSMul 𝕜
  tfae_have 1 → 3 := fun _ ↦ isLocallySigmaCompact_iff.mpr fun z ↦ by
    obtain ⟨K, hKc, hKz⟩ := exists_compact_mem_nhds z
    exact ⟨K, hKz, hKc.isSigmaCompact⟩
  tfae_have 2 → 3 := fun _ ↦
    isLocallySigmaCompact_iff.mpr fun _ ↦ ⟨Set.univ, Filter.univ_mem, isSigmaCompact_univ⟩
  tfae_have 3 → 4 := fun hlocMC ↦ by
    have hlocMU : IsLocallySigmaCompact (MinimalUscoSpace X Y) :=
      isLocallySigmaCompact_of_homeomorph (minimalUscoHomeomorphMinimalCusco X Y) hlocMC
    have hlocY : IsLocallySigmaCompact Y :=
      Papers.arxiv_2408_07409.Topology.IsClosedEmbedding.isLocallySigmaCompact
        (isClosedEmbedding_constMinimalUsco X (Y := Y)) hlocMU
    have hfd : FiniteDimensional 𝕜 Y :=
      finiteDimensional_of_isLocallySigmaCompact_complete 𝕜 Y hlocY
    have hlocD2 : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y) :=
      Papers.arxiv_2408_07409.IsClosed.isLocallySigmaCompact
        (isClosed_twoValuedMinimalUscoSet X Y) hlocMU
    have _ : DiscreteTopology X :=
      discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology X Y hlocD2
        (not_discreteTopology_of_nontrivial_tvs Y)
    have hlocPi : IsLocallySigmaCompact (X → Y) :=
      isLocallySigmaCompact_of_homeomorph (discreteUniformEquiv X Y).toHomeomorph.symm hlocMU
    exact ⟨hfd, finite_of_isLocallySigmaCompact_pi_tvs X Y hlocPi⟩
  tfae_have 4 → 1 := by
    rintro ⟨_, _⟩
    have _ : DiscreteTopology X :=
      DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
    have _ : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
    have _ : LocallyCompactSpace Y := LocallyCompactSpace.of_finiteDimensional_of_complete 𝕜 Y
    exact (discreteCuscoUniformEquiv X Y).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  tfae_have 4 → 2 := by
    rintro ⟨_, _⟩
    have _ : DiscreteTopology X :=
      DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
    have _ : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
    have heq : Y ≃L[𝕜] (Fin (Module.finrank 𝕜 Y) → 𝕜) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜).symm
    have _ : SigmaCompactSpace Y := heq.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
    exact (discreteCuscoUniformEquiv X Y).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  tfae_finish

/-- Real specialization of **Corollary 4.1** over `ℝ`. -/
theorem locallyCompactSpace_minimalCuscoSpace_real_tfae
    (X Y : Type*) [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [CompleteSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] [Nontrivial Y] :
    List.TFAE [
      LocallyCompactSpace (MinimalCuscoSpace X Y),
      SigmaCompactSpace (MinimalCuscoSpace X Y),
      IsLocallySigmaCompact (MinimalCuscoSpace X Y),
      FiniteDimensional ℝ Y ∧ Finite X] :=
  locallyCompactSpace_minimalCuscoSpace_tfae ℝ X Y

end LocalCompactnessCorollary

/-! ### Cellularity (`HasSuslinProperty`) of `MC(X, Y)` -/

section Cellularity

private lemma hasSuslinProperty_of_isOpen_subset {Z : Type*} [TopologicalSpace Z]
    {U V : Set Z} (hUo : IsOpen U) (hUV : U ⊆ V) (hV : TopologicalSpace.HasSuslinProperty V) :
    TopologicalSpace.HasSuslinProperty U := by
  let ι : U → V := fun x ↦ ⟨x.1, hUV x.2⟩
  have hι_emb : _root_.Topology.IsOpenEmbedding ι :=
    ⟨⟨_root_.Topology.IsInducing.subtypeVal.of_comp_iff.mp _root_.Topology.IsInducing.subtypeVal,
      fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : V → Z) h)⟩, by
      rw [show Set.range ι = Subtype.val ⁻¹' U by ext ⟨z, hzV⟩; simp [ι]]
      exact hUo.preimage continuous_subtype_val⟩
  rw [TopologicalSpace.hasSuslinProperty_iff_forall_isCellularFamily_countable]
  intro 𝒞 h𝒞
  have hcell : TopologicalSpace.IsCellularFamily ((Set.image ι) '' 𝒞) := by
    refine TopologicalSpace.isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩; exact ⟨hι_emb.isOpenMap W (h𝒞.isOpen hW), (h𝒞.nonempty hW).image ι⟩
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      exact Set.disjoint_left.mp (h𝒞.pairwiseDisjoint hW₁ hW₂ fun hW ↦ hne (congr_arg _ hW))
        hu₁ (hι_emb.injective hEq ▸ hu₂)
  exact countable_of_injective_of_countable_image hι_emb.injective.image_injective.injOn
    (hV.countable_of_isCellularFamily hcell)

private lemma hausdorffDist_singleton_lt_iff_subset_ball {Y : Type*} [PseudoMetricSpace Y]
    (a : Y) {S : Set Y} (hSne : S.Nonempty) (hSc : IsCompact S) {ε : ℝ} (_hε : 0 < ε) :
    Metric.hausdorffDist ({a} : Set Y) S < ε ↔ S ⊆ Metric.ball a ε := by
  have hfin : Metric.hausdorffEDist ({a} : Set Y) S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (singleton_nonempty a) hSne isCompact_singleton.isBounded hSc.isBounded
  refine ⟨fun hlt y hyS ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyS hlt hfin
    rw [mem_singleton_iff.mp hz] at hyz
    exact Metric.mem_ball.mpr (dist_comm y a ▸ hyz)
  · obtain ⟨y₀, hy₀, hymax⟩ :=
      hSc.exists_isMaxOn hSne (continuous_id.dist continuous_const).continuousOn
    refine (Metric.hausdorffDist_le_of_infDist dist_nonneg (fun z hz ↦ ?_)
        (fun y hy ↦ ?_)).trans_lt (Metric.mem_ball.mp (hsub hy₀))
    · rw [mem_singleton_iff.mp hz]
      exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simp [dist_comm])
    · rw [Metric.infDist_singleton]; exact hymax hy

private lemma isOpen_constMinimalCusco_ball {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [PseudoMetricSpace Y]
    (a : Y) {K : Set X} (hKc : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    IsOpen ((constMinimalCusco X a).ball K ε) := by
  rw [isOpen_iff_mem_nhds]
  intro G hGF
  rw [MinimalCuscoSpace.mem_ball] at hGF
  have hSc : IsCompact (⋃ x ∈ K, G x) := G.isUsco.isCompact_biUnion hKc
  by_cases hSne : (⋃ x ∈ K, G x).Nonempty
  · have hSsub : (⋃ x ∈ K, G x) ⊆ Metric.ball a ε := iUnion₂_subset fun x hxK ↦
      (hausdorffDist_singleton_lt_iff_subset_ball a (G.nonempty x) (G.isCompact x) hε).mp
        (by simpa [constMinimalCusco_apply] using hGF x hxK)
    obtain ⟨y₀, hy₀, hymax⟩ :=
      hSc.exists_isMaxOn hSne (continuous_id.dist (continuous_const (y := a))).continuousOn
    let M : ℝ := dist y₀ a
    have hM_lt : M < ε := Metric.mem_ball.mp (hSsub hy₀)
    refine Filter.mem_of_superset ((MinimalCuscoSpace.hasBasis_nhds G).mem_of_mem
      (i := (K, (ε - M) / 2)) ⟨hKc, by linarith⟩) fun H hHG ↦ ?_
    rw [MinimalCuscoSpace.mem_ball] at hHG ⊢
    intro x hxK
    rw [constMinimalCusco_apply,
      hausdorffDist_singleton_lt_iff_subset_ball a (H.nonempty x) (H.isCompact x) hε]
    intro y hyH
    have hfin : Metric.hausdorffEDist (G x) (H x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (G.nonempty x) (H.nonempty x) (G.isCompact x).isBounded (H.isCompact x).isBounded
    obtain ⟨z, hzG, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyH (hHG x hxK) hfin
    rw [Metric.mem_ball]
    dsimp only at hyz
    have hzM : dist z a ≤ M := hymax (mem_biUnion hxK hzG)
    linarith [dist_triangle y z a, dist_comm z y ▸ hyz, hzM]
  · obtain rfl : K = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxK ↦
      let ⟨y, hy⟩ := G.nonempty x; hSne ⟨y, mem_biUnion hxK hy⟩
    rw [show (constMinimalCusco X a).ball ∅ ε = Set.univ by ext; simp]
    exact Filter.univ_mem

private lemma exists_pairwise_disjoint_isOpen_inter_nonempty {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [T2Space X] {A : Set X} (hAinf : A.Infinite) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, (V n ∩ A).Nonempty) ∧
      Pairwise fun m n ↦ Disjoint (V m) (V n) := by
  let State := {C : Set X // IsClosed C ∧ (A \ C).Infinite}
  have hex_step : ∀ st : State, ∃ W : Set X,
      IsOpen W ∧ (W ∩ A).Nonempty ∧ W ⊆ st.1ᶜ ∧ (A \ (st.1 ∪ closure W)).Infinite := by
    intro ⟨C, hCc, hRinf⟩
    obtain ⟨y, hyR, z, hzR, hyz⟩ := hRinf.nontrivial
    obtain ⟨O₁, O₂, hO₁, hO₂, hyO₁, hzO₂, hdisj⟩ := t2_separation hyz
    obtain ⟨S₂, hS₂z, hS₂c, hS₂O₂⟩ := exists_mem_nhds_isClosed_subset (hO₂.mem_nhds hzO₂)
    obtain ⟨W₂, hW₂S₂, hW₂, hzW₂⟩ := mem_nhds_iff.mp hS₂z
    have hW₂O₂ : closure W₂ ⊆ O₂ :=
      (closure_mono hW₂S₂).trans (hS₂c.closure_eq.subset.trans hS₂O₂)
    by_cases hcase : (O₂ ∩ (A \ C)).Infinite
    · refine ⟨O₁ \ C, hO₁.sdiff hCc, ⟨y, ⟨hyO₁, hyR.2⟩, hyR.1⟩, fun _ h ↦ h.2, hcase.mono ?_⟩
      rintro u ⟨huO₂, huR⟩
      exact ⟨huR.1, (Or.elim · huR.2 fun hucl ↦ Set.disjoint_left.mp (hdisj.closure_left hO₂)
        (closure_mono Set.sdiff_subset hucl) huO₂)⟩
    · refine ⟨W₂ \ C, hW₂.sdiff hCc, ⟨z, ⟨hzW₂, hzR.2⟩, hzR.1⟩, fun _ h ↦ h.2,
        (hRinf.sdiff (not_not.mp hcase)).mono ?_⟩
      rintro u ⟨huR, huO₂⟩
      exact ⟨huR.1, (Or.elim · huR.2 fun hucl ↦
        huO₂ ⟨hW₂O₂ (closure_mono Set.sdiff_subset hucl), huR⟩)⟩
  let seq : ℕ → State :=
    Nat.rec ⟨∅, isClosed_empty, by simpa using hAinf⟩ fun _ st ↦
      ⟨st.1 ∪ closure (hex_step st).choose, st.2.1.union isClosed_closure,
        (hex_step st).choose_spec.2.2.2⟩
  let V : ℕ → Set X := fun n ↦ (hex_step (seq n)).choose
  have hmono : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ⊆ (seq n).1 := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | @step _ _ ih => exact ih.trans subset_union_left
  have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (V m) (V n) := fun hmn ↦
    Set.disjoint_left.mpr fun _ hxm hxn ↦ (hex_step (seq _)).choose_spec.2.2.1 hxn
      ((subset_closure.trans (subset_union_right.trans (hmono hmn))) hxm)
  refine ⟨V, fun n ↦ (hex_step (seq n)).choose_spec.1,
    fun n ↦ (hex_step (seq n)).choose_spec.2.1, fun m n hmn ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hlt_disj hlt
  · exact (hmn rfl).elim
  · exact (hlt_disj hgt).symm

private lemma discreteTopology_of_forall_isCompact_finite {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] (hfin : ∀ A : Set X, IsCompact A → A.Finite) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  have hsingle_eq : K ∩ (K \ {x})ᶜ = ({x} : Set X) := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hyK, hy⟩ ↦ by_contra fun hyx ↦ hy ⟨hyK, hyx⟩,
      by rintro rfl; exact ⟨mem_of_mem_nhds hKx, fun h ↦ h.2 rfl⟩⟩
  have hnhds : ({x} : Set X) ∈ 𝓝 x := hsingle_eq ▸ Filter.inter_mem hKx
    ((hfin K hKc).sdiff.isClosed.isOpen_compl.mem_nhds fun hx ↦ hx.2 rfl)
  exact isOpen_iff_mem_nhds.mpr fun _ hy ↦ mem_singleton_iff.mp hy ▸ hnhds

/-- **Theorem**: For a locally compact Hausdorff space `X` and a separable
nontrivial locally convex metric topological vector space `Y` over `ℝ` (hence non-discrete), the
Suslin property (`HasSuslinProperty`), local Suslin property (`IsLocallySuslin`), and discreteness
of `X` are equivalent. In `(2) → (3)`, `b` is chosen inside a convex neighborhood of `a` contained
in `Metric.ball a (ε / 2)` so that `G_h(z) ⊆ segment ℝ a b` stays within `ε / 2` of `a` even for
arbitrary compatible metrics `d`. -/
theorem hasSuslinProperty_minimalCuscoSpace_tfae
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [SeparableSpace Y] [Nontrivial Y] :
    List.TFAE [
      TopologicalSpace.HasSuslinProperty (MinimalCuscoSpace X Y),
      IsLocallySuslin (MinimalCuscoSpace X Y),
      DiscreteTopology X] := by
  tfae_have 1 → 2 := fun h ↦ isLocallySuslin_of_hasSuslinProperty h
  tfae_have 2 → 3 := by
    classical
    intro hloc
    rw [isLocallySuslin_iff] at hloc
    refine discreteTopology_of_forall_isCompact_finite fun A hAc ↦ ?_
    by_contra hAinf
    obtain ⟨V, hVo, hVA, hVdisj⟩ :=
      exists_pairwise_disjoint_isOpen_inter_nonempty (A := A) hAinf
    choose x hxV hxA using hVA
    have hnot_open : ¬ ∀ a : Y, IsOpen ({a} : Set Y) := fun hall ↦
      not_discreteTopology_of_nontrivial_tvs Y (discreteTopology_iff_isOpen_singleton.mpr hall)
    push Not at hnot_open
    obtain ⟨a, ha_not_open⟩ := hnot_open
    obtain ⟨U', hU'nhds, hU'sus⟩ := hloc (constMinimalCusco X a)
    obtain ⟨⟨B, ε⟩, ⟨hBc, hε⟩, hBU'⟩ :=
      (MinimalCuscoSpace.hasBasis_nhds (constMinimalCusco X a)).mem_iff.mp hU'nhds
    let K : Set X := A ∪ B
    have hKc : IsCompact K := hAc.union hBc
    let U₀ : Set (MinimalCuscoSpace X Y) := (constMinimalCusco X a).ball K ε
    have hU₀_sub : U₀ ⊆ U' := fun _ hG ↦ hBU' (MinimalCuscoSpace.mem_ball.mpr fun z hzB ↦
      MinimalCuscoSpace.mem_ball.mp hG z (Or.inr hzB))
    have hU₀_sus : TopologicalSpace.HasSuslinProperty U₀ :=
      hasSuslinProperty_of_isOpen_subset (isOpen_constMinimalCusco_ball a hKc hε) hU₀_sub hU'sus
    obtain ⟨C, hC_nhds, hC_conv, hC_sub⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ Y).mp inferInstance
        a (Metric.ball a (ε / 2)) (Metric.ball_mem_nhds a (half_pos hε))
    have hnot_sub_C : ¬ C ⊆ ({a} : Set Y) := fun hsub ↦ ha_not_open
      (isOpen_iff_mem_nhds.mpr fun _ hy ↦ by
        rw [mem_singleton_iff.mp hy]
        exact Filter.mem_of_superset hC_nhds hsub)
    obtain ⟨b, hb_C, hba⟩ := not_subset.mp hnot_sub_C
    rw [mem_singleton_iff] at hba
    let δ : ℝ := dist a b
    have hδ_pos : 0 < δ := dist_pos.mpr (Ne.symm hba)
    have hseg_sub : segment ℝ a b ⊆ Metric.ball a (ε / 2) :=
      (hC_conv.segment_subset (mem_of_mem_nhds hC_nhds) hb_C).trans hC_sub
    have hδ_lt : δ < ε / 2 := by
      simpa only [δ, Metric.mem_ball, dist_comm] using hC_sub hb_C
    let W : (ℕ → Bool) → Set X := fun h ↦ ⋃ n ∈ {n : ℕ | h n = true}, V n
    have hWo : ∀ h : ℕ → Bool, IsOpen (W h) := fun h ↦ isOpen_biUnion fun n _ ↦ hVo n
    let Gmap : (ℕ → Bool) → MinimalCuscoSpace X Y := fun h ↦
      twoPointMinimalCuscoSpace (hWo h) a b
    let Ball : (ℕ → Bool) → Set (MinimalCuscoSpace X Y) := fun h ↦ (Gmap h).ball K (δ / 4)
    have hGh_OpenBall : ∀ h, Gmap h ∈ interior (Ball h) := fun h ↦
      mem_interior_iff_mem_nhds.mpr ((MinimalCuscoSpace.hasBasis_nhds (Gmap h)).mem_of_mem
        (i := (K, δ / 4)) ⟨hKc, by positivity⟩)
    have hBall_sub : ∀ h, Ball h ⊆ U₀ := fun h G hG ↦ by
      rw [MinimalCuscoSpace.mem_ball] at hG ⊢
      intro z hzK
      rw [constMinimalCusco_apply,
        hausdorffDist_singleton_lt_iff_subset_ball a (G.nonempty z) (G.isCompact z) hε]
      intro u huG
      have hfin : Metric.hausdorffEDist (Gmap h z) (G z) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((Gmap h).nonempty z) (G.nonempty z)
          ((Gmap h).isCompact z).isBounded (G.isCompact z).isBounded
      obtain ⟨w, hwGh, huw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' huG (hG z hzK) hfin
      have hw_seg : w ∈ segment ℝ a b := by
        have hw' : w ∈ twoPointMinimalCusco (W h) a b z := by
          simpa [Gmap, twoPointMinimalCuscoSpace_apply] using hwGh
        rcases twoPointMinimalCusco_trichotomy (hWo h) a b z with hval | hval | hval <;>
          rw [hval] at hw'
        · exact (mem_singleton_iff.mp hw').symm ▸ left_mem_segment ℝ a b
        · exact (mem_singleton_iff.mp hw').symm ▸ right_mem_segment ℝ a b
        · exact hw'
      rw [Metric.mem_ball]
      linarith [dist_triangle u w a, dist_comm w u ▸ huw, Metric.mem_ball.mp (hseg_sub hw_seg)]
    have hBall_disj : Pairwise fun h g : ℕ → Bool ↦ Disjoint (Ball h) (Ball g) := by
      intro h g hhg
      obtain ⟨n, hhn⟩ := Function.ne_iff.mp hhg
      have hval_eval : ∀ f : ℕ → Bool,
          (f n = true → Gmap f (x n) = {a}) ∧ (f n = false → Gmap f (x n) = {b}) := fun f ↦ by
        refine ⟨fun hft ↦ by simpa [Gmap, twoPointMinimalCuscoSpace_apply] using
            twoPointMinimalCusco_of_mem a b (hWo f) (mem_biUnion hft (hxV n)), fun hff ↦ ?_⟩
        have hx_not_cl : x n ∉ closure (W f) := by
          rw [mem_closure_iff]
          push Not
          refine ⟨V n, hVo n, hxV n, ?_⟩
          rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
          intro u huV huW
          obtain ⟨m, hm, huVm⟩ := mem_iUnion₂.mp huW
          exact Set.disjoint_left.mp (hVdisj fun (hEq : m = n) ↦
            Bool.false_ne_true (hff.symm.trans (hEq ▸ hm))) huVm huV
        simpa [Gmap, twoPointMinimalCuscoSpace_apply] using
          twoPointMinimalCusco_of_notMem_closure a b hx_not_cl
      have hdist_FG : Metric.hausdorffDist (Gmap h (x n)) (Gmap g (x n)) = δ := by
        cases hhv : h n <;> cases hgv : g n
        · exact (hhn (hhv.trans hgv.symm)).elim
        · rw [(hval_eval h).2 hhv, (hval_eval g).1 hgv, Metric.hausdorffDist,
            Metric.hausdorffEDist_singleton, ← dist_edist, dist_comm]
        · rw [(hval_eval h).1 hhv, (hval_eval g).2 hgv, Metric.hausdorffDist,
            Metric.hausdorffEDist_singleton, ← dist_edist]
        · exact (hhn (hhv.trans hgv.symm)).elim
      rw [Set.disjoint_left]
      intro G hGh hGg
      rw [MinimalCuscoSpace.mem_ball] at hGh hGg
      have hfin : Metric.hausdorffEDist (Gmap h (x n)) (G (x n)) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((Gmap h).nonempty (x n)) (G.nonempty (x n))
          ((Gmap h).isCompact (x n)).isBounded (G.isCompact (x n)).isBounded
      have htri := Metric.hausdorffDist_triangle hfin (u := Gmap g (x n))
      rw [Metric.hausdorffDist_comm (s := G (x n))] at htri
      linarith [hdist_FG, hGh (x n) (Or.inl (hxA n)), hGg (x n) (Or.inl (hxA n))]
    let Cfam : (ℕ → Bool) → Set U₀ := fun h ↦ Subtype.val ⁻¹' interior (Ball h)
    have hC_inj : Function.Injective Cfam := fun h g hEq ↦ by_contra fun hne ↦ by
      have hmem : (⟨Gmap h, hBall_sub h (interior_subset (hGh_OpenBall h))⟩ : U₀) ∈ Cfam g :=
        hEq ▸ hGh_OpenBall h
      exact Set.disjoint_left.mp (hBall_disj hne)
        (interior_subset (hGh_OpenBall h)) (interior_subset hmem)
    have hcell : TopologicalSpace.IsCellularFamily ((Set.range Cfam)) := by
      refine TopologicalSpace.isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨h, rfl⟩
        exact ⟨isOpen_interior.preimage continuous_subtype_val,
          ⟨⟨Gmap h, hBall_sub h (interior_subset (hGh_OpenBall h))⟩, hGh_OpenBall h⟩⟩
      · rintro _ ⟨h, rfl⟩ _ ⟨g, rfl⟩ hne
        exact ((hBall_disj fun hEq ↦ hne (congr_arg Cfam hEq)).mono
          interior_subset interior_subset).preimage Subtype.val
    rw [← image_univ] at hcell
    have hcnt_bool : Countable (ℕ → Bool) := countable_univ_iff.mp
      (countable_of_injective_of_countable_image hC_inj.injOn
        (hU₀_sus.countable_of_isCellularFamily hcell))
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    exact Function.cantor_surjective (fun n : ℕ ↦ {m : ℕ | f n m = true}) fun s ↦ by
      obtain ⟨n, hn⟩ := hf (fun m ↦ @decide (m ∈ s) (Classical.propDecidable _))
      refine ⟨n, ?_⟩
      ext m
      have hnm := congrFun hn m
      simp only [Set.mem_ofPred_eq, hnm]
      exact ⟨@of_decide_eq_true (m ∈ s) _, @decide_eq_true (m ∈ s) _⟩
  tfae_have 3 → 1 := fun _ ↦ (discreteCuscoUniformEquiv X Y).toHomeomorph.hasSuslinProperty_iff.mpr
    (TopologicalSpace.HasSuslinProperty.pi_of_separableSpace fun _ : X ↦ Y)
  tfae_finish

end Cellularity

/-! ### Cardinal invariants, metrizability, and second-countability -/

section CardinalInvariantsAndMetrizability

universe u v

private lemma exists_cofinal_isCompact_card_le (X : Type u) [TopologicalSpace X] :
    ∃ Q : Set (Set X), (∀ K ∈ Q, IsCompact K) ∧
      (∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K) ∧ #Q ≤ compactCofinality X := by
  have hne : {#Q | (Q : Set (Set X))
      (_ : (∀ K ∈ Q, IsCompact K) ∧ ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K)}.Nonempty :=
    ⟨#{K : Set X | IsCompact K}, {K : Set X | IsCompact K},
      ⟨fun _ h ↦ h, fun L hL ↦ ⟨L, hL, Subset.rfl⟩⟩, rfl⟩
  obtain ⟨Q, ⟨hQc, hcof⟩, hcard⟩ := csInf_mem hne
  rw [compactCofinality_def]
  exact ⟨Q, hQc, hcof, hcard.le.trans (le_max_right _ _)⟩

private lemma compactCofinality_le_of_cofinal {X : Type u} [TopologicalSpace X]
    {Q : Set (Set X)} (hQc : ∀ K ∈ Q, IsCompact K)
    (hcof : ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K) :
    compactCofinality X ≤ max Cardinal.aleph0 #Q := by
  rw [compactCofinality_def]
  exact max_le_max_left Cardinal.aleph0
    (csInf_le (OrderBot.bddBelow _) ⟨Q, ⟨hQc, hcof⟩, rfl⟩)

private lemma compactCofinality_le_aleph0_iff_hemicompactSpace (X : Type u)
    [TopologicalSpace X] :
    compactCofinality X ≤ Cardinal.aleph0 ↔ HemicompactSpace X := by
  refine ⟨fun hle ↦ ?_, fun hhemi ↦ ?_⟩
  · obtain ⟨Q, hQc, hcof, hQcard⟩ := exists_cofinal_isCompact_card_le X
    have hQcnt : Q.Countable := Cardinal.mk_le_aleph0_iff.mp (hQcard.trans hle)
    obtain ⟨K, rfl⟩ := hQcnt.exists_eq_range
      (by obtain ⟨K, hKQ, -⟩ := hcof ∅ isCompact_empty; exact ⟨K, hKQ⟩)
    refine hemicompactSpace_iff.mpr ⟨K, fun n ↦ hQc _ (mem_range_self n), fun L hL ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hLK⟩ := hcof L hL
    exact ⟨n, hLK⟩
  · obtain ⟨K, hKc, hcof⟩ := hemicompactSpace_iff.mp hhemi
    refine (compactCofinality_le_of_cofinal (Q := Set.range K)
      (by rintro _ ⟨n, rfl⟩; exact hKc n) (fun L hL ↦ ?_)).trans
        (max_le le_rfl (Cardinal.mk_le_aleph0_iff.mpr (countable_range K)))
    obtain ⟨n, hn⟩ := hcof L hL
    exact ⟨K n, mem_range_self n, hn⟩

private lemma spaceCharacter_le_uniformCharacter (Z : Type u) [UniformSpace Z] :
    TopologicalSpace.spaceCharacter Z ≤ QuasiUniformity.uniformCharacter (𝓤 Z).sets := by
  obtain ⟨ℬ, hℬ, hcard⟩ :=
    QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter (𝓤 Z).sets
  rw [← hcard]
  refine ciSup_le' fun z ↦ ?_
  let 𝒩 : Set (Set Z) := Set.range fun B : ℬ ↦ interior (SetRel.ball B.1 z)
  have hsub : 𝒩 ⊆ TopologicalSpace.openNhds z := by
    rintro _ ⟨B, rfl⟩
    exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds z (hℬ.subset B.2))⟩
  have hbase : ∀ U ∈ TopologicalSpace.openNhds z, ∃ N ∈ 𝒩, N ⊆ U := by
    rintro U ⟨hUo, hzU⟩
    obtain ⟨V, hV, hVU⟩ :=
      Filter.eventually_iff_exists_mem.mp (mem_nhds_uniformity_iff_left.mp (hUo.mem_nhds hzU))
    obtain ⟨B, hB, hBV⟩ := hℬ.exists_subset hV
    exact ⟨interior (SetRel.ball B z), ⟨⟨B, hB⟩, rfl⟩,
      interior_subset.trans fun y hy ↦ hVU (y, z) (hBV (SetRel.mem_ball.mp hy)) rfl⟩
  exact (TopologicalSpace.pointCharacter_le_of_isBase hsub hbase).trans Cardinal.mk_range_le

private lemma infiniteUniformWeight_minimalCuscoSpace_le_lift_compactCofinality
    (X : Type u) (Y : Type v) [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] :
    infiniteUniformWeight (MinimalCuscoSpace X Y) ≤
      Cardinal.lift.{v, u} (compactCofinality X) := by
  obtain ⟨Q, hQc, hcof, hQcard⟩ := exists_cofinal_isCompact_card_le X
  let ent : Q × ℕ → Set (MinimalCuscoSpace X Y × MinimalCuscoSpace X Y) := fun p ↦
    {fg | ∀ x ∈ p.1.1, Metric.hausdorffDist (fg.1 x) (fg.2 x) < 1 / (p.2 + 1 : ℝ)}
  let ℬ : Set (Set (MinimalCuscoSpace X Y × MinimalCuscoSpace X Y)) := Set.range ent
  have hℬ : QuasiUniformity.IsQuasiUniformityBase (𝓤 (MinimalCuscoSpace X Y)).sets ℬ := by
    refine ⟨?_, fun U hU ↦ ?_⟩
    · rintro _ ⟨⟨K, n⟩, rfl⟩
      exact (MinimalCuscoSpace.hasBasis_uniformity).mem_of_mem
        (i := (K.1, 1 / (n + 1 : ℝ))) ⟨hQc K.1 K.2, by positivity⟩
    · obtain ⟨⟨L, ε⟩, ⟨hLc, hε⟩, hLU⟩ :=
        (MinimalCuscoSpace.hasBasis_uniformity).mem_iff.mp hU
      obtain ⟨K, hKQ, hLK⟩ := hcof L hLc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨ent (⟨K, hKQ⟩, n), mem_range_self _,
        fun fg hfg ↦ hLU fun z hzL ↦ (hfg z (hLK hzL)).trans hn⟩
  have hcf0 : Cardinal.aleph0 ≤ compactCofinality X := by
    rw [compactCofinality_def]; exact le_max_left _ _
  have hcf_aleph0 : Cardinal.aleph0 ≤ Cardinal.lift.{v, u} (compactCofinality X) :=
    Cardinal.lift_aleph0.{v, u} ▸ Cardinal.lift_le.mpr hcf0
  have hℬ_card : #ℬ ≤ Cardinal.lift.{v, u} (compactCofinality X) := by
    have hprod_u : #(Q × ℕ) ≤ compactCofinality X := by
      rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0,
        Cardinal.lift_id'.{0, u}]
      exact (mul_le_mul' hQcard hcf0).trans (Cardinal.mul_eq_self hcf0).le
    have h1 := Cardinal.mk_range_le_lift.{u, max u v} (f := ent)
    have h2 :
        Cardinal.lift.{max u v, u} #(Q × ℕ) ≤ Cardinal.lift.{v, u} (compactCofinality X) := by
      rw [Cardinal.lift_umax.{u, v}]; exact Cardinal.lift_le.{v, u}.mpr hprod_u
    exact (Cardinal.lift_id'.{u, max u v} #ℬ).symm.trans_le (h1.trans h2)
  rw [infiniteUniformWeight_def]
  exact max_le hcf_aleph0
    ((QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hℬ).trans hℬ_card)

private lemma lift_compactCofinality_le_infiniteTightness_minimalCuscoSpace
    (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [Nontrivial Y] :
    Cardinal.lift.{v, u} (compactCofinality X) ≤
      infiniteTightness (MinimalCuscoSpace X Y) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  let ε : ℝ := dist a b / 2
  have hε_pos : 0 < ε := half_pos (dist_pos.mpr hab)
  have hε_lt : ε < dist a b := half_lt_self (dist_pos.mpr hab)
  let fam : {K : Set X // IsCompact K} → MinimalCuscoSpace X Y := fun K ↦
    twoPointMinimalCuscoSpace (isOpen_interior (s := K.1)) a b
  have hmem_cl : constMinimalCusco X a ∈ closure (Set.range fam) := by
    rw [mem_closure_iff_nhds_basis (MinimalCuscoSpace.hasBasis_nhds (constMinimalCusco X a))]
    rintro ⟨L, η⟩ ⟨hLc, hη⟩
    obtain ⟨U, hUo, hLU, hcl⟩ := exists_isOpen_superset_isCompact_closure hLc
    refine ⟨fam ⟨closure U, hcl⟩, ⟨mem_range_self _, ?_⟩⟩
    rw [MinimalCuscoSpace.mem_ball]
    intro x hxL
    have hval : fam ⟨closure U, hcl⟩ x = {a} := by
      simpa [fam, twoPointMinimalCuscoSpace_apply] using
        twoPointMinimalCusco_of_mem a b isOpen_interior
          (interior_maximal subset_closure hUo (hLU hxL))
    rw [constMinimalCusco_apply, hval, Metric.hausdorffDist_self_zero]
    exact hη
  obtain ⟨𝓕₀, h𝓕₀_sub, h𝓕₀_card, hmem_cl₀⟩ :=
    TopologicalSpace.topologicalTightness_le_iff.mp le_rfl hmem_cl
  choose φ hφ using fun F : 𝓕₀ ↦ h𝓕₀_sub F.2
  let 𝒬 : Set (Set X) := Set.range fun F : 𝓕₀ ↦ (φ F).1
  have hcf_le : compactCofinality X ≤ max Cardinal.aleph0 (#𝒬 : Cardinal.{u}) := by
    refine compactCofinality_le_of_cofinal (Q := 𝒬) (by rintro _ ⟨F, rfl⟩; exact (φ F).2)
      fun L hLc ↦ ?_
    obtain ⟨G, hGball, hG𝓕₀⟩ := mem_closure_iff_nhds.mp hmem_cl₀ _
      ((MinimalCuscoSpace.hasBasis_nhds (constMinimalCusco X a)).mem_of_mem
        (i := (L, ε)) ⟨hLc, hε_pos⟩)
    let F₀ : 𝓕₀ := ⟨G, hG𝓕₀⟩
    refine ⟨(φ F₀).1, mem_range_self F₀, fun x hxL ↦ by_contra fun hxK ↦ ?_⟩
    have hx_not_cl : x ∉ closure (interior (φ F₀).1) := fun hxcl ↦
      hxK (((φ F₀).2.isClosed.closure_subset_iff.mpr interior_subset) hxcl)
    have hGx : G x = {b} := by
      change F₀.1 x = {b}
      rw [← hφ F₀]
      simpa [fam, twoPointMinimalCuscoSpace_apply] using
        twoPointMinimalCusco_of_notMem_closure a b hx_not_cl
    have hdist : Metric.hausdorffDist (constMinimalCusco X a x) (G x) < ε :=
      MinimalCuscoSpace.mem_ball.mp hGball x hxL
    rw [constMinimalCusco_apply, hGx, Metric.hausdorffDist,
      Metric.hausdorffEDist_singleton, ← dist_edist] at hdist
    linarith
  have h𝒬_card : Cardinal.lift.{v, u} (#𝒬 : Cardinal.{u}) ≤ (#𝓕₀ : Cardinal.{max u v}) := by
    have h1 := Cardinal.mk_range_le_lift.{max u v, u} (f := fun F : 𝓕₀ ↦ (φ F).1)
    rw [Cardinal.lift_umax] at h1
    exact h1.trans (Cardinal.lift_id'.{u, max u v} (#𝓕₀ : Cardinal.{max u v})).le
  rw [infiniteTightness_def]
  calc
    Cardinal.lift.{v, u} (compactCofinality X) ≤
        Cardinal.lift.{v, u} (max Cardinal.aleph0 (#𝒬 : Cardinal.{u})) :=
      Cardinal.lift_le.mpr hcf_le
    _ = max Cardinal.aleph0 (Cardinal.lift.{v, u} (#𝒬 : Cardinal.{u})) := by simp
    _ ≤ max Cardinal.aleph0 (TopologicalSpace.topologicalTightness (MinimalCuscoSpace X Y)) :=
      max_le (le_max_left _ _) (h𝒬_card.trans (h𝓕₀_card.trans (le_max_right _ _)))

/-- **Proposition (Section 4)**: For a locally compact Hausdorff space `X` and a nontrivial
metric topological vector space `Y` over `ℝ` (generalizing Section 4's standing assumption by not
requiring local convexity), the infinite-floored tightness, character, and uniform weight of
`MC(X, Y)` all equal the infinite-floored cofinality of `K(X)`. -/
theorem tightness_eq_character_eq_uniformWeight_minimalCuscoSpace
    (X Y : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [Nontrivial Y] :
    infiniteTightness (MinimalCuscoSpace X Y) = infiniteCharacter (MinimalCuscoSpace X Y) ∧
      infiniteCharacter (MinimalCuscoSpace X Y) =
        infiniteUniformWeight (MinimalCuscoSpace X Y) ∧
      infiniteUniformWeight (MinimalCuscoSpace X Y) = compactCofinality X := by
  have h1 : infiniteTightness (MinimalCuscoSpace X Y) ≤
      infiniteCharacter (MinimalCuscoSpace X Y) := by
    rw [infiniteTightness_def, infiniteCharacter_def]
    exact max_le_max_left Cardinal.aleph0
      (TopologicalSpace.topologicalTightness_le_spaceCharacter (MinimalCuscoSpace X Y))
  have h2 : infiniteCharacter (MinimalCuscoSpace X Y) ≤
      infiniteUniformWeight (MinimalCuscoSpace X Y) := by
    rw [infiniteCharacter_def, infiniteUniformWeight_def]
    exact max_le_max_left Cardinal.aleph0
      (spaceCharacter_le_uniformCharacter (MinimalCuscoSpace X Y))
  have h3 : infiniteUniformWeight (MinimalCuscoSpace X Y) ≤ compactCofinality X := by
    simpa using infiniteUniformWeight_minimalCuscoSpace_le_lift_compactCofinality X Y
  have h4 : compactCofinality X ≤ infiniteTightness (MinimalCuscoSpace X Y) := by
    simpa using lift_compactCofinality_le_infiniteTightness_minimalCuscoSpace X Y
  exact ⟨le_antisymm h1 (h2.trans (h3.trans h4)),
    le_antisymm h2 (h3.trans (h4.trans h1)), le_antisymm h3 (h4.trans (h1.trans h2))⟩

private lemma isCountablyTight_of_sequentialSpace (Z : Type*)
    [TopologicalSpace Z] [SequentialSpace Z] :
    TopologicalSpace.IsCountablyTight Z := by
  intro A z hz
  let S : Set Z := ⋃ (B : Set Z) (_ : B ⊆ A ∧ B.Countable), closure B
  have hS_seq : IsSeqClosed S := fun u w huS huw ↦ by
    choose B hB using fun n ↦ mem_iUnion₂.mp (huS n)
    exact mem_iUnion₂.mpr ⟨⋃ n : ℕ, B n,
      ⟨iUnion_subset fun n ↦ (hB n).1.1, countable_iUnion fun n ↦ (hB n).1.2⟩,
      isClosed_closure.mem_of_tendsto huw
        (Filter.Eventually.of_forall fun n ↦ closure_mono (subset_iUnion B n) (hB n).2)⟩
  have hAS : A ⊆ S := fun a ha ↦ mem_iUnion₂.mpr
    ⟨{a}, ⟨singleton_subset_iff.mpr ha, countable_singleton a⟩, subset_closure (mem_singleton a)⟩
  obtain ⟨B, ⟨hBA, hBcnt⟩, hzB⟩ := mem_iUnion₂.mp ((closure_minimal hAS hS_seq.isClosed) hz)
  exact ⟨B, hBA, hBcnt, hzB⟩

/-- **Corollary**: For a locally compact Hausdorff space `X` and a nontrivial
metric topological vector space `Y` over `ℝ` (generalizing Section 4's standing assumption by not
requiring local convexity), metrizability, first-countability, the Fréchet--Urysohn property,
sequentiality, and countable tightness of `MC(X, Y)` are all equivalent to hemicompactness of
`X`. -/
theorem metrizableSpace_minimalCuscoSpace_tfae
    (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [Nontrivial Y] :
    List.TFAE [
      MetrizableSpace (MinimalCuscoSpace X Y),
      FirstCountableTopology (MinimalCuscoSpace X Y),
      FrechetUrysohnSpace (MinimalCuscoSpace X Y),
      SequentialSpace (MinimalCuscoSpace X Y),
      TopologicalSpace.IsCountablyTight (MinimalCuscoSpace X Y),
      HemicompactSpace X] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ isCountablyTight_of_sequentialSpace (MinimalCuscoSpace X Y)
  tfae_have 5 → 6 := fun hct ↦ by
    have hinf_tight : infiniteTightness (MinimalCuscoSpace X Y) ≤ Cardinal.aleph0 := by
      rw [infiniteTightness_def]
      exact max_le le_rfl ((TopologicalSpace.isCountablyTight_iff_topologicalTightness_le_aleph0
        (MinimalCuscoSpace X Y)).mp hct)
    rw [← compactCofinality_le_aleph0_iff_hemicompactSpace]
    exact Cardinal.lift_le.{v, u}.mp <|
      (lift_compactCofinality_le_infiniteTightness_minimalCuscoSpace X Y).trans
        (by simpa using hinf_tight)
  tfae_have 6 → 1 := fun hhemi ↦ by
    have h1 : Cardinal.lift.{v, u} (compactCofinality X) ≤ Cardinal.aleph0 :=
      (Cardinal.lift_le.{v, u}.mpr ((compactCofinality_le_aleph0_iff_hemicompactSpace X).mpr
        hhemi)).trans (by simp)
    have hw_le : QuasiUniformity.uniformCharacter (𝓤 (MinimalCuscoSpace X Y)).sets ≤
        Cardinal.aleph0 := (le_max_right Cardinal.aleph0 _).trans <| by
      rw [← infiniteUniformWeight_def]
      exact (infiniteUniformWeight_minimalCuscoSpace_le_lift_compactCofinality X Y).trans h1
    obtain ⟨ℬ, hℬ, hℬcnt⟩ :=
      QuasiUniformity.uniformCharacter_le_aleph0_iff_exists_countable_base.mp hw_le
    have hbasis : (𝓤 (MinimalCuscoSpace X Y)).HasBasis (fun _ : ℬ ↦ True) Subtype.val :=
      ⟨fun _ ↦ ⟨fun hU ↦ let ⟨B, hB, hBU⟩ := hℬ.exists_subset hU; ⟨⟨B, hB⟩, trivial, hBU⟩,
        fun ⟨B, _, hBU⟩ ↦ Filter.mem_of_superset (hℬ.subset B.2) hBU⟩⟩
    have : Countable ℬ := hℬcnt.to_subtype
    exact @UniformSpace.metrizableSpace (MinimalCuscoSpace X Y) _
      hbasis.isCountablyGenerated inferInstance
  tfae_finish

/-- **Theorem (Section 4)**: For a locally compact Hausdorff space `X` and a separable nontrivial
locally convex metric topological vector space `Y` over `ℝ`, second-countability and metrizability
of `MC(X, Y)`, local second-countability of `MC(X, Y)`, and countable discreteness of `X` are
equivalent. -/
theorem secondCountableTopology_minimalCuscoSpace_tfae
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [SeparableSpace Y] [Nontrivial Y] :
    List.TFAE [
      SecondCountableTopology (MinimalCuscoSpace X Y) ∧ MetrizableSpace (MinimalCuscoSpace X Y),
      IsLocallySecondCountable (MinimalCuscoSpace X Y),
      Countable X ∧ DiscreteTopology X] := by
  tfae_have 1 → 2 := fun ⟨h2, _⟩ ↦ @isLocallySecondCountable_of_secondCountableTopology _ _ h2
  tfae_have 2 → 3 := fun hloc2 ↦ by
    have hhemi : HemicompactSpace X :=
      ((metrizableSpace_minimalCuscoSpace_tfae X Y).out 2 6).mp hloc2.firstCountableTopology
    have hdisc : DiscreteTopology X :=
      ((hasSuslinProperty_minimalCuscoSpace_tfae X Y).out 2 3).mp hloc2.isLocallySuslin
    obtain ⟨K, hKc, hcof⟩ := hemicompactSpace_iff.mp hhemi
    have huniv_eq : (Set.univ : Set X) = ⋃ n : ℕ, K n := by
      ext x
      obtain ⟨n, hn⟩ := hcof {x} isCompact_singleton
      exact ⟨fun _ ↦ mem_iUnion.mpr ⟨n, hn (mem_singleton x)⟩, fun _ ↦ trivial⟩
    exact ⟨countable_univ_iff.mp
      (huniv_eq ▸ countable_iUnion fun n ↦ (hKc n).finite_of_discrete.countable), hdisc⟩
  tfae_have 3 → 1 := fun ⟨_, _⟩ ↦ by
    let e := (discreteCuscoUniformEquiv X Y).toHomeomorph
    have _ : SecondCountableTopology (MinimalCuscoSpace X Y) :=
      e.isInducing.secondCountableTopology
    have _ : PseudoMetrizableSpace (MinimalCuscoSpace X Y) :=
      e.isInducing.pseudoMetrizableSpace
    exact ⟨inferInstance, inferInstance⟩
  tfae_finish

end CardinalInvariantsAndMetrizability

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete witness on `MU(ℝ, ℝ)`: the minimal USCO space on `ℝ` is metrizable because `ℝ` is
locally compact and `σ`-compact, hence hemicompact. -/
theorem metrizableSpace_minimalUscoSpace_real_real :
    MetrizableSpace (MinimalUscoSpace ℝ ℝ) :=
  ((metrizableSpace_minimalUscoSpace_tfae ℝ ℝ).out 1 6).mpr (inferInstance : HemicompactSpace ℝ)

/-- Concrete witness on `MC(ℝ, ℝ)`: the minimal cusco space on `ℝ` is metrizable. -/
theorem metrizableSpace_minimalCuscoSpace_real_real :
    MetrizableSpace (MinimalCuscoSpace ℝ ℝ) :=
  ((metrizableSpace_minimalCuscoSpace_tfae ℝ ℝ).out 1 6).mpr (inferInstance : HemicompactSpace ℝ)

/-- Concrete witness on `MC(ℝ, ℂ)`: the minimal cusco space into `ℂ` is metrizable. -/
theorem metrizableSpace_minimalCuscoSpace_real_complex :
    MetrizableSpace (MinimalCuscoSpace ℝ ℂ) :=
  ((metrizableSpace_minimalCuscoSpace_tfae ℝ ℂ).out 1 6).mpr (inferInstance : HemicompactSpace ℝ)

/-- Concrete negative Suslin witness on `MC(ℝ, ℝ)`: since `ℝ` is not discrete, `MC(ℝ, ℝ)` is
neither locally ccc nor ccc. -/
theorem not_isLocallySuslin_minimalCuscoSpace_real_real :
    ¬ IsLocallySuslin (MinimalCuscoSpace ℝ ℝ) := fun hloc ↦
  not_discreteTopology_of_nontrivial_tvs ℝ
    (((hasSuslinProperty_minimalCuscoSpace_tfae ℝ ℝ).out 2 3).mp hloc)

/-- Concrete negative local `σ`-compactness witness on `MC(ℝ, ℝ)`: since `ℝ` is infinite,
`MC(ℝ, ℝ)` is not locally `σ`-compact (nor locally compact). -/
theorem not_isLocallySigmaCompact_minimalCuscoSpace_real_real :
    ¬ IsLocallySigmaCompact (MinimalCuscoSpace ℝ ℝ) := fun hloc ↦ by
  have h4 : FiniteDimensional ℝ ℝ ∧ Finite ℝ :=
    ((locallyCompactSpace_minimalCuscoSpace_tfae ℝ ℝ ℝ).out 3 4).mp hloc
  exact not_finite_iff_infinite.mpr inferInstance h4.2

/-- Concrete Suslin witness on `MC(ℤ, ℂ)`: since `ℤ` is discrete and `ℂ` is separable locally
convex, `MC(ℤ, ℂ)` has the Suslin property. -/
theorem hasSuslinProperty_minimalCuscoSpace_int_complex :
    TopologicalSpace.HasSuslinProperty (MinimalCuscoSpace ℤ ℂ) :=
  ((hasSuslinProperty_minimalCuscoSpace_tfae ℤ ℂ).out 1 3).mpr
    (inferInstance : DiscreteTopology ℤ)

/-- Concrete second-countable metrizability witness on `MC(ℤ, ℂ)`: since `ℤ` is countable and
discrete, `MC(ℤ, ℂ)` is both second-countable and metrizable. -/
theorem secondCountable_and_metrizable_minimalCuscoSpace_int_complex :
    SecondCountableTopology (MinimalCuscoSpace ℤ ℂ) ∧
      MetrizableSpace (MinimalCuscoSpace ℤ ℂ) := by
  have h3 : Countable ℤ ∧ DiscreteTopology ℤ := ⟨inferInstance, inferInstance⟩
  exact ((secondCountableTopology_minimalCuscoSpace_tfae ℤ ℂ).out 1 3).mpr h3

/-- Concrete non-local-compactness witness on `MC(ℤ, ℂ)`: although `MC(ℤ, ℂ)` is Polish
(second-countable metrizable), it is not locally compact because `ℤ` is infinite. -/
theorem not_locallyCompactSpace_minimalCuscoSpace_int_complex :
    ¬ LocallyCompactSpace (MinimalCuscoSpace ℤ ℂ) := fun hloc ↦ by
  have h4 : FiniteDimensional ℂ ℂ ∧ Finite ℤ :=
    ((locallyCompactSpace_minimalCuscoSpace_tfae ℂ ℤ ℂ).out 1 4).mp hloc
  exact not_finite_iff_infinite.mpr inferInstance h4.2

/-- Concrete local compactness and `σ`-compactness witness on `MC(Fin 2, ℂ)`: since `Fin 2` is
nonempty and finite and `ℂ` is finite-dimensional, `MC(Fin 2, ℂ)` is both locally compact and
`σ`-compact. -/
theorem locallyCompact_and_sigmaCompact_minimalCuscoSpace_finTwo_complex :
    LocallyCompactSpace (MinimalCuscoSpace (Fin 2) ℂ) ∧
      SigmaCompactSpace (MinimalCuscoSpace (Fin 2) ℂ) := by
  have htfae := locallyCompactSpace_minimalCuscoSpace_tfae ℂ (Fin 2) ℂ
  have h4 : FiniteDimensional ℂ ℂ ∧ Finite (Fin 2) := ⟨inferInstance, inferInstance⟩
  exact ⟨(htfae.out 1 4).mpr h4, (htfae.out 2 4).mpr h4⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_07409
