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

public import PaperLib.Topology.Cardinal.ProductSuslin
public import PaperLib.Topology.Compactness.Hemicompact
public import PaperLib.Topology.UniformSpace.UniformCharacter
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2408_07409.UniformSpaceMu

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular
import Papers.arxiv_2408_07409.DenseSelection

/-!
# Suslin Property, Cardinal Invariants, and Metrizability of `MU(X, Y)`

This module establishes the local-to-global cellularity, cardinal-invariant, and metrizability
results of Section 3 of Bardyla, Novotný, and Šupina for the space `MinimalUscoSpace X Y`
(`MU(X, Y)`) equipped with the topology `τ_uc` and uniformity `U_uc` of uniform convergence on
compact subsets of a locally compact Hausdorff space `X` into a metric space `Y`.

## Main declarations

- `Papers.arxiv_2408_07409.IsLocallySuslin`,
  `Papers.arxiv_2408_07409.IsLocallySecondCountable`,
  `Papers.arxiv_2408_07409.isLocallySuslin_of_hasSuslinProperty`,
  `Papers.arxiv_2408_07409.isLocallySecondCountable_of_secondCountableTopology`: local Suslin
  (locally ccc) and local second-countability predicates on topological spaces.
- `Papers.arxiv_2408_07409.hasSuslinProperty_minimalUscoSpace_tfae`: equivalence of the Suslin
  property of `MU(X, Y)`, local Suslin property of `MU(X, Y)`, and discreteness of `X` for
  non-discrete separable metric `Y`.
- `Papers.arxiv_2408_07409.compactCofinality`,
  `Papers.arxiv_2408_07409.infiniteTightness`,
  `Papers.arxiv_2408_07409.infiniteCharacter`,
  `Papers.arxiv_2408_07409.infiniteUniformWeight`: infinite-floored cofinality of compact sets,
  tightness, character, and uniform weight.
- `Papers.arxiv_2408_07409.tightness_eq_character_eq_uniformWeight_eq_compactCofinality`:
  equality `t(MU(X, Y)) = χ(MU(X, Y)) = w(MU(X, Y), U_uc) = cf(K(X), ⊆)` for locally compact
  Hausdorff `X` and nontrivial metric `Y`.
- `Papers.arxiv_2408_07409.metrizableSpace_minimalUscoSpace_tfae`: six-way equivalence of
  metrizability, first-countability, Fréchet--Urysohn property, sequentiality, and countable
  tightness of `MU(X, Y)` with hemicompactness of `X`.
- `Papers.arxiv_2408_07409.secondCountableTopology_minimalUscoSpace_tfae`: equivalence of
  second-countability and metrizability of `MU(X, Y)`, local second-countability of `MU(X, Y)`,
  and countable discreteness of `X`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 3:
  - Lines 490--494: `IsLocallySuslin`, `IsLocallySecondCountable` (line 577).
  - Theorem 3.16 (lines 499--521): `hasSuslinProperty_minimalUscoSpace_tfae`.
  - Lines 523--528: `compactCofinality`, `infiniteTightness`, `infiniteCharacter`,
    `infiniteUniformWeight`.
  - Proposition 3.17 (lines 537--547):
    `tightness_eq_character_eq_uniformWeight_eq_compactCofinality`.
  - Theorem 3.18 (lines 559--575): `metrizableSpace_minimalUscoSpace_tfae`.
  - Theorem 3.19 (lines 579--595):
    `secondCountableTopology_minimalUscoSpace_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology TopologicalSpace
open scoped Uniformity Cardinal

/-! ### Local Suslin and local second-countability properties -/

section LocalProperties

/-- A topological space `Z` is *locally Suslin* (or *locally ccc*) if every point `z : Z` admits a
neighborhood `U ∈ 𝓝 z` whose subspace topology satisfies `TopologicalSpace.HasSuslinProperty`. -/
def IsLocallySuslin (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U ∈ 𝓝 z, TopologicalSpace.HasSuslinProperty U

theorem isLocallySuslin_def (Z : Type*) [TopologicalSpace Z] :
    IsLocallySuslin Z = ∀ z : Z, ∃ U ∈ 𝓝 z, TopologicalSpace.HasSuslinProperty U := by
  rfl

@[simp, grind =]
theorem isLocallySuslin_iff {Z : Type*} [TopologicalSpace Z] :
    IsLocallySuslin Z ↔ ∀ z : Z, ∃ U ∈ 𝓝 z, TopologicalSpace.HasSuslinProperty U := by
  rfl

/-- A topological space `Z` is *locally second-countable* if every point `z : Z` admits a
neighborhood `U ∈ 𝓝 z` whose subspace topology is second-countable. -/
def IsLocallySecondCountable (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U ∈ 𝓝 z, SecondCountableTopology U

theorem isLocallySecondCountable_def (Z : Type*) [TopologicalSpace Z] :
    IsLocallySecondCountable Z = ∀ z : Z, ∃ U ∈ 𝓝 z, SecondCountableTopology U := by
  rfl

@[simp, grind =]
theorem isLocallySecondCountable_iff {Z : Type*} [TopologicalSpace Z] :
    IsLocallySecondCountable Z ↔ ∀ z : Z, ∃ U ∈ 𝓝 z, SecondCountableTopology U := by
  rfl

/-- Every topological space satisfying `TopologicalSpace.HasSuslinProperty` is locally Suslin. -/
theorem isLocallySuslin_of_hasSuslinProperty {Z : Type*}
    [TopologicalSpace Z] (hZ : TopologicalSpace.HasSuslinProperty Z) :
    IsLocallySuslin Z :=
  fun _ ↦ ⟨Set.univ, Filter.univ_mem, (Homeomorph.Set.univ Z).hasSuslinProperty_iff.mpr hZ⟩

/-- Every second-countable topological space is locally second-countable. -/
theorem isLocallySecondCountable_of_secondCountableTopology {Z : Type*}
    [TopologicalSpace Z] [SecondCountableTopology Z] :
    IsLocallySecondCountable Z :=
  fun _ ↦ ⟨Set.univ, Filter.univ_mem, inferInstance⟩

/-- Every locally second-countable topological space is first-countable. -/
theorem IsLocallySecondCountable.firstCountableTopology {Z : Type*}
    [TopologicalSpace Z] (hZ : IsLocallySecondCountable Z) :
    FirstCountableTopology Z := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨U, hUz, hU2⟩ := hZ z
  let u₀ : U := ⟨z, mem_of_mem_nhds hUz⟩
  have hmap : Filter.map (Subtype.val : U → Z) (𝓝 u₀) = 𝓝 z := by
    rw [nhds_subtype_eq_comap, Filter.map_comap, Subtype.range_coe, inf_of_le_left]
    exact le_principal_iff.mpr hUz
  have _ : FirstCountableTopology U := inferInstance
  rw [← hmap]
  infer_instance

/-- Every locally second-countable topological space is locally Suslin. -/
theorem IsLocallySecondCountable.isLocallySuslin {Z : Type*}
    [TopologicalSpace Z] (hZ : IsLocallySecondCountable Z) :
    IsLocallySuslin Z := by
  intro z
  obtain ⟨U, hUz, hU2⟩ := hZ z
  exact ⟨U, hUz, TopologicalSpace.HasSuslinProperty.of_secondCountableTopology U⟩

end LocalProperties

/-! ### Cellularity (`HasSuslinProperty`) of `MU(X, Y)` -/

section Cellularity

private lemma hasSuslinProperty_of_isOpenEmbedding {U Z : Type*}
    [TopologicalSpace U] [TopologicalSpace Z] {f : U → Z}
    (hf : Topology.IsOpenEmbedding f) (hZ : TopologicalSpace.HasSuslinProperty Z) :
    TopologicalSpace.HasSuslinProperty U := by
  rw [TopologicalSpace.hasSuslinProperty_iff_forall_isCellularFamily_countable]
  intro 𝒞 h𝒞
  have hcell : TopologicalSpace.IsCellularFamily ((Set.image f) '' 𝒞) := by
    refine TopologicalSpace.isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact ⟨hf.isOpenMap W (h𝒞.isOpen hW), (h𝒞.nonempty hW).image f⟩
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have hdisj := h𝒞.pairwiseDisjoint hW₁ hW₂ fun hW ↦ hne (congr_arg _ hW)
      exact Set.disjoint_left.mp hdisj hu₁ (hf.injective hEq ▸ hu₂)
  exact countable_of_injective_of_countable_image hf.injective.image_injective.injOn
    (hZ.countable_of_isCellularFamily hcell)

private lemma hasSuslinProperty_of_isOpen_subset {Z : Type*} [TopologicalSpace Z]
    {U V : Set Z} (hUo : IsOpen U) (hUV : U ⊆ V) (hV : TopologicalSpace.HasSuslinProperty V) :
    TopologicalSpace.HasSuslinProperty U := by
  let ι : U → V := fun x ↦ ⟨x.1, hUV x.2⟩
  have hι_emb : Topology.IsOpenEmbedding ι := {
    toIsEmbedding := ⟨IsInducing.subtypeVal.of_comp_iff.mp IsInducing.subtypeVal,
      fun a b h ↦ Subtype.ext (congr_arg (Subtype.val : V → Z) h)⟩
    isOpen_range := by
      have hrange : Set.range ι = Subtype.val ⁻¹' U := by
        ext ⟨z, hzV⟩
        simp only [ι, mem_range, Subtype.mk.injEq, Subtype.exists, exists_prop, exists_eq_right,
          mem_preimage]
      rw [hrange]
      exact hUo.preimage continuous_subtype_val
  }
  exact hasSuslinProperty_of_isOpenEmbedding hι_emb hV

private lemma hausdorffDist_singleton_lt_iff_subset_ball {Y : Type*} [PseudoMetricSpace Y]
    (a : Y) {S : Set Y} (hSne : S.Nonempty) (hSc : IsCompact S) {ε : ℝ} (_hε : 0 < ε) :
    Metric.hausdorffDist ({a} : Set Y) S < ε ↔ S ⊆ Metric.ball a ε := by
  have hfin : Metric.hausdorffEDist ({a} : Set Y) S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (singleton_nonempty a) hSne isCompact_singleton.isBounded hSc.isBounded
  constructor
  · intro hlt y hyS
    obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyS hlt hfin
    rw [mem_singleton_iff.mp hz] at hyz
    exact Metric.mem_ball.mpr (by rw [dist_comm]; exact hyz)
  · intro hsub
    obtain ⟨y₀, hy₀, hymax⟩ :=
      hSc.exists_isMaxOn hSne (continuous_id.dist continuous_const).continuousOn
    let M : ℝ := dist y₀ a
    have hM_nonneg : 0 ≤ M := dist_nonneg
    have hM_lt : M < ε := Metric.mem_ball.mp (hsub hy₀)
    refine (Metric.hausdorffDist_le_of_infDist hM_nonneg (fun z hz ↦ ?_) (fun y hy ↦ ?_)).trans_lt
      hM_lt
    · rw [mem_singleton_iff.mp hz]
      exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simp [M, dist_comm])
    · rw [Metric.infDist_singleton]
      exact show dist y a ≤ M from hymax hy

private lemma isOpen_constMinimalUsco_ball {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (a : Y) {K : Set X} (hKc : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    IsOpen ((constMinimalUsco X a).ball K ε) := by
  rw [isOpen_iff_mem_nhds]
  intro G hGF
  rw [MinimalUscoSpace.mem_ball] at hGF
  let S : Set Y := ⋃ x ∈ K, G x
  have hSc : IsCompact S := G.isUsco.isCompact_biUnion hKc
  by_cases hSne : S.Nonempty
  · have hSsub : S ⊆ Metric.ball a ε := by
      refine iUnion₂_subset fun x hxK ↦ ?_
      have hdist : Metric.hausdorffDist ({a} : Set Y) (G x) < ε := by
        simpa [constMinimalUsco_apply] using hGF x hxK
      exact (hausdorffDist_singleton_lt_iff_subset_ball a (G.nonempty x) (G.isCompact x)
        hε).mp hdist
    obtain ⟨y₀, hy₀, hymax⟩ :=
      hSc.exists_isMaxOn hSne (continuous_id.dist continuous_const).continuousOn
    let M : ℝ := dist y₀ a
    have hM_lt : M < ε := Metric.mem_ball.mp (hSsub hy₀)
    let η : ℝ := (ε - M) / 2
    have hη : 0 < η := by simp only [η]; linarith
    refine Filter.mem_of_superset
      ((MinimalUscoSpace.hasBasis_nhds G).mem_of_mem (i := (K, η)) ⟨hKc, hη⟩) ?_
    intro H hHG
    rw [MinimalUscoSpace.mem_ball] at hHG ⊢
    intro x hxK
    rw [constMinimalUsco_apply,
      hausdorffDist_singleton_lt_iff_subset_ball a (H.nonempty x) (H.isCompact x) hε]
    intro y hyH
    have hfin : Metric.hausdorffEDist (G x) (H x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (G.nonempty x) (H.nonempty x) (G.isCompact x).isBounded (H.isCompact x).isBounded
    obtain ⟨z, hzG, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyH (hHG x hxK) hfin
    rw [dist_comm] at hyz
    have hzS : z ∈ S := mem_biUnion hxK hzG
    have hza : dist z a ≤ M := hymax hzS
    rw [Metric.mem_ball]
    calc
      dist y a ≤ dist y z + dist z a := dist_triangle y z a
      _ < η + M := add_lt_add_of_lt_of_le hyz hza
      _ < ε := by simp only [η]; linarith
  · have hKemp : K = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hxK
      obtain ⟨y, hy⟩ := G.nonempty x
      exact hSne ⟨y, mem_biUnion hxK hy⟩
    subst hKemp
    have huniv : (constMinimalUsco X a).ball ∅ ε = Set.univ := by
      ext H
      simp
    rw [huniv]
    exact Filter.univ_mem

private noncomputable def disjointOpenSeqAux {X : Type*} [TopologicalSpace X]
    (A : Set X)
    (step : ∀ (n : ℕ) (V : Fin n → Set X),
      (∀ k, IsOpen (V k)) → (A \ ⋃ k, closure (V k)).Infinite →
      ∃ W : Set X, IsOpen W ∧ (W ∩ A).Nonempty ∧ (∀ k, Disjoint (V k) W) ∧
        (A \ ((⋃ k, closure (V k)) ∪ closure W)).Infinite)
    (hAinf : A.Infinite) :
    ∀ n : ℕ, {V : Fin n → Set X //
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k ∩ A).Nonempty) ∧
      (∀ j k, j ≠ k → Disjoint (V j) (V k)) ∧
      (A \ ⋃ k, closure (V k)).Infinite}
  | 0 => ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun j ↦ Fin.elim0 j, by simpa using hAinf⟩
  | n + 1 =>
    let prev := disjointOpenSeqAux A step hAinf n
    let hex := step n prev.1 prev.2.1 prev.2.2.2.2
    let W := hex.choose
    have hspec := hex.choose_spec
    ⟨Fin.snoc prev.1 W,
      fun k ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hspec.1)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact prev.2.1 i) k,
      fun k ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hspec.2.1)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact prev.2.2.1 i) k,
      fun j k ↦ by
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ k
          · intro h
            exact (h rfl).elim
          · intro i _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact (hspec.2.2.1 i).symm
        · intro i
          refine Fin.lastCases ?_ ?_ k
          · intro _
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact hspec.2.2.1 i
          · intro l hne
            have hil : i ≠ l := fun h ↦ hne (congr_arg Fin.castSucc h)
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact prev.2.2.2.1 i l hil,
      by
        have hunion : (⋃ k : Fin (n + 1),
            closure (Fin.snoc (α := fun _ : Fin (n + 1) ↦ Set X) prev.1 W k)) =
            (⋃ k : Fin n, closure (prev.1 k)) ∪ closure W := by
          ext u
          simp only [mem_iUnion, mem_union, Fin.exists_fin_succ', Fin.snoc_castSucc,
            Fin.snoc_last]
        rw [hunion]
        exact hspec.2.2.2⟩

private lemma disjointOpenSeqAuxEval {X : Type*} [TopologicalSpace X]
    {A : Set X}
    {step : ∀ (n : ℕ) (V : Fin n → Set X),
      (∀ k, IsOpen (V k)) → (A \ ⋃ k, closure (V k)).Infinite →
      ∃ W : Set X, IsOpen W ∧ (W ∩ A).Nonempty ∧ (∀ k, Disjoint (V k) W) ∧
        (A \ ((⋃ k, closure (V k)) ∪ closure W)).Infinite}
    {hAinf : A.Infinite} {M N : ℕ} (hMN : M = N) (i : Fin M) :
    (disjointOpenSeqAux A step hAinf M).1 i =
      (disjointOpenSeqAux A step hAinf N).1 (i.cast hMN) := by
  subst hMN
  rfl

private lemma exists_pairwise_disjoint_isOpen_inter_nonempty {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [T2Space X] {A : Set X} (hAinf : A.Infinite) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, (V n ∩ A).Nonempty) ∧
      Pairwise fun m n ↦ Disjoint (V m) (V n) := by
  have step : ∀ (n : ℕ) (V : Fin n → Set X),
      (∀ k, IsOpen (V k)) → (A \ ⋃ k, closure (V k)).Infinite →
      ∃ W : Set X, IsOpen W ∧ (W ∩ A).Nonempty ∧ (∀ k, Disjoint (V k) W) ∧
        (A \ ((⋃ k, closure (V k)) ∪ closure W)).Infinite := by
    intro n V _ hRinf
    let C : Set X := ⋃ k, closure (V k)
    let R : Set X := A \ C
    have hC_closed : IsClosed C := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hR_nt : R.Nontrivial := hRinf.nontrivial
    obtain ⟨y, hyR, z, hzR, hyz⟩ := hR_nt
    obtain ⟨O₁, O₂, hO₁, hO₂, hyO₁, hzO₂, hdisj⟩ := t2_separation hyz
    obtain ⟨S₂, hS₂z, hS₂c, hS₂O₂⟩ := exists_mem_nhds_isClosed_subset (hO₂.mem_nhds hzO₂)
    obtain ⟨W₂, hW₂S₂, hW₂, hzW₂⟩ := mem_nhds_iff.mp hS₂z
    have hW₂O₂ : closure W₂ ⊆ O₂ :=
      (closure_mono hW₂S₂).trans (hS₂c.closure_eq.subset.trans hS₂O₂)
    by_cases hcase : (O₂ ∩ R).Infinite
    · refine ⟨O₁ \ C, hO₁.sdiff hC_closed, ⟨y, ⟨hyO₁, hyR.2⟩, hyR.1⟩, fun k ↦ ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro u huV huW
        exact huW.2 (mem_iUnion.mpr ⟨k, subset_closure huV⟩)
      · have hsub : O₂ ∩ R ⊆ A \ (C ∪ closure (O₁ \ C)) := by
          intro u ⟨huO₂, huR⟩
          refine ⟨huR.1, fun huU ↦ ?_⟩
          rcases huU with huC | hucl
          · exact huR.2 huC
          · have hucl₁ : u ∈ closure O₁ := closure_mono Set.sdiff_subset hucl
            exact Set.disjoint_left.mp (hdisj.closure_left hO₂) hucl₁ huO₂
        exact hcase.mono hsub
    · have hO₂fin : (O₂ ∩ R).Finite := not_not.mp hcase
      refine ⟨W₂ \ C, hW₂.sdiff hC_closed, ⟨z, ⟨hzW₂, hzR.2⟩, hzR.1⟩, fun k ↦ ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro u huV huW
        exact huW.2 (mem_iUnion.mpr ⟨k, subset_closure huV⟩)
      · have hsub : R \ (O₂ ∩ R) ⊆ A \ (C ∪ closure (W₂ \ C)) := by
          intro u ⟨huR, huO₂⟩
          refine ⟨huR.1, fun huU ↦ ?_⟩
          rcases huU with huC | hucl
          · exact huR.2 huC
          · exact huO₂ ⟨hW₂O₂ (closure_mono Set.sdiff_subset hucl), huR⟩
        exact (hRinf.sdiff hO₂fin).mono hsub
  refine ⟨fun n ↦ (disjointOpenSeqAux A step hAinf (n + 1)).1 (Fin.last n),
    fun n ↦ (disjointOpenSeqAux A step hAinf (n + 1)).2.1 (Fin.last n),
    fun n ↦ (disjointOpenSeqAux A step hAinf (n + 1)).2.2.1 (Fin.last n),
    fun m n hmn ↦ ?_⟩
  let N : ℕ := max m n + 1
  have hm : m < N := Nat.lt_succ_of_le (le_max_left m n)
  have hn : n < N := Nat.lt_succ_of_le (le_max_right m n)
  have hprefix : ∀ (d k : ℕ) (hk : k < k + 1 + d),
      (disjointOpenSeqAux A step hAinf (k + 1 + d)).1 ⟨k, hk⟩ =
        (disjointOpenSeqAux A step hAinf (k + 1)).1 (Fin.last k) := by
    intro d
    induction d with
    | zero => intro k hk; rfl
    | succ d ihd =>
      intro k hk
      have hk' : k < k + 1 + d := (Nat.lt_succ_self k).trans_le (Nat.le_add_right _ _)
      have hstep_eq : (disjointOpenSeqAux A step hAinf (k + 1 + (d + 1))).1 ⟨k, hk⟩ =
          (disjointOpenSeqAux A step hAinf (k + 1 + d)).1 ⟨k, hk'⟩ :=
        Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + d + 1) ↦ Set X) _ _ ⟨k, hk'⟩
      exact hstep_eq.trans (ihd k hk')
  obtain ⟨dm, hdm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
  obtain ⟨dn, hdn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
  have hpm : (disjointOpenSeqAux A step hAinf N).1 ⟨m, hm⟩ =
      (disjointOpenSeqAux A step hAinf (m + 1)).1 (Fin.last m) :=
    (disjointOpenSeqAuxEval hdm ⟨m, hm⟩).trans (hprefix dm m (hdm ▸ hm))
  have hpn : (disjointOpenSeqAux A step hAinf N).1 ⟨n, hn⟩ =
      (disjointOpenSeqAux A step hAinf (n + 1)).1 (Fin.last n) :=
    (disjointOpenSeqAuxEval hdn ⟨n, hn⟩).trans (hprefix dn n (hdn ▸ hn))
  dsimp only
  rw [← hpm, ← hpn]
  exact (disjointOpenSeqAux A step hAinf N).2.2.2.1 ⟨m, hm⟩ ⟨n, hn⟩ fun hEq ↦
    hmn (Fin.mk.inj hEq)

private lemma discreteTopology_of_forall_isCompact_finite {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] (hfin : ∀ A : Set X, IsCompact A → A.Finite) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  have hKfin : K.Finite := hfin K hKc
  have hKdiff_closed : IsClosed (K \ {x}) := hKfin.sdiff.isClosed
  have hx_mem_compl : x ∈ (K \ {x})ᶜ := fun hx ↦ hx.2 rfl
  have hsingle_eq : K ∩ (K \ {x})ᶜ = ({x} : Set X) := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hyK, hy⟩ ↦ by_contra fun hyx ↦ hy ⟨hyK, hyx⟩,
      fun hy ↦ by
        rw [mem_singleton_iff.mp hy]
        exact ⟨mem_of_mem_nhds hKx, fun h ↦ h.2 rfl⟩⟩
  have hnhds : ({x} : Set X) ∈ 𝓝 x := by
    rw [← hsingle_eq]
    exact Filter.inter_mem hKx (hKdiff_closed.isOpen_compl.mem_nhds hx_mem_compl)
  exact isOpen_iff_mem_nhds.mpr fun y hy ↦ by
    rw [mem_singleton_iff.mp hy]
    exact hnhds

/-- **Theorem**: For a locally compact Hausdorff space `X` and a non-discrete
separable metric space `Y`, the Suslin property of `MU(X, Y)`, the local Suslin property of
`MU(X, Y)`, and the discreteness of `X` are equivalent. -/
theorem hasSuslinProperty_minimalUscoSpace_tfae
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [SeparableSpace Y]
    (hnd : ¬ DiscreteTopology Y) :
    List.TFAE [
      TopologicalSpace.HasSuslinProperty (MinimalUscoSpace X Y),
      IsLocallySuslin (MinimalUscoSpace X Y),
      DiscreteTopology X] := by
  tfae_have 1 → 2 := fun h ↦ isLocallySuslin_of_hasSuslinProperty h
  tfae_have 2 → 3 := by
    classical
    intro hloc
    refine discreteTopology_of_forall_isCompact_finite fun A hAc ↦ ?_
    by_contra hAinf
    obtain ⟨V, hVo, hVA, hVdisj⟩ :=
      exists_pairwise_disjoint_isOpen_inter_nonempty (A := A) hAinf
    choose x hxV hxA using hVA
    have hnot_open_all : ¬ ∀ a : Y, IsOpen ({a} : Set Y) :=
      fun hall ↦ hnd (discreteTopology_iff_isOpen_singleton.mpr hall)
    push Not at hnot_open_all
    obtain ⟨a, ha_not_open⟩ := hnot_open_all
    obtain ⟨U', hU'nhds, hU'sus⟩ := hloc (constMinimalUsco X a)
    obtain ⟨⟨B, ε⟩, ⟨hBc, hε⟩, hBU'⟩ :=
      (MinimalUscoSpace.hasBasis_nhds (constMinimalUsco X a)).mem_iff.mp hU'nhds
    let K : Set X := A ∪ B
    have hKc : IsCompact K := hAc.union hBc
    let U₀ : Set (MinimalUscoSpace X Y) := (constMinimalUsco X a).ball K ε
    have hU₀_open : IsOpen U₀ := isOpen_constMinimalUsco_ball a hKc hε
    have hU₀_sub : U₀ ⊆ U' := fun G hG ↦ hBU'
      (MinimalUscoSpace.mem_ball.mpr fun z hzB ↦ MinimalUscoSpace.mem_ball.mp hG z (Or.inr hzB))
    have hU₀_sus : TopologicalSpace.HasSuslinProperty U₀ :=
      hasSuslinProperty_of_isOpen_subset hU₀_open hU₀_sub hU'sus
    have hnot_sub_ball : ¬ Metric.ball a (ε / 2) ⊆ ({a} : Set Y) := fun hsub ↦
      ha_not_open (isOpen_iff_mem_nhds.mpr fun y hy ↦ by
        rw [mem_singleton_iff.mp hy]
        exact Filter.mem_of_superset (Metric.ball_mem_nhds a (half_pos hε)) hsub)
    obtain ⟨b, hb_ball, hba⟩ := not_subset.mp hnot_sub_ball
    rw [mem_singleton_iff] at hba
    let δ : ℝ := dist a b
    have hδ_pos : 0 < δ := dist_pos.mpr (Ne.symm hba)
    have hδ_lt : δ < ε / 2 := by
      simpa only [δ, Metric.mem_ball, dist_comm] using hb_ball
    let W : (ℕ → Bool) → Set X := fun h ↦ ⋃ n ∈ {n : ℕ | h n = true}, V n
    have hWo : ∀ h : ℕ → Bool, IsOpen (W h) := fun h ↦ isOpen_biUnion fun n _ ↦ hVo n
    let F : (ℕ → Bool) → MinimalUscoSpace X Y := fun h ↦
      MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco (W h) a b)
        (isMinimalUsco_twoPointMinimalUsco (hWo h) a b)
    let Ball : (ℕ → Bool) → Set (MinimalUscoSpace X Y) := fun h ↦ (F h).ball K (δ / 4)
    let OpenBall : (ℕ → Bool) → Set (MinimalUscoSpace X Y) := fun h ↦ interior (Ball h)
    have hFh_OpenBall : ∀ h, F h ∈ OpenBall h := fun h ↦
      mem_interior_iff_mem_nhds.mpr
        ((MinimalUscoSpace.hasBasis_nhds (F h)).mem_of_mem (i := (K, δ / 4)) ⟨hKc, by positivity⟩)
    have hBall_sub : ∀ h, Ball h ⊆ U₀ := by
      intro h G hG
      rw [MinimalUscoSpace.mem_ball] at hG ⊢
      intro z hzK
      have hsub_pair : F h z ⊆ {a, b} := by
        simpa [F] using twoPointMinimalUsco_subset_pair (W h) a b z
      have hdist_aFh : Metric.hausdorffDist (constMinimalUsco X a z) (F h z) ≤ δ := by
        rw [constMinimalUsco_apply]
        refine Metric.hausdorffDist_le_of_infDist hδ_pos.le (fun u hu ↦ ?_) (fun v hv ↦ ?_)
        · rw [mem_singleton_iff.mp hu]
          obtain ⟨v₀, hv₀⟩ := (F h).nonempty z
          have hv₀_le : dist a v₀ ≤ δ := by
            rcases hsub_pair hv₀ with rfl | rfl
            · rw [dist_self]; exact hδ_pos.le
            · exact le_rfl
          exact (Metric.infDist_le_dist_of_mem hv₀).trans hv₀_le
        · rw [Metric.infDist_singleton]
          rcases hsub_pair hv with rfl | rfl
          · rw [dist_self]; exact hδ_pos.le
          · rw [dist_comm]
      have hfin : Metric.hausdorffEDist (constMinimalUsco X a z) (F h z) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((constMinimalUsco X a).nonempty z) ((F h).nonempty z)
          ((constMinimalUsco X a).isCompact z).isBounded ((F h).isCompact z).isBounded
      calc
        Metric.hausdorffDist (constMinimalUsco X a z) (G z) ≤
            Metric.hausdorffDist (constMinimalUsco X a z) (F h z) +
              Metric.hausdorffDist (F h z) (G z) :=
          Metric.hausdorffDist_triangle hfin
        _ < δ + δ / 4 := add_lt_add_of_le_of_lt hdist_aFh (hG z hzK)
        _ < ε := by linarith
    have hBall_disj : Pairwise fun h g : ℕ → Bool ↦ Disjoint (Ball h) (Ball g) := by
      intro h g hhg
      obtain ⟨n, hhn⟩ := Function.ne_iff.mp hhg
      have hxK : x n ∈ K := Or.inl (hxA n)
      have hval_eval : ∀ f : ℕ → Bool,
          (f n = true → F f (x n) = {a}) ∧ (f n = false → F f (x n) = {b}) := by
        intro f
        refine ⟨fun hft ↦ ?_, fun hff ↦ ?_⟩
        · have hxWf : x n ∈ W f := mem_biUnion hft (hxV n)
          simpa [F] using twoPointMinimalUsco_of_mem a b (hWo f) hxWf
        · have hx_not_cl : x n ∉ closure (W f) := by
            rw [mem_closure_iff]
            push Not
            refine ⟨V n, hVo n, hxV n, ?_⟩
            rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
            intro u huV huW
            obtain ⟨m, hm, huVm⟩ := mem_iUnion₂.mp huW
            have hmn : m ≠ n := fun hEq ↦ by
              rw [hEq] at hm
              exact Bool.false_ne_true (hff.symm.trans hm)
            exact Set.disjoint_left.mp (hVdisj hmn) huVm huV
          simpa [F] using twoPointMinimalUsco_of_notMem_closure a b hx_not_cl
      have hdist_FG : Metric.hausdorffDist (F h (x n)) (F g (x n)) = δ := by
        cases hhn_val : h n <;> cases hgn_val : g n
        · exact (hhn (hhn_val.trans hgn_val.symm)).elim
        · rw [(hval_eval h).2 hhn_val, (hval_eval g).1 hgn_val, Metric.hausdorffDist,
            Metric.hausdorffEDist_singleton, ← dist_edist, dist_comm]
        · rw [(hval_eval h).1 hhn_val, (hval_eval g).2 hgn_val, Metric.hausdorffDist,
            Metric.hausdorffEDist_singleton, ← dist_edist]
        · exact (hhn (hhn_val.trans hgn_val.symm)).elim
      rw [Set.disjoint_left]
      intro G hGh hGg
      rw [MinimalUscoSpace.mem_ball] at hGh hGg
      have hfin : Metric.hausdorffEDist (F h (x n)) (G (x n)) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((F h).nonempty (x n)) (G.nonempty (x n))
          ((F h).isCompact (x n)).isBounded (G.isCompact (x n)).isBounded
      have hcomm : Metric.hausdorffDist (G (x n)) (F g (x n)) =
          Metric.hausdorffDist (F g (x n)) (G (x n)) := Metric.hausdorffDist_comm
      have hlt : δ < δ / 4 + δ / 4 := calc
        δ = Metric.hausdorffDist (F h (x n)) (F g (x n)) := hdist_FG.symm
        _ ≤ Metric.hausdorffDist (F h (x n)) (G (x n)) +
              Metric.hausdorffDist (G (x n)) (F g (x n)) :=
          Metric.hausdorffDist_triangle hfin
        _ = Metric.hausdorffDist (F h (x n)) (G (x n)) +
              Metric.hausdorffDist (F g (x n)) (G (x n)) := by rw [hcomm]
        _ < δ / 4 + δ / 4 := add_lt_add (hGh (x n) hxK) (hGg (x n) hxK)
      linarith
    let C : (ℕ → Bool) → Set U₀ := fun h ↦ Subtype.val ⁻¹' OpenBall h
    have hC_inj : Function.Injective C := by
      intro h g hEq
      by_contra hne
      have hmem : (⟨F h, hBall_sub h (interior_subset (hFh_OpenBall h))⟩ : U₀) ∈ C h :=
        hFh_OpenBall h
      rw [hEq] at hmem
      exact Set.disjoint_left.mp (hBall_disj hne)
        (interior_subset (hFh_OpenBall h)) (interior_subset hmem)
    have hcell : TopologicalSpace.IsCellularFamily (Set.range C) := by
      refine TopologicalSpace.isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨h, rfl⟩
        exact ⟨isOpen_interior.preimage continuous_subtype_val,
          ⟨⟨F h, hBall_sub h (interior_subset (hFh_OpenBall h))⟩, hFh_OpenBall h⟩⟩
      · rintro _ ⟨h, rfl⟩ _ ⟨g, rfl⟩ hne
        have hhg : h ≠ g := fun hEq ↦ hne (congr_arg C hEq)
        exact ((hBall_disj hhg).mono interior_subset interior_subset).preimage Subtype.val
    rw [← image_univ] at hcell
    have hcnt_bool : Countable (ℕ → Bool) := countable_univ_iff.mp
      (countable_of_injective_of_countable_image hC_inj.injOn
        (hU₀_sus.countable_of_isCellularFamily hcell))
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let f' : ℕ → Set ℕ := fun n ↦ {m : ℕ | f n m = true}
    exact Function.cantor_surjective f' fun s ↦ by
      obtain ⟨n, hn⟩ := hf (fun m ↦ @decide (m ∈ s) (Classical.propDecidable _))
      refine ⟨n, ?_⟩
      ext m
      have hnm := congrFun hn m
      simp only [f', Set.mem_ofPred_eq]
      rw [hnm]
      exact ⟨@of_decide_eq_true (m ∈ s) _, @decide_eq_true (m ∈ s) _⟩
  tfae_have 3 → 1 := by
    intro _
    have hpi : TopologicalSpace.HasSuslinProperty (X → Y) :=
      TopologicalSpace.HasSuslinProperty.pi_of_separableSpace fun _ : X ↦ Y
    exact (discreteUniformEquiv X Y).toHomeomorph.hasSuslinProperty_iff.mpr hpi
  tfae_finish

end Cellularity

/-! ### Infinite-floored cardinal invariants and Proposition 3.17 -/

section CardinalInvariants

universe u v

/-- The infinite-floored cofinality `cf(K(X), ⊆) = max ℵ₀ (min {|Q| : Q cofinal in K(X)})`
of the family of compact subsets of `X` ordered by inclusion. -/
noncomputable def compactCofinality (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max Cardinal.aleph0
    (sInf {#Q | (Q : Set (Set X))
      (_ : (∀ K ∈ Q, IsCompact K) ∧ ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K)})

theorem compactCofinality_def (X : Type u) [TopologicalSpace X] :
    compactCofinality X = max Cardinal.aleph0
      (sInf {#Q | (Q : Set (Set X))
        (_ : (∀ K ∈ Q, IsCompact K) ∧ ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K)}) := by
  rfl

/-- The infinite-floored tightness `max ℵ₀ t(Z)` of a topological space `Z`. -/
noncomputable def infiniteTightness (Z : Type u) [TopologicalSpace Z] : Cardinal.{u} :=
  max Cardinal.aleph0 (TopologicalSpace.topologicalTightness Z)

theorem infiniteTightness_def (Z : Type u) [TopologicalSpace Z] :
    infiniteTightness Z = max Cardinal.aleph0 (TopologicalSpace.topologicalTightness Z) := by
  rfl

/-- The infinite-floored character `max ℵ₀ χ(Z)` of a topological space `Z`. -/
noncomputable def infiniteCharacter (Z : Type u) [TopologicalSpace Z] : Cardinal.{u} :=
  max Cardinal.aleph0 (TopologicalSpace.spaceCharacter Z)

theorem infiniteCharacter_def (Z : Type u) [TopologicalSpace Z] :
    infiniteCharacter Z = max Cardinal.aleph0 (TopologicalSpace.spaceCharacter Z) := by
  rfl

/-- The infinite-floored uniform weight `max ℵ₀ w(Z, U)` of a uniform space `Z`. -/
noncomputable def infiniteUniformWeight (Z : Type u) [UniformSpace Z] : Cardinal.{u} :=
  max Cardinal.aleph0 (QuasiUniformity.uniformCharacter (𝓤 Z).sets)

theorem infiniteUniformWeight_def (Z : Type u) [UniformSpace Z] :
    infiniteUniformWeight Z =
      max Cardinal.aleph0 (QuasiUniformity.uniformCharacter (𝓤 Z).sets) := by
  rfl

private lemma nonempty_compactCofinality_set (X : Type u) [TopologicalSpace X] :
    {#Q | (Q : Set (Set X))
      (_ : (∀ K ∈ Q, IsCompact K) ∧ ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K)}.Nonempty :=
  ⟨#{K : Set X | IsCompact K}, {K : Set X | IsCompact K},
    ⟨fun _ h ↦ h, fun L hL ↦ ⟨L, hL, Subset.rfl⟩⟩, rfl⟩

private lemma exists_cofinal_isCompact_card_le (X : Type u) [TopologicalSpace X] :
    ∃ Q : Set (Set X), (∀ K ∈ Q, IsCompact K) ∧
      (∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K) ∧ #Q ≤ compactCofinality X := by
  obtain ⟨Q, ⟨hQc, hcof⟩, hcard⟩ := csInf_mem (nonempty_compactCofinality_set X)
  exact ⟨Q, hQc, hcof, hcard.le.trans (le_max_right _ _)⟩

private lemma compactCofinality_le_of_cofinal {X : Type u} [TopologicalSpace X]
    {Q : Set (Set X)} (hQc : ∀ K ∈ Q, IsCompact K)
    (hcof : ∀ L : Set X, IsCompact L → ∃ K ∈ Q, L ⊆ K) :
    compactCofinality X ≤ max Cardinal.aleph0 #Q :=
  max_le_max_left Cardinal.aleph0
    (csInf_le (OrderBot.bddBelow _) ⟨Q, ⟨hQc, hcof⟩, rfl⟩)

private lemma compactCofinality_le_aleph0_iff_hemicompactSpace (X : Type u)
    [TopologicalSpace X] :
    compactCofinality X ≤ Cardinal.aleph0 ↔ HemicompactSpace X := by
  constructor
  · intro hle
    obtain ⟨Q, hQc, hcof, hQcard⟩ := exists_cofinal_isCompact_card_le X
    have hQcnt : Q.Countable := Cardinal.mk_le_aleph0_iff.mp (hQcard.trans hle)
    have hQne : Q.Nonempty := by
      obtain ⟨K, hKQ, -⟩ := hcof ∅ isCompact_empty
      exact ⟨K, hKQ⟩
    obtain ⟨K, rfl⟩ := hQcnt.exists_eq_range hQne
    refine hemicompactSpace_iff.mpr ⟨K, fun n ↦ hQc _ (mem_range_self n), fun L hL ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hLK⟩ := hcof L hL
    exact ⟨n, hLK⟩
  · intro hhemi
    obtain ⟨K, hKc, hcof⟩ := hemicompactSpace_iff.mp hhemi
    refine (compactCofinality_le_of_cofinal (Q := Set.range K)
      (by rintro _ ⟨n, rfl⟩; exact hKc n) (fun L hL ↦ ?_)).trans ?_
    · obtain ⟨n, hn⟩ := hcof L hL
      exact ⟨K n, mem_range_self n, hn⟩
    · exact max_le le_rfl (Cardinal.mk_le_aleph0_iff.mpr (countable_range K))

private lemma spaceCharacter_le_uniformCharacter (Z : Type u) [UniformSpace Z] :
    TopologicalSpace.spaceCharacter Z ≤ QuasiUniformity.uniformCharacter (𝓤 Z).sets := by
  obtain ⟨ℬ, hℬ, hcard⟩ :=
    QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter (𝓤 Z).sets
  rw [← hcard]
  refine ciSup_le' fun z ↦ ?_
  let 𝒩 : Set (Set Z) := Set.range fun B : ℬ ↦ interior (SetRel.ball B.1 z)
  have hsub : 𝒩 ⊆ TopologicalSpace.openNhds z := by
    rintro _ ⟨B, rfl⟩
    refine ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact SetRel.ball_mem_nhds z (hℬ.subset B.2)
  have hbase : ∀ U ∈ TopologicalSpace.openNhds z, ∃ N ∈ 𝒩, N ⊆ U := by
    rintro U ⟨hUo, hzU⟩
    obtain ⟨V, hV, hVU⟩ :=
      Filter.eventually_iff_exists_mem.mp (mem_nhds_uniformity_iff_left.mp (hUo.mem_nhds hzU))
    obtain ⟨B, hB, hBV⟩ := hℬ.exists_subset hV
    exact ⟨interior (SetRel.ball B z), ⟨⟨B, hB⟩, rfl⟩,
      interior_subset.trans fun y hy ↦ hVU (y, z) (hBV (SetRel.mem_ball.mp hy)) rfl⟩
  exact (TopologicalSpace.pointCharacter_le_of_isBase hsub hbase).trans Cardinal.mk_range_le

private lemma infiniteUniformWeight_minimalUscoSpace_le_lift_compactCofinality
    (X : Type u) (Y : Type v) [TopologicalSpace X] [MetricSpace Y] :
    infiniteUniformWeight (MinimalUscoSpace X Y) ≤
      Cardinal.lift.{v, u} (compactCofinality X) := by
  obtain ⟨Q, hQc, hcof, hQcard⟩ := exists_cofinal_isCompact_card_le X
  let ent : Q × ℕ → Set (MinimalUscoSpace X Y × MinimalUscoSpace X Y) := fun p ↦
    {fg | ∀ x ∈ p.1.1, Metric.hausdorffDist (fg.1 x) (fg.2 x) < 1 / (p.2 + 1 : ℝ)}
  let ℬ : Set (Set (MinimalUscoSpace X Y × MinimalUscoSpace X Y)) := Set.range ent
  have hℬ : QuasiUniformity.IsQuasiUniformityBase (𝓤 (MinimalUscoSpace X Y)).sets ℬ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨K, n⟩, rfl⟩
      exact (MinimalUscoSpace.hasBasis_uniformity).mem_of_mem
        (i := (K.1, 1 / (n + 1 : ℝ))) ⟨hQc K.1 K.2, by positivity⟩
    · intro U hU
      obtain ⟨⟨L, ε⟩, ⟨hLc, hε⟩, hLU⟩ :=
        (MinimalUscoSpace.hasBasis_uniformity).mem_iff.mp hU
      obtain ⟨K, hKQ, hLK⟩ := hcof L hLc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨ent (⟨K, hKQ⟩, n), mem_range_self _, fun fg hfg ↦ hLU fun x hxL ↦ ?_⟩
      exact (hfg x (hLK hxL)).trans hn
  have hcf_aleph0 : Cardinal.aleph0 ≤ Cardinal.lift.{v, u} (compactCofinality X) :=
    Cardinal.lift_aleph0.{v, u} ▸ Cardinal.lift_le.mpr (le_max_left Cardinal.aleph0 _)
  have hℬ_card : #ℬ ≤ Cardinal.lift.{v, u} (compactCofinality X) := by
    have hprod_u : #(Q × ℕ) ≤ compactCofinality X := by
      rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0,
        Cardinal.lift_id'.{0, u}]
      exact (mul_le_mul' hQcard (le_max_left Cardinal.aleph0 _)).trans
        (Cardinal.mul_eq_self (le_max_left Cardinal.aleph0 _)).le
    have h1 := Cardinal.mk_range_le_lift.{u, max u v} (f := ent)
    have h2 :
        Cardinal.lift.{max u v, u} #(Q × ℕ) ≤ Cardinal.lift.{v, u} (compactCofinality X) := by
      rw [Cardinal.lift_umax.{u, v}]
      exact Cardinal.lift_le.{v, u}.mpr hprod_u
    exact (Cardinal.lift_id'.{u, max u v} #ℬ).symm.trans_le (h1.trans h2)
  exact max_le hcf_aleph0
    ((QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hℬ).trans hℬ_card)

private lemma lift_compactCofinality_le_infiniteTightness_minimalUscoSpace
    (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    Cardinal.lift.{v, u} (compactCofinality X) ≤
      infiniteTightness (MinimalUscoSpace X Y) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  let ε : ℝ := dist a b / 2
  have hε_pos : 0 < ε := half_pos (dist_pos.mpr hab)
  have hε_lt : ε < dist a b := half_lt_self (dist_pos.mpr hab)
  let fam : {K : Set X // IsCompact K} → MinimalUscoSpace X Y := fun K ↦
    MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco (interior K.1) a b)
      (isMinimalUsco_twoPointMinimalUsco isOpen_interior a b)
  let 𝓕 : Set (MinimalUscoSpace X Y) := Set.range fam
  have hmem_cl : constMinimalUsco X a ∈ closure 𝓕 := by
    rw [mem_closure_iff_nhds_basis (MinimalUscoSpace.hasBasis_nhds (constMinimalUsco X a))]
    rintro ⟨L, η⟩ ⟨hLc, hη⟩
    obtain ⟨U, hUo, hLU, hcl⟩ := exists_isOpen_superset_isCompact_closure hLc
    let Q : {K : Set X // IsCompact K} := ⟨closure U, hcl⟩
    refine ⟨fam Q, ⟨mem_range_self Q, ?_⟩⟩
    rw [MinimalUscoSpace.mem_ball]
    intro x hxL
    have hx_int : x ∈ interior Q.1 :=
      interior_maximal subset_closure hUo (hLU hxL)
    have hval : fam Q x = {a} := by
      simpa [fam] using twoPointMinimalUsco_of_mem a b isOpen_interior hx_int
    rw [constMinimalUsco_apply, hval, Metric.hausdorffDist_self_zero]
    exact hη
  obtain ⟨𝓕₀, h𝓕₀_sub, h𝓕₀_card, hmem_cl₀⟩ :=
    TopologicalSpace.topologicalTightness_le_iff.mp le_rfl hmem_cl
  choose φ hφ using fun F : 𝓕₀ ↦ h𝓕₀_sub F.2
  let 𝒬 : Set (Set X) := Set.range fun F : 𝓕₀ ↦ (φ F).1
  have hcf_le : compactCofinality X ≤ max Cardinal.aleph0 (#𝒬 : Cardinal.{u}) := by
    refine compactCofinality_le_of_cofinal (Q := 𝒬) ?_ ?_
    · rintro _ ⟨F, rfl⟩
      exact (φ F).2
    · intro L hLc
      have hball : (constMinimalUsco X a).ball L ε ∈ 𝓝 (constMinimalUsco X a) :=
        (MinimalUscoSpace.hasBasis_nhds (constMinimalUsco X a)).mem_of_mem
          (i := (L, ε)) ⟨hLc, hε_pos⟩
      obtain ⟨G, hGball, hG𝓕₀⟩ := mem_closure_iff_nhds.mp hmem_cl₀ _ hball
      let F₀ : 𝓕₀ := ⟨G, hG𝓕₀⟩
      refine ⟨(φ F₀).1, mem_range_self F₀, fun x hxL ↦ ?_⟩
      by_contra hxK
      have hx_not_cl : x ∉ closure (interior (φ F₀).1) := fun hxcl ↦
        hxK (((φ F₀).2.isClosed.closure_subset_iff.mpr interior_subset) hxcl)
      have hGx : G x = {b} := by
        change F₀.1 x = {b}
        rw [← hφ F₀]
        simpa [fam] using twoPointMinimalUsco_of_notMem_closure a b hx_not_cl
      have hdist : Metric.hausdorffDist (constMinimalUsco X a x) (G x) < ε :=
        MinimalUscoSpace.mem_ball.mp hGball x hxL
      rw [constMinimalUsco_apply, hGx, Metric.hausdorffDist,
        Metric.hausdorffEDist_singleton, ← dist_edist] at hdist
      linarith
  have h𝒬_card : Cardinal.lift.{v, u} (#𝒬 : Cardinal.{u}) ≤ (#𝓕₀ : Cardinal.{max u v}) := by
    have h1 := Cardinal.mk_range_le_lift.{max u v, u} (f := fun F : 𝓕₀ ↦ (φ F).1)
    rw [Cardinal.lift_umax] at h1
    exact h1.trans (Cardinal.lift_id'.{u, max u v} (#𝓕₀ : Cardinal.{max u v})).le
  calc
    Cardinal.lift.{v, u} (compactCofinality X) ≤
        Cardinal.lift.{v, u} (max Cardinal.aleph0 (#𝒬 : Cardinal.{u})) :=
      Cardinal.lift_le.mpr hcf_le
    _ = max Cardinal.aleph0 (Cardinal.lift.{v, u} (#𝒬 : Cardinal.{u})) := by simp
    _ ≤ infiniteTightness (MinimalUscoSpace X Y) :=
      max_le (le_max_left _ _) (h𝒬_card.trans (h𝓕₀_card.trans (le_max_right _ _)))

/-- **Proposition**: For a locally compact Hausdorff space `X` and a nontrivial
metric space `Y`, the infinite-floored tightness, character, and uniform weight of `MU(X, Y)` all
equal the infinite-floored cofinality of `K(X)`. -/
theorem tightness_eq_character_eq_uniformWeight_eq_compactCofinality
    (X Y : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    infiniteTightness (MinimalUscoSpace X Y) = infiniteCharacter (MinimalUscoSpace X Y) ∧
      infiniteCharacter (MinimalUscoSpace X Y) =
        infiniteUniformWeight (MinimalUscoSpace X Y) ∧
      infiniteUniformWeight (MinimalUscoSpace X Y) = compactCofinality X := by
  have h1 : infiniteTightness (MinimalUscoSpace X Y) ≤
      infiniteCharacter (MinimalUscoSpace X Y) :=
    max_le_max_left Cardinal.aleph0
      (TopologicalSpace.topologicalTightness_le_spaceCharacter (MinimalUscoSpace X Y))
  have h2 : infiniteCharacter (MinimalUscoSpace X Y) ≤
      infiniteUniformWeight (MinimalUscoSpace X Y) :=
    max_le_max_left Cardinal.aleph0 (spaceCharacter_le_uniformCharacter (MinimalUscoSpace X Y))
  have h3 : infiniteUniformWeight (MinimalUscoSpace X Y) ≤ compactCofinality X := by
    simpa using infiniteUniformWeight_minimalUscoSpace_le_lift_compactCofinality X Y
  have h4 : compactCofinality X ≤ infiniteTightness (MinimalUscoSpace X Y) := by
    simpa using lift_compactCofinality_le_infiniteTightness_minimalUscoSpace X Y
  exact ⟨le_antisymm h1 (h2.trans (h3.trans h4)),
    le_antisymm h2 (h3.trans (h4.trans h1)),
    le_antisymm h3 (h4.trans (h1.trans h2))⟩

private lemma compactCofinality_le_aleph0_of_infiniteTightness_le_aleph0
    (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y]
    (ht : infiniteTightness (MinimalUscoSpace X Y) ≤ Cardinal.aleph0) :
    compactCofinality X ≤ Cardinal.aleph0 := by
  have h1 : Cardinal.lift.{v, u} (compactCofinality X) ≤
      Cardinal.lift.{v, u} Cardinal.aleph0 :=
    (lift_compactCofinality_le_infiniteTightness_minimalUscoSpace X Y).trans
      (by simpa using ht)
  exact Cardinal.lift_le.{v, u}.mp h1

private lemma infiniteUniformWeight_le_aleph0_of_compactCofinality_le_aleph0
    (X : Type u) (Y : Type v) [TopologicalSpace X] [MetricSpace Y]
    (hcf : compactCofinality X ≤ Cardinal.aleph0) :
    infiniteUniformWeight (MinimalUscoSpace X Y) ≤ Cardinal.aleph0 := by
  have h1 : Cardinal.lift.{v, u} (compactCofinality X) ≤ Cardinal.aleph0 :=
    (Cardinal.lift_le.{v, u}.mpr hcf).trans (by simp)
  exact (infiniteUniformWeight_minimalUscoSpace_le_lift_compactCofinality X Y).trans h1

end CardinalInvariants

/-! ### Metrizability and second-countability
-/

section MetrizabilityAndSecondCountability

private lemma isCountablyTight_of_sequentialSpace (Z : Type*)
    [TopologicalSpace Z] [SequentialSpace Z] :
    TopologicalSpace.IsCountablyTight Z := by
  intro A z hz
  let S : Set Z := ⋃ (B : Set Z) (_ : B ⊆ A ∧ B.Countable), closure B
  have hS_seq : IsSeqClosed S := by
    intro u w huS huw
    choose B hB using fun n ↦ mem_iUnion₂.mp (huS n)
    let U : Set Z := ⋃ n : ℕ, B n
    have hUA : U ⊆ A := iUnion_subset fun n ↦ (hB n).1.1
    have hUcnt : U.Countable := countable_iUnion fun n ↦ (hB n).1.2
    have hwU : w ∈ closure U := isClosed_closure.mem_of_tendsto huw
      (Filter.Eventually.of_forall fun n ↦ closure_mono (subset_iUnion B n) (hB n).2)
    exact mem_iUnion₂.mpr ⟨U, ⟨hUA, hUcnt⟩, hwU⟩
  have hAS : A ⊆ S := fun a ha ↦ mem_iUnion₂.mpr
    ⟨{a}, ⟨singleton_subset_iff.mpr ha, countable_singleton a⟩, subset_closure (mem_singleton a)⟩
  have hzS : z ∈ S := (closure_minimal hAS hS_seq.isClosed) hz
  obtain ⟨B, ⟨hBA, hBcnt⟩, hzB⟩ := mem_iUnion₂.mp hzS
  exact ⟨B, hBA, hBcnt, hzB⟩

/-- **Theorem**: For a locally compact Hausdorff space `X` and a
nontrivial metric space `Y`, metrizability, first-countability, the Fréchet--Urysohn property,
sequentiality, and countable tightness of `MU(X, Y)` are all equivalent to hemicompactness of
`X`. -/
theorem metrizableSpace_minimalUscoSpace_tfae
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    List.TFAE [
      MetrizableSpace (MinimalUscoSpace X Y),
      FirstCountableTopology (MinimalUscoSpace X Y),
      FrechetUrysohnSpace (MinimalUscoSpace X Y),
      SequentialSpace (MinimalUscoSpace X Y),
      TopologicalSpace.IsCountablyTight (MinimalUscoSpace X Y),
      HemicompactSpace X] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ isCountablyTight_of_sequentialSpace (MinimalUscoSpace X Y)
  tfae_have 5 → 6 := by
    intro hct
    have htight_le : TopologicalSpace.topologicalTightness (MinimalUscoSpace X Y) ≤
        Cardinal.aleph0 :=
      (TopologicalSpace.isCountablyTight_iff_topologicalTightness_le_aleph0
        (MinimalUscoSpace X Y)).mp hct
    have hinf_tight : infiniteTightness (MinimalUscoSpace X Y) ≤ Cardinal.aleph0 :=
      max_le le_rfl htight_le
    rw [← compactCofinality_le_aleph0_iff_hemicompactSpace]
    exact compactCofinality_le_aleph0_of_infiniteTightness_le_aleph0 X Y hinf_tight
  tfae_have 6 → 1 := by
    intro hhemi
    have hcf_le : compactCofinality X ≤ Cardinal.aleph0 :=
      (compactCofinality_le_aleph0_iff_hemicompactSpace X).mpr hhemi
    have hw_le : QuasiUniformity.uniformCharacter (𝓤 (MinimalUscoSpace X Y)).sets ≤
        Cardinal.aleph0 := by
      refine (le_max_right Cardinal.aleph0 _).trans ?_
      rw [← infiniteUniformWeight_def]
      exact infiniteUniformWeight_le_aleph0_of_compactCofinality_le_aleph0 X Y hcf_le
    obtain ⟨ℬ, hℬ, hℬcnt⟩ :=
      QuasiUniformity.uniformCharacter_le_aleph0_iff_exists_countable_base.mp hw_le
    have hbasis : (𝓤 (MinimalUscoSpace X Y)).HasBasis (fun _ : ℬ ↦ True) Subtype.val :=
      ⟨fun U ↦ ⟨fun hU ↦ let ⟨B, hB, hBU⟩ := hℬ.exists_subset hU; ⟨⟨B, hB⟩, trivial, hBU⟩,
        fun ⟨B, _, hBU⟩ ↦ Filter.mem_of_superset (hℬ.subset B.2) hBU⟩⟩
    have : Countable ℬ := hℬcnt.to_subtype
    exact @UniformSpace.metrizableSpace (MinimalUscoSpace X Y) _
      hbasis.isCountablyGenerated inferInstance
  tfae_finish

/-- **Theorem**: For a locally compact Hausdorff space `X` and a
non-discrete separable metric space `Y`, second-countability and metrizability of `MU(X, Y)`, local
second-countability of `MU(X, Y)`, and countable discreteness of `X` are equivalent. -/
theorem secondCountableTopology_minimalUscoSpace_tfae
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [SeparableSpace Y]
    (hnd : ¬ DiscreteTopology Y) :
    List.TFAE [
      SecondCountableTopology (MinimalUscoSpace X Y) ∧ MetrizableSpace (MinimalUscoSpace X Y),
      IsLocallySecondCountable (MinimalUscoSpace X Y),
      Countable X ∧ DiscreteTopology X] := by
  tfae_have 1 → 2 := fun ⟨h2, _⟩ ↦ @isLocallySecondCountable_of_secondCountableTopology _ _ h2
  tfae_have 2 → 3 := by
    intro hloc2
    have _ : Nontrivial Y := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnd inferInstance
    have hfc : FirstCountableTopology (MinimalUscoSpace X Y) := hloc2.firstCountableTopology
    have hhemi : HemicompactSpace X :=
      ((metrizableSpace_minimalUscoSpace_tfae X Y).out 2 6).mp hfc
    have hdisc : DiscreteTopology X :=
      ((hasSuslinProperty_minimalUscoSpace_tfae X Y hnd).out 2 3).mp hloc2.isLocallySuslin
    obtain ⟨K, hKc, hcof⟩ := hemicompactSpace_iff.mp hhemi
    have huniv_cnt : (Set.univ : Set X).Countable := by
      have huniv_eq : (Set.univ : Set X) = ⋃ n : ℕ, K n := by
        ext x
        simp only [mem_univ, mem_iUnion, true_iff]
        obtain ⟨n, hn⟩ := hcof {x} isCompact_singleton
        exact ⟨n, hn (mem_singleton x)⟩
      rw [huniv_eq]
      exact countable_iUnion fun n ↦ (hKc n).finite_of_discrete.countable
    exact ⟨countable_univ_iff.mp huniv_cnt, hdisc⟩
  tfae_have 3 → 1 := by
    rintro ⟨hcnt, hdisc⟩
    let e : MinimalUscoSpace X Y ≃ₜ (X → Y) := (discreteUniformEquiv X Y).toHomeomorph
    have _ : SecondCountableTopology (MinimalUscoSpace X Y) :=
      e.isInducing.secondCountableTopology
    have _ : PseudoMetrizableSpace (MinimalUscoSpace X Y) :=
      e.isInducing.pseudoMetrizableSpace
    exact ⟨inferInstance, inferInstance⟩
  tfae_finish

end MetrizabilityAndSecondCountability

attribute [nolint defsWithUnderscore] IsLocallySuslin IsLocallySecondCountable compactCofinality
  infiniteTightness infiniteCharacter infiniteUniformWeight

end Papers.arxiv_2408_07409
