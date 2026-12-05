module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Spectrality and monoids", arXiv:2407.04644v2 (published in Palest. J. Math.,
14(1), (2025), pp. 423-426), https://arxiv.org/abs/2407.04644v2. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.LowerSpectral
public import Papers.arxiv_2407_04644.Defs

/-!
# Spectrality of Ideal Spaces of Monoids

Formalization of Section 3 of Amartya Goswami, *Spectrality and monoids* (`arXiv:2407.04644v2`,
published in *Palest. J. Math.*, 14(1), (2025), pp. 423–426), including the general open-subspace
criterion, the complete spectrality proof when the empty ideal is admitted (`ProperIdeal M`), the
sharp necessary-and-sufficient characterization for strictly nonempty proper ideals
(`NonemptyProperIdeal M`), the counterexample on `Multiplicative ℕ` satisfying the hypotheses of
Section 2, and nontrivial positive witnesses on `ℕ` and `Multiplicative ℕ`:

1. **Open compact sober subspaces of spectral spaces**:
   `Papers.arxiv_2407_04644.isSpectralSpace_of_isOpen_subtype` establishes that any quasi-compact,
   sober, open subspace of a spectral space is spectral.
2. **Spectrality of `ProperIdeal M` (admitting the empty ideal)**:
   - Step (1): `Papers.arxiv_2407_04644.spectralSpace_withLower` (spectrality of `WithLower
     (SemigroupIdeal M)` via Priestley's theorem).
   - Step (2): `Papers.arxiv_2407_04644.ProperIdeal.instCompactSpace` (quasi-compactness via
     Alexander's subbasis theorem).
   - Step (3): `Papers.arxiv_2407_04644.ProperIdeal.closure_singleton_eq_closedSubbasisSet`,
     `Papers.arxiv_2407_04644.ProperIdeal.instT0Space`,
     `Papers.arxiv_2407_04644.ProperIdeal.instQuasiSober` (singleton closures
     $\mathcal{C}_I = \mathcal{V}_I$, $T_0$, and sobriety).
   - Step (4): `Papers.arxiv_2407_04644.ProperIdeal.isOpenEmbedding_toWithLower` (open embedding
     into `WithLower (SemigroupIdeal M)`).
   - Main theorem: `Papers.arxiv_2407_04644.ProperIdeal.instSpectralSpace`.
3. **Sharp characterization and counterexample for `NonemptyProperIdeal M`**:
   - Unconditional properties: `Papers.arxiv_2407_04644.NonemptyProperIdeal.instCompactSpace`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.closure_singleton_eq_closedSubbasisSet`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.instT0Space`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.isOpenEmbedding_toNonemptyIdeal`.
   - Repaired spectrality theorem:
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_of_exists_least_nonempty` and
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.instSpectralSpaceOfMonoidWithZero`.
   - Exact equivalence for commutative monoids:
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.isIrreducible_univ_of_nonempty`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.quasiSober_iff_exists_least_nonempty`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_exists_least_nonempty`, and
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_nonempty_sInf_forall`.
   - Witnesses: `Papers.arxiv_2407_04644.ProperIdeal.instNontrivialNat`,
     `Papers.arxiv_2407_04644.ProperIdeal.spectralSpace_nat`,
     `Papers.arxiv_2407_04644.ProperIdeal.instNontrivialMultiplicativeNat`,
     `Papers.arxiv_2407_04644.ProperIdeal.spectralSpace_multiplicativeNat`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.instNontrivialNat`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_nat`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.isIrreducible_univ_multiplicativeNat`,
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_quasiSober_multiplicativeNat`, and
     `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_spectralSpace_multiplicativeNat`.

## Main declarations

- `Papers.arxiv_2407_04644.isSpectralSpace_of_isOpen_subtype`
- `Papers.arxiv_2407_04644.spectralSpace_withLower`
- `Papers.arxiv_2407_04644.ProperIdeal.instCompactSpace`,
  `Papers.arxiv_2407_04644.ProperIdeal.closure_singleton_eq_closedSubbasisSet`,
  `Papers.arxiv_2407_04644.ProperIdeal.instT0Space`,
  `Papers.arxiv_2407_04644.ProperIdeal.instQuasiSober`,
  `Papers.arxiv_2407_04644.ProperIdeal.isOpenEmbedding_toWithLower`,
  `Papers.arxiv_2407_04644.ProperIdeal.instSpectralSpace`
- `Papers.arxiv_2407_04644.NonemptyProperIdeal.instCompactSpace`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.closure_singleton_eq_closedSubbasisSet`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.instT0Space`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.isOpenEmbedding_toNonemptyIdeal`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_of_exists_least_nonempty`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.instSpectralSpaceOfMonoidWithZero`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.isIrreducible_univ_of_nonempty`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.quasiSober_iff_exists_least_nonempty`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_exists_least_nonempty`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_nonempty_sInf_forall`
- `Papers.arxiv_2407_04644.ProperIdeal.spectralSpace_nat`,
  `Papers.arxiv_2407_04644.ProperIdeal.spectralSpace_multiplicativeNat`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_nat`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.isIrreducible_univ_multiplicativeNat`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_quasiSober_multiplicativeNat`,
  `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_spectralSpace_multiplicativeNat`.

## Source correspondence

- `main.tex`:
  - Section 3, Lemma 3.2: `Papers.arxiv_2407_04644.isSpectralSpace_of_isOpen_subtype`
  - Section 3, Step (1): `Papers.arxiv_2407_04644.spectralSpace_withLower`
  - Section 3, Step (2): `Papers.arxiv_2407_04644.ProperIdeal.instCompactSpace`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.instCompactSpace`
  - Section 3, Step (3):
    `Papers.arxiv_2407_04644.ProperIdeal.closure_singleton_eq_closedSubbasisSet`,
    `Papers.arxiv_2407_04644.ProperIdeal.instT0Space`,
    `Papers.arxiv_2407_04644.ProperIdeal.instQuasiSober`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.closure_singleton_eq_closedSubbasisSet`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.instT0Space`
  - Section 3, Step (4): `Papers.arxiv_2407_04644.ProperIdeal.isOpenEmbedding_toWithLower`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.isOpenEmbedding_toNonemptyIdeal`
  - Section 3, Theorem 3.1:
    `Papers.arxiv_2407_04644.ProperIdeal.instSpectralSpace`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_of_exists_least_nonempty`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.instSpectralSpaceOfMonoidWithZero`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.spectralSpace_iff_exists_least_nonempty`,
    `Papers.arxiv_2407_04644.NonemptyProperIdeal.not_spectralSpace_multiplicativeNat`.
  - See `README.md` (`## Formalization Notes`) for details on the nonempty-ideal counterexample
    and both repairs.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2407_04644

/-! ### 1. Quasi-Compact Sober Open Subspaces of Spectral Spaces -/

/-- A quasi-compact, sober, open subspace of a spectral space is spectral. -/
theorem isSpectralSpace_of_isOpen_subtype {X : Type*} [TopologicalSpace X] [SpectralSpace X]
    {S : Set X} (hS : IsOpen S) [CompactSpace S] [QuasiSober S] : SpectralSpace S where
  toCompactSpace := ‹CompactSpace S›
  toQuasiSober := ‹QuasiSober S›
  toT0Space := hS.isOpenEmbedding_subtypeVal.isEmbedding.t0Space
  toPrespectralSpace := by
    have hopen : IsOpenEmbedding (Subtype.val : S → X) := hS.isOpenEmbedding_subtypeVal
    refine PrespectralSpace.of_isTopologicalBasis
      (B := {U : Set S | IsOpen U ∧ IsCompact U}) ?_ fun _ hU ↦ hU.2
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) fun x U hx hU ↦ ?_
    have hxU : (x : X) ∈ Subtype.val '' U := ⟨x, hx, rfl⟩
    obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
      (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
        hxU (hopen.isOpenMap _ hU)
    have him : Subtype.val '' (Subtype.val ⁻¹' V : Set S) = V :=
      image_preimage_eq_iff.mpr (hVU.trans (image_subset_range _ _))
    refine ⟨Subtype.val ⁻¹' V, ⟨hVo.preimage hopen.continuous, ?_⟩, hxV, fun y hy ↦ ?_⟩
    · rw [hopen.isEmbedding.isCompact_iff, him]
      exact hVc
    · exact Subtype.val_injective.mem_set_image.mp (hVU hy)
  toQuasiSeparatedSpace := by
    have hopen : IsOpenEmbedding (Subtype.val : S → X) := hS.isOpenEmbedding_subtypeVal
    refine ⟨fun U V hUo hUc hVo hVc ↦ ?_⟩
    have hUV : IsCompact ((Subtype.val '' U) ∩ (Subtype.val '' V)) :=
      QuasiSeparatedSpace.inter_isCompact _ _
        (hopen.isOpenMap _ hUo) (hUc.image hopen.continuous)
        (hopen.isOpenMap _ hVo) (hVc.image hopen.continuous)
    rw [← image_inter Subtype.val_injective] at hUV
    exact hopen.isEmbedding.isCompact_iff.mpr hUV

/-! ### 2. Spectrality of All Proper Ideals (`ProperIdeal`, Empty Ideal Included) -/

/-- The lattice of all left semigroup ideals of `M` equipped with the lower topology is a spectral
space. -/
theorem spectralSpace_withLower (M : Type*) [Mul M] :
    SpectralSpace (WithLower (SemigroupIdeal M)) :=
  inferInstance

namespace ProperIdeal

section Mul

/-- In `ProperIdeal M`, the closure of a singleton `{I}` equals the subbasic closed set
`closedSubbasisSet I.toIdeal`. -/
theorem closure_singleton_eq_closedSubbasisSet {M : Type*} [Mul M] (I : ProperIdeal M) :
    _root_.closure ({I} : Set (ProperIdeal M)) = closedSubbasisSet I.toIdeal := by
  rw [IsLower.closure_singleton, closedSubbasisSet_eq_Ici]

/-- For any magma `M`, `ProperIdeal M` equipped with the coarse lower topology is a $T_0$ space. -/
instance instT0Space (M : Type*) [Mul M] : T0Space (ProperIdeal M) :=
  IsLower.t0Space

/-- For any magma `M`, `ProperIdeal M` equipped with the coarse lower topology is quasi-sober:
every nonempty irreducible closed subset `Z` has generic point `sInf (toIdeal '' Z)`. -/
instance instQuasiSober (M : Type*) [Mul M] : QuasiSober (ProperIdeal M) := by
  refine ⟨fun {Z} hZ hZc ↦ ?_⟩
  obtain ⟨I₀, hI₀⟩ := hZ.nonempty
  let K : SemigroupIdeal M := sInf (toIdeal '' Z)
  have hKne : K ≠ ⊤ :=
    fun h ↦ I₀.ne_top (top_unique (h ▸ sInf_le ⟨I₀, hI₀, rfl⟩))
  let g : ProperIdeal M := ⟨K, hKne⟩
  refine ⟨g, ?_⟩
  rw [isGenericPoint_def, IsLower.closure_singleton]
  refine subset_antisymm ?_ fun I hI ↦
    le_iff.mpr (sInf_le (⟨I, hI, rfl⟩ : I.toIdeal ∈ toIdeal '' Z))
  have hgZ : g ∈ Z := by
    by_contra hg
    obtain ⟨b, hb, hgF, hFZ⟩ :=
      (IsLower.isTopologicalBasis (α := ProperIdeal M)).exists_subset_of_mem_open
        hg hZc.isOpen_compl
    obtain ⟨F, hFfin, rfl⟩ :=
      (hb : ∃ F : Set (ProperIdeal M), F.Finite ∧ (upperClosure F : Set (ProperIdeal M))ᶜ = b)
    have hZsub : Z ⊆ ⋃ I ∈ F, Ici I := by
      intro J hJ
      by_contra hJc
      exact hFZ (by simpa only [mem_compl_iff, coe_upperClosure] using hJc) hJ
    classical
    let t : Finset (Set (ProperIdeal M)) := hFfin.toFinset.image fun I ↦ Ici I
    have ht_closed : ∀ z ∈ t, IsClosed z := by
      rintro _ hz
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hz
      exact isClosed_Ici
    have ht_cov : Z ⊆ ⋃₀ (t : Set (Set (ProperIdeal M))) := by
      refine hZsub.trans fun J hJ ↦ ?_
      obtain ⟨I, hIF, hIJ⟩ := mem_iUnion₂.mp hJ
      exact mem_sUnion.mpr ⟨Ici I, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (hFfin.mem_toFinset.mpr hIF)), hIJ⟩
    obtain ⟨_, hz, hZ_sub⟩ := (isIrreducible_iff_sUnion_isClosed.mp hZ) t ht_closed ht_cov
    obtain ⟨I, hIF_fin, rfl⟩ := Finset.mem_image.mp hz
    have hIF : I ∈ F := hFfin.mem_toFinset.mp hIF_fin
    have hIg : I ≤ g :=
      le_iff.mpr (le_sInf fun _ ⟨J, hJ, hJe⟩ ↦ hJe ▸ le_iff.mp (hZ_sub hJ))
    rw [mem_compl_iff, coe_upperClosure] at hgF
    exact hgF (mem_iUnion₂.mpr ⟨I, hIF, hIg⟩)
  exact fun _ hJ ↦ (IsLower.isUpperSet_of_isClosed hZc) hJ hgZ

/-- The canonical map `I ↦ WithLower.toLower I.toIdeal` embeds `ProperIdeal M` as an open
subspace of `WithLower (SemigroupIdeal M)`. -/
theorem isOpenEmbedding_toWithLower (M : Type*) [Mul M] :
    IsOpenEmbedding (fun I : ProperIdeal M ↦ WithLower.toLower I.toIdeal) := by
  let f : ProperIdeal M → WithLower (SemigroupIdeal M) := fun I ↦ WithLower.toLower I.toIdeal
  have hinj : Function.Injective f := fun _ _ h ↦ ProperIdeal.ext (WithLower.toLower.injective h)
  have hind : IsInducing f := ⟨coarseLowerTopology_eq_induced M⟩
  have hrange : range f = ({WithLower.toLower (⊤ : SemigroupIdeal M)} :
      Set (WithLower (SemigroupIdeal M)))ᶜ := by
    ext x
    constructor
    · rintro ⟨I, rfl⟩ hx
      exact I.ne_top (WithLower.toLower.injective hx)
    · intro hx
      refine ⟨⟨WithLower.ofLower x, fun h ↦ hx ?_⟩, rfl⟩
      exact WithLower.ofLower.injective (by simpa only [WithLower.ofLower_toLower] using h)
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [hrange, WithLower.toLower_top, ← Ici_top]
  exact isClosed_Ici.isOpen_compl

end Mul

section Monoid

/-- For every monoid `M`, `ProperIdeal M` equipped with the coarse lower topology is compact,
proved via Alexander's subbasis theorem. -/
instance instCompactSpace (M : Type*) [Monoid M] : CompactSpace (ProperIdeal M) := by
  refine compactSpace_generateFrom (coarseLowerTopology_def M) fun P hP hcov ↦ ?_
  have hchoose : ∀ s : P, ∃ J : SemigroupIdeal M, (closedSubbasisSet J)ᶜ = s.1 :=
    fun s ↦ hP s.2
  choose J hJ using hchoose
  let K : SemigroupIdeal M := ⨆ s : P, J s
  have hK : K = ⊤ := by
    by_contra hKne
    let I : ProperIdeal M := ⟨K, hKne⟩
    have hI : I ∈ ⋃₀ P := hcov.symm ▸ mem_univ I
    obtain ⟨s, hsP, hIs⟩ := mem_sUnion.mp hI
    change I ∈ (⟨s, hsP⟩ : P).1 at hIs
    rw [← hJ ⟨s, hsP⟩, mem_compl_iff, mem_closedSubbasisSet_iff] at hIs
    exact hIs (le_iSup J ⟨s, hsP⟩)
  obtain ⟨s, hs⟩ := SemigroupIdeal.exists_mem_of_iSup_eq_top J hK
  have hs_univ : s.1 = univ := by
    rw [← hJ s, hs, closedSubbasisSet_top, compl_empty]
  exact ⟨{s.1}, singleton_subset_iff.mpr s.2, finite_singleton s.1,
    by simpa only [sUnion_singleton] using hs_univ⟩

/-- For every monoid `M`, the space `ProperIdeal M` of proper left semigroup ideals (including `⊥`)
equipped with the coarse lower topology is a spectral space. -/
instance instSpectralSpace (M : Type*) [Monoid M] : SpectralSpace (ProperIdeal M) := by
  let f : ProperIdeal M → WithLower (SemigroupIdeal M) := fun I ↦ WithLower.toLower I.toIdeal
  have hopen : IsOpenEmbedding f := isOpenEmbedding_toWithLower M
  have _ : SpectralSpace (WithLower (SemigroupIdeal M)) := spectralSpace_withLower M
  let e : ProperIdeal M ≃ₜ range f :=
    (Equiv.ofInjective f hopen.injective).toHomeomorphOfIsInducing
      (IsInducing.subtypeVal.of_comp_iff.mp hopen.isInducing)
  have _ : CompactSpace (range f) := e.compactSpace
  have _ : QuasiSober (range f) := e.symm.isOpenEmbedding.quasiSober
  have _ : SpectralSpace (range f) :=
    isSpectralSpace_of_isOpen_subtype hopen.isOpen_range
  exact e.isOpenEmbedding.spectralSpace

end Monoid

end ProperIdeal

/-! ### 3. Strictly Nonempty Proper Ideals (`NonemptyProperIdeal`) -/

namespace NonemptyProperIdeal

section Mul

/-- In `NonemptyProperIdeal M`, the closure of a singleton `{I}` equals `closedSubbasisSet
I.toNonemptyIdeal`. -/
theorem closure_singleton_eq_closedSubbasisSet {M : Type*} [Mul M] (I : NonemptyProperIdeal M) :
    _root_.closure ({I} : Set (NonemptyProperIdeal M)) = closedSubbasisSet I.toNonemptyIdeal := by
  rw [IsLower.closure_singleton, closedSubbasisSet_eq_Ici]

/-- For any magma `M`, `NonemptyProperIdeal M` equipped with the coarse lower topology is a $T_0$
space. -/
instance instT0Space (M : Type*) [Mul M] : T0Space (NonemptyProperIdeal M) :=
  IsLower.t0Space

/-- For any nonempty magma `M`, `toNonemptyIdeal` embeds `NonemptyProperIdeal M` as an open
subspace `{⊤}ᶜ` of `NonemptyIdeal M`. -/
theorem isOpenEmbedding_toNonemptyIdeal (M : Type*) [Mul M] [Nonempty M] :
    IsOpenEmbedding (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) := by
  have hind : IsInducing (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) :=
    ⟨coarseLowerTopology_eq_induced M⟩
  have hrange : range (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) =
      ({(⊤ : NonemptyIdeal M)} : Set (NonemptyIdeal M))ᶜ := by
    ext J
    constructor
    · rintro ⟨I, rfl⟩ htop
      exact I.ne_top (congrArg NonemptyIdeal.toIdeal htop)
    · intro hne
      refine ⟨⟨J.toIdeal, J.nonempty, fun h ↦ hne ?_⟩, rfl⟩
      exact NonemptyIdeal.toIdeal_injective h
  refine ⟨⟨hind, toNonemptyIdeal_injective⟩, ?_⟩
  rw [hrange, ← Ici_top]
  exact isClosed_Ici.isOpen_compl

end Mul

section Monoid

/-- For every monoid `M`, `NonemptyProperIdeal M` equipped with the coarse lower topology is
compact, proved via Alexander's subbasis theorem. -/
instance instCompactSpace (M : Type*) [Monoid M] : CompactSpace (NonemptyProperIdeal M) := by
  refine compactSpace_generateFrom (coarseLowerTopology_def M) fun P hP hcov ↦ ?_
  by_cases hPne : P.Nonempty
  · have hchoose : ∀ s : P, ∃ J : NonemptyIdeal M, (closedSubbasisSet J)ᶜ = s.1 :=
      fun s ↦ hP s.2
    choose J hJ using hchoose
    obtain ⟨s₀, hs₀⟩ := hPne
    let K : SemigroupIdeal M := ⨆ s : P, (J s).toIdeal
    have hKne : (K : Set M).Nonempty :=
      (J ⟨s₀, hs₀⟩).nonempty.mono (le_iSup (fun s : P ↦ (J s).toIdeal) ⟨s₀, hs₀⟩)
    have hK : K = ⊤ := by
      by_contra hKne_top
      let I : NonemptyProperIdeal M := ⟨K, hKne, hKne_top⟩
      have hI : I ∈ ⋃₀ P := hcov.symm ▸ mem_univ I
      obtain ⟨s, hsP, hIs⟩ := mem_sUnion.mp hI
      change I ∈ (⟨s, hsP⟩ : P).1 at hIs
      rw [← hJ ⟨s, hsP⟩, mem_compl_iff, mem_closedSubbasisSet_iff] at hIs
      exact hIs (le_iSup (fun t : P ↦ (J t).toIdeal) ⟨s, hsP⟩)
    obtain ⟨s, hs⟩ := SemigroupIdeal.exists_mem_of_iSup_eq_top (fun t : P ↦ (J t).toIdeal) hK
    have hs_univ : s.1 = univ := by
      rw [← hJ s]
      ext I
      simp only [mem_compl_iff, mem_closedSubbasisSet_iff, hs, top_le_iff, mem_univ, iff_true]
      exact I.ne_top
    exact ⟨{s.1}, singleton_subset_iff.mpr s.2, finite_singleton s.1,
      by simpa only [sUnion_singleton] using hs_univ⟩
  · rw [not_nonempty_iff_eq_empty] at hPne
    subst hPne
    exact ⟨∅, Subset.rfl, finite_empty, hcov⟩

/-- Repaired spectrality theorem for strictly nonempty proper ideals: whenever a monoid `M` admits
a least nonempty left ideal, `NonemptyProperIdeal M` with the coarse lower topology is a spectral
space. -/
theorem spectralSpace_of_exists_least_nonempty (M : Type*) [Monoid M]
    (hK : ∃ K : SemigroupIdeal M, (K : Set M).Nonempty ∧
      ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I) :
    SpectralSpace (NonemptyProperIdeal M) := by
  obtain ⟨K, hKne, hKmin⟩ := hK
  let _ : CompleteLattice (NonemptyIdeal M) := NonemptyIdeal.completeLatticeOfLeast K hKne hKmin
  have _ : IsCompactlyGenerated (NonemptyIdeal M) :=
    NonemptyIdeal.isCompactlyGenerated_of_least K hKne hKmin
  have _ : SpectralSpace (NonemptyIdeal M) := Topology.IsLower.spectralSpace
  have hopen : IsOpenEmbedding (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) :=
    isOpenEmbedding_toNonemptyIdeal M
  let e : NonemptyProperIdeal M ≃ₜ
      range (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M) :=
    (Equiv.ofInjective toNonemptyIdeal hopen.injective).toHomeomorphOfIsInducing
      (IsInducing.subtypeVal.of_comp_iff.mp hopen.isInducing)
  have _ : CompactSpace (range (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M)) :=
    e.compactSpace
  have _ : QuasiSober (range (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M)) :=
    hopen.isOpen_range.isOpenEmbedding_subtypeVal.quasiSober
  have _ : SpectralSpace (range (toNonemptyIdeal : NonemptyProperIdeal M → NonemptyIdeal M)) :=
    isSpectralSpace_of_isOpen_subtype hopen.isOpen_range
  have _ : QuasiSober (NonemptyProperIdeal M) := hopen.quasiSober
  exact e.isOpenEmbedding.spectralSpace

/-- Every monoid with zero `M` has a spectral space `NonemptyProperIdeal M` of nonempty proper
ideals. -/
instance instSpectralSpaceOfMonoidWithZero (M : Type*) [MonoidWithZero M] :
    SpectralSpace (NonemptyProperIdeal M) :=
  spectralSpace_of_exists_least_nonempty M
    ⟨SemigroupIdeal.closure ({(0 : M)} : Set M),
      ⟨0, SemigroupIdeal.mem_closure_of_mem (mem_singleton 0)⟩,
      fun _ hI ↦ SemigroupIdeal.closure_singleton_zero_le_of_nonempty hI⟩

end Monoid

section CommCharacterization

/-- Whenever `NonemptyProperIdeal M` is nonempty for a commutative semigroup `M`, the entire space
is irreducible in the coarse lower topology (because open sets are lower sets and
`NonemptyProperIdeal M` is closed under binary intersections). -/
theorem isIrreducible_univ_of_nonempty (M : Type*) [CommSemigroup M]
    [Nonempty (NonemptyProperIdeal M)] :
    IsIrreducible (univ : Set (NonemptyProperIdeal M)) := by
  refine ⟨univ_nonempty, fun U V hUo hVo ⟨I₁, _, hI₁⟩ ⟨I₂, _, hI₂⟩ ↦ ?_⟩
  exact ⟨I₁ ⊓ I₂, mem_univ _,
    IsLower.isLowerSet_of_isOpen hUo inf_le_left hI₁,
    IsLower.isLowerSet_of_isOpen hVo inf_le_right hI₂⟩

/-- For any commutative monoid `M`, `NonemptyProperIdeal M` is quasi-sober if and only if `M`
admits a least nonempty ideal. -/
theorem quasiSober_iff_exists_least_nonempty (M : Type*) [CommMonoid M] :
    QuasiSober (NonemptyProperIdeal M) ↔
      ∃ K : SemigroupIdeal M, (K : Set M).Nonempty ∧
        ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I := by
  constructor
  · intro hSober
    by_cases hne : Nonempty (NonemptyProperIdeal M)
    · obtain ⟨K, hK⟩ :=
        hSober.sober (isIrreducible_univ_of_nonempty M) isClosed_univ
      refine ⟨K.toIdeal, K.nonempty, fun I hI ↦ ?_⟩
      by_cases htop : I = ⊤
      · subst htop
        exact le_top
      · have hmem : (⟨I, hI, htop⟩ : NonemptyProperIdeal M) ∈
            _root_.closure ({K} : Set (NonemptyProperIdeal M)) :=
          hK.def ▸ mem_univ _
        rw [closure_singleton_eq_closedSubbasisSet, mem_closedSubbasisSet_iff] at hmem
        exact hmem
    · refine ⟨⊤, ⟨1, mem_univ 1⟩, fun I hI ↦ ?_⟩
      by_contra hnot
      have hne_top : I ≠ ⊤ := fun h ↦ hnot (h ▸ le_rfl)
      exact hne ⟨⟨I, hI, hne_top⟩⟩
  · intro hK
    have _ : SpectralSpace (NonemptyProperIdeal M) :=
      spectralSpace_of_exists_least_nonempty M hK
    infer_instance

/-- Sharp characterization for commutative monoids: `NonemptyProperIdeal M` with the coarse lower
topology is a spectral space if and only if `M` admits a least nonempty ideal. -/
theorem spectralSpace_iff_exists_least_nonempty (M : Type*) [CommMonoid M] :
    SpectralSpace (NonemptyProperIdeal M) ↔
      ∃ K : SemigroupIdeal M, (K : Set M).Nonempty ∧
        ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I :=
  ⟨fun hS ↦ (quasiSober_iff_exists_least_nonempty M).mp hS.toQuasiSober,
    spectralSpace_of_exists_least_nonempty M⟩

/-- Equivalent intersection-stability characterization: for a commutative monoid `M`,
`NonemptyProperIdeal M` is spectral if and only if nonempty ideals are closed under arbitrary
nonempty intersections. -/
theorem spectralSpace_iff_nonempty_sInf_forall (M : Type*) [CommMonoid M] :
    SpectralSpace (NonemptyProperIdeal M) ↔
      ∀ S : Set (SemigroupIdeal M), S.Nonempty → (∀ I ∈ S, (I : Set M).Nonempty) →
        ((sInf S : SemigroupIdeal M) : Set M).Nonempty :=
  (spectralSpace_iff_exists_least_nonempty M).trans
    (SemigroupIdeal.nonempty_sInf_forall_iff_exists_least_nonempty (M := M)).symm

end CommCharacterization

end NonemptyProperIdeal

/-! ### 4. Concrete Positive and Negative Witnesses -/

namespace ProperIdeal

/-- Positive nontriviality witness for `ProperIdeal ℕ`: `⊥` and `SemigroupIdeal.closure {2}` are
distinct proper ideals of `(ℕ, *, 1)`. -/
instance instNontrivialNat : Nontrivial (ProperIdeal ℕ) := by
  refine ⟨⟨⊥, ?_⟩, ⟨SemigroupIdeal.closure ({(2 : ℕ)} : Set ℕ), ?_⟩, ?_⟩
  · intro h
    have hx : (1 : ℕ) ∈ (⊥ : SemigroupIdeal ℕ) := h ▸ mem_univ 1
    exact hx
  · rw [SemigroupIdeal.ne_top_iff_one_notMem, SemigroupIdeal.mem_closure'']
    rintro ⟨y, z, hz, hyz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    omega
  · intro h
    have heq : (⊥ : SemigroupIdeal ℕ) = SemigroupIdeal.closure ({(2 : ℕ)} : Set ℕ) :=
      congrArg toIdeal h
    have h2 : (2 : ℕ) ∈ (⊥ : SemigroupIdeal ℕ) :=
      heq ▸ SemigroupIdeal.mem_closure_of_mem (mem_singleton 2)
    exact h2

/-- Positive `[Nontrivial]` witness: `ProperIdeal ℕ` is a spectral space. -/
theorem spectralSpace_nat : SpectralSpace (ProperIdeal ℕ) :=
  inferInstance

/-- Positive nontriviality witness for `ProperIdeal (Multiplicative ℕ)`. -/
instance instNontrivialMultiplicativeNat : Nontrivial (ProperIdeal (Multiplicative ℕ)) := by
  refine ⟨⟨⊥, ?_⟩,
    ⟨SemigroupIdeal.closure ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ)), ?_⟩, ?_⟩
  · intro h
    have hx : (1 : Multiplicative ℕ) ∈ (⊥ : SemigroupIdeal (Multiplicative ℕ)) := h ▸ mem_univ 1
    exact hx
  · rw [SemigroupIdeal.ne_top_iff_one_notMem, SemigroupIdeal.mem_closure'']
    rintro ⟨y, z, hz, hyz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have hadd := congrArg Multiplicative.toAdd hyz
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hadd
    omega
  · intro h
    have heq : (⊥ : SemigroupIdeal (Multiplicative ℕ)) =
        SemigroupIdeal.closure ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ)) :=
      congrArg toIdeal h
    have h1 : Multiplicative.ofAdd 1 ∈ (⊥ : SemigroupIdeal (Multiplicative ℕ)) :=
      heq ▸ SemigroupIdeal.mem_closure_of_mem (mem_singleton _)
    exact h1

/-- Positive `[Nontrivial]` witness contrasting with `NonemptyProperIdeal (Multiplicative ℕ)`:
when the empty ideal is admitted, `ProperIdeal (Multiplicative ℕ)` is a spectral space. -/
theorem spectralSpace_multiplicativeNat : SpectralSpace (ProperIdeal (Multiplicative ℕ)) :=
  inferInstance

end ProperIdeal

namespace NonemptyProperIdeal

/-- Positive nontriviality witness for `NonemptyProperIdeal ℕ`: `SemigroupIdeal.closure {0}` and
`SemigroupIdeal.closure {2}` are distinct nonempty proper ideals of `(ℕ, *, 1)`. -/
instance instNontrivialNat : Nontrivial (NonemptyProperIdeal ℕ) := by
  refine ⟨⟨SemigroupIdeal.closure ({(0 : ℕ)} : Set ℕ),
      ⟨0, SemigroupIdeal.mem_closure_of_mem (mem_singleton 0)⟩, ?_⟩,
    ⟨SemigroupIdeal.closure ({(2 : ℕ)} : Set ℕ),
      ⟨2, SemigroupIdeal.mem_closure_of_mem (mem_singleton 2)⟩, ?_⟩, ?_⟩
  · rw [SemigroupIdeal.ne_top_iff_one_notMem, SemigroupIdeal.mem_closure'']
    rintro ⟨y, z, hz, hyz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    omega
  · rw [SemigroupIdeal.ne_top_iff_one_notMem, SemigroupIdeal.mem_closure'']
    rintro ⟨y, z, hz, hyz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    omega
  · intro h
    have heq : SemigroupIdeal.closure ({(0 : ℕ)} : Set ℕ) =
        SemigroupIdeal.closure ({(2 : ℕ)} : Set ℕ) := congrArg toIdeal h
    have h2 : (2 : ℕ) ∈ SemigroupIdeal.closure ({(0 : ℕ)} : Set ℕ) :=
      heq ▸ SemigroupIdeal.mem_closure_of_mem (mem_singleton 2)
    rw [SemigroupIdeal.mem_closure''] at h2
    obtain ⟨y, z, hz, hyz⟩ := h2
    rw [mem_singleton_iff] at hz
    subst hz
    omega

/-- Positive `[Nontrivial]` witness: `NonemptyProperIdeal ℕ` is a spectral space. -/
theorem spectralSpace_nat : SpectralSpace (NonemptyProperIdeal ℕ) :=
  inferInstance

/-- `NonemptyProperIdeal (Multiplicative ℕ)` is nonempty (containing
`SemigroupIdeal.closure {ofAdd 1}`). -/
instance instNonemptyMultiplicativeNat : Nonempty (NonemptyProperIdeal (Multiplicative ℕ)) := by
  refine ⟨⟨SemigroupIdeal.closure ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ)),
    ⟨Multiplicative.ofAdd 1, SemigroupIdeal.mem_closure_of_mem (mem_singleton _)⟩, ?_⟩⟩
  rw [SemigroupIdeal.ne_top_iff_one_notMem, SemigroupIdeal.mem_closure'']
  rintro ⟨y, z, hz, hyz⟩
  rw [mem_singleton_iff] at hz
  subst hz
  have hadd := congrArg Multiplicative.toAdd hyz
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hadd
  omega

/-- The whole space `NonemptyProperIdeal (Multiplicative ℕ)` is closed and irreducible in the
coarse lower topology. -/
theorem isIrreducible_univ_multiplicativeNat :
    IsIrreducible (univ : Set (NonemptyProperIdeal (Multiplicative ℕ))) :=
  isIrreducible_univ_of_nonempty (Multiplicative ℕ)

/-- Negative witness: on the nontrivial commutative monoid `Multiplicative ℕ`, the space
`NonemptyProperIdeal (Multiplicative ℕ)` of strictly nonempty proper ideals is not quasi-sober
(even though it is compact, $T_0$, and satisfies $\mathcal{C}_I = \mathcal{V}_I$ at every point). -/
theorem not_quasiSober_multiplicativeNat :
    ¬ QuasiSober (NonemptyProperIdeal (Multiplicative ℕ)) := by
  rw [quasiSober_iff_exists_least_nonempty]
  exact SemigroupIdeal.multiplicativeNat_not_exists_least_nonempty

/-- Negative witness: `NonemptyProperIdeal (Multiplicative ℕ)` is not a spectral space. -/
theorem not_spectralSpace_multiplicativeNat :
    ¬ SpectralSpace (NonemptyProperIdeal (Multiplicative ℕ)) :=
  fun hS ↦ not_quasiSober_multiplicativeNat hS.toQuasiSober

end NonemptyProperIdeal

end Papers.arxiv_2407_04644

