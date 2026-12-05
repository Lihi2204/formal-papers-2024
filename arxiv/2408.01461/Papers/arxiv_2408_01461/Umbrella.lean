module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.SetFamilies
public import Papers.arxiv_2408_01461.WeakChoice
public import Papers.arxiv_2408_01461.Extensions
public import Papers.arxiv_2408_01461.HerrlichChew
public import Papers.arxiv_2408_01461.CDeltaUltrafilters
public import Papers.arxiv_2408_01461.HewittTheorem
public import Papers.arxiv_2408_01461.Applications
public import Papers.arxiv_2408_01461.HereditaryCompactness
public import Papers.arxiv_2408_01461.BaireTopologies

/-!
# Ultrafilter Characterizations of $\mathbb{N}$-Compactness and Realcompactness in $\mathbf{ZF}$

Root export module for the Lean 4 formalization of AliReza Olfati and Eliza Wajch,
*"Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
absence of the axiom of choice"*, `arXiv:2408.01461v1` (`math.GN`, August 2024), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

- `Papers.«arxiv-2408.01461».SetFamilies`: $\delta$-closed families $\mathcal{A}_\delta$, clopen
  and $c_\delta$-families $\mathcal{CO}(X)$ and $\mathcal{CO}_\delta(X)$, functionally accessible
  families, weak countable intersection property, $\mathbf{E}$-completely regular and
  $\mathbf{E}$-compact spaces, $\mathbb{N}$-compactness, and strong zero-dimensionality
  (Section 1 & Definitions 2.1--2.4).
- `Papers.«arxiv-2408.01461».WeakChoice`: weak choice principles $\mathbf{BPI}$,
  $\mathbf{Tych(Haus)}$, $\mathbf{CC}$, $\mathbf{CMC}$, and $\mathbf{\Delta\Delta}$, with their
  equivalences and implications (Definitions 1.1--1.5).
- `Papers.«arxiv-2408.01461».Extensions`: space extensions, Hewitt $\mathbf{E}$-compact
  extensions $v_{\mathbf{E}}\mathbf{X}$, existence and uniqueness of $v_{\mathbf{E}}\mathbf{X}$,
  closed-map characterization, intersections and preimages of $\mathbf{E}$-compact spaces, and
  Alexandroff-compactification criteria for $\mathbb{N}$-compactness and realcompactness
  (Section 2, Definitions 2.5--2.17).
- `Papers.«arxiv-2408.01461».HerrlichChew`: equivalence of $\mathbf{BPI}$ with compactness of
  $\mathbb{N}(\infty)^J$ ($J$ infinite) and $v_{\mathbb{N}(\infty)}\mathbf{X}$, and the
  choice-free proof of the Herrlich--Chew theorem (Section 3, Proposition 3.1 & Theorem 3.2 /
  Theorem 1.7(i)).
- `Papers.«arxiv-2408.01461».CDeltaUltrafilters`: idempotence $\mathcal{A}_{\delta\delta} =
  \mathcal{A}_\delta$ under $\mathbf{CMC}$ and the $c_\delta$-ultrafilter characterization of
  $\mathbb{N}$-compactness in $\mathbf{ZF}$ and $\mathbf{ZF + CMC}$ (Section 4, Lemma 4.1 &
  Theorem 4.2 / Theorem 1.7(iv)).
- `Papers.«arxiv-2408.01461».HewittTheorem`: functional accessibility and $\sigma$-closure of
  $\mathcal{Z}(X)$ under $\mathbf{CMC}$, intersection of zero-set closures in
  $v_{\mathbb{R}(\infty)}\mathbf{X}$, Hewitt's theorem in $\mathbf{ZF}$ via weak c.i.p., and
  Hewitt's theorem for metrizable spaces in $\mathbf{ZF}$ and arbitrary Tychonoff spaces in
  $\mathbf{ZF + CMC}$ (Section 5, Lemmas 5.1--5.2, Theorem 5.3 / Theorem 1.7(ii), Corollary 5.4 /
  Theorem 1.7(iii)).
- `Papers.«arxiv-2408.01461».Applications`: Lindelöf spaces, strongly zero-dimensional
  realcompact spaces, countable unions of $z$-, $c_\delta$-, and $\mathbf{2}$-embedded
  subspaces, and union with a compact subspace (Section 6, Theorems 6.1--6.10).
- `Papers.«arxiv-2408.01461».HereditaryCompactness`: hereditary realcompactness and hereditary
  $\mathbb{N}$-compactness via one-point complements (Section 6, Definition 6.11, Theorem 6.12,
  Corollary 6.13).
- `Papers.«arxiv-2408.01461».BaireTopologies`: $z$-perfect and $c_\delta$-perfect mappings,
  Baire and $c_\delta$-topologies, extension remainder preservation, singleton $G_\delta$/zero-set
  criteria, and properties of zero-dimensional $F_\sigma$-subspaces of $\mathbb{R}$ (Section 6,
  Definition 6.15--Theorem 6.22).
- `Papers.«arxiv-2408.01461»` (this root module): consolidated statement of Theorem 1.7
  (`main_theorem_s1_t7`) and the counterexample `not_isECompact_iInter_of_nonT2` documenting the
  tacit Hausdorff hypothesis on the ambient space in Proposition 2.14.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace
open scoped OnePoint Papers.arxiv_2408_01461

universe u

/-- **Main Theorem (Theorem 1.7 of Olfati--Wajch, `arXiv:2408.01461v1`)**:
1. (**Theorem 3.2**, $\mathbf{ZF}$): A zero-dimensional $T_1$ space $\mathbf{X}$ is
   $\mathbb{N}$-compact iff every clopen ultrafilter with c.i.p. in $\mathbf{X}$ is fixed.
2. (**Theorem 5.3**, $\mathbf{ZF}$): A Tychonoff space $\mathbf{X}$ is realcompact iff every
   $z$-ultrafilter with weak c.i.p. in $\mathbf{X}$ is fixed.
3. (**Corollary 5.4**, $\mathbf{ZF + CMC}$): Under `CountableMultipleChoice.{u}`, a Tychonoff
   space $\mathbf{X}$ is realcompact iff every $z$-ultrafilter with c.i.p. in $\mathbf{X}$ is
   fixed.
4. (**Theorem 4.2**, $\mathbf{ZF + CMC}$): Under `CountableMultipleChoice.{u}`, a
   zero-dimensional $T_1$ space $\mathbf{X}$ is $\mathbb{N}$-compact iff every
   $c_\delta$-ultrafilter with c.i.p. in $\mathbf{X}$ is fixed. -/
theorem main_theorem_s1_t7 :
    (∀ (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X],
      IsNCompactSpace X ↔ HasNoFreeCIPSetUltrafilter (clopenSets X)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [T35Space X],
      IsRealcompactSpace X ↔
        ∀ 𝒰 : Set (Set X), IsSetUltrafilter (zeroSets X) 𝒰 →
          HasWeakCountableIntersectionProperty 𝒰 → ¬ IsFreeSetFilter 𝒰) ∧
    (CountableMultipleChoice.{u} →
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X],
        IsRealcompactSpace X ↔ HasNoFreeCIPSetUltrafilter (zeroSets X)) ∧
    (CountableMultipleChoice.{u} →
      ∀ (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X],
        IsNCompactSpace X ↔ HasNoFreeCIPSetUltrafilter (cDeltaSets X)) :=
  ⟨fun X _ _ _ ↦ isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets X,
   fun X _ _ ↦ isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter X,
   fun hCMC X _ _ ↦ hCMC.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets X,
   fun hCMC X _ _ _ ↦ hCMC.isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_cDeltaSets X⟩

/-! ### Counterexample for Proposition 2.14 without Ambient Hausdorffness -/

/-- The underlying type $\omega_1 \oplus \mathrm{Bool}$ used to construct the one-point
compactification of the first uncountable ordinal $\omega_1$ with a doubled point at infinity. -/
abbrev DoubledInfinityOrdinal : Type 1 := FirstUncountableOrdinal ⊕ Bool

/-- The topology on `DoubledInfinityOrdinal` where $\omega_1$ is an open subspace with its order
topology and each of the two points at infinity (`Sum.inr false`, `Sum.inr true`) has neighborhoods
whose complements in $\omega_1$ are compact. This space is $T_1$ and locally compact Hausdorff,
but fails $T_2$. -/
@[instance_reducible]
def doubledInfinityOrdinalTopology : TopologicalSpace DoubledInfinityOrdinal where
  IsOpen U := IsOpen (Sum.inl ⁻¹' U) ∧
    ∀ b : Bool, Sum.inr b ∈ U → IsCompact ((Sum.inl ⁻¹' U)ᶜ : Set FirstUncountableOrdinal)
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ by simp⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun b hb ↦ by
    rw [preimage_inter, compl_inter]
    exact (hU.2 b hb.1).union (hV.2 b hb.2)⟩
  isOpen_sUnion 𝒮 h𝒮 := ⟨by
    rw [preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (h𝒮 U hU).1,
    fun b hb ↦ by
      obtain ⟨U, hU𝒮, hbU⟩ := mem_sUnion.mp hb
      have hsub : (Sum.inl ⁻¹' ⋃₀ 𝒮)ᶜ ⊆ (Sum.inl ⁻¹' U)ᶜ :=
        compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem hU𝒮))
      have hclosed : IsClosed ((Sum.inl ⁻¹' ⋃₀ 𝒮)ᶜ) :=
        isClosed_compl_iff.mpr (by
          rw [preimage_sUnion]; exact isOpen_biUnion fun V hV ↦ (h𝒮 V hV).1)
      exact ((h𝒮 U hU𝒮).2 b hbU).of_isClosed_subset hclosed hsub⟩

private def doubledInfinityBranch (b : Bool) : Set DoubledInfinityOrdinal :=
  range Sum.inl ∪ {Sum.inr b}

private def onePointToBranch (b : Bool) :
    OnePoint FirstUncountableOrdinal → doubledInfinityBranch b :=
  OnePoint.rec ⟨Sum.inr b, Or.inr rfl⟩ fun α ↦ ⟨Sum.inl α, Or.inl ⟨α, rfl⟩⟩

private def branchToOnePoint (b : Bool) :
    doubledInfinityBranch b → OnePoint FirstUncountableOrdinal
  | ⟨Sum.inl α, _⟩ => (α : OnePoint FirstUncountableOrdinal)
  | ⟨Sum.inr _, _⟩ => ∞

private def onePointEquivBranch (b : Bool) :
    let _ := doubledInfinityOrdinalTopology
    OnePoint FirstUncountableOrdinal ≃ₜ doubledInfinityBranch b := by
  let _ := doubledInfinityOrdinalTopology
  have _ := t5Space_firstUncountableOrdinal
  have _ := locallyCompactSpace_firstUncountableOrdinal
  refine
    { toFun := onePointToBranch b
      invFun := branchToOnePoint b
      left_inv := fun z ↦ by cases z using OnePoint.rec <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl α => rfl
        | inr c =>
          rcases hx with ⟨α, h⟩ | h
          · cases h
          · rw [mem_singleton_iff, Sum.inr.injEq] at h
            subst h; rfl
      continuous_toFun := by
        rw [continuous_def]; intro U hUo
        obtain ⟨W, ⟨hWo, hWc⟩, hWeq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hUo
        by_cases hb : Sum.inr b ∈ W
        · have hpre_compl : ((onePointToBranch b) ⁻¹' U)ᶜ =
              (OnePoint.some : FirstUncountableOrdinal → OnePoint FirstUncountableOrdinal) ''
                ((Sum.inl ⁻¹' W)ᶜ : Set FirstUncountableOrdinal) := by
            ext z; cases z using OnePoint.rec with
            | infty =>
              simp only [mem_compl_iff, mem_preimage, ← hWeq, mem_image, OnePoint.coe_ne_infty,
                and_false, exists_false, iff_false, not_not]
              exact hb
            | coe α =>
              simp only [mem_compl_iff, mem_preimage, ← hWeq, mem_image]
              exact ⟨fun hα ↦ ⟨α, hα, rfl⟩, fun ⟨x, hx, hxα⟩ ↦ Option.some.inj hxα ▸ hx⟩
          rw [← isClosed_compl_iff, hpre_compl]
          exact ((hWc b hb).image OnePoint.continuous_coe).isClosed
        · have hpre : (onePointToBranch b) ⁻¹' U =
              (OnePoint.some : FirstUncountableOrdinal → OnePoint FirstUncountableOrdinal) ''
                (Sum.inl ⁻¹' W) := by
            ext z; cases z using OnePoint.rec with
            | infty =>
              simp only [mem_preimage, ← hWeq, mem_image, OnePoint.coe_ne_infty, and_false,
                exists_false, iff_false]
              exact hb
            | coe α =>
              simp only [mem_preimage, ← hWeq, mem_image]
              exact ⟨fun hα ↦ ⟨α, hα, rfl⟩, fun ⟨x, hx, hxα⟩ ↦ Option.some.inj hxα ▸ hx⟩
          rw [hpre]
          exact OnePoint.isOpen_image_coe.mpr hWo
      continuous_invFun := by
        rw [continuous_def]; intro U hUo
        by_cases hinf : ∞ ∈ U
        · have hcompl_comp : IsCompact
              ((OnePoint.some : FirstUncountableOrdinal → OnePoint FirstUncountableOrdinal) ⁻¹'
                Uᶜ) := by
            have himg :
                (OnePoint.some : FirstUncountableOrdinal → OnePoint FirstUncountableOrdinal) ''
                  ((OnePoint.some : FirstUncountableOrdinal → OnePoint FirstUncountableOrdinal) ⁻¹'
                    Uᶜ) = Uᶜ := by
              ext z; cases z using OnePoint.rec with
              | infty => simp [hinf]
              | coe α => simp
            rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff, himg]
            exact hUo.isClosed_compl.isCompact
          let W : Set DoubledInfinityOrdinal :=
            (Sum.inl '' ((OnePoint.some : FirstUncountableOrdinal →
              OnePoint FirstUncountableOrdinal) ⁻¹' U)) ∪ {Sum.inr b}
          have hWo : IsOpen W := by
            refine ⟨?_, fun c hc ↦ ?_⟩
            · have hpre : Sum.inl ⁻¹' W =
                  (OnePoint.some : FirstUncountableOrdinal →
                    OnePoint FirstUncountableOrdinal) ⁻¹' U := by
                ext α; simp [W]
              rw [hpre]
              exact hUo.preimage OnePoint.continuous_coe
            · have hpre_compl : (Sum.inl ⁻¹' W)ᶜ =
                  (OnePoint.some : FirstUncountableOrdinal →
                    OnePoint FirstUncountableOrdinal) ⁻¹' Uᶜ := by
                ext α; simp [W]
              rw [hpre_compl]; exact hcompl_comp
          refine IsInducing.subtypeVal.isOpen_iff.mpr ⟨W, hWo, ?_⟩
          ext ⟨x, hx⟩
          cases x with
          | inl α => simp [branchToOnePoint, W]
          | inr c =>
            rcases hx with ⟨α, h⟩ | h
            · cases h
            · rw [mem_singleton_iff, Sum.inr.injEq] at h; subst h
              simp [branchToOnePoint, W, hinf]
        · let W : Set DoubledInfinityOrdinal :=
            Sum.inl '' ((OnePoint.some : FirstUncountableOrdinal →
              OnePoint FirstUncountableOrdinal) ⁻¹' U)
          have hWo : IsOpen W := by
            refine ⟨?_, fun c hc ↦ ?_⟩
            · have hpre : Sum.inl ⁻¹' W =
                  (OnePoint.some : FirstUncountableOrdinal →
                    OnePoint FirstUncountableOrdinal) ⁻¹' U := by
                ext α; simp [W]
              rw [hpre]; exact hUo.preimage OnePoint.continuous_coe
            · rcases hc with ⟨_, _, h⟩; cases h
          refine IsInducing.subtypeVal.isOpen_iff.mpr ⟨W, hWo, ?_⟩
          ext ⟨x, hx⟩
          cases x with
          | inl α => simp [branchToOnePoint, W]
          | inr c =>
            rcases hx with ⟨α, h⟩ | h
            · cases h
            · rw [mem_singleton_iff, Sum.inr.injEq] at h; subst h
              simp [branchToOnePoint, W, hinf] }

/-- **Counterexample to Proposition 2.14 without ambient $T_2$**: in `DoubledInfinityOrdinal`
equipped with `doubledInfinityOrdinalTopology` (a $T_1$ non-$T_2$ space), the two branches
`doubledInfinityBranch false` and `doubledInfinityBranch true` are each homeomorphic to the
compact Hausdorff space `OnePoint FirstUncountableOrdinal` and hence realcompact (`IsECompact ℝ`),
yet their intersection is homeomorphic to `FirstUncountableOrdinal`, which is not realcompact. -/
theorem not_isECompact_iInter_of_nonT2 :
    ∃ (X : Type 1) (_ : TopologicalSpace X) (A : Bool → Set X),
      (∀ b : Bool, IsECompact ℝ (A b)) ∧ ¬ IsECompact ℝ ↥(⋂ b : Bool, A b) := by
  refine ⟨DoubledInfinityOrdinal, doubledInfinityOrdinalTopology, doubledInfinityBranch, ?_⟩
  let _ : TopologicalSpace DoubledInfinityOrdinal := doubledInfinityOrdinalTopology
  have _ := t5Space_firstUncountableOrdinal
  have _ := locallyCompactSpace_firstUncountableOrdinal
  refine ⟨fun b ↦ ?_, fun hinter ↦ ?_⟩
  · have h1 : IsRealcompactSpace (OnePoint FirstUncountableOrdinal) :=
      IsRealcompactSpace.of_compactSpace
    exact (isECompact_real_iff_isRealcompactSpace (doubledInfinityBranch b)).mpr
      (IsRealcompactSpace.of_isClosedEmbedding h1 (onePointEquivBranch b).symm.isClosedEmbedding)
  · have hinter_eq : (⋂ b : Bool, doubledInfinityBranch b) = range Sum.inl := by
      ext x; simp only [mem_iInter, doubledInfinityBranch, mem_union, mem_range, mem_singleton_iff]
      cases x with
      | inl α => simp
      | inr c =>
        refine ⟨fun h ↦ ?_, by rintro ⟨α, h⟩; cases h⟩
        have h1 := h (!c)
        rcases h1 with ⟨α, h⟩ | h
        · cases h
        · cases c <;> simp at h
    have hinl_emb : IsEmbedding (Sum.inl : FirstUncountableOrdinal → DoubledInfinityOrdinal) := by
      refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, Sum.inl_injective⟩
      simp only [isOpen_induced_iff]
      refine ⟨fun hUo ↦ ⟨Sum.inl '' U, ⟨by rw [preimage_image_eq _ Sum.inl_injective]; exact hUo,
        fun c hc ↦ by rcases hc with ⟨_, _, h⟩; cases h⟩, preimage_image_eq _ Sum.inl_injective⟩,
        ?_⟩
      rintro ⟨W, ⟨hWo, _⟩, rfl⟩; exact hWo
    let e : FirstUncountableOrdinal ≃ₜ ↥(⋂ b : Bool, doubledInfinityBranch b) :=
      (hinl_emb.toHomeomorph).trans (Homeomorph.setCongr hinter_eq.symm)
    exact not_isRealcompactSpace_firstUncountableOrdinal
      (IsRealcompactSpace.of_isClosedEmbedding
        ((isECompact_real_iff_isRealcompactSpace ↥(⋂ b : Bool, doubledInfinityBranch b)).mp hinter)
        e.isClosedEmbedding)

end Papers.arxiv_2408_01461
