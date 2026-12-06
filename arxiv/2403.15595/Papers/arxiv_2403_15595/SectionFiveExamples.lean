module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.IrreducibleContinua

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Section 5 Counterexamples: Indecomposable Unions, Fans, Bouquet, Solenoid, and Sine Curve

Formalizes six counterexamples from Section 5 (`main.tex` L880–1062) of
`arXiv:2403.15595v1` under standard Lean axioms: the one-point union of two indecomposable
continua (`SolenoidWedge`), the shrinking harmonic fan, the Cantor circle
bouquet, dyadic solenoid singletons, the one-sided topologist's sine curve
(`OneSidedSine`), and the dyadic solenoid with attached tail (`SolenoidWithTail`).
-/

public section
namespace Papers.arxiv_2403_15595
open Set Function TopologicalSpace Topology

/-! ### Part 1: Union of Two Indecomposable Continua at One Point -/
section UnionTwoIndecomposable

private lemma isContinuum_connectedComponentIn_se {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsCompact D) {x : X} (hx : x ∈ D) : IsContinuum (connectedComponentIn D x) :=
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  isContinuum_iff.mpr ⟨⟨x, mem_connectedComponentIn hx⟩, (connectedComponentIn_eq_image hx) ▸
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponentIn_iff.mpr hx⟩

private lemma isIndecomposableSpace_of_homeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Y ≃ₜ Z) (hY : IsIndecomposableSpace Y) :
    IsIndecomposableSpace Z :=
  let ⟨_, hconn, hind⟩ := isIndecomposableSpace_iff.mp hY
  isIndecomposableSpace_iff.mpr ⟨e.compactSpace, e.connectedSpace_iff.mp hconn,
    fun K hK hKu ↦ image_eq_empty.mp <| (e.symm.image_interior K).symm ▸
      hind (e.symm '' K) (hK.image e.symm.continuous.continuousOn) fun hEq ↦ hKu <| by
        simpa [image_image, image_univ, e.surjective.range_eq] using congrArg (e '' ·) hEq⟩

private lemma isConnected_axes_union {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ConnectedSpace Y] [ConnectedSpace Z] (y₀ : Y) (z₀ : Z) :
    IsConnected {q : Y × Z | q.1 = y₀ ∨ q.2 = z₀} :=
  (show {q : Y × Z | q.1 = y₀ ∨ q.2 = z₀} =
      range (fun y : Y ↦ (y, z₀)) ∪ range (fun z : Z ↦ (y₀, z)) by
    ext ⟨y, z⟩; simp [or_comm, eq_comm]) ▸
    ⟨⟨(y₀, z₀), Or.inl ⟨y₀, rfl⟩⟩,
      (isConnected_range (continuous_id.prodMk continuous_const)).isPreconnected.union'
        ⟨(y₀, z₀), ⟨y₀, rfl⟩, ⟨z₀, rfl⟩⟩
        (isConnected_range (continuous_const.prodMk continuous_id)).isPreconnected⟩

private lemma notMem_nbo_and_nwc_of_union_indecomposable_side {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] {A B : Set X} {p : X} (hA_cl : IsClosed A)
    (hB_cl : IsClosed B) (hB_nt : Nontrivial B) (hB_ind : IsIndecomposableSpace B)
    (hAB_univ : A ∪ B = univ) (hAB_inter : A ∩ B = {p}) (n : ℕ) {K : NonemptyCompacts X}
    (hKB : ¬ (B ⊆ (K : Set X))) (hK_hit : ((K : Set X) ∩ B).Nonempty) :
    K ∉ nboHyperspace X n ∧ K ∉ nwcHyperspace X n := by
  obtain ⟨_, _, hB_hind⟩ := isIndecomposableSpace_iff.mp hB_ind
  let pB : B := ⟨p, (hAB_inter.symm ▸ mem_singleton p).2⟩
  let W : Set X := (A ∪ (K : Set X))ᶜ
  have hW_o : IsOpen W := (hA_cl.union K.isCompact.isClosed).isOpen_compl
  have hW_B : W ⊆ B := fun z hz ↦ (hAB_univ.symm ▸ mem_univ z).resolve_left (hz ∘ Or.inl)
  have hW_Kc : W ⊆ (K : Set X)ᶜ := fun _ hz hzK ↦ hz (Or.inr hzK)
  have hW_ne : W.Nonempty := by_contra fun hWe ↦ by
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hWe
    obtain ⟨b, hbB, hbK⟩ := not_subset.mp hKB
    have hbp : b = p :=
      mem_singleton_iff.mp <| hAB_inter ▸ ⟨(hWe.symm ▸ mem_univ b).resolve_right hbK, hbB⟩
    have huniv : ({pB} : Set B) = univ := IsClopen.eq_univ ⟨isClosed_singleton, by
      convert K.isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val
      ext ⟨z, hzB⟩
      refine ⟨fun hz hKz ↦ hbK ?_, fun hzK ↦ Subtype.ext <| mem_singleton_iff.mp <|
        hAB_inter ▸ ⟨(hWe.symm ▸ mem_univ z).resolve_right hzK, hzB⟩⟩
      have hzp : z = p := congrArg Subtype.val hz; rwa [hbp, ← hzp]⟩ ⟨pB, rfl⟩
    obtain ⟨b', hb'⟩ := exists_ne pB; exact hb' (mem_singleton_iff.mp (huniv ▸ mem_univ b'))
  classical
  let r : X → B := fun x ↦ if hx : x ∈ B then ⟨x, hx⟩ else pB
  have hr_cont : Continuous r := continuousOn_univ.mp <| hAB_univ ▸
    ((continuousOn_const (c := pB)).congr fun x hxA ↦ by
      by_cases hxB : x ∈ B <;> simp only [r, hxB, ↓reduceDIte]
      exact Subtype.ext (mem_singleton_iff.mp (hAB_inter ▸ ⟨hxA, hxB⟩))).union_of_isClosed
    (continuousOn_iff_continuous_domRestrict.mpr <| continuous_id.congr fun ⟨x, hxB⟩ ↦
      by simp [r, hxB]) hA_cl hB_cl
  have hr_proper {D : Set X} (hD : IsContinuum D) (hDK : D ⊆ (K : Set X)ᶜ)
      (hDW : (D ∩ W).Nonempty) : IsContinuum (r '' D) ∧ r '' D ≠ univ := by
    obtain ⟨w, hwD, hwW⟩ := hDW
    refine ⟨hD.image hr_cont.continuousOn, fun hEq ↦ ?_⟩
    by_cases hpK : p ∈ (K : Set X)
    · have hpD : p ∉ D := fun hpD ↦ hDK hpD hpK
      have hD_B : D ⊆ B := by_contra fun hnot ↦ by
        obtain ⟨a, haD, haB⟩ := not_subset.mp hnot
        obtain ⟨z, hzD, hzA, hzB⟩ := isPreconnected_closed_iff.mp hD.isPreconnected A B hA_cl
          hB_cl (fun z _ ↦ hAB_univ.symm ▸ mem_univ z)
          ⟨a, haD, (hAB_univ.symm ▸ mem_univ a).resolve_right haB⟩ ⟨w, hwD, hW_B hwW⟩
        exact hpD (mem_singleton_iff.mp (hAB_inter.subset ⟨hzA, hzB⟩) ▸ hzD)
      obtain ⟨d, hdD, hdr⟩ := hEq.symm ▸ mem_univ pB
      exact hpD ((by simpa [r, hD_B hdD] using (congrArg Subtype.val hdr : (r d).1 = p) : d = p)
        ▸ hdD)
    · obtain ⟨k, hkK, hkB⟩ := hK_hit
      obtain ⟨d, hdD, hdr⟩ := hEq.symm ▸ mem_univ (⟨k, hkB⟩ : B)
      have hd : (r d).1 = k := congrArg Subtype.val hdr
      exact (em (d ∈ B)).elim
        (fun hdB ↦ hDK hdD ((by simpa [r, hdB] using hd : d = k) ▸ hkK))
        (fun hdB ↦ hpK ((by simpa [r, hdB] using hd : p = k) ▸ hkK))
  refine ⟨fun hNBO ↦ ?_, fun hNWC ↦ ?_⟩
  · obtain ⟨D, -, hDc, hDK, hDn, hDhit⟩ := lemanbo.mp hNBO {W} (finite_singleton W)
      (singleton_nonempty W) (by simp [hW_o, hW_ne, hW_Kc])
    obtain ⟨x, hxD, hxW⟩ := hDhit W rfl
    have : Finite (ConnectedComponents D) :=
      ENat.card_lt_top.mp (hDn.trans_lt (WithTop.coe_lt_top n))
    obtain ⟨hC, hCn⟩ := hr_proper (isContinuum_connectedComponentIn_se hDc (interior_subset hxD))
      ((connectedComponentIn_subset D x).trans hDK)
      ⟨x, mem_connectedComponentIn (interior_subset hxD), hxW⟩
    exact (hB_hind _ hC hCn).subset <| show (⟨x, hW_B hxW⟩ : B) ∈ _ from interior_maximal
      (s := r '' connectedComponentIn D x)
      (t := (Subtype.val : B → X) ⁻¹' (Aᶜ ∩ interior (connectedComponentIn D x)))
      (fun y ⟨_, hyC⟩ ↦ ⟨y.1, interior_subset hyC, by simp [r, y.2]⟩)
      ((hA_cl.isOpen_compl.inter isOpen_interior).preimage continuous_subtype_val)
      ⟨fun hxA ↦ hxW (Or.inl hxA),
        mem_interior_connectedComponentIn_of_mem_interior_of_finite hxD⟩
  · obtain ⟨F, -, hFfin, -, -, hF⟩ := isDegQ2_subtype_iff.mp ((mem_nwcHyperspace_iff.mp hNWC
      ).resolve_left fun h ↦ let ⟨w, hw⟩ := hW_ne; hW_Kc hw (h ▸ mem_univ w))
    have : BaireSpace B := BaireSpace.of_t2Space_locallyCompactSpace; let ⟨w, hw⟩ := hW_ne
    refine not_isMeagre_of_isOpen (hW_o.preimage continuous_subtype_val) ⟨⟨w, hW_B hw⟩, hw⟩
      ((isMeagre_biUnion hFfin.countable fun b _ ↦
        isMeagre_composant_of_isIndecomposableSpace hB_ind (r b)).mono fun z hzW ↦ ?_)
    obtain ⟨D, hDc, hDK, hzD, b, hbF, hbD⟩ := hF z.1 (hW_Kc hzW)
    obtain ⟨hDc', hDn'⟩ := hr_proper hDc hDK ⟨z.1, hzD, hzW⟩
    exact mem_iUnion₂.mpr ⟨b, hbF, mem_composant_iff.mpr
      ⟨r '' D, hDc', hDn', ⟨b, hbD, rfl⟩, ⟨z.1, hzD, by simp [r, z.2]⟩⟩⟩

/-- If a second-countable compact connected Hausdorff space `X` is the union `A ∪ B` of two
nontrivial indecomposable continua intersecting at a single point `p`, then `X` is decomposable
while `CC_n(X) = NWC_n(X) = NBO_n(X) = {X}` for every `n : ℕ`. -/
theorem isDecomposableSpace_and_hyperspaces_eq_singleton_top_of_union_indecomposable
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [SecondCountableTopology X] {A B : Set X} {p : X} (hA_cont : IsContinuum A)
    (hB_cont : IsContinuum B) (hA_nt : Nontrivial A) (hB_nt : Nontrivial B)
    (hA_ind : IsIndecomposableSpace A) (hB_ind : IsIndecomposableSpace B)
    (hAB_univ : A ∪ B = univ) (hAB_inter : A ∩ B = {p}) : IsDecomposableSpace X ∧ ∀ n : ℕ,
      ccHyperspace X n = {⊤} ∧ nwcHyperspace X n = {⊤} ∧ nboHyperspace X n = {⊤} := by
  have hp : p ∈ A ∩ B := hAB_inter.symm ▸ mem_singleton p
  refine ⟨isDecomposableSpace_iff.mpr ⟨A, B, hA_cont, hB_cont,
    fun h ↦ let ⟨⟨b, hbB⟩, hne⟩ := exists_ne (⟨p, hp.2⟩ : B)
      hne (Subtype.ext (mem_singleton_iff.mp (hAB_inter ▸ ⟨h ▸ mem_univ b, hbB⟩))),
    fun h ↦ let ⟨⟨a, haA⟩, hne⟩ := exists_ne (⟨p, hp.1⟩ : A)
      hne (Subtype.ext (mem_singleton_iff.mp (hAB_inter ▸ ⟨haA, h ▸ mem_univ a⟩))),
    hAB_univ⟩, fun n ↦ ?_⟩
  have hno (K : NonemptyCompacts X) (hKne : K ≠ ⊤) :
      K ∉ nboHyperspace X n ∧ K ∉ nwcHyperspace X n := by
    have hA := notMem_nbo_and_nwc_of_union_indecomposable_side (K := K) hB_cont.isClosed
      hA_cont.isClosed hA_nt hA_ind (union_comm A B ▸ hAB_univ) (inter_comm A B ▸ hAB_inter) n
    have hB := notMem_nbo_and_nwc_of_union_indecomposable_side (K := K) hA_cont.isClosed
      hB_cont.isClosed hB_nt hB_ind hAB_univ hAB_inter n
    by_cases hpK : p ∈ (K : Set X)
    · obtain ⟨z, hzK⟩ := nonempty_compl.mpr fun h ↦
        hKne (SetLike.coe_injective (h.trans NonemptyCompacts.coe_top.symm))
      exact (hAB_univ.symm ▸ mem_univ z).elim (fun hzA ↦ hA (fun h ↦ hzK (h hzA)) ⟨p, hpK, hp.1⟩)
        (fun hzB ↦ hB (fun h ↦ hzK (h hzB)) ⟨p, hpK, hp.2⟩)
    · obtain ⟨k, hkK⟩ := K.nonempty
      exact (hAB_univ.symm ▸ mem_univ k).elim (fun hkA ↦ hA (fun h ↦ hpK (h hp.1)) ⟨k, hkK, hkA⟩)
        (fun hkB ↦ hB (fun h ↦ hpK (h hp.2)) ⟨k, hkK, hkB⟩)
  have hNWC : nwcHyperspace X n = {⊤} := eq_singleton_iff_unique_mem.mpr
    ⟨top_mem_nwcHyperspace, fun K hK ↦ by_contra fun hne ↦ (hno K hne).2 hK⟩
  exact ⟨Subset.antisymm (ccHyperspace_subset_nwcHyperspace.trans hNWC.le)
      (singleton_subset_iff.mpr top_mem_ccHyperspace), hNWC, eq_singleton_iff_unique_mem.mpr
      ⟨top_mem_nboHyperspace, fun K hK ↦ by_contra fun hne ↦ (hno K hne).1 hK⟩⟩

/-- One-point wedge of two dyadic solenoids joined at `(0, 0)`. -/
def solenoidWedgeSet : Set (Dynamics.dyadicSolenoid × Dynamics.dyadicSolenoid) :=
  {q | q.1 = 0 ∨ q.2 = 0}
lemma solenoidWedgeSet_def : solenoidWedgeSet = {q | q.1 = 0 ∨ q.2 = 0} := by rfl
@[simp, grind =] lemma mem_solenoidWedgeSet_iff
    {q : Dynamics.dyadicSolenoid × Dynamics.dyadicSolenoid} :
    q ∈ solenoidWedgeSet ↔ q.1 = 0 ∨ q.2 = 0 := by rw [solenoidWedgeSet_def]; rfl
/-- Wedge of two dyadic solenoids joined at `(0, 0)`. -/
abbrev SolenoidWedge : Type := ↥solenoidWedgeSet
instance instCompactSpaceSolenoidWedge : CompactSpace SolenoidWedge :=
  isCompact_iff_compactSpace.mp <| IsClosed.isCompact <| solenoidWedgeSet_def ▸
    (isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd)
instance instConnectedSpaceSolenoidWedge : ConnectedSpace SolenoidWedge :=
  have : ConnectedSpace Dynamics.dyadicSolenoid := connectedSpace_dyadicSolenoid
  isConnected_iff_connectedSpace.mp <|
    solenoidWedgeSet_def ▸ isConnected_axes_union (0 : Dynamics.dyadicSolenoid) 0

/-- Concrete witness for the one-point wedge of two indecomposable continua. -/
theorem solenoidWedge_example : IsDecomposableSpace SolenoidWedge ∧ ∀ n : ℕ,
    ccHyperspace SolenoidWedge n = {⊤} ∧
      nwcHyperspace SolenoidWedge n = {⊤} ∧ nboHyperspace SolenoidWedge n = {⊤} := by
  have : ConnectedSpace Dynamics.dyadicSolenoid := connectedSpace_dyadicSolenoid
  let fL : Dynamics.dyadicSolenoid → SolenoidWedge :=
    fun x ↦ ⟨(x, 0), mem_solenoidWedgeSet_iff.mpr (Or.inr rfl)⟩
  let fR : Dynamics.dyadicSolenoid → SolenoidWedge :=
    fun y ↦ ⟨(0, y), mem_solenoidWedgeSet_iff.mpr (Or.inl rfl)⟩
  have hfL : Continuous fL := (continuous_id.prodMk continuous_const).subtype_mk _
  have hfR : Continuous fR := (continuous_const.prodMk continuous_id).subtype_mk _
  let eL : Dynamics.dyadicSolenoid ≃ₜ range fL := (hfL.isClosedEmbedding fun _ _ h ↦
    congrArg (fun q : SolenoidWedge ↦ q.1.1) h).isEmbedding.toHomeomorph
  let eR : Dynamics.dyadicSolenoid ≃ₜ range fR := (hfR.isClosedEmbedding fun _ _ h ↦
    congrArg (fun q : SolenoidWedge ↦ q.1.2) h).isEmbedding.toHomeomorph
  let center : SolenoidWedge := ⟨(0, 0), mem_solenoidWedgeSet_iff.mpr (Or.inl rfl)⟩
  exact isDecomposableSpace_and_hyperspaces_eq_singleton_top_of_union_indecomposable
    (A := range fL) (B := range fR) (p := center)
    ⟨⟨center, 0, rfl⟩, isCompact_range hfL, isConnected_range hfL⟩
    ⟨⟨center, 0, rfl⟩, isCompact_range hfR, isConnected_range hfR⟩
    eL.injective.nontrivial eR.injective.nontrivial
    (isIndecomposableSpace_of_homeomorph eL isIndecomposableSpace_dyadicSolenoid)
    (isIndecomposableSpace_of_homeomorph eR isIndecomposableSpace_dyadicSolenoid)
    (eq_univ_of_forall fun q ↦ (mem_solenoidWedgeSet_iff.mp q.2).elim
      (fun h1 ↦ Or.inr ⟨q.1.2, Subtype.ext (Prod.ext h1.symm rfl)⟩)
      (fun h2 ↦ Or.inl ⟨q.1.1, Subtype.ext (Prod.ext rfl h2.symm)⟩))
    (Set.ext fun q ↦ ⟨fun ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ mem_singleton_iff.mpr (Subtype.ext (Prod.ext
      (congrArg (fun z : SolenoidWedge ↦ z.1.1) hy.symm : q.1.1 = 0)
      (congrArg (fun z : SolenoidWedge ↦ z.1.2) hx.symm : q.1.2 = 0))),
      fun h ↦ by rw [mem_singleton_iff.mp h]; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩)
end UnionTwoIndecomposable

/-! ### Part 2: Shrinking Harmonic Fan -/
section ShrinkingFanExample
/-- `ShrinkingFan` is semi-locally connected at `{shrinkingFanVertex}`, yet
`{shrinkingFanVertex} ∉ ⋃ i ≥ 1, CC_i(ShrinkingFan)`. -/
theorem shrinkingFan_following_example :
    IsSemiLocallyConnectedAt ShrinkingFan {shrinkingFanVertex} ∧
      ({shrinkingFanVertex} : NonemptyCompacts ShrinkingFan) ∉
        ⋃ (i : ℕ) (_ : 1 ≤ i), ccHyperspace ShrinkingFan i :=
  ⟨isSemiLocallyConnectedAt_shrinkingFanVertex, shrinkingFanVertex_notMem_iUnion_ccHyperspace⟩
end ShrinkingFanExample

/-! ### Part 3: Cantor Circle Bouquet -/
section CantorCircleBouquetExample

/-- `{cantorCircleBase}` cuts `CantorCircleBouquet` into infinitely many components. -/
theorem cantorCircleBase_notMem_ncHyperspace_one :
    ({cantorCircleBase} : NonemptyCompacts CantorCircleBouquet) ∉
      ncHyperspace CantorCircleBouquet 1 := by
  intro hnc; rw [mem_ncHyperspace_iff, NonemptyCompacts.coe_singleton, Nat.cast_one,
    enatCard_connectedComponents_le_one_iff_isPreconnected] at hnc
  let e := cantorSetHomeomorphNatToBool
  let g : ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet) → Bool :=
    fun q ↦ e (cantorCircleComplBaseHomeomorph q).1 0
  have hg : Continuous g := (continuous_apply 0).comp
    (e.continuous.comp (continuous_fst.comp cantorCircleComplBaseHomeomorph.continuous))
  have : PreconnectedSpace ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet) :=
    isPreconnected_iff_preconnectedSpace.mp hnc
  let m1 : ↥({(1 : Circle)}ᶜ : Set Circle) := ⟨-1, fun h ↦ by
    have := congrArg (Subtype.val : Circle → ℂ) (mem_singleton_iff.mp h); norm_num at this⟩
  have hpt (b : Bool) : b ∈ g '' univ :=
    ⟨cantorCircleComplBaseHomeomorph.symm (e.symm (fun _ ↦ b), m1), trivial, by simp [g]⟩
  obtain ⟨_, -, hx0, hx1⟩ := (isPreconnected_univ.image g hg.continuousOn) {false} {true}
    (isOpen_discrete _) (isOpen_discrete _) (fun b _ ↦ by cases b <;> simp)
    ⟨false, hpt false, rfl⟩ ⟨true, hpt true, rfl⟩
  exact Bool.false_ne_true (hx0.symm.trans hx1)

private lemma exists_circle_arc_compl_singleton {z₀ z₁ : Circle} (hz₀ : z₀ ≠ 1) (hz₁ : z₁ ≠ z₀) :
    ∃ Arc U : Set Circle, IsContinuum Arc ∧ IsOpen U ∧ U ⊆ Arc ∧
      (1 : Circle) ∈ U ∧ z₁ ∈ U ∧ z₀ ∉ Arc := by
  have hexp_pi : Circle.exp Real.pi = -1 :=
    Subtype.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)
  have harg_lt : ∀ w : Circle, w ≠ z₀ →
      Complex.arg ((-z₀⁻¹ * w : Circle) : ℂ) ∈ Ioo (-Real.pi) Real.pi := fun w hw ↦ by
    refine ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun hpi ↦ hw ?_⟩
    have hu : (-z₀⁻¹ * w : Circle) = -1 := by rw [← Circle.exp_arg (-z₀⁻¹ * w), hpi, hexp_pi]
    simpa using congrArg (-z₀ * ·) hu
  let t₀ := Complex.arg ((-z₀⁻¹ * 1 : Circle) : ℂ)
  let t₁ := Complex.arg ((-z₀⁻¹ * z₁ : Circle) : ℂ)
  have ht₀ := harg_lt 1 hz₀.symm; have ht₁ := harg_lt z₁ hz₁
  let a := (-Real.pi + min t₀ t₁) / 2; let b := (max t₀ t₁ + Real.pi) / 2
  have hord : -Real.pi < a ∧ a < min t₀ t₁ ∧ max t₀ t₁ < b ∧ b < Real.pi := by
    dsimp [a, b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [lt_min ht₀.1 ht₁.1, max_lt ht₀.2 ht₁.2]
  let φ := Homeomorph.mulLeft (-z₀); let f : ℝ → Circle := fun t ↦ -z₀ * Circle.exp t
  have hf : Continuous f := continuous_const.mul Circle.exp.continuous
  refine ⟨f '' Icc a b, f '' Ioo a b,
    (isContinuum_Icc_real (hord.2.1.le.trans (min_le_max.trans hord.2.2.1.le))).image
      hf.continuousOn,
    (show f '' Ioo a b = φ '' (Circle.exp '' Ioo a b) by ext w; simp [f, φ, mem_image]) ▸
      φ.isOpenMap _ (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo),
    image_mono Ioo_subset_Icc_self,
    ⟨t₀, ⟨hord.2.1.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hord.2.2.1⟩,
      by dsimp [f]; rw [Circle.exp_arg]; simp⟩,
    ⟨t₁, ⟨hord.2.1.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hord.2.2.1⟩,
      by dsimp [f]; rw [Circle.exp_arg]; simp⟩, fun ⟨t, ht, htz⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp t = Circle.exp Real.pi from
    hexp_pi ▸ mul_left_cancel (a := -z₀) (by simpa [f] using htz))
  have : (-1 : ℤ) < m := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [hord.1, ht.1] : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi))
      Real.two_pi_pos.le
  have : m < 0 := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [ht.2, hord.2.2.2] : (m : ℝ) * (2 * Real.pi) < 0 * (2 * Real.pi))
      Real.two_pi_pos.le
  omega

/-- Every singleton `{p}` with `p ≠ cantorCircleBase` belongs to `CC_1(CantorCircleBouquet)`. -/
theorem mem_ccHyperspace_one_singleton_of_ne_cantorCircleBase {p : CantorCircleBouquet}
    (hp : p ≠ cantorCircleBase) :
    ({p} : NonemptyCompacts CantorCircleBouquet) ∈ ccHyperspace CantorCircleBouquet 1 := by
  obtain ⟨⟨c₀, z₀⟩, rfl, hz₀1, -⟩ := exists_mk_of_ne_cantorCircleBase hp
  refine mem_ccHyperspace_iff.mpr (Or.inr ((isDegQ1_subtype_iff_of_isOpen
    isClosed_singleton.isOpen_compl).mpr ⟨{cantorCircleBase}, singleton_nonempty _,
      finite_singleton _, singleton_subset_iff.mpr hp.symm, (ncard_singleton _).le,
      fun q hq ↦ ?_⟩))
  obtain ⟨c₁, z₁, rfl, hz_case⟩ : ∃ c₁ : cantorSet, ∃ z₁ : Circle,
      cantorCircleMk (c₁, z₁) = q ∧ (z₁ ≠ z₀ ∨ (z₁ = z₀ ∧ c₁ ≠ c₀)) := by
    by_cases hqb : q = cantorCircleBase
    · exact ⟨⟨0, zero_mem_cantorSet⟩, 1, hqb ▸ cantorCircleMk_one _, Or.inl hz₀1.symm⟩
    · obtain ⟨⟨c₁, z₁⟩, hmk, -, -⟩ := exists_mk_of_ne_cantorCircleBase hqb
      exact ⟨c₁, z₁, hmk, (eq_or_ne z₁ z₀).elim (fun hzz ↦ Or.inr ⟨hzz, fun hcc ↦
        hq (mem_singleton_iff.mpr (by rw [← hmk, hcc, hzz]))⟩) Or.inl⟩
  have hgoal_of {K : Set cantorSet} {Arc U : Set Circle} (h1K : (1 : Circle) ∈ U → K = univ)
      (hKc : IsCompact K) (hKo : IsOpen K) (hArc : IsContinuum Arc) (hUo : IsOpen U)
      (hU_sub : U ⊆ Arc) (h1Arc : (1 : Circle) ∈ Arc) (hc₁K : c₁ ∈ K) (hz₁U : z₁ ∈ U)
      (hmiss : ∀ c ∈ K, ∀ w ∈ Arc, cantorCircleMk (c, w) ≠ cantorCircleMk (c₀, z₀)) :
      ∃ D, IsContinuum D ∧ D ⊆ {cantorCircleMk (c₀, z₀)}ᶜ ∧
        cantorCircleMk (c₁, z₁) ∈ interior D ∧ ({cantorCircleBase} ∩ D).Nonempty := by
    let D := cantorCircleMk '' (K ×ˢ Arc)
    have heq : D = ⋃ c : K, (fun w : Circle ↦ cantorCircleMk (c.1, w)) '' Arc := by
      ext x; simp only [D, mem_image, mem_prod, mem_iUnion, Prod.exists]
      exact ⟨fun ⟨c, w, h, hx⟩ ↦ ⟨⟨c, h.1⟩, w, h.2, hx⟩,
        fun ⟨c, w, h, hx⟩ ↦ ⟨c.1, w, ⟨c.2, h⟩, hx⟩⟩
    have hD_conn : IsConnected D := heq ▸ ⟨⟨cantorCircleBase, mem_iUnion.mpr
        ⟨⟨c₁, hc₁K⟩, 1, h1Arc, cantorCircleMk_one c₁⟩⟩,
      isPreconnected_iUnion ⟨cantorCircleBase, mem_iInter.mpr fun c ↦
        ⟨1, h1Arc, cantorCircleMk_one c.1⟩⟩ fun c ↦ (hArc.isConnected.image _
        (cantorCircleMk.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).isPreconnected⟩
    have hV_open : IsOpen (cantorCircleMk '' (K ×ˢ U)) :=
      isQuotientMap_cantorCircleMk.isOpen_preimage.mp <| by
        convert hKo.prod hUo; ext ⟨c, w⟩
        simp only [mem_preimage, mem_image, mem_prod, Prod.exists]
        refine ⟨fun ⟨c', w', ⟨hc', hw'⟩, hEq⟩ ↦ ?_, fun h ↦ ⟨c, w, h, rfl⟩⟩
        rcases cantorCircleMk_eq_iff.mp hEq with ⟨hw'1, hw1⟩ | hcw
        · have hw'1' : w' = 1 := hw'1; have hw1' : w = 1 := hw1
          have h1U : (1 : Circle) ∈ U := hw'1' ▸ hw'; exact ⟨(h1K h1U) ▸ mem_univ c, hw1' ▸ h1U⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcw; exact ⟨hc', hw'⟩
    exact ⟨D, ⟨hD_conn.nonempty,
        (hKc.prod hArc.isCompact).image cantorCircleMk.continuous, hD_conn⟩,
      fun _ ⟨⟨c, w⟩, ⟨hc, hw⟩, hEq⟩ hEq₀ ↦ hmiss c hc w hw (hEq.trans hEq₀),
      interior_maximal (image_mono (prod_mono_right hU_sub)) hV_open
        ⟨(c₁, z₁), ⟨hc₁K, hz₁U⟩, rfl⟩,
      ⟨cantorCircleBase, rfl, (c₁, 1), ⟨hc₁K, h1Arc⟩, cantorCircleMk_one c₁⟩⟩
  rcases hz_case with hz₁_ne | ⟨rfl, hc_ne⟩
  · obtain ⟨Arc, U, hArc, hU_o, hU_sub, h1U, hz₁U, hz₀_not⟩ :=
      exists_circle_arc_compl_singleton hz₀1 hz₁_ne
    refine hgoal_of (fun _ ↦ rfl) isCompact_univ isOpen_univ hArc hU_o hU_sub (hU_sub h1U)
      (mem_univ c₁) hz₁U fun c _ w hw hEq ↦ (cantorCircleMk_eq_iff.mp hEq).elim
      (fun h ↦ hz₀1 h.2) (fun hcw ↦ hz₀_not ((Prod.mk.inj hcw).2 ▸ hw))
  · let e := cantorSetHomeomorphNatToBool
    obtain ⟨N, hN⟩ := Function.ne_iff.mp (fun h ↦ hc_ne (e.injective h))
    have hK : IsClopen {c : cantorSet | e c N = e c₁ N} :=
      (isClopen_discrete ({e c₁ N} : Set Bool)).preimage ((continuous_apply N).comp e.continuous)
    refine hgoal_of (fun h1 ↦ (h1 rfl).elim) hK.isClosed.isCompact hK.isOpen
      isContinuum_univ isClosed_singleton.isOpen_compl
      (subset_univ _) trivial rfl hz₀1 fun c hc w _ hEq ↦ (cantorCircleMk_eq_iff.mp hEq).elim
      (fun h ↦ hz₀1 h.2) fun hcw ↦ hN ((Prod.mk.inj hcw).1 ▸ hc : e c₀ N = e c₁ N).symm

/-- In `CantorCircleBouquet`, `CC_1(X) ∩ F_1(X)` is all singletons except `{cantorCircleBase}`. -/
theorem ccHyperspace_one_inter_singletons_cantorCircleBouquet :
    ccHyperspace CantorCircleBouquet 1 ∩ singletonsHyperspace CantorCircleBouquet =
      {A ∈ singletonsHyperspace CantorCircleBouquet |
        A ≠ ({cantorCircleBase} : NonemptyCompacts CantorCircleBouquet)} := by
  ext A; refine ⟨fun ⟨hcc, hF⟩ ↦ ⟨hF, fun hEq ↦ cantorCircleBase_notMem_ncHyperspace_one
      (hEq ▸ nonCutHyperspace_subset_ncHyperspace .cc 1
        (nonCutHyperspace_cc (X := CantorCircleBouquet) ▸ hcc))⟩,
    fun ⟨hF, hne⟩ ↦ let ⟨p, hEq⟩ := mem_singletonsHyperspace_iff.mp hF
      ⟨hEq ▸ mem_ccHyperspace_one_singleton_of_ne_cantorCircleBase
        (fun hp ↦ hne (hEq ▸ congrArg (fun x ↦ ({x} : NonemptyCompacts _)) hp)), hF⟩⟩

/-- In `CantorCircleBouquet`, `NC_1(X) ∩ F_1(X)` is all singletons except `{cantorCircleBase}`. -/
theorem ncHyperspace_one_inter_singletons_cantorCircleBouquet :
    ncHyperspace CantorCircleBouquet 1 ∩ singletonsHyperspace CantorCircleBouquet =
      {A ∈ singletonsHyperspace CantorCircleBouquet |
        A ≠ ({cantorCircleBase} : NonemptyCompacts CantorCircleBouquet)} :=
  Subset.antisymm
    (fun _ ⟨hnc, hF⟩ ↦ ⟨hF, fun hEq ↦ cantorCircleBase_notMem_ncHyperspace_one (hEq ▸ hnc)⟩)
    (ccHyperspace_one_inter_singletons_cantorCircleBouquet ▸ inter_subset_inter_left _
      (nonCutHyperspace_cc (X := CantorCircleBouquet) ▸
        nonCutHyperspace_subset_ncHyperspace .cc 1))

/-- `CantorCircleBouquet` is in fact aposyndetic at `cantorCircleBase`, witnessing the wording
discrepancy in Example 5.16 (`main.tex:974`, which writes "not aposyndetic at
$[\mathcal{C} \times \{q\}]$" where aposyndesis *with respect to* $\{[\mathcal{C} \times \{q\}]\}$
fails). -/
theorem isAposyndeticAt_cantorCircleBase :
    IsAposyndeticAt CantorCircleBouquet cantorCircleBase := by
  rw [isAposyndeticAt_iff]; intro q hq
  obtain ⟨⟨c₀, z₀⟩, rfl, hz₀1, -⟩ := exists_mk_of_ne_cantorCircleBase hq
  obtain ⟨Arc, U, hArc, hU_o, hU_sub, h1U, -, hz₀_not⟩ :=
    exists_circle_arc_compl_singleton hz₀1 hz₀1.symm
  let c₁ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let B : Set CantorCircleBouquet := cantorCircleMk '' ((univ : Set cantorSet) ×ˢ Arc)
  have heq : B = ⋃ c : cantorSet, (fun w : Circle ↦ cantorCircleMk (c, w)) '' Arc := by
    ext x; simp only [B, mem_image, mem_prod, mem_univ, true_and, mem_iUnion]
    exact ⟨fun ⟨p, hp, hx⟩ ↦ ⟨p.1, p.2, hp, hx⟩, fun ⟨c, w, hw, hx⟩ ↦ ⟨(c, w), hw, hx⟩⟩
  have h1Arc : (1 : Circle) ∈ Arc := hU_sub h1U
  have hB_conn : IsConnected B := heq ▸ ⟨⟨cantorCircleBase, mem_iUnion.mpr
      ⟨c₁, 1, h1Arc, cantorCircleMk_one c₁⟩⟩,
    isPreconnected_iUnion ⟨cantorCircleBase, mem_iInter.mpr fun c ↦
      ⟨1, h1Arc, cantorCircleMk_one c⟩⟩ fun c ↦ (hArc.isConnected.image _
      (cantorCircleMk.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).isPreconnected⟩
  have hV_open : IsOpen (cantorCircleMk '' ((univ : Set cantorSet) ×ˢ U)) :=
    isQuotientMap_cantorCircleMk.isOpen_preimage.mp <| by
      convert isOpen_univ.prod hU_o; ext ⟨c, w⟩
      simp only [mem_preimage, mem_image, mem_prod, mem_univ, true_and, Prod.exists]
      refine ⟨fun ⟨c', w', hw', hEq⟩ ↦ ?_, fun h ↦ ⟨c, w, h, rfl⟩⟩
      rcases cantorCircleMk_eq_iff.mp hEq with ⟨_, hw1⟩ | hcw
      · exact (show w = 1 from hw1) ▸ h1U
      · exact (Prod.mk.inj hcw).2 ▸ hw'
  refine isAposyndeticAtWith_iff.mpr ⟨B, ⟨hB_conn.nonempty,
      (isCompact_univ.prod hArc.isCompact).image cantorCircleMk.continuous, hB_conn⟩,
    fun _ ⟨⟨c, w⟩, ⟨_, hw⟩, hEq⟩ hEq₀ ↦ (cantorCircleMk_eq_iff.mp (hEq.trans hEq₀)).elim
      (fun h ↦ hz₀1 h.2) fun hcw ↦ hz₀_not ((Prod.mk.inj hcw).2 ▸ hw),
    interior_maximal (image_mono (prod_mono_right hU_sub)) hV_open
      ⟨(c₁, 1), ⟨mem_univ c₁, h1U⟩, cantorCircleMk_one c₁⟩⟩

/-- `CantorCircleBouquet` is not aposyndetic with respect to `{cantorCircleBase}` (and is not
aposyndetic), yet `NC_1(X) ∩ F_1(X) = CC_1(X) ∩ F_1(X) = {{p} | p ≠ cantorCircleBase}`
(Example 5.16, `main.tex:973–975`; see `isAposyndeticAt_cantorCircleBase`). -/
theorem cantorCircleBouquet_singletons_eq :
    ¬ IsAposyndeticWith CantorCircleBouquet {cantorCircleBase} ∧
      ¬ IsAposyndetic CantorCircleBouquet ∧
      ncHyperspace CantorCircleBouquet 1 ∩ singletonsHyperspace CantorCircleBouquet =
        {A ∈ singletonsHyperspace CantorCircleBouquet |
          A ≠ ({cantorCircleBase} : NonemptyCompacts CantorCircleBouquet)} ∧
      ccHyperspace CantorCircleBouquet 1 ∩ singletonsHyperspace CantorCircleBouquet =
        {A ∈ singletonsHyperspace CantorCircleBouquet |
          A ≠ ({cantorCircleBase} : NonemptyCompacts CantorCircleBouquet)} :=
  ⟨not_isAposyndeticWith_cantorCircleBase, not_isAposyndetic_cantorCircleBouquet,
    ncHyperspace_one_inter_singletons_cantorCircleBouquet,
    ccHyperspace_one_inter_singletons_cantorCircleBouquet⟩
end CantorCircleBouquetExample

/-! ### Part 4: Dyadic Solenoid Singletons -/
section DyadicSolenoidSingletons
open Dynamics

private lemma isDegQ3_compl_singleton_dyadicSolenoid_aux (p : dyadicSolenoid) :
    IsDegQ3 ↥({p}ᶜ : Set dyadicSolenoid) 1 := by
  rw [isDegQ3_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl]
  obtain ⟨z₀, hz₀⟩ := exists_ne p
  refine ⟨⟨z₀, hz₀⟩, fun y hy ↦ ⟨{y}, singleton_nonempty y, finite_singleton y,
    singleton_subset_iff.mpr hy, (ncard_singleton y).le, rfl, fun U hUo hUne _ ↦ ?_⟩⟩
  let φ := Homeomorph.addLeft y; let f : ℝ → dyadicSolenoid := fun s ↦ y + solenoidRealHom s
  have hcont : Continuous f := continuous_const.add continuous_solenoidRealHom
  have hstep {S : Set ℝ} (hS : Dense (solenoidRealHom '' S)) (hpS : p ∉ f '' S)
      (hIcc : ∀ t ∈ S, Icc (min 0 t) (max 0 t) ⊆ S) :
      ∃ D, IsContinuum D ∧ D ⊆ {p}ᶜ ∧ ({y} ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
    obtain ⟨_, huU, t, ht, rfl⟩ := hS.inter_open_nonempty
      (φ ⁻¹' U) (hUo.preimage φ.continuous) (hUne.preimage φ.surjective)
    exact ⟨f '' Icc (min 0 t) (max 0 t),
      (isContinuum_Icc_real min_le_max).image hcont.continuousOn,
      fun _ ⟨s, hs, hEq⟩ hps ↦ hpS ⟨s, hIcc t ht hs, hEq.trans hps⟩,
      ⟨y, rfl, 0, ⟨min_le_left _ _, le_max_left _ _⟩, by simp [f]⟩,
      ⟨f t, ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, huU⟩⟩
  by_cases hpos : p ∈ f '' Ici (0 : ℝ)
  · refine hstep dense_solenoidRealHom_Iic (fun hneg ↦ ?_)
      fun _ ht _ hs ↦ hs.2.trans (max_le le_rfl ht)
    obtain ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩ := And.intro hpos hneg
    obtain rfl : t₁ = t₂ := injective_solenoidRealHom (add_left_cancel (hx₁.trans hx₂.symm))
    dsimp [f] at hx₁; rw [le_antisymm ht₂ ht₁, map_zero, add_zero] at hx₁; exact hy hx₁
  · exact hstep dense_solenoidRealHom_Ici hpos fun _ ht _ hs ↦ (le_min le_rfl ht).trans hs.1

/-- In `Dynamics.dyadicSolenoid`, `NB_1(X) ∩ F_1(X) = F_1(X)`. -/
theorem nbHyperspace_one_inter_singletons_dyadicSolenoid :
    nbHyperspace dyadicSolenoid 1 ∩ singletonsHyperspace dyadicSolenoid =
      singletonsHyperspace dyadicSolenoid :=
  inter_eq_right.mpr fun _ hF ↦ let ⟨p, hEq⟩ := mem_singletonsHyperspace_iff.mp hF
    hEq ▸ mem_nbHyperspace_iff.mpr (Or.inr (isDegQ3_compl_singleton_dyadicSolenoid_aux p))

/-- In `Dynamics.dyadicSolenoid`, `NC_1(X) ∩ F_1(X) = F_1(X)`. -/
theorem ncHyperspace_one_inter_singletons_dyadicSolenoid :
    ncHyperspace dyadicSolenoid 1 ∩ singletonsHyperspace dyadicSolenoid =
      singletonsHyperspace dyadicSolenoid :=
  inter_eq_right.mpr fun _ hF ↦ nonCutHyperspace_subset_ncHyperspace .nb 1
    (nonCutHyperspace_nb (X := dyadicSolenoid) ▸
      (nbHyperspace_one_inter_singletons_dyadicSolenoid.symm ▸ hF).1)

/-- In `Dynamics.dyadicSolenoid`, `NWC_1(X) = {⊤}`. -/
theorem nwcHyperspace_one_dyadicSolenoid : nwcHyperspace dyadicSolenoid 1 = {⊤} :=
  nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace isIndecomposableSpace_dyadicSolenoid 1

/-- `Dynamics.dyadicSolenoid` is not a topological arc. -/
theorem not_isTopologicalArc_dyadicSolenoid : ¬ IsTopologicalArc dyadicSolenoid := fun hArc ↦
  let ⟨e⟩ := isTopologicalArc_iff.mp hArc
  isIndecomposableSpace_iff_not_isDecomposableSpace.mp
    (isIndecomposableSpace_of_homeomorph e isIndecomposableSpace_dyadicSolenoid)
    isDecomposableSpace_unitInterval

/-- Summary for `Dynamics.dyadicSolenoid` singletons. -/
theorem dyadicSolenoid_singletons_example :
    IsIrreducibleContinuum dyadicSolenoid ∧ ¬ IsTopologicalArc dyadicSolenoid ∧
      nwcHyperspace dyadicSolenoid 1 = {⊤} ∧
      ncHyperspace dyadicSolenoid 1 ∩ singletonsHyperspace dyadicSolenoid =
        singletonsHyperspace dyadicSolenoid ∧
      nbHyperspace dyadicSolenoid 1 ∩ singletonsHyperspace dyadicSolenoid =
        singletonsHyperspace dyadicSolenoid :=
  ⟨isIrreducibleContinuum_dyadicSolenoid, not_isTopologicalArc_dyadicSolenoid,
    nwcHyperspace_one_dyadicSolenoid, ncHyperspace_one_inter_singletons_dyadicSolenoid,
    nbHyperspace_one_inter_singletons_dyadicSolenoid⟩
end DyadicSolenoidSingletons

/-! ### Part 5: One-Sided Topologist's Sine Curve (`OneSidedSine`) -/
section OneSidedSineExample

/-- The top endpoint `(0, 1)` of the limit bar of `OneSidedSine`. -/
def oneSidedSineTopLimit : OneSidedSine :=
  ⟨(0, 1), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
@[simp] lemma oneSidedSineTopLimit_coe : (oneSidedSineTopLimit : ℝ × ℝ) = (0, 1) := by rfl

private lemma sine_graph_closure_pt {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    (⟨(0, y), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, hy⟩)⟩ : OneSidedSine) ∈
      closure {q : OneSidedSine | 0 < q.1.1} := by
  rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let d : ℝ := Real.arcsin y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hd : 1 < d ∧ 1 / ε < d := by
    have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
    have : 1 / ε < ((k + 1 : ℕ) : ℝ) := hk.trans (by push_cast; linarith)
    dsimp [d]; constructor <;> nlinarith [Real.neg_pi_div_two_le_arcsin y, Real.two_le_pi]
  have hd0 : 0 < d := zero_lt_one.trans hd.1
  refine ⟨⟨(1 / d, y), mem_oneSidedSineSet_iff.mpr (Or.inl ⟨⟨by positivity,
    div_le_one_of_le₀ hd.1.le hd0.le⟩,
    by dsimp; rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy.1 hy.2]⟩)⟩,
    show 0 < 1 / d by positivity, ?_⟩
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (one_div_pos.mpr hd0), sub_self, abs_zero]
  exact max_lt ((div_lt_iff₀ hd0).mpr (by have := (div_lt_iff₀ hε).mp hd.2; linarith)) hε

/-- The complement of `{oneSidedSineBotLimit}` in `OneSidedSine` is connected. -/
theorem isConnected_compl_oneSidedSineBotLimit :
    IsConnected ({oneSidedSineBotLimit}ᶜ : Set OneSidedSine) := by
  let γ : Ioc (0 : ℝ) 1 → OneSidedSine := fun t ↦
    ⟨(t.1, Real.sin (1 / t.1)), mem_oneSidedSineSet_iff.mpr (Or.inl ⟨t.2, rfl⟩)⟩
  have hG_eq : ({q : OneSidedSine | 0 < q.1.1}) = range γ := by
    ext ⟨⟨x, y⟩, hxy⟩; refine ⟨fun hx ↦ ?_, fun ⟨t, hEq⟩ ↦
      have htx : t.1 = x := congrArg (fun z : OneSidedSine ↦ z.1.1) hEq; htx ▸ t.2.1⟩
    have h := (mem_oneSidedSineSet_iff.mp hxy).resolve_right fun h0 ↦ hx.ne' h0.1
    exact ⟨⟨x, h.1⟩, Subtype.ext (Prod.ext rfl h.2.symm)⟩
  have : ConnectedSpace (Ioc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioc zero_lt_one)
  refine (hG_eq ▸ isConnected_range ((continuous_subtype_val.prodMk (Real.continuous_sin.comp
    (continuous_const.div continuous_subtype_val fun t : Ioc (0 : ℝ) 1 ↦
      t.2.1.ne'))).subtype_mk _)).subset_closure
    (fun q hq hEq ↦ by
      have h0 := congrArg (fun z : OneSidedSine ↦ z.1.1) (mem_singleton_iff.mp hEq)
      rw [oneSidedSineBotLimit_coe] at h0; linarith [show 0 < q.1.1 from hq])
    fun ⟨⟨x, y⟩, hxy⟩ _ ↦ by
      rcases mem_oneSidedSineSet_iff.mp hxy with ⟨hx, _⟩ | ⟨rfl, hy⟩
      exacts [subset_closure hx.1, sine_graph_closure_pt hy]

/-- In `OneSidedSine`, `{oneSidedSineBotLimit}` belongs to `NWC_2(OneSidedSine)`. -/
theorem oneSidedSineBotLimit_mem_nwcHyperspace_two :
    ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∈ nwcHyperspace OneSidedSine 2 := by
  refine mem_nwcHyperspace_iff.mpr (Or.inr (isDegQ2_subtype_iff.mpr
    ⟨{oneSidedSineTopLimit, oneSidedSineRightEnd}, ⟨oneSidedSineTopLimit, Or.inl rfl⟩,
      (finite_singleton _).insert _, fun z hz hbot ↦ ?_,
      (ncard_insert_le _ _).trans (by rw [ncard_singleton]), fun q hq ↦ ?_⟩))
  · have h0 := congrArg (fun w : OneSidedSine ↦ w.1) (mem_singleton_iff.mp hbot)
    rcases hz with rfl | rfl
    · simp [oneSidedSineTopLimit_coe, oneSidedSineBotLimit_coe] at h0; norm_num at h0
    · simp [oneSidedSineRightEnd_coe, oneSidedSineBotLimit_coe] at h0
  · have harc {a : ℝ} (ha : a ≤ 1) (g : Icc a 1 → OneSidedSine) (hg : Continuous g)
        (hga : g ⟨a, le_rfl, ha⟩ = q) {r : OneSidedSine}
        (hr : r ∈ ({oneSidedSineTopLimit, oneSidedSineRightEnd} : Set _))
        (hg1 : g ⟨1, ha, le_rfl⟩ = r) (hnb : ∀ t, g t ≠ oneSidedSineBotLimit) :
        ∃ D, IsContinuum D ∧ D ⊆ {oneSidedSineBotLimit}ᶜ ∧ q ∈ D ∧
          ({oneSidedSineTopLimit, oneSidedSineRightEnd} ∩ D).Nonempty :=
      have : ConnectedSpace (Icc a 1) := isConnected_iff_connectedSpace.mp (isConnected_Icc ha)
      ⟨range g, image_univ ▸ isContinuum_univ.image hg.continuousOn,
        fun _ ⟨t, ht⟩ hEq ↦ hnb t (ht.trans (mem_singleton_iff.mp hEq)),
        ⟨⟨a, le_rfl, ha⟩, hga⟩, ⟨r, hr, ⟨1, ha, le_rfl⟩, hg1⟩⟩
    by_cases hq0 : q.1.1 = 0
    · have hb := ((mem_oneSidedSineSet_iff.mp q.2).resolve_left fun h ↦ h.1.1.ne' hq0).2
      have hgt : -1 < q.1.2 := lt_of_le_of_ne hb.1 fun hEq ↦
        hq (Subtype.ext ((Prod.ext hq0 hEq.symm).trans oneSidedSineBotLimit_coe.symm))
      exact harc hb.2 (fun y ↦ ⟨(0, y.1), mem_oneSidedSineSet_iff.mpr
          (Or.inr ⟨rfl, ⟨by linarith [y.2.1], y.2.2⟩⟩)⟩)
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
        (Subtype.ext (Prod.ext hq0.symm rfl)) (Or.inl rfl)
        (Subtype.ext oneSidedSineTopLimit_coe.symm) fun y hbot ↦ by
          linarith [y.2.1, (congrArg (fun w : OneSidedSine ↦ w.1.2) hbot).trans
            (congrArg Prod.snd oneSidedSineBotLimit_coe)]
    · have hg := (mem_oneSidedSineSet_iff.mp q.2).resolve_right fun h ↦ hq0 h.1
      exact harc hg.1.2 (fun t ↦ ⟨(t.1, Real.sin (1 / t.1)),
          mem_oneSidedSineSet_iff.mpr (Or.inl ⟨⟨by linarith [hg.1.1, t.2.1], t.2.2⟩, rfl⟩)⟩)
        ((continuous_subtype_val.prodMk (Real.continuous_sin.comp (continuous_const.div
          continuous_subtype_val fun t ↦ by linarith [hg.1.1, t.2.1]))).subtype_mk _)
        (Subtype.ext (Prod.ext rfl hg.2.symm)) (Or.inr rfl)
        (Subtype.ext (by simp [oneSidedSineRightEnd_coe])) fun t hbot ↦ by
          linarith [hg.1.1, t.2.1, (congrArg (fun w : OneSidedSine ↦ w.1.1) hbot).trans
            (congrArg Prod.fst oneSidedSineBotLimit_coe)]

/-- In `OneSidedSine`, `{oneSidedSineBotLimit}` does not belong to `NWC_1(OneSidedSine)`. -/
theorem oneSidedSineBotLimit_notMem_nwcHyperspace_one :
    ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ nwcHyperspace OneSidedSine 1 := by
  intro hnwc
  have hne (w : OneSidedSine) (hw : (w : ℝ × ℝ) ≠ (0, -1)) :
      w ∈ ({oneSidedSineBotLimit}ᶜ : Set _) := fun hEq ↦
    hw (oneSidedSineBotLimit_coe ▸ congrArg Subtype.val (mem_singleton_iff.mp hEq))
  obtain ⟨K', hK', htop, hright⟩ := isContinuumwiseConnected_iff.mp
    (isDegQ2_one_iff_isContinuumwiseConnected.mp ((mem_nwcHyperspace_iff.mp hnwc).resolve_left
      fun h ↦ hne oneSidedSineRightEnd (by rw [oneSidedSineRightEnd_coe]; norm_num)
        (by rw [← NonemptyCompacts.coe_singleton, h]; exact mem_univ _))).2
    ⟨oneSidedSineTopLimit, hne _ (by rw [oneSidedSineTopLimit_coe]; norm_num)⟩
    ⟨oneSidedSineRightEnd, hne _ (by rw [oneSidedSineRightEnd_coe]; norm_num)⟩
  let K : Set OneSidedSine := Subtype.val '' K'; have hKc := isContinuum_image_val_iff.mpr hK'
  have hproj := hKc.isPreconnected.image (fun q : OneSidedSine ↦ q.1.1)
    (continuous_fst.comp continuous_subtype_val).continuousOn
  have hG_sub : {q : OneSidedSine | 0 < q.1.1} ⊆ K := fun ⟨⟨x, y⟩, hxy⟩ hx ↦ by
    have hx' := (mem_oneSidedSineSet_iff.mp hxy).resolve_right fun h ↦ hx.ne' h.1
    have hle : x ≤ (oneSidedSineRightEnd : ℝ × ℝ).1 := oneSidedSineRightEnd_coe ▸ hx'.1.2
    obtain ⟨⟨⟨x', y'⟩, hxy'⟩, hqK, hxx'⟩ := hproj.ordConnected.out
      ⟨oneSidedSineTopLimit, ⟨_, htop, rfl⟩, rfl⟩ ⟨oneSidedSineRightEnd, ⟨_, hright, rfl⟩, rfl⟩
      ⟨by dsimp; rw [oneSidedSineTopLimit_coe]; exact hx.le, hle⟩
    dsimp at hxx'; have hpos' : 0 < x' := hxx' ▸ hx; subst hxx'
    have hy' := ((mem_oneSidedSineSet_iff.mp hxy').resolve_right fun h ↦ hpos'.ne' h.1).2
    rwa [show (⟨(x', y), hxy⟩ : OneSidedSine) = ⟨(x', y'), hxy'⟩ from
      Subtype.ext (Prod.ext rfl (hx'.2.trans hy'.symm))]
  exact (Subtype.coe_image_subset _ K' <| hKc.isClosed.closure_subset_iff.mpr hG_sub
    ((Subtype.ext oneSidedSineBotLimit_coe : oneSidedSineBotLimit =
      ⟨(0, -1), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩) ▸
      sine_graph_closure_pt (by norm_num))) rfl

/-- In `OneSidedSine`, `{oneSidedSineBotLimit}` does not belong to `CC_2(OneSidedSine)`. -/
theorem oneSidedSineBotLimit_notMem_ccHyperspace_two :
    ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ ccHyperspace OneSidedSine 2 :=
  fun hcc ↦ oneSidedSineBotLimit_notMem_nwcHyperspace_one <|
    ccHyperspace_subset_nwcHyperspace (lemaCCn hcc isConnected_compl_oneSidedSineBotLimit)

/-- In `OneSidedSine`, `NWC_2(OneSidedSine) ≠ CC_2(OneSidedSine)`. -/
theorem nwcHyperspace_two_ne_ccHyperspace_two_oneSidedSine :
    nwcHyperspace OneSidedSine 2 ≠ ccHyperspace OneSidedSine 2 := fun hEq ↦
  oneSidedSineBotLimit_notMem_ccHyperspace_two (hEq ▸ oneSidedSineBotLimit_mem_nwcHyperspace_two)

/-- Summary for `OneSidedSine`: `OneSidedSine` is irreducible and
`{oneSidedSineBotLimit} ∈ NWC_2(OneSidedSine) \ CC_2(OneSidedSine)`. -/
theorem oneSidedSine_example :
    IsIrreducibleContinuum OneSidedSine ∧
      ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∈ nwcHyperspace OneSidedSine 2 ∧
      ({oneSidedSineBotLimit} : NonemptyCompacts OneSidedSine) ∉ ccHyperspace OneSidedSine 2 ∧
      nwcHyperspace OneSidedSine 2 ≠ ccHyperspace OneSidedSine 2 :=
  ⟨isIrreducibleContinuum_oneSidedSine, oneSidedSineBotLimit_mem_nwcHyperspace_two,
    oneSidedSineBotLimit_notMem_ccHyperspace_two,
    nwcHyperspace_two_ne_ccHyperspace_two_oneSidedSine⟩
end OneSidedSineExample

/-! ### Part 6: Dyadic Solenoid with Attached Tail (`dyadicSolenoid ∪ I`) -/
section SolenoidWithTailExample
open Dynamics

/-- Subset of `dyadicSolenoid × unitInterval` attaching `{0} × [0, 1]` to `dyadicSolenoid`. -/
def solenoidWithTailSet : Set (dyadicSolenoid × unitInterval) := {q | q.2 = 0 ∨ q.1 = 0}
lemma solenoidWithTailSet_def : solenoidWithTailSet = {q | q.2 = 0 ∨ q.1 = 0} := by rfl
@[simp, grind =] lemma mem_solenoidWithTailSet_iff {q : dyadicSolenoid × unitInterval} :
    q ∈ solenoidWithTailSet ↔ q.2 = 0 ∨ q.1 = 0 := by rw [solenoidWithTailSet_def]; rfl
/-- The continuum `dyadicSolenoid ∪ I` attaching an arc to `dyadicSolenoid` at `0`. -/
abbrev SolenoidWithTail : Type := ↥solenoidWithTailSet
/-- The attachment point `(0, 0)` of `SolenoidWithTail`. -/
def solenoidWithTailBase : SolenoidWithTail :=
  ⟨(0, 0), mem_solenoidWithTailSet_iff.mpr (Or.inl rfl)⟩
@[simp] lemma solenoidWithTailBase_coe :
    (solenoidWithTailBase : dyadicSolenoid × unitInterval) = (0, 0) := by rfl
/-- Embedding `x : dyadicSolenoid` into `dyadicSolenoid × {0}` in `SolenoidWithTail`. -/
def solenoidWithTailPt (x : dyadicSolenoid) : SolenoidWithTail :=
  ⟨(x, 0), mem_solenoidWithTailSet_iff.mpr (Or.inl rfl)⟩
@[simp] lemma solenoidWithTailPt_coe (x : dyadicSolenoid) :
    (solenoidWithTailPt x : dyadicSolenoid × unitInterval) = (x, 0) := by rfl
/-- The attached arc `{0} × [0, 1]` inside `SolenoidWithTail`. -/
def tailArcSet : Set SolenoidWithTail := {q | q.1.1 = 0}
lemma tailArcSet_def : tailArcSet = {q : SolenoidWithTail | q.1.1 = 0} := by rfl
@[simp, grind =] lemma mem_tailArcSet_iff {q : SolenoidWithTail} :
    q ∈ tailArcSet ↔ q.1.1 = 0 := by rw [tailArcSet_def]; rfl

instance instCompactSpaceSolenoidWithTail : CompactSpace SolenoidWithTail :=
  isCompact_iff_compactSpace.mp <| IsClosed.isCompact <| solenoidWithTailSet_def ▸
    (isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_fst)
instance instConnectedSpaceSolenoidWithTail : ConnectedSpace SolenoidWithTail :=
  have : ConnectedSpace dyadicSolenoid := connectedSpace_dyadicSolenoid
  isConnected_iff_connectedSpace.mp <| (by ext q; simp [or_comm] :
    solenoidWithTailSet = {q : dyadicSolenoid × unitInterval | q.1 = 0 ∨ q.2 = 0}) ▸
    isConnected_axes_union (0 : dyadicSolenoid) (0 : unitInterval)
instance instNontrivialSolenoidWithTail : Nontrivial SolenoidWithTail :=
  ⟨⟨solenoidWithTailBase, ⟨(0, 1), mem_solenoidWithTailSet_iff.mpr (Or.inr rfl)⟩,
    fun h ↦ zero_ne_one (congrArg (fun q : SolenoidWithTail ↦ q.1.2) h)⟩⟩

/-- The attached tail arc `tailArc` as a `NonemptyCompacts SolenoidWithTail`. -/
def tailArc : NonemptyCompacts SolenoidWithTail :=
  ⟨⟨tailArcSet, (isClosed_singleton.preimage
    (continuous_fst.comp continuous_subtype_val)).isCompact⟩, ⟨solenoidWithTailBase, rfl⟩⟩
@[simp] lemma coe_tailArc : (tailArc : Set SolenoidWithTail) = tailArcSet := by rfl

/-- The attached tail `tailArcSet` is homeomorphic to `unitInterval`, hence a topological arc. -/
theorem isTopologicalArc_tailArc : IsTopologicalArc ↥tailArcSet :=
  isTopologicalArc_iff.mpr ⟨{
    toFun := fun q ↦ q.1.1.2
    invFun := fun t ↦ ⟨⟨(0, t), mem_solenoidWithTailSet_iff.mpr (Or.inr rfl)⟩, rfl⟩
    left_inv := fun q ↦ Subtype.ext (Subtype.ext (Prod.ext (mem_tailArcSet_iff.mp q.2).symm rfl))
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    continuous_invFun := ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _ }⟩

private lemma tailArc_coe_ne_univ : (tailArc : Set SolenoidWithTail) ≠ univ := fun h ↦
  one_ne_zero (injective_solenoidRealHom ((mem_tailArcSet_iff.mp
    (coe_tailArc ▸ h ▸ mem_univ (solenoidWithTailPt (solenoidRealHom 1)))).trans
    (map_zero solenoidRealHom).symm))

/-- `SolenoidWithTail` is decomposable into `dyadicSolenoid × {0}` and `{0} × [0, 1]`. -/
theorem isDecomposableSpace_solenoidWithTail : IsDecomposableSpace SolenoidWithTail := by
  have : ConnectedSpace dyadicSolenoid := connectedSpace_dyadicSolenoid
  have hf : Continuous solenoidWithTailPt := (continuous_id.prodMk continuous_const).subtype_mk _
  obtain ⟨e⟩ := isTopologicalArc_iff.mp isTopologicalArc_tailArc
  refine isDecomposableSpace_iff.mpr ⟨range solenoidWithTailPt, tailArcSet,
    ⟨⟨solenoidWithTailBase, 0, rfl⟩, isCompact_range hf, isConnected_range hf⟩,
    ⟨coe_tailArc ▸ tailArc.nonempty, coe_tailArc ▸ tailArc.isCompact,
      isConnected_iff_connectedSpace.mpr (e.symm.connectedSpace_iff.mp inferInstance)⟩,
    fun h ↦ let ⟨_, hx⟩ := h ▸ mem_univ (⟨(0, 1), mem_solenoidWithTailSet_iff.mpr (Or.inr rfl)⟩ :
      SolenoidWithTail); zero_ne_one (congrArg (fun q : SolenoidWithTail ↦ q.1.2) hx),
    coe_tailArc ▸ tailArc_coe_ne_univ, eq_univ_of_forall fun q ↦
      (mem_solenoidWithTailSet_iff.mp q.2).imp
        (fun h2 ↦ ⟨q.1.1, Subtype.ext (Prod.ext rfl h2.symm)⟩) mem_tailArcSet_iff.mpr⟩

/-- For any `x` outside `composant dyadicSolenoid 0`, `SolenoidWithTail` is irreducible about
`tailArc ∪ {solenoidWithTailPt x}`. -/
theorem isIrreducibleAbout_tailArc_union_singleton {x : dyadicSolenoid}
    (hx : x ∉ composant dyadicSolenoid 0) :
    IsIrreducibleAbout SolenoidWithTail
      ((tailArc : Set SolenoidWithTail) ∪ {solenoidWithTailPt x}) := by
  rw [isIrreducibleAbout_iff]; intro K hKc hAK
  have hπK : (Prod.fst ∘ Subtype.val) '' K = univ := by_contra fun hne ↦ hx <|
    mem_composant_iff.mpr ⟨_, hKc.image (continuous_fst.comp continuous_subtype_val).continuousOn,
      hne, ⟨solenoidWithTailBase, hAK (Or.inl (coe_tailArc ▸ rfl)), rfl⟩,
      ⟨solenoidWithTailPt x, hAK (Or.inr rfl), rfl⟩⟩
  refine eq_univ_of_forall fun q ↦ (mem_solenoidWithTailSet_iff.mp q.2).elim (fun hq2 ↦ ?_)
    fun hq1 ↦ hAK (Or.inl (coe_tailArc ▸ mem_tailArcSet_iff.mpr hq1))
  by_cases hq0 : q.1.1 = 0
  · exact hAK (Or.inl (coe_tailArc ▸ mem_tailArcSet_iff.mpr hq0))
  · obtain ⟨q', hq'K, hqq'⟩ := hπK.symm ▸ mem_univ q.1.1; have hq'1 : q'.1.1 = q.1.1 := hqq'
    exact Subtype.ext (Prod.ext hq'1 (((mem_solenoidWithTailSet_iff.mp q'.2).resolve_right
      (hq'1 ▸ hq0)).trans hq2.symm)) ▸ hq'K

private noncomputable def tailArcComplHomeomorph :
    ↥((tailArc : Set SolenoidWithTail)ᶜ) ≃ₜ ↥({(0 : dyadicSolenoid)}ᶜ : Set dyadicSolenoid) where
  toFun q := ⟨q.1.1.1, fun h0 ↦ q.2 (by change q.1 ∈ tailArcSet; rwa [mem_tailArcSet_iff])⟩
  invFun y := ⟨solenoidWithTailPt y.1, fun hT ↦ by
    change solenoidWithTailPt y.1 ∈ tailArcSet at hT; rw [mem_tailArcSet_iff] at hT; exact y.2 hT⟩
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl ((mem_solenoidWithTailSet_iff.mp
    q.1.2).resolve_right fun h0 ↦ q.2 (by
      change q.1 ∈ tailArcSet; rwa [mem_tailArcSet_iff])).symm))
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

/-- `tailArc ∈ NB_1(SolenoidWithTail)`. -/
theorem tailArc_mem_nbHyperspace_one : tailArc ∈ nbHyperspace SolenoidWithTail 1 :=
  mem_nbHyperspace_iff.mpr (Or.inr ((isDegQ3_congr tailArcComplHomeomorph.symm).mp
    (isDegQ3_compl_singleton_dyadicSolenoid_aux 0)))

/-- `tailArc ∉ NWC_1(SolenoidWithTail)`. -/
theorem tailArc_notMem_nwcHyperspace_one :
    tailArc ∉ nwcHyperspace SolenoidWithTail 1 := fun h ↦ by
  have hmem : ({(0 : dyadicSolenoid)} : NonemptyCompacts dyadicSolenoid) ∈
      nwcHyperspace dyadicSolenoid 1 := mem_nwcHyperspace_iff.mpr (Or.inr
    ((isDegQ2_congr tailArcComplHomeomorph).mp
      ((mem_nwcHyperspace_iff.mp h).resolve_left tailArc_coe_ne_univ)))
  rw [nwcHyperspace_one_dyadicSolenoid, mem_singleton_iff] at hmem
  obtain ⟨x, hx⟩ := exists_ne (0 : dyadicSolenoid)
  have hx0 : x ∈ ({(0 : dyadicSolenoid)} : Set dyadicSolenoid) := by
    rw [← NonemptyCompacts.coe_singleton, hmem, NonemptyCompacts.coe_top]; exact mem_univ x
  exact hx (mem_singleton_iff.mp hx0)

/-- `tailArc ∉ CC_1(SolenoidWithTail)`. -/
theorem tailArc_notMem_ccHyperspace_one : tailArc ∉ ccHyperspace SolenoidWithTail 1 :=
  fun hcc ↦ tailArc_notMem_nwcHyperspace_one (ccHyperspace_subset_nwcHyperspace hcc)

/-- Summary for `SolenoidWithTail`. -/
theorem solenoidWithTail_example :
    IsDecomposableSpace SolenoidWithTail ∧
      (∃ x : dyadicSolenoid, x ∉ composant dyadicSolenoid 0) ∧
      (∀ x : dyadicSolenoid, x ∉ composant dyadicSolenoid 0 →
        IsIrreducibleAbout SolenoidWithTail
          ((tailArc : Set SolenoidWithTail) ∪ {solenoidWithTailPt x})) ∧
      tailArc ∈ nbHyperspace SolenoidWithTail 1 ∧
      tailArc ∉ nwcHyperspace SolenoidWithTail 1 ∧
      tailArc ∉ ccHyperspace SolenoidWithTail 1 :=
  ⟨isDecomposableSpace_solenoidWithTail,
    exists_notMem_composant_of_isIndecomposableSpace isIndecomposableSpace_dyadicSolenoid 0,
    fun _ hx ↦ isIrreducibleAbout_tailArc_union_singleton hx, tailArc_mem_nbHyperspace_one,
    tailArc_notMem_nwcHyperspace_one, tailArc_notMem_ccHyperspace_one⟩

end SolenoidWithTailExample
end Papers.arxiv_2403_15595
