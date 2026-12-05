module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_20464.Defs

/-!
# Compactness and Properness via Lifting Properties

This module formalizes Section 4 and Appendix Section 8.3.1 of arXiv:2409.20464 under standard Lean
axioms: lifting characterizations of injectivity, induced topology, dense range, and disjoint
closures; the Smirnov–Vulikh–Taimanov extension theorem (Engelking Theorem 3.2.1) and its lifting
reformulation; Bourbaki's filter adjunction space `X ⊔_ℱ {∞}`; the lifting characterizations of
compact Hausdorff spaces and proper maps; and the characterization of compactness from finite
closed maps of cardinality `< 5` and from a single "complicated enough" finite closed map.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology Set Filter

universe u

/-! ### Private Helpers -/

private lemma continuous_to_indiscrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IndiscreteTopology Y] (f : X → Y) : Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [IndiscreteTopology.isOpen_iff] at hU
  rcases hU with rfl | rfl
  · exact isOpen_empty
  · exact isOpen_univ

private noncomputable def sierpChar {X : TopCat.{u}} (U : Set X) (hU : IsOpen U) :
    X ⟶ sierpTop.{u} := by
  classical
  refine TopCat.ofHom ⟨fun x ↦ ULift.up (if x ∈ U then Sierp.o else Sierp.c),
    continuous_uliftUp.comp ((continuous_to_sierp_iff _).mpr ?_)⟩
  have hpre : (fun x : X ↦ if x ∈ U then Sierp.o else Sierp.c) ⁻¹' {Sierp.o} = U := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [hpre]; exact hU

private noncomputable def lambda3Char {X : TopCat.{u}} (B₁ B₂ : Set X) (hB₁ : IsClosed B₁)
    (hB₂ : IsClosed B₂) (hdisj : Disjoint B₁ B₂) : X ⟶ lambda3Top.{u} := by
  classical
  refine TopCat.ofHom ⟨fun x ↦ ULift.up (if x ∈ B₁ then Lambda3.a
    else if x ∈ B₂ then Lambda3.b else Lambda3.u),
    continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)⟩
  · have hpre : (fun x : X ↦ if x ∈ B₁ then Lambda3.a
        else if x ∈ B₂ then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.a} = B₁ := by
      ext x; by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;> simp [h1, h2]
    rw [hpre]; exact hB₁
  · have hpre : (fun x : X ↦ if x ∈ B₁ then Lambda3.a
        else if x ∈ B₂ then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.b} = B₂ := by
      ext x
      by_cases h1 : x ∈ B₁
      · have h2 : x ∉ B₂ := fun h2 ↦ Set.disjoint_left.mp hdisj h1 h2
        simp [h1, h2]
      · by_cases h2 : x ∈ B₂ <;> simp [h1, h2]
    rw [hpre]; exact hB₂

private def sierpHomOfCl {Y : TopCat.{u}} (y₀ y₁ : Y) (hy : y₁ ∈ closure ({y₀} : Set Y)) :
    sierpTop.{u} ⟶ Y :=
  TopCat.ofHom ⟨(fun z : Sierp ↦ match z with | .o => y₀ | .c => y₁) ∘ ULift.down,
    ((continuous_from_sierp_iff (fun z : Sierp ↦ match z with | .o => y₀ | .c => y₁)).mpr hy).comp
      continuous_uliftDown⟩

/-! ### Section 4.1.1 & Appendix 8.3.1: Dense embeddings via lifting properties -/

/-- Section 4.1.1 eq. `(def:Engel:inj)`: `i ⋧ ({a ↔ b} → {•})` iff `i` is injective. -/
theorem hasLiftingProperty_indisc2ToPt_left_iff_injective {A X : TopCat.{u}} (i : A ⟶ X) :
    HasLiftingProperty i indisc2ToPt.{u} ↔ Function.Injective i := by
  classical
  rw [toPt_eq indisc2ToPt.{u}, hasLiftingProperty_toPt_iff]
  constructor
  · intro h a₁ a₂ hia
    by_contra hne
    let t : A ⟶ indisc2Top.{u} :=
      TopCat.ofHom ⟨fun a ↦ ULift.up (if a = a₁ then Indisc2.a else Indisc2.b),
        continuous_to_indiscrete _⟩
    obtain ⟨l, hl⟩ := h t
    have h1 : l (i a₁) = ULift.up Indisc2.a := by simpa [t] using hl a₁
    have h2 : l (i a₂) = ULift.up Indisc2.b := by simpa [t, Ne.symm hne] using hl a₂
    rw [hia] at h1
    exact Indisc2.noConfusion (congrArg ULift.down (h1.symm.trans h2))
  · intro hi t
    refine ⟨TopCat.ofHom ⟨fun x ↦ if h : ∃ a, i a = x then t h.choose else ULift.up Indisc2.a,
      continuous_to_indiscrete _⟩, fun a ↦ ?_⟩
    change (if h : ∃ a', i a' = i a then t h.choose else ULift.up Indisc2.a) = t a
    split_ifs with hex
    · rw [hi hex.choose_spec]
    · exact False.elim (hex ⟨a, rfl⟩)

/-- Section 4.1.1 eq. `(def:Engel:ind)`: `i ⋧ ({o → c} → {•})` iff the topology on `A` is induced
by `i : A ⟶ X`. -/
theorem hasLiftingProperty_sierpToPt_left_iff_isInducing {A X : TopCat.{u}} (i : A ⟶ X) :
    HasLiftingProperty i sierpToPt.{u} ↔ Topology.IsInducing i := by
  classical
  rw [toPt_eq sierpToPt.{u}, hasLiftingProperty_toPt_iff, Topology.isInducing_iff]
  constructor
  · intro h
    ext U
    constructor
    · intro hU
      obtain ⟨l, hl⟩ := h (sierpChar U hU)
      let V : Set X := (ULift.down ∘ l) ⁻¹' {Sierp.o}
      have hV : IsOpen V :=
        (continuous_to_sierp_iff _).mp (continuous_uliftDown.comp l.hom.continuous)
      refine ⟨V, hV, ?_⟩
      ext a
      have ha := congrArg ULift.down (hl a)
      change (l (i a)).down = Sierp.o ↔ a ∈ U
      rw [ha]
      change (if a ∈ U then Sierp.o else Sierp.c) = Sierp.o ↔ a ∈ U
      by_cases hmem : a ∈ U <;> simp [hmem]
    · rintro ⟨V, hV, rfl⟩
      exact hV.preimage i.hom.continuous
  · intro h t
    have hU : IsOpen ((ULift.down ∘ t) ⁻¹' {Sierp.o}) :=
      (continuous_to_sierp_iff _).mp (continuous_uliftDown.comp t.hom.continuous)
    rw [h, isOpen_induced_iff] at hU
    obtain ⟨V, hV, hpre⟩ := hU
    refine ⟨sierpChar V hV, fun a ↦ ?_⟩
    have ha : i a ∈ V ↔ (t a).down = Sierp.o := by
      have hmem : a ∈ i ⁻¹' V ↔ a ∈ (ULift.down ∘ t) ⁻¹' {Sierp.o} := by rw [hpre]
      simpa using hmem
    apply ULift.ext
    change (if i a ∈ V then Sierp.o else Sierp.c) = (t a).down
    cases hta : (t a).down with
    | o => simp [ha.mpr hta]
    | c =>
      have hiV : i a ∉ V := fun hmem ↦ Sierp.noConfusion ((ha.mp hmem).symm.trans hta)
      simp [hiV]

/-- Section 4.1.1 eq. `(def:Engel:dense)` & Appendix 8.3.1: `i ⋧ ({c} → {o → c})` iff `i` has
dense range. -/
theorem hasLiftingProperty_closedPtToSierp_left_iff_denseRange {A X : TopCat.{u}} (i : A ⟶ X) :
    HasLiftingProperty i closedPtToSierp.{u} ↔ DenseRange i := by
  classical
  rw [hasLiftingProperty_topCat_iff, DenseRange, dense_iff_inter_open]
  constructor
  · intro h U hU hne
    by_contra hdisj
    have hsq : ∀ a, closedPtToSierp.{u} (toPt A a) = sierpChar U hU (i a) := fun a ↦ by
      rw [closedPtToSierp_apply]
      have hna : i a ∉ U := fun hmem ↦ hdisj ⟨i a, hmem, ⟨a, rfl⟩⟩
      apply ULift.ext
      change Sierp.c = if i a ∈ U then Sierp.o else Sierp.c
      simp [hna]
    obtain ⟨l, -, hl⟩ := h (toPt A) (sierpChar U hU) hsq
    obtain ⟨x, hxU⟩ := hne
    have hbx := hl x
    rw [closedPtToSierp_apply] at hbx
    have hdown := congrArg ULift.down hbx
    change Sierp.c = if x ∈ U then Sierp.o else Sierp.c at hdown
    simp [hxU] at hdown
  · intro h t b hsq
    refine ⟨toPt X, fun _ ↦ rfl, fun x ↦ ?_⟩
    rw [closedPtToSierp_apply]
    let U : Set X := (ULift.down ∘ b) ⁻¹' {Sierp.o}
    have hU : IsOpen U :=
      (continuous_to_sierp_iff _).mp (continuous_uliftDown.comp b.hom.continuous)
    have hno : x ∉ U := by
      intro hxU
      obtain ⟨y, hyU, ⟨a, rfl⟩⟩ := h U hU ⟨x, hxU⟩
      have hba := hsq a
      rw [closedPtToSierp_apply] at hba
      have hbo : (b (i a)).down = Sierp.o := hyU
      have hbc : (b (i a)).down = Sierp.c := (congrArg ULift.down hba).symm
      exact Sierp.noConfusion (hbo.symm.trans hbc)
    apply ULift.ext
    change Sierp.c = (b x).down
    cases hbx : (b x).down with
    | o => exact False.elim (hno hbx)
    | c => rfl

/-! ### Section 4.1.2: Disjoint closures via `Λ = {a ← u → b}` -/

/-- Section 4.1.2 eq. `(def:Engel:BB)`: for an embedding `i : A ⟶ X` and continuous `f : A ⟶ Y`,
preimages of disjoint closed sets in `Y` have disjoint closures in `X` iff every continuous map
`Y ⟶ Λ` composed with `f` extends along `i`. -/
theorem disjoint_closures_iff_lift_lambda3 {A X Y : TopCat.{u}} (i : A ⟶ X) (f : A ⟶ Y)
    (hi : Topology.IsEmbedding i) :
    (∀ B₁ B₂ : Set Y, IsClosed B₁ → IsClosed B₂ → Disjoint B₁ B₂ →
      Disjoint (closure (i '' (f ⁻¹' B₁))) (closure (i '' (f ⁻¹' B₂)))) ↔
    (∀ χ : Y ⟶ lambda3Top.{u}, ∃ h : X ⟶ lambda3Top.{u}, ∀ a, h (i a) = χ (f a)) := by
  classical
  constructor
  · intro hdisj χ
    let B₁ : Set Y := (ULift.down ∘ χ) ⁻¹' {Lambda3.a}
    let B₂ : Set Y := (ULift.down ∘ χ) ⁻¹' {Lambda3.b}
    have hχ : IsClosed B₁ ∧ IsClosed B₂ :=
      (continuous_to_lambda3_iff _).mp (continuous_uliftDown.comp χ.hom.continuous)
    have hBdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun y h1 h2 ↦
      Lambda3.noConfusion ((show (χ y).down = Lambda3.a from h1).symm.trans h2)
    let C₁ : Set X := closure (i '' (f ⁻¹' B₁))
    let C₂ : Set X := closure (i '' (f ⁻¹' B₂))
    have hCdisj : Disjoint C₁ C₂ := hdisj B₁ B₂ hχ.1 hχ.2 hBdisj
    refine ⟨lambda3Char C₁ C₂ isClosed_closure isClosed_closure hCdisj, fun a ↦ ?_⟩
    have hpre₁ : i ⁻¹' C₁ = f ⁻¹' B₁ := by
      have := (hi.isInducing.closure_eq_preimage_closure_image (f ⁻¹' B₁)).symm
      rwa [(hχ.1.preimage f.hom.continuous).closure_eq] at this
    have hpre₂ : i ⁻¹' C₂ = f ⁻¹' B₂ := by
      have := (hi.isInducing.closure_eq_preimage_closure_image (f ⁻¹' B₂)).symm
      rwa [(hχ.2.preimage f.hom.continuous).closure_eq] at this
    have hm1 : i a ∈ C₁ ↔ (χ (f a)).down = Lambda3.a := by
      have : a ∈ i ⁻¹' C₁ ↔ a ∈ f ⁻¹' B₁ := by rw [hpre₁]
      simpa [B₁] using this
    have hm2 : i a ∈ C₂ ↔ (χ (f a)).down = Lambda3.b := by
      have : a ∈ i ⁻¹' C₂ ↔ a ∈ f ⁻¹' B₂ := by rw [hpre₂]
      simpa [B₂] using this
    apply ULift.ext
    change (if i a ∈ C₁ then Lambda3.a else if i a ∈ C₂ then Lambda3.b else Lambda3.u) =
      (χ (f a)).down
    cases hfa : (χ (f a)).down with
    | a => simp [hm1.mpr hfa]
    | b =>
      have hc1 : i a ∉ C₁ := fun h ↦ Lambda3.noConfusion ((hm1.mp h).symm.trans hfa)
      simp [hc1, hm2.mpr hfa]
    | u =>
      have hc1 : i a ∉ C₁ := fun h ↦ Lambda3.noConfusion ((hm1.mp h).symm.trans hfa)
      have hc2 : i a ∉ C₂ := fun h ↦ Lambda3.noConfusion ((hm2.mp h).symm.trans hfa)
      simp [hc1, hc2]
  · intro hlift B₁ B₂ hB₁ hB₂ hBdisj
    obtain ⟨h, hh⟩ := hlift (lambda3Char B₁ B₂ hB₁ hB₂ hBdisj)
    let D₁ : Set X := (ULift.down ∘ h) ⁻¹' {Lambda3.a}
    let D₂ : Set X := (ULift.down ∘ h) ⁻¹' {Lambda3.b}
    have hD : IsClosed D₁ ∧ IsClosed D₂ :=
      (continuous_to_lambda3_iff _).mp (continuous_uliftDown.comp h.hom.continuous)
    have hDdisj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun x h1 h2 ↦
      Lambda3.noConfusion ((show (h x).down = Lambda3.a from h1).symm.trans h2)
    have hsub1 : closure (i '' (f ⁻¹' B₁)) ⊆ D₁ := by
      refine closure_minimal ?_ hD.1
      rintro _ ⟨a, ha, rfl⟩
      have hha := congrArg ULift.down (hh a)
      change (h (i a)).down = Lambda3.a
      rw [hha]
      change (if f a ∈ B₁ then Lambda3.a else if f a ∈ B₂ then Lambda3.b else Lambda3.u) =
        Lambda3.a
      simp [show f a ∈ B₁ from ha]
    have hsub2 : closure (i '' (f ⁻¹' B₂)) ⊆ D₂ := by
      refine closure_minimal ?_ hD.2
      rintro _ ⟨a, ha, rfl⟩
      have hha := congrArg ULift.down (hh a)
      change (h (i a)).down = Lambda3.b
      rw [hha]
      have hnot1 : f a ∉ B₁ := fun h1 ↦ Set.disjoint_left.mp hBdisj h1 ha
      change (if f a ∈ B₁ then Lambda3.a else if f a ∈ B₂ then Lambda3.b else Lambda3.u) =
        Lambda3.b
      simp [hnot1, show f a ∈ B₂ from ha]
    exact hDdisj.mono hsub1 hsub2

/-- Section 4.1.2 eq. `(def:Engel:BBall)`: for an embedding `i : A ⟶ X`, `i ⋧ (Λ → {•})` iff
disjoint closed subsets of `A` have disjoint closures in `X`. -/
theorem hasLiftingProperty_lambda3ToPt_left_iff_disjoint_closures {A X : TopCat.{u}} (i : A ⟶ X)
    (hi : Topology.IsEmbedding i) :
    HasLiftingProperty i lambda3ToPt.{u} ↔
      ∀ B₁ B₂ : Set A, IsClosed B₁ → IsClosed B₂ → Disjoint B₁ B₂ →
        Disjoint (closure (i '' B₁)) (closure (i '' B₂)) := by
  rw [toPt_eq lambda3ToPt.{u}, hasLiftingProperty_toPt_iff]
  simpa using (disjoint_closures_iff_lift_lambda3 i (𝟙 A) hi).symm

/-! ### Section 4.1.3: Smirnov–Vulikh–Taimanov Theorem and Proposition `thm:Engel` -/

/-- The 3-morphism generating class `{indisc2ToPt, sierpToPt, closedPtToSierp}` whose left
orthogonal is the class of dense embeddings. -/
def denseEmbeddingGenProp : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ indisc2ToPt.{u}) ⊔
    MorphismProperty.ofHoms (fun _ : Unit ↦ sierpToPt.{u}) ⊔
    MorphismProperty.ofHoms (fun _ : Unit ↦ closedPtToSierp.{u})

/-- Characterization of `denseEmbeddingGenProp.llp`: dense topological embeddings. -/
theorem llp_denseEmbeddingGenProp_iff {A X : TopCat.{u}} (i : A ⟶ X) :
    denseEmbeddingGenProp.{u}.llp i ↔ Topology.IsEmbedding i ∧ DenseRange i := by
  have h1 : denseEmbeddingGenProp.{u}.llp i ↔
      HasLiftingProperty i indisc2ToPt.{u} ∧ HasLiftingProperty i sierpToPt.{u} ∧
      HasLiftingProperty i closedPtToSierp.{u} := by
    constructor
    · intro h
      refine ⟨h _ (Or.inl (Or.inl (MorphismProperty.ofHoms.mk ()))),
        h _ (Or.inl (Or.inr (MorphismProperty.ofHoms.mk ()))),
        h _ (Or.inr (MorphismProperty.ofHoms.mk ()))⟩
    · rintro ⟨ha, hb, hc⟩ _ _ _ ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
      · exact ha
      · exact hb
      · exact hc
  rw [h1, hasLiftingProperty_indisc2ToPt_left_iff_injective,
    hasLiftingProperty_sierpToPt_left_iff_isInducing,
    hasLiftingProperty_closedPtToSierp_left_iff_denseRange,
    Topology.isEmbedding_iff]
  tauto

/-- Smirnov–Vulikh–Taimanov Theorem (Engelking, Theorem 3.2.1): a continuous map `f : A ⟶ Y`
from a dense subspace `i : A ⟶ X` into a compact Hausdorff space `Y` extends continuously to `X`
iff preimages of disjoint closed sets in `Y` have disjoint closures in `X`. -/
theorem smirnov_vulikh_taimanov {A X Y : TopCat.{u}} [CompactSpace Y] [T2Space Y]
    (i : A ⟶ X) (f : A ⟶ Y) (hdense : DenseRange i) :
    (∃ F : X ⟶ Y, ∀ a, F (i a) = f a) ↔
      ∀ B₁ B₂ : Set Y, IsClosed B₁ → IsClosed B₂ → Disjoint B₁ B₂ →
        Disjoint (closure (i '' (f ⁻¹' B₁))) (closure (i '' (f ⁻¹' B₂))) := by
  constructor
  · rintro ⟨F, hF⟩ B₁ B₂ hB₁ hB₂ hdisj
    have hsub1 : closure (i '' (f ⁻¹' B₁)) ⊆ F ⁻¹' B₁ := by
      refine closure_minimal ?_ (hB₁.preimage F.hom.continuous)
      rintro _ ⟨a, ha, rfl⟩
      change F (i a) ∈ B₁
      rw [hF a]; exact ha
    have hsub2 : closure (i '' (f ⁻¹' B₂)) ⊆ F ⁻¹' B₂ := by
      refine closure_minimal ?_ (hB₂.preimage F.hom.continuous)
      rintro _ ⟨a, ha, rfl⟩
      change F (i a) ∈ B₂
      rw [hF a]; exact ha
    exact (hdisj.preimage F).mono hsub1 hsub2
  · intro hdisj
    let 𝒢 : X → Filter Y := fun x ↦ Filter.map f (Filter.comap i (𝓝 x))
    have hneBot : ∀ x : X, (𝒢 x).NeBot := fun x ↦ by
      have hcomap : (Filter.comap i (𝓝 x)).NeBot := by
        rw [Filter.comap_neBot_iff]
        intro U hU
        obtain ⟨y, hyU, ⟨a, rfl⟩⟩ := mem_closure_iff_nhds.mp (hdense x) U hU
        exact ⟨a, hyU⟩
      exact Filter.map_neBot
    have hmem_cl : ∀ (x : X) (y : Y) (B : Set Y), ClusterPt y (𝒢 x) → B ∈ 𝓝 y →
        x ∈ closure (i '' (f ⁻¹' B)) := by
      intro x y B hcl hB
      rw [mem_closure_iff_nhds]
      intro W hW
      have hW' : f '' (i ⁻¹' W) ∈ 𝒢 x := Filter.image_mem_map (Filter.preimage_mem_comap hW)
      have hinf : (𝓝 y ⊓ 𝒢 x).NeBot := hcl.neBot
      obtain ⟨z, hzB, ⟨a, haW, rfl⟩⟩ := hinf.nonempty_of_mem (Filter.inter_mem_inf hB hW')
      exact ⟨i a, haW, ⟨a, hzB, rfl⟩⟩
    have huniq : ∀ (x : X) (y₁ y₂ : Y), ClusterPt y₁ (𝒢 x) → ClusterPt y₂ (𝒢 x) → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      by_contra hne
      obtain ⟨V₁, V₂, hV₁, hV₂, hy₁, hy₂, hVdisj⟩ := t2_separation hne
      obtain ⟨B₁, hB₁_nhds, hB₁_cl, hB₁_sub⟩ :=
        exists_mem_nhds_isClosed_subset (hV₁.mem_nhds hy₁)
      obtain ⟨B₂, hB₂_nhds, hB₂_cl, hB₂_sub⟩ :=
        exists_mem_nhds_isClosed_subset (hV₂.mem_nhds hy₂)
      exact Set.disjoint_left.mp (hdisj B₁ B₂ hB₁_cl hB₂_cl (hVdisj.mono hB₁_sub hB₂_sub))
        (hmem_cl x y₁ B₁ h1 hB₁_nhds) (hmem_cl x y₂ B₂ h2 hB₂_nhds)
    have hex : ∀ x : X, ∃ y : Y, ClusterPt y (𝒢 x) := fun x ↦ by
      have : (𝒢 x).NeBot := hneBot x
      obtain ⟨y, -, hy⟩ := isCompact_univ.exists_clusterPt (f := 𝒢 x)
        (Filter.le_principal_iff.mpr Filter.univ_mem)
      exact ⟨y, hy⟩
    let F : X → Y := fun x ↦ (hex x).choose
    have hFcl : ∀ x : X, ClusterPt (F x) (𝒢 x) := fun x ↦ (hex x).choose_spec
    have hFle : ∀ x : X, 𝒢 x ≤ 𝓝 (F x) := by
      intro x U hU
      obtain ⟨V, hVU, hVopen, hFxV⟩ := mem_nhds_iff.mp hU
      refine Filter.mem_of_superset ?_ hVU
      by_contra hnot
      have hne : (𝒢 x ⊓ Filter.principal Vᶜ).NeBot := by
        rw [Filter.inf_principal_neBot_iff]
        intro s hs
        by_contra hempty
        have hsub : s ⊆ V := fun y hy ↦ by
          by_contra hyV; exact hempty ⟨y, hy, hyV⟩
        exact hnot (Filter.mem_of_superset hs hsub)
      obtain ⟨y', hy'V, hy'cl⟩ := hVopen.isClosed_compl.isCompact.exists_clusterPt
        (f := 𝒢 x ⊓ Filter.principal Vᶜ) inf_le_right
      exact hy'V ((huniq x y' (F x) (hy'cl.mono inf_le_left) (hFcl x)) ▸ hFxV)
    have hFext : ∀ a : A, F (i a) = f a := by
      intro a
      have hpure : pure (f a) ≤ 𝓝 (f a) ⊓ 𝒢 (i a) := by
        refine le_inf (pure_le_nhds (f a)) ?_
        intro s hs
        obtain ⟨W, hW, hsub⟩ := Filter.mem_comap.mp hs
        exact hsub (show i a ∈ W from mem_of_mem_nhds hW)
      exact huniq (i a) (F (i a)) (f a) (hFcl (i a)) (Filter.neBot_of_le hpure)
    have hFcont : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro x U hU
      obtain ⟨K, hK_nhds, hK_cl, hK_sub⟩ := exists_mem_nhds_isClosed_subset hU
      obtain ⟨V, hVK, hVopen, hFxV⟩ := mem_nhds_iff.mp hK_nhds
      obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp (hFle x (hVopen.mem_nhds hFxV))
      obtain ⟨W₀, hW₀W, hW₀open, hxW₀⟩ := mem_nhds_iff.mp hW_nhds
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hW₀open.mem_nhds hxW₀) fun x' hx' ↦ ?_
      have hV_mem' : V ∈ 𝒢 x' :=
        Filter.mem_comap.mpr ⟨W₀, hW₀open.mem_nhds hx', (Set.preimage_mono hW₀W).trans hW_sub⟩
      have hFx'_cl : F x' ∈ closure V := by
        rw [mem_closure_iff_nhds]
        intro O hO
        exact (hFcl x').neBot.nonempty_of_mem (Filter.inter_mem_inf hO hV_mem')
      exact hK_sub (closure_minimal hVK hK_cl hFx'_cl)
    exact ⟨TopCat.ofHom ⟨F, hFcont⟩, hFext⟩

/-- Proposition `thm:Engel` (Section 4.1.3): lifting-property formulation of Engelking Theorem
3.2.1 for compact Hausdorff `Y` and a dense embedding `i ∈ denseEmbeddingGenProp.llp`. -/
theorem thm_engel {A X Y : TopCat.{u}} [CompactSpace Y] [T2Space Y] (i : A ⟶ X) (f : A ⟶ Y)
    (hi : denseEmbeddingGenProp.{u}.llp i) :
    (∀ χ : Y ⟶ lambda3Top.{u}, ∃ h : X ⟶ lambda3Top.{u}, ∀ a, h (i a) = χ (f a)) ↔
      (∃ F : X ⟶ Y, ∀ a, F (i a) = f a) := by
  obtain ⟨hemb, hdense⟩ := (llp_denseEmbeddingGenProp_iff i).mp hi
  rw [← disjoint_closures_iff_lift_lambda3 i f hemb, ← smirnov_vulikh_taimanov i f hdense]

/-- Second claim of Proposition `thm:Engel`: a dense embedding `i` lifting against `Λ → {•}` lifts
against `Y → {•}` for every compact Hausdorff space `Y`. -/
theorem thm_engel_toPt {A X Y : TopCat.{u}} [CompactSpace Y] [T2Space Y] (i : A ⟶ X)
    (hi : denseEmbeddingGenProp.{u}.llp i) (hl : HasLiftingProperty i lambda3ToPt.{u}) :
    HasLiftingProperty i (toPt Y) := by
  rw [hasLiftingProperty_toPt_iff]
  rw [toPt_eq lambda3ToPt.{u}, hasLiftingProperty_toPt_iff] at hl
  intro f
  refine (thm_engel i f hi).mp fun χ ↦ ?_
  exact hl (f ≫ χ)

/-! ### Section 4.1.4: Generating classes for Corollary `coro:KtoOlr` -/

/-- The 4-morphism generating class of Corollary `coro:KtoOlr` eq. `(KtoOlr)`. -/
def compactGenProp : MorphismProperty TopCat.{u} :=
  denseEmbeddingGenProp.{u} ⊔ MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToPt.{u})

/-- Characterization of `compactGenProp.llp`. -/
theorem llp_compactGenProp_iff {A X : TopCat.{u}} (i : A ⟶ X) :
    compactGenProp.{u}.llp i ↔
      denseEmbeddingGenProp.{u}.llp i ∧ HasLiftingProperty i lambda3ToPt.{u} := by
  constructor
  · intro h
    exact ⟨fun _ _ g hg ↦ h g (Or.inl hg), h _ (Or.inr (MorphismProperty.ofHoms.mk ()))⟩
  · rintro ⟨hd, hl⟩ _ _ g (hg | ⟨⟨⟩⟩)
    · exact hd g hg
    · exact hl

/-- The single-morphism generating class `{compact4ToSierp}` of Corollary `coro:KtoOlr`
eq. `(KtoOlrSimplified)`. -/
def compactGenSingleProp : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ compact4ToSierp.{u})

/-- Characterization of `compactGenSingleProp.llp`. -/
theorem llp_compactGenSingleProp_iff {A X : TopCat.{u}} (i : A ⟶ X) :
    compactGenSingleProp.{u}.llp i ↔ HasLiftingProperty i compact4ToSierp.{u} := by
  constructor
  · intro h; exact h _ (MorphismProperty.ofHoms.mk ())
  · intro h _ _ _ ⟨⟨⟩⟩; exact h

private def compact4ToLambda3 : compact4Top.{u} ⟶ lambda3Top.{u} :=
  TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with
      | .a => .a | .u => .u | .b => .b | .x => .b), by
    refine continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)
    · have hpre : (fun z : ULift.{u} Compact4 ↦ match z.down with
          | .a => Lambda3.a | .u => .u | .b => .b | .x => .b) ⁻¹' {Lambda3.a} =
          ULift.down ⁻¹' {Compact4.a} := by ext ⟨z⟩; cases z <;> simp
      rw [hpre]
      exact (isOpen_compl_iff.mp ((isOpen_compact4_iff _).mpr (by simp))).preimage
        continuous_uliftDown
    · have hpre : (fun z : ULift.{u} Compact4 ↦ match z.down with
          | .a => Lambda3.a | .u => .u | .b => .b | .x => .b) ⁻¹' {Lambda3.b} =
          ULift.down ⁻¹' {Compact4.b, Compact4.x} := by ext ⟨z⟩; cases z <;> simp
      rw [hpre]
      exact (isOpen_compl_iff.mp ((isOpen_compact4_iff _).mpr (by simp))).preimage
        continuous_uliftDown⟩

private lemma hasLiftingProperty_indisc2ToPt_of_compact4ToSierp {A X : TopCat.{u}} (i : A ⟶ X)
    (h : HasLiftingProperty i compact4ToSierp.{u}) : HasLiftingProperty i indisc2ToPt.{u} := by
  let iX : indisc2Top.{u} ⟶ compact4Top.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .a => .b | .b => .x), by
      refine continuous_uliftUp.comp ((continuous_to_compact4_iff _).mpr ⟨?_, ?_⟩)
      · have hpre : (fun z : ULift.{u} Indisc2 ↦ match z.down with
            | .a => Compact4.b | .b => Compact4.x) ⁻¹' {Compact4.a} = ∅ := by
          ext ⟨z⟩; cases z <;> simp
        rw [hpre]; exact isClosed_empty
      · have hpre : (fun z : ULift.{u} Indisc2 ↦ match z.down with
            | .a => Compact4.b | .b => Compact4.x) ⁻¹' {Compact4.b, Compact4.x} = Set.univ := by
          ext ⟨z⟩; cases z <;> simp
        rw [hpre]; exact isClosed_univ⟩
  let rX : compact4Top.{u} ⟶ indisc2Top.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .x => .b | _ => .a),
      continuous_to_indiscrete _⟩
  exact hasLiftingProperty_of_retract_right iX rX closedPtToSierp.{u} (toPt sierpTop.{u})
    (fun ⟨z⟩ ↦ by cases z <;> rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [compact4ToSierp_apply, closedPtToSierp_apply]) (fun _ ↦ rfl) h

private lemma hasLiftingProperty_sierpToPt_of_compact4ToSierp {A X : TopCat.{u}} (i : A ⟶ X)
    (h : HasLiftingProperty i compact4ToSierp.{u}) : HasLiftingProperty i sierpToPt.{u} := by
  let iX : sierpTop.{u} ⟶ compact4Top.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .o => .u | .c => .a), by
      refine continuous_uliftUp.comp ((continuous_to_compact4_iff _).mpr ⟨?_, ?_⟩)
      · have hpre : (fun z : ULift.{u} Sierp ↦ match z.down with
            | .o => Compact4.u | .c => Compact4.a) ⁻¹' {Compact4.a} =
            ULift.down ⁻¹' {Sierp.c} := by ext ⟨z⟩; cases z <;> simp
        rw [hpre]
        exact ((isClosed_sierp_iff _).mpr (by simp)).preimage continuous_uliftDown
      · have hpre : (fun z : ULift.{u} Sierp ↦ match z.down with
            | .o => Compact4.u | .c => Compact4.a) ⁻¹' {Compact4.b, Compact4.x} = ∅ := by
          ext ⟨z⟩; cases z <;> simp
        rw [hpre]; exact isClosed_empty⟩
  let rX : compact4Top.{u} ⟶ sierpTop.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .u => .o | _ => .c), by
      refine continuous_uliftUp.comp ((continuous_to_sierp_iff _).mpr ?_)
      have hpre : (fun z : ULift.{u} Compact4 ↦ match z.down with
          | .u => Sierp.o | _ => Sierp.c) ⁻¹' {Sierp.o} = ULift.down ⁻¹' {Compact4.u} := by
        ext ⟨z⟩; cases z <;> simp
      rw [hpre]
      exact ((isOpen_compact4_iff _).mpr (by simp)).preimage continuous_uliftDown⟩
  exact hasLiftingProperty_of_retract_right iX rX closedPtToSierp.{u} (toPt sierpTop.{u})
    (fun ⟨z⟩ ↦ by cases z <;> rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [compact4ToSierp_apply, closedPtToSierp_apply]) (fun _ ↦ rfl) h

private lemma hasLiftingProperty_closedPtToSierp_of_compact4ToSierp {A X : TopCat.{u}} (i : A ⟶ X)
    (h : HasLiftingProperty i compact4ToSierp.{u}) : HasLiftingProperty i closedPtToSierp.{u} := by
  let iX : ptTop.{u} ⟶ compact4Top.{u} :=
    TopCat.ofHom ⟨fun _ ↦ ULift.up Compact4.a, continuous_const⟩
  exact hasLiftingProperty_of_retract_right iX (toPt compact4Top.{u}) (𝟙 sierpTop.{u})
    (𝟙 sierpTop.{u}) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by
      rw [compact4ToSierp_apply]
      change _ = closedPtToSierp.{u} _
      rw [closedPtToSierp_apply])
    (fun _ ↦ by
      rw [closedPtToSierp_apply]
      change _ = compact4ToSierp.{u} _
      rw [compact4ToSierp_apply]) h

private lemma hasLiftingProperty_lambda3ToPt_of_compact4ToSierp {A X : TopCat.{u}} (i : A ⟶ X)
    (h : HasLiftingProperty i compact4ToSierp.{u}) : HasLiftingProperty i lambda3ToPt.{u} := by
  let iX : lambda3Top.{u} ⟶ compact4Top.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .a => .a | .u => .u | .b => .b), by
      refine continuous_uliftUp.comp ((continuous_to_compact4_iff _).mpr ⟨?_, ?_⟩)
      · have hpre : (fun z : ULift.{u} Lambda3 ↦ match z.down with
            | .a => Compact4.a | .u => .u | .b => .b) ⁻¹' {Compact4.a} =
            ULift.down ⁻¹' {Lambda3.a} := by ext ⟨z⟩; cases z <;> simp
        rw [hpre]
        exact (isOpen_compl_iff.mp ((isOpen_lambda3_iff _).mpr (by simp))).preimage
          continuous_uliftDown
      · have hpre : (fun z : ULift.{u} Lambda3 ↦ match z.down with
            | .a => Compact4.a | .u => .u | .b => .b) ⁻¹' {Compact4.b, Compact4.x} =
            ULift.down ⁻¹' {Lambda3.b} := by ext ⟨z⟩; cases z <;> simp
        rw [hpre]
        exact (isOpen_compl_iff.mp ((isOpen_lambda3_iff _).mpr (by simp))).preimage
          continuous_uliftDown⟩
  exact hasLiftingProperty_of_retract_right iX compact4ToLambda3 closedPtToSierp.{u}
    (toPt sierpTop.{u}) (fun ⟨z⟩ ↦ by cases z <;> rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [compact4ToSierp_apply, closedPtToSierp_apply]) (fun _ ↦ rfl) h

/-- Equivalence of the 4-morphism and single-morphism left lifting classes in Corollary
`coro:KtoOlr`. -/
theorem llp_compactGenProp_eq_llp_compactGenSingleProp :
    compactGenProp.{u}.llp = compactGenSingleProp.{u}.llp := by
  classical
  ext A X i
  rw [llp_compactGenProp_iff, llp_compactGenSingleProp_iff]
  constructor
  · rintro ⟨hd, hl⟩
    obtain ⟨hemb, hdense⟩ := (llp_denseEmbeddingGenProp_iff i).mp hd
    have hc : HasLiftingProperty i closedPtToSierp.{u} :=
      (hasLiftingProperty_closedPtToSierp_left_iff_denseRange i).mpr hdense
    rw [hasLiftingProperty_topCat_iff] at hc ⊢
    rw [toPt_eq lambda3ToPt.{u}, hasLiftingProperty_toPt_iff] at hl
    intro t b hsq
    obtain ⟨l_pt, -, hb_const⟩ := hc (toPt A) b fun a ↦ by
      rw [closedPtToSierp_apply, ← hsq a, compact4ToSierp_apply]
    obtain ⟨h₀, hh₀⟩ := hl (t ≫ compact4ToLambda3.{u})
    let liftFun : X → Compact4 := fun x ↦
      match (h₀ x).down with
      | .a => .a
      | .u => .u
      | .b => if hx : ∃ a, i a = x then (t hx.choose).down else .b
    have hcont : Continuous (fun x ↦ ULift.up (liftFun x)) := by
      refine continuous_uliftUp.comp ((continuous_to_compact4_iff _).mpr ⟨?_, ?_⟩)
      · have hL := (continuous_to_lambda3_iff _).mp (continuous_uliftDown.comp h₀.hom.continuous)
        have hpre : liftFun ⁻¹' {Compact4.a} = (ULift.down ∘ h₀) ⁻¹' {Lambda3.a} := by
          ext x
          change liftFun x = Compact4.a ↔ (h₀ x).down = Lambda3.a
          dsimp [liftFun]
          cases hx0 : (h₀ x).down with
          | a => simp
          | u => simp
          | b =>
            split_ifs with hex
            · have hta := congrArg ULift.down (hh₀ hex.choose)
              rw [hex.choose_spec, hx0] at hta
              change Lambda3.b = match (t hex.choose).down with
                | .a => .a | .u => .u | .b => .b | .x => .b at hta
              cases ht : (t hex.choose).down <;> simp [ht] at hta ⊢
            · simp
        rw [hpre]; exact hL.1
      · have hL := (continuous_to_lambda3_iff _).mp (continuous_uliftDown.comp h₀.hom.continuous)
        have hpre : liftFun ⁻¹' {Compact4.b, Compact4.x} =
            (ULift.down ∘ h₀) ⁻¹' {Lambda3.b} := by
          ext x
          change (liftFun x = Compact4.b ∨ liftFun x = Compact4.x) ↔ (h₀ x).down = Lambda3.b
          dsimp [liftFun]
          cases hx0 : (h₀ x).down with
          | a => simp
          | u => simp
          | b =>
            split_ifs with hex
            · have hta := congrArg ULift.down (hh₀ hex.choose)
              rw [hex.choose_spec, hx0] at hta
              change Lambda3.b = match (t hex.choose).down with
                | .a => .a | .u => .u | .b => .b | .x => .b at hta
              cases ht : (t hex.choose).down <;> simp [ht] at hta ⊢
            · simp
        rw [hpre]; exact hL.2
    refine ⟨TopCat.ofHom ⟨fun x ↦ ULift.up (liftFun x), hcont⟩, fun a ↦ ?_, fun x ↦ ?_⟩
    · apply ULift.ext
      change liftFun (i a) = (t a).down
      have hha : (h₀ (i a)).down = match (t a).down with
          | .a => .a | .u => .u | .b => .b | .x => .b := congrArg ULift.down (hh₀ a)
      dsimp [liftFun]
      rw [hha]
      cases hta : (t a).down with
      | a => rfl
      | u => rfl
      | b =>
        change (if hx : ∃ a', i a' = i a then (t hx.choose).down else Compact4.b) = Compact4.b
        split_ifs with hex
        · rw [hemb.injective hex.choose_spec, hta]
        · exact False.elim (hex ⟨a, rfl⟩)
      | x =>
        change (if hx : ∃ a', i a' = i a then (t hx.choose).down else Compact4.b) = Compact4.x
        split_ifs with hex
        · rw [hemb.injective hex.choose_spec, hta]
        · exact False.elim (hex ⟨a, rfl⟩)
    · rw [compact4ToSierp_apply, ← hb_const x, closedPtToSierp_apply]
  · intro h
    refine ⟨?_, hasLiftingProperty_lambda3ToPt_of_compact4ToSierp i h⟩
    rw [llp_denseEmbeddingGenProp_iff, Topology.isEmbedding_iff]
    exact ⟨⟨(hasLiftingProperty_sierpToPt_left_iff_isInducing i).mp
        (hasLiftingProperty_sierpToPt_of_compact4ToSierp i h),
      (hasLiftingProperty_indisc2ToPt_left_iff_injective i).mp
        (hasLiftingProperty_indisc2ToPt_of_compact4ToSierp i h)⟩,
      (hasLiftingProperty_closedPtToSierp_left_iff_denseRange i).mp
        (hasLiftingProperty_closedPtToSierp_of_compact4ToSierp i h)⟩

/-! ### Bourbaki's filter adjunction space `X ⊔_ℱ {∞}` (Section 4.1.4 & 4.2) -/

/-- The filter adjunction space `X ⊔_ℱ {∞}` (Bourbaki I§6.5), obtained by adjoining a point
`infty` (`∞`) to `X`. -/
inductive FilterSpace (X : Type u) [TopologicalSpace X] (_ℱ : Filter X) : Type u
  | some (x : X) : FilterSpace X _ℱ
  | infty : FilterSpace X _ℱ

/-- Eliminator on `FilterSpace X ℱ`, sending `infty ↦ y` and `some x ↦ f x`. -/
def FilterSpace.elim {X : Type u} [TopologicalSpace X] {ℱ : Filter X} {Y : Type*}
    (y : Y) (f : X → Y) : FilterSpace X ℱ → Y
  | .some x => f x
  | .infty => y

@[simp]
lemma FilterSpace.elim_some {X : Type u} [TopologicalSpace X] {ℱ : Filter X} {Y : Type*}
    (y : Y) (f : X → Y) (x : X) : FilterSpace.elim (ℱ := ℱ) y f (.some x) = f x := by rfl

@[simp]
lemma FilterSpace.elim_infty {X : Type u} [TopologicalSpace X] {ℱ : Filter X} {Y : Type*}
    (y : Y) (f : X → Y) : FilterSpace.elim (ℱ := ℱ) y f .infty = y := by rfl

lemma FilterSpace.some_injective {X : Type u} [TopologicalSpace X] (ℱ : Filter X) :
    Function.Injective (FilterSpace.some : X → FilterSpace X ℱ) := fun _ _ h ↦ by
  cases h; rfl

instance instTopologicalSpaceFilterSpace (X : Type u) [TopologicalSpace X] (ℱ : Filter X) :
    TopologicalSpace (FilterSpace X ℱ) where
  IsOpen U := IsOpen (FilterSpace.some ⁻¹' U) ∧
    (FilterSpace.infty ∈ U → FilterSpace.some ⁻¹' U ∈ ℱ)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ Filter.univ_mem⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, fun h ↦ Filter.inter_mem (hs.2 h.1) (ht.2 h.2)⟩
  isOpen_sUnion S hS := ⟨by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht ↦ (hS t ht).1, by
    rintro ⟨t, ht, hnt⟩
    exact Filter.mem_of_superset ((hS t ht).2 hnt)
      (Set.preimage_mono (Set.subset_sUnion_of_mem ht))⟩

/-- Open sets in `FilterSpace X ℱ`. -/
@[simp]
lemma isOpen_filterSpace_iff {X : Type u} [TopologicalSpace X] {ℱ : Filter X}
    (U : Set (FilterSpace X ℱ)) :
    IsOpen U ↔ IsOpen (FilterSpace.some ⁻¹' U) ∧
      (FilterSpace.infty ∈ U → FilterSpace.some ⁻¹' U ∈ ℱ) := by
  rfl

/-- Continuity of the canonical inclusion `FilterSpace.some : X → FilterSpace X ℱ`. -/
lemma continuous_filterSpace_some {X : Type u} [TopologicalSpace X] (ℱ : Filter X) :
    Continuous (FilterSpace.some : X → FilterSpace X ℱ) := by
  rw [continuous_def]
  intro U hU
  exact ((isOpen_filterSpace_iff U).mp hU).1

/-- The canonical inclusion `FilterSpace.some : X → FilterSpace X ℱ` is a topological
embedding. -/
theorem isEmbedding_filterSpace_some {X : Type u} [TopologicalSpace X] (ℱ : Filter X) :
    Topology.IsEmbedding (FilterSpace.some : X → FilterSpace X ℱ) := by
  rw [Topology.isEmbedding_iff, Topology.isInducing_iff]
  refine ⟨?_, FilterSpace.some_injective ℱ⟩
  ext V
  constructor
  · intro hV
    refine ⟨FilterSpace.some '' V, ?_, Set.preimage_image_eq V (FilterSpace.some_injective ℱ)⟩
    rw [isOpen_filterSpace_iff, Set.preimage_image_eq V (FilterSpace.some_injective ℱ)]
    exact ⟨hV, fun ⟨_, _, h⟩ ↦ by cases h⟩
  · rintro ⟨U, hU, rfl⟩
    exact ((isOpen_filterSpace_iff U).mp hU).1

/-- When `ℱ` is a proper filter (`ℱ.NeBot`), `FilterSpace.some : X → FilterSpace X ℱ` has dense
range. -/
theorem denseRange_filterSpace_some {X : Type u} [TopologicalSpace X] (ℱ : Filter X) [ℱ.NeBot] :
    DenseRange (FilterSpace.some : X → FilterSpace X ℱ) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨z, hzU⟩
  cases z with
  | some x => exact ⟨.some x, hzU, ⟨x, rfl⟩⟩
  | infty =>
    have hmem : FilterSpace.some ⁻¹' U ∈ ℱ := ((isOpen_filterSpace_iff U).mp hU).2 hzU
    obtain ⟨x, hx⟩ := Filter.NeBot.nonempty_of_mem ‹ℱ.NeBot› hmem
    exact ⟨.some x, hx, ⟨x, rfl⟩⟩

/-- Continuity of `FilterSpace.elim y f : FilterSpace X ℱ → Y` is equivalent to continuity of `f`
together with `Filter.Tendsto f ℱ (𝓝 y)`. -/
@[simp]
theorem continuous_filterSpace_elim_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {ℱ : Filter X} (y : Y) (f : X → Y) :
    Continuous (FilterSpace.elim (ℱ := ℱ) y f : FilterSpace X ℱ → Y) ↔
      Continuous f ∧ Filter.Tendsto f ℱ (𝓝 y) := by
  constructor
  · intro hg
    refine ⟨hg.comp (continuous_filterSpace_some ℱ), ?_⟩
    rw [tendsto_nhds]
    intro W hW hyW
    exact ((isOpen_filterSpace_iff _).mp (hW.preimage hg)).2 hyW
  · rintro ⟨hf, ht⟩
    rw [continuous_def]
    intro W hW
    rw [isOpen_filterSpace_iff]
    exact ⟨hW.preimage hf, fun hyW ↦ ht (hW.mem_nhds hyW)⟩

/-- The canonical `TopCat` morphism `X ⟶ FilterSpace X ℱ`. -/
def filterSpaceInclHom (X : Type u) [TopologicalSpace X] (ℱ : Filter X) :
    TopCat.of X ⟶ TopCat.of (FilterSpace X ℱ) :=
  TopCat.ofHom ⟨FilterSpace.some, continuous_filterSpace_some ℱ⟩

@[simp]
lemma filterSpaceInclHom_apply (X : Type u) [TopologicalSpace X] (ℱ : Filter X) (x : X) :
    filterSpaceInclHom X ℱ x = FilterSpace.some x := by rfl

/-- For any ultrafilter `𝒰` on `X`, the inclusion `X ⟶ X ⊔_𝒰 {∞}` lies in
`compactGenProp.llp`. -/
theorem mem_llp_compactGenProp_ultrafilter (X : Type u) [TopologicalSpace X] (𝒰 : Ultrafilter X) :
    compactGenProp.{u}.llp (filterSpaceInclHom X (𝒰 : Filter X)) := by
  have hemb : Topology.IsEmbedding (filterSpaceInclHom X (𝒰 : Filter X)) :=
    isEmbedding_filterSpace_some (𝒰 : Filter X)
  have hdense : DenseRange (filterSpaceInclHom X (𝒰 : Filter X)) :=
    denseRange_filterSpace_some (𝒰 : Filter X)
  rw [llp_compactGenProp_iff, llp_denseEmbeddingGenProp_iff,
    hasLiftingProperty_lambda3ToPt_left_iff_disjoint_closures _ hemb]
  refine ⟨⟨hemb, hdense⟩, fun B₁ B₂ hB₁ hB₂ hdisj ↦ ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  cases z with
  | some x =>
    have hmem : ∀ B : Set X, IsClosed B →
        FilterSpace.some x ∈ closure (filterSpaceInclHom X (𝒰 : Filter X) '' B) → x ∈ B := by
      intro B hB hcl
      have h := hemb.isInducing.closure_eq_preimage_closure_image B
      rw [hB.closure_eq] at h
      have hx : x ∈ (filterSpaceInclHom X (𝒰 : Filter X)) ⁻¹'
          closure (filterSpaceInclHom X (𝒰 : Filter X) '' B) := hcl
      rwa [← h] at hx
    exact Set.disjoint_left.mp hdisj (hmem B₁ hB₁ hz1) (hmem B₂ hB₂ hz2)
  | infty =>
    have hnone_mem : ∀ B : Set X, IsClosed B →
        (FilterSpace.infty : FilterSpace X (𝒰 : Filter X)) ∈
          closure (filterSpaceInclHom X (𝒰 : Filter X) '' B) → B ∈ 𝒰 := by
      intro B hB hcl
      rcases Ultrafilter.mem_or_compl_mem 𝒰 B with hmem | hcompl
      · exact hmem
      · exfalso
        let U : Set (FilterSpace X (𝒰 : Filter X)) := (FilterSpace.some '' B)ᶜ
        have hpreU : FilterSpace.some ⁻¹' U = Bᶜ := by
          ext x
          change (FilterSpace.some x ∉ FilterSpace.some '' B) ↔ x ∉ B
          simp [(FilterSpace.some_injective (𝒰 : Filter X)).mem_set_image]
        have hUopen : IsOpen U := by
          rw [isOpen_filterSpace_iff, hpreU]
          exact ⟨hB.isOpen_compl, fun _ ↦ hcompl⟩
        have hnoneU : (FilterSpace.infty : FilterSpace X (𝒰 : Filter X)) ∈ U := by
          rintro ⟨x, -, h⟩; cases h
        obtain ⟨w, hwU, hwB⟩ := mem_closure_iff_nhds.mp hcl U (hUopen.mem_nhds hnoneU)
        exact hwU hwB
    have hempty : (∅ : Set X) ∈ (𝒰 : Filter X) := by
      rw [← hdisj.inter_eq]
      exact Filter.inter_mem (hnone_mem B₁ hB₁ hz1) (hnone_mem B₂ hB₂ hz2)
    exact Filter.empty_notMem (𝒰 : Filter X) hempty

/-! ### Corollary `coro:KtoOlr` -/

/-- Corollary `coro:KtoOlr` eq. `(KtoOlr)`: a Hausdorff space `Y` is compact iff
`(Y → {•}) ∈ compactGenProp.llp.rlp`. -/
theorem compactSpace_iff_mem_rlp_llp_compactGenProp (Y : Type u) [TopologicalSpace Y] [T2Space Y] :
    CompactSpace Y ↔ compactGenProp.{u}.llp.rlp (toPt (TopCat.of Y)) := by
  constructor
  · intro _ A X i hi
    obtain ⟨hd, hl⟩ := (llp_compactGenProp_iff i).mp hi
    exact thm_engel_toPt i hd hl
  · intro h
    rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
    intro 𝒰 _
    have hlift : HasLiftingProperty (filterSpaceInclHom Y (𝒰 : Filter Y)) (toPt (TopCat.of Y)) :=
      h _ (mem_llp_compactGenProp_ultrafilter Y 𝒰)
    rw [hasLiftingProperty_toPt_iff] at hlift
    obtain ⟨g, hg⟩ := hlift (𝟙 (TopCat.of Y))
    have hgeq : (g : FilterSpace Y (𝒰 : Filter Y) → Y) = FilterSpace.elim (g .infty) id := by
      funext z
      cases z with
      | infty => rfl
      | some y => exact hg y
    have hcont : Continuous (FilterSpace.elim (ℱ := (𝒰 : Filter Y)) (g .infty) id) :=
      hgeq ▸ g.hom.continuous
    exact ⟨g .infty, Set.mem_univ _,
      ((continuous_filterSpace_elim_iff (g .infty) id).mp hcont).2⟩

/-- Corollary `coro:KtoOlr` eq. `(KtoOlrSimplified)`: a Hausdorff space `Y` is compact iff
`(Y → {•}) ∈ compactGenSingleProp.llp.rlp`. -/
theorem compactSpace_iff_mem_rlp_llp_compactGenSingleProp (Y : Type u) [TopologicalSpace Y]
    [T2Space Y] :
    CompactSpace Y ↔ compactGenSingleProp.{u}.llp.rlp (toPt (TopCat.of Y)) := by
  rw [← llp_compactGenProp_eq_llp_compactGenSingleProp]
  exact compactSpace_iff_mem_rlp_llp_compactGenProp Y

/-! ### Section 4.2: Proposition `propo_Theorem1d` (Bourbaki I§10.2, Theorem 1d) -/

/-- Inductive predicate defining the class of ultrafilter adjunction inclusions `Z ⟶ Z ⊔_𝒰 {∞}`
for discrete topological spaces `Z` and ultrafilters `𝒰` on `Z`. -/
inductive UltrafilterInclusion : ∀ ⦃A B : TopCat.{u}⦄, (A ⟶ B) → Prop
  | mk (Z : Type u) [TopologicalSpace Z] [DiscreteTopology Z] (𝒰 : Ultrafilter Z) :
      UltrafilterInclusion (filterSpaceInclHom Z (𝒰 : Filter Z))

/-- The class of ultrafilter adjunction inclusions `Z ⟶ Z ⊔_𝒰 {∞}` for discrete `Z` and
ultrafilters `𝒰` on `Z` (Proposition `propo_Theorem1d`). -/
def ultrafilterInclusions : MorphismProperty TopCat.{u} := UltrafilterInclusion

/-- Proposition `propo_Theorem1d` (second claim, Bourbaki I§10.2 Theorem 1d):
`ultrafilterInclusions.rlp` is precisely the class of proper maps. -/
theorem mem_rlp_ultrafilterInclusions_iff_isProperMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ultrafilterInclusions.{u}.rlp f ↔ IsProperMap f := by
  rw [isProperMap_iff_ultrafilter]
  constructor
  · intro h
    refine ⟨f.hom.continuous, fun 𝒰 y hty ↦ ?_⟩
    let _ : TopologicalSpace (Discrete X) := ⊥
    have _ : DiscreteTopology (Discrete X) := ⟨rfl⟩
    let 𝒰' : Ultrafilter (Discrete X) := 𝒰.map Discrete.mk
    have hlift :
        HasLiftingProperty (filterSpaceInclHom (Discrete X) (𝒰' : Filter (Discrete X))) f :=
      h _ (UltrafilterInclusion.mk (Discrete X) 𝒰')
    rw [hasLiftingProperty_topCat_iff] at hlift
    let t : TopCat.of (Discrete X) ⟶ X :=
      TopCat.ofHom ⟨Discrete.as, continuous_of_discreteTopology⟩
    have hft : Filter.Tendsto (f ∘ t) (𝒰' : Filter (Discrete X)) (𝓝 y) := by
      have hcomp : Filter.map (f ∘ t) (𝒰' : Filter (Discrete X)) =
          Filter.map f (𝒰 : Filter X) := by
        change Filter.map (f ∘ Discrete.as) (Filter.map Discrete.mk (𝒰 : Filter X)) = _
        rw [Filter.map_map]; rfl
      rw [Filter.Tendsto, hcomp]; exact hty
    let b : TopCat.of (FilterSpace (Discrete X) (𝒰' : Filter (Discrete X))) ⟶ Y :=
      TopCat.ofHom ⟨FilterSpace.elim y (f ∘ t),
        (continuous_filterSpace_elim_iff y (f ∘ t)).mpr ⟨continuous_of_discreteTopology, hft⟩⟩
    obtain ⟨g, hg1, hg2⟩ := hlift t b (fun _ ↦ rfl)
    have hgeq : (g : FilterSpace (Discrete X) (𝒰' : Filter (Discrete X)) → X) =
        FilterSpace.elim (g .infty) t := by
      funext z
      cases z with
      | infty => rfl
      | some d => exact hg1 d
    have hcont : Continuous (FilterSpace.elim (ℱ := (𝒰' : Filter (Discrete X))) (g .infty) t) :=
      hgeq ▸ g.hom.continuous
    have htend : Filter.Tendsto t (𝒰' : Filter (Discrete X)) (𝓝 (g .infty)) :=
      ((continuous_filterSpace_elim_iff (g .infty) t).mp hcont).2
    have hle : (𝒰 : Filter X) ≤ 𝓝 (g .infty) := by
      have hmap : Filter.map t (𝒰' : Filter (Discrete X)) = (𝒰 : Filter X) := by
        change Filter.map Discrete.as (Filter.map Discrete.mk (𝒰 : Filter X)) = _
        rw [Filter.map_map]; exact Filter.map_id
      rwa [Filter.Tendsto, hmap] at htend
    exact ⟨g .infty, hg2 .infty, hle⟩
  · rintro ⟨-, hprop⟩ A B i hi
    cases hi with
    | mk Z 𝒰 =>
      rw [hasLiftingProperty_topCat_iff]
      intro t b hsq
      have hbeq : (b : FilterSpace Z (𝒰 : Filter Z) → Y) =
          FilterSpace.elim (b .infty) (f ∘ t) := by
        funext z
        cases z with
        | infty => rfl
        | some a => exact (hsq a).symm
      have hbcont : Continuous (FilterSpace.elim (ℱ := (𝒰 : Filter Z)) (b .infty) (f ∘ t)) :=
        hbeq ▸ b.hom.continuous
      have hft : Filter.Tendsto (f ∘ t) (𝒰 : Filter Z) (𝓝 (b .infty)) :=
        ((continuous_filterSpace_elim_iff (b .infty) (f ∘ t)).mp hbcont).2
      have hmap : Filter.Tendsto f ((𝒰.map t : Ultrafilter X) : Filter X) (𝓝 (b .infty)) := by
        simpa [Filter.Tendsto, Filter.map_map] using hft
      obtain ⟨x, hfx, hxle⟩ := hprop hmap
      refine ⟨TopCat.ofHom ⟨FilterSpace.elim x t,
        (continuous_filterSpace_elim_iff x t).mpr ⟨t.hom.continuous, hxle⟩⟩,
        fun _ ↦ rfl, fun z ↦ ?_⟩
      cases z with
      | infty => exact hfx
      | some a => exact hsq a

/-- Proposition `propo_Theorem1d` (first claim): a topological space `X` is quasi-compact iff
`(X → {•}) ∈ ultrafilterInclusions.rlp`. -/
theorem compactSpace_iff_mem_rlp_ultrafilterInclusions (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ultrafilterInclusions.{u}.rlp (toPt (TopCat.of X)) := by
  rw [mem_rlp_ultrafilterInclusions_iff_isProperMap, isProperMap_iff_ultrafilter,
    ← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  constructor
  · intro h
    refine ⟨(toPt (TopCat.of X)).hom.continuous, fun 𝒰 _ _ ↦ ?_⟩
    obtain ⟨x, -, hx⟩ := h 𝒰 (Filter.le_principal_iff.mpr Filter.univ_mem)
    exact ⟨x, rfl, hx⟩
  · rintro ⟨-, h⟩ 𝒰 _
    obtain ⟨x, -, hx⟩ := h (𝒰 := 𝒰) (y := PUnit.unit) tendsto_const_nhds
    exact ⟨x, Set.mem_univ _, hx⟩

/-! ### Section 4.3.1: Corollary `coro:proper` / `coro:Engel:2` -/

/-- Section 4.3.1: for a space `X` and a finite space `Y` (in particular, for finite spaces),
a continuous map `g : X ⟶ Y` lifts on the right against `{o} → {o → c}` iff `g` is closed. -/
theorem hasLiftingProperty_openPtToSierp_iff_isClosedMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite Y] (g : TopCat.of X ⟶ TopCat.of Y) :
    HasLiftingProperty openPtToSierp.{u} g ↔ IsClosedMap g := by
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h s hs
    rw [isClosed_iff_specialization_of_finite]
    rintro y ⟨x₀, hx₀, rfl⟩ y₁ hy₁
    let t : ptTop.{u} ⟶ TopCat.of X := TopCat.ofHom ⟨fun _ ↦ x₀, continuous_const⟩
    obtain ⟨l, hl1, hl2⟩ := h t (sierpHomOfCl (g x₀) y₁ hy₁) (fun _ ↦ by
      rw [openPtToSierp_apply]; rfl)
    have hcl : l (ULift.up Sierp.c) ∈ closure ({l (ULift.up Sierp.o)} : Set X) :=
      (continuous_from_sierp_iff (fun z : Sierp ↦ l (ULift.up z))).mp
        (l.hom.continuous.comp continuous_uliftUp)
    have ho : l (ULift.up Sierp.o) = x₀ := by
      have := hl1 PUnit.unit
      rwa [openPtToSierp_apply] at this
    rw [ho] at hcl
    have hx₁ : l (ULift.up Sierp.c) ∈ s :=
      closure_minimal (singleton_subset_iff.mpr hx₀) hs hcl
    exact ⟨l (ULift.up Sierp.c), hx₁, hl2 (ULift.up Sierp.c)⟩
  · intro hg t b hsq
    have hcl : b (ULift.up Sierp.c) ∈ closure ({b (ULift.up Sierp.o)} : Set Y) :=
      (continuous_from_sierp_iff (fun z : Sierp ↦ b (ULift.up z))).mp
        (b.hom.continuous.comp continuous_uliftUp)
    let x₀ : X := t PUnit.unit
    have hgx₀ : g x₀ = b (ULift.up Sierp.o) := by
      have := hsq PUnit.unit
      rwa [openPtToSierp_apply] at this
    have hsub : closure ({g x₀} : Set Y) ⊆ g '' closure ({x₀} : Set X) :=
      closure_minimal (singleton_subset_iff.mpr ⟨x₀, subset_closure (Set.mem_singleton x₀), rfl⟩)
        (hg _ isClosed_closure)
    rw [← hgx₀] at hcl
    obtain ⟨x₁, hx₁cl, hgx₁⟩ := hsub hcl
    refine ⟨sierpHomOfCl x₀ x₁ hx₁cl, fun _ ↦ by rw [openPtToSierp_apply]; rfl, fun ⟨z⟩ ↦ ?_⟩
    cases z
    · exact hgx₀
    · exact hgx₁

private lemma isProperMap_of_isClosedMap_of_finite {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite X] (g : TopCat.of X ⟶ TopCat.of Y)
    (hg : IsClosedMap g) : IsProperMap g := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨g.hom.continuous, fun 𝒰 y hty ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, (𝒰 : Filter X) = pure x₀ := by
    have hfin : (Set.univ : Set X).Finite := Set.toFinite Set.univ
    have hunion : (⋃ x ∈ (Set.univ : Set X), ({x} : Set X)) ∈ 𝒰 := by
      have : (⋃ x ∈ (Set.univ : Set X), ({x} : Set X)) = Set.univ := by ext x; simp
      rw [this]; exact Filter.univ_mem
    obtain ⟨x₀, -, hx₀mem⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).mp hunion
    refine ⟨x₀, Filter.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
    · obtain ⟨x, hxs, hx0⟩ := (𝒰.neBot).nonempty_of_mem (Filter.inter_mem hs hx₀mem)
      rwa [Set.mem_singleton_iff.mp hx0] at hxs
    · exact Filter.mem_of_superset hx₀mem (Set.singleton_subset_iff.mpr hs)
  have hycl : y ∈ closure ({g x₀} : Set Y) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hmem : g ⁻¹' U ∈ (𝒰 : Filter X) := hty hU
    rw [hx₀, Filter.mem_pure] at hmem
    exact ⟨g x₀, hmem, rfl⟩
  have hsub : closure ({g x₀} : Set Y) ⊆ g '' closure ({x₀} : Set X) :=
    closure_minimal (singleton_subset_iff.mpr ⟨x₀, subset_closure (Set.mem_singleton x₀), rfl⟩)
      (hg _ isClosed_closure)
  obtain ⟨x₁, hx₁cl, hgx₁⟩ := hsub hycl
  refine ⟨x₁, hgx₁, ?_⟩
  rw [hx₀]
  intro U hU
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.mp hx₁cl U hU
  simpa [Set.mem_singleton_iff.mp hz] using hzU

/-- The class of finite closed maps between spaces of cardinality `< 5` (Section 4.3.1). -/
def finiteClosedLt5Prop : MorphismProperty TopCat.{u} :=
  fun A B g ↦ (MorphismProperty.ofHoms (fun _ : Unit ↦ openPtToSierp.{u})).rlp g ∧
    Finite A ∧ Finite B ∧ Nat.card A < 5 ∧ Nat.card B < 5

private lemma finiteClosedLt5Prop_le_rlp_ultrafilterInclusions :
    finiteClosedLt5Prop.{u} ≤ ultrafilterInclusions.{u}.rlp := by
  rintro A B g ⟨hrlp, hA, hB, _, _⟩
  rw [mem_rlp_ultrafilterInclusions_iff_isProperMap]
  have hopen : HasLiftingProperty openPtToSierp.{u} g :=
    hrlp _ (MorphismProperty.ofHoms.mk ())
  have hclosed : IsClosedMap g := (hasLiftingProperty_openPtToSierp_iff_isClosedMap g).mp hopen
  exact isProperMap_of_isClosedMap_of_finite g hclosed

/-- Corollary `coro:proper` (second claim): every morphism in `finiteClosedLt5Prop.llp.rlp` is a
proper map. -/
theorem rlp_llp_finiteClosedLt5Prop_le_isProperMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : finiteClosedLt5Prop.{u}.llp.rlp f) : IsProperMap f := by
  rw [← mem_rlp_ultrafilterInclusions_iff_isProperMap]
  intro A B i hi
  refine hf i fun C D g hg ↦ ?_
  exact finiteClosedLt5Prop_le_rlp_ultrafilterInclusions g hg i hi

private lemma compactGenSingleProp_le_finiteClosedLt5Prop :
    compactGenSingleProp.{u} ≤ finiteClosedLt5Prop.{u} := by
  intro A B g hg
  rcases hg with ⟨⟨⟩⟩
  have hclosed : IsClosedMap compact4ToSierp.{u} := by
    intro s _
    by_cases hne : s.Nonempty
    · have himg : compact4ToSierp.{u} '' s = {ULift.up Sierp.c} := by
        ext ⟨z⟩
        constructor
        · rintro ⟨a, -, ha⟩
          rw [compact4ToSierp_apply] at ha
          exact ha.symm
        · intro hz
          obtain ⟨a, ha⟩ := hne
          refine ⟨a, ha, ?_⟩
          rw [compact4ToSierp_apply]
          exact hz.symm
      rw [himg]
      have hcl : IsClosed ({Sierp.c} : Set Sierp) := (isClosed_sierp_iff _).mpr (by simp)
      have hpre : ({ULift.up Sierp.c} : Set (ULift.{u} Sierp)) = ULift.down ⁻¹' {Sierp.c} := by
        ext ⟨z⟩; simp
      rw [hpre]; exact hcl.preimage continuous_uliftDown
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
      exact isClosed_empty
  have hopen : HasLiftingProperty openPtToSierp.{u} compact4ToSierp.{u} :=
    (hasLiftingProperty_openPtToSierp_iff_isClosedMap compact4ToSierp.{u}).mpr hclosed
  refine ⟨fun _ _ _ h ↦ ?_, inferInstance, inferInstance, ?_, ?_⟩
  · rcases h with ⟨⟨⟩⟩; exact hopen
  · rw [Nat.card_eq_fintype_card, Fintype.card_ulift]; decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_ulift]; decide

/-- Corollary `coro:proper` / `coro:Engel:2` (first claim): a Hausdorff space `K` is compact iff
`(K → {•}) ∈ finiteClosedLt5Prop.llp.rlp`. -/
theorem compactSpace_iff_mem_rlp_llp_finiteClosedLt5Prop (K : Type u) [TopologicalSpace K]
    [T2Space K] :
    CompactSpace K ↔ finiteClosedLt5Prop.{u}.llp.rlp (toPt (TopCat.of K)) := by
  constructor
  · intro hK
    have hsing : compactGenSingleProp.{u}.llp.rlp (toPt (TopCat.of K)) :=
      (compactSpace_iff_mem_rlp_llp_compactGenSingleProp K).mp hK
    intro A B i hi
    refine hsing i fun C D g hg ↦ ?_
    exact hi g (compactGenSingleProp_le_finiteClosedLt5Prop g hg)
  · intro h
    have hprop : IsProperMap (toPt (TopCat.of K)) :=
      rlp_llp_finiteClosedLt5Prop_le_isProperMap (toPt (TopCat.of K)) h
    exact (compactSpace_iff_mem_rlp_ultrafilterInclusions K).mpr
      ((mem_rlp_ultrafilterInclusions_iff_isProperMap _).mpr hprop)

/-! ### Section 4.3.3: Corollary `coro:KtoOlrSimplifiedFurther` -/

private lemma hasLiftingProperty_sierpToPt_of_lambda3ToPt {A B : TopCat.{u}} (i : A ⟶ B)
    (h : HasLiftingProperty i lambda3ToPt.{u}) : HasLiftingProperty i sierpToPt.{u} := by
  let iX : sierpTop.{u} ⟶ lambda3Top.{u} :=
    TopCat.ofHom ⟨fun z ↦ ULift.up (match z.down with | .o => .u | .c => .a), by
      refine continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)
      · have hpre : (fun z : ULift.{u} Sierp ↦ match z.down with
            | .o => Lambda3.u | .c => Lambda3.a) ⁻¹' {Lambda3.a} =
            ULift.down ⁻¹' {Sierp.c} := by ext ⟨z⟩; cases z <;> simp
        rw [hpre]
        exact ((isClosed_sierp_iff _).mpr (by simp)).preimage continuous_uliftDown
      · have hpre : (fun z : ULift.{u} Sierp ↦ match z.down with
            | .o => Lambda3.u | .c => Lambda3.a) ⁻¹' {Lambda3.b} = ∅ := by
          ext ⟨z⟩; cases z <;> simp
        rw [hpre]; exact isClosed_empty⟩
  exact hasLiftingProperty_of_retract_right iX lambda3ToSierp.{u} (𝟙 ptTop.{u}) (𝟙 ptTop.{u})
    (fun ⟨z⟩ ↦ by cases z <;> (rw [lambda3ToSierp_apply]; rfl))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) h

private lemma hasLiftingProperty_lambda3ToPt_of_fibre {A B X Y : TopCat.{u}} (i : A ⟶ B)
    (g : X ⟶ Y) (y₀ : Y) (a b u : X) (hga : g a = y₀) (hgb : g b = y₀) (hgu : g u = y₀)
    (hau : a ∈ closure ({u} : Set X)) (hbu : b ∈ closure ({u} : Set X))
    (hno : ∀ w, g w = y₀ → w ∈ closure ({a} : Set X) → w ∈ closure ({b} : Set X) → False)
    (hig : HasLiftingProperty i g) : HasLiftingProperty i lambda3ToPt.{u} := by
  classical
  let F : Type u := {w : X // g w = y₀}
  let qX : TopCat.of F ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let qY : ptTop.{u} ⟶ Y := TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩
  have hfib : HasLiftingProperty i (toPt (TopCat.of F)) := by
    refine hasLiftingProperty_of_pullback_right qX qY (fun Z uZ vZ hcomm ↦ ?_)
      (fun hx _ ↦ Subtype.ext hx) (fun x ↦ x.2) hig
    refine ⟨TopCat.ofHom ⟨fun z ↦ ⟨uZ z, hcomm z⟩, uZ.hom.continuous.subtype_mk _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let fBase : Lambda3 → X := fun z ↦ match z with | .a => a | .b => b | .u => u
  have hfBase : Continuous fBase := by
    rw [continuous_iff_isClosed]
    intro s hs
    rw [← isOpen_compl_iff, isOpen_lambda3_iff]
    intro hor hu
    have hu' : u ∈ s := hu
    rcases hor with ha | hb
    · exact ha (closure_minimal (singleton_subset_iff.mpr hu') hs hau)
    · exact hb (closure_minimal (singleton_subset_iff.mpr hu') hs hbu)
  let iX : lambda3Top.{u} ⟶ TopCat.of F :=
    TopCat.ofHom ⟨fun z ↦ ⟨fBase z.down, by cases z.down <;> assumption⟩,
      Continuous.subtype_mk (hfBase.comp continuous_uliftDown) (fun ⟨z⟩ ↦ by
        cases z <;> assumption)⟩
  let rX : TopCat.of F ⟶ lambda3Top.{u} :=
    TopCat.ofHom ⟨fun w ↦ ULift.up (if w.1 ∈ closure ({a} : Set X) then Lambda3.a
      else if w.1 ∈ closure ({b} : Set X) then Lambda3.b else Lambda3.u), by
      refine continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)
      · have hpre : (fun w : F ↦ if w.1 ∈ closure ({a} : Set X) then Lambda3.a
            else if w.1 ∈ closure ({b} : Set X) then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.a} =
            Subtype.val ⁻¹' closure ({a} : Set X) := by
          ext w
          by_cases ha : w.1 ∈ closure ({a} : Set X) <;>
            by_cases hb : w.1 ∈ closure ({b} : Set X) <;> simp [ha, hb]
        rw [hpre]; exact isClosed_closure.preimage continuous_subtype_val
      · have hpre : (fun w : F ↦ if w.1 ∈ closure ({a} : Set X) then Lambda3.a
            else if w.1 ∈ closure ({b} : Set X) then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.b} =
            Subtype.val ⁻¹' closure ({b} : Set X) := by
          ext w
          by_cases hb : w.1 ∈ closure ({b} : Set X)
          · have ha : w.1 ∉ closure ({a} : Set X) := fun ha ↦ hno w.1 w.2 ha hb
            simp [ha, hb]
          · by_cases ha : w.1 ∈ closure ({a} : Set X) <;> simp [ha, hb]
        rw [hpre]; exact isClosed_closure.preimage continuous_subtype_val⟩
  have haa : a ∈ closure ({a} : Set X) := subset_closure (Set.mem_singleton a)
  have hbb : b ∈ closure ({b} : Set X) := subset_closure (Set.mem_singleton b)
  have hba : b ∉ closure ({a} : Set X) := fun h ↦ hno b hgb h hbb
  have hua : u ∉ closure ({a} : Set X) := fun h ↦
    hba (closure_minimal (singleton_subset_iff.mpr h) isClosed_closure hbu)
  have hub : u ∉ closure ({b} : Set X) := fun h ↦
    hno a hga haa (closure_minimal (singleton_subset_iff.mpr h) isClosed_closure hau)
  exact hasLiftingProperty_of_retract_right iX rX (𝟙 ptTop.{u}) (𝟙 ptTop.{u})
    (fun ⟨z⟩ ↦ by
      apply ULift.ext
      cases z with
      | a =>
        change (if a ∈ closure ({a} : Set X) then Lambda3.a else _) = Lambda3.a
        simp [haa]
      | b =>
        change (if b ∈ closure ({a} : Set X) then Lambda3.a
          else if b ∈ closure ({b} : Set X) then Lambda3.b else Lambda3.u) = Lambda3.b
        simp [hba, hbb]
      | u =>
        change (if u ∈ closure ({a} : Set X) then Lambda3.a
          else if u ∈ closure ({b} : Set X) then Lambda3.b else Lambda3.u) = Lambda3.u
        simp [hua, hub])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hfib

private lemma hasLiftingProperty_closedPtToSierp_of_not_isClopen_range {A B X Y : TopCat.{u}}
    [Finite Y] (i : A ⟶ B) (g : X ⟶ Y) (hg_closed : IsClosedMap g)
    (hnc : ¬ IsClopen (Set.range g)) (hig : HasLiftingProperty i g) :
    HasLiftingProperty i closedPtToSierp.{u} := by
  classical
  have hcl_range : IsClosed (Set.range g) := by
    rw [← Set.image_univ]; exact hg_closed _ isClosed_univ
  have hnot_cl_compl : ¬ IsClosed (Set.range g)ᶜ := by
    rw [isClosed_compl_iff]
    exact fun ho ↦ hnc ⟨hcl_range, ho⟩
  rw [isClosed_iff_specialization_of_finite] at hnot_cl_compl
  push Not at hnot_cl_compl
  obtain ⟨o, ho_not, c, hco, hc_mem⟩ := hnot_cl_compl
  have hc_range : c ∈ Set.range g := by
    by_contra hnot; exact hc_mem hnot
  obtain ⟨x₀, hx₀⟩ := hc_range
  let iX : ptTop.{u} ⟶ X := TopCat.ofHom ⟨fun _ ↦ x₀, continuous_const⟩
  let rY : Y ⟶ sierpTop.{u} :=
    TopCat.ofHom ⟨fun y ↦ ULift.up (if y ∈ Set.range g then Sierp.c else Sierp.o), by
      refine continuous_uliftUp.comp ((continuous_to_sierp_iff_isClosed _).mpr ?_)
      have hpre : (fun y : Y ↦ if y ∈ Set.range g then Sierp.c else Sierp.o) ⁻¹' {Sierp.c} =
          Set.range g := by
        ext y
        change (if y ∈ Set.range g then Sierp.c else Sierp.o) = Sierp.c ↔ y ∈ Set.range g
        by_cases hy : y ∈ Set.range g <;> simp [hy]
      rw [hpre]; exact hcl_range⟩
  exact hasLiftingProperty_of_retract_right iX (toPt X) (sierpHomOfCl o c hco) rY
    (fun _ ↦ rfl)
    (fun ⟨z⟩ ↦ by
      apply ULift.ext
      cases z with
      | o =>
        change (if o ∈ Set.range g then Sierp.c else Sierp.o) = Sierp.o
        simp [show o ∉ Set.range g from ho_not]
      | c =>
        change (if c ∈ Set.range g then Sierp.c else Sierp.o) = Sierp.c
        simp [show c ∈ Set.range g from ⟨x₀, hx₀⟩])
    (fun _ ↦ by rw [closedPtToSierp_apply]; exact hx₀)
    (fun x ↦ by
      rw [closedPtToSierp_apply]
      apply ULift.ext
      change Sierp.c = if g x ∈ Set.range g then Sierp.c else Sierp.o
      simp)
    hig

/-- Corollary `coro:KtoOlrSimplifiedFurther`: if `g : X ⟶ Y` is a closed map of finite spaces
having (i) a fibre `g⁻¹({y₀})` containing points `a, b, u` with `a, b ∈ closure {u}` and no common
lower bound in the fibre, and (ii) a non-clopen image `Set.range g` (in particular `g` is
non-surjective), then a Hausdorff space `K` is compact iff `(K → {•}) ∈ {g}.llp.rlp`. -/
theorem compactSpace_iff_mem_rlp_llp_singleton_of_complicated {X Y : TopCat.{u}}
    [Finite X] [Finite Y] (g : X ⟶ Y) (hg_closed : IsClosedMap g)
    (y₀ : Y) (a b u : X) (hga : g a = y₀) (hgb : g b = y₀) (hgu : g u = y₀)
    (hau : a ∈ closure ({u} : Set X)) (hbu : b ∈ closure ({u} : Set X))
    (hno : ∀ w, g w = y₀ → w ∈ closure ({a} : Set X) → w ∈ closure ({b} : Set X) → False)
    (hnc : ¬ IsClopen (Set.range g))
    (K : Type u) [TopologicalSpace K] [T2Space K] :
    CompactSpace K ↔
      (MorphismProperty.ofHoms (fun _ : Unit ↦ g)).llp.rlp (toPt (TopCat.of K)) := by
  classical
  constructor
  · intro _ A B i hi
    have hig : HasLiftingProperty i g := hi g (MorphismProperty.ofHoms.mk ())
    have hlam : HasLiftingProperty i lambda3ToPt.{u} :=
      hasLiftingProperty_lambda3ToPt_of_fibre i g y₀ a b u hga hgb hgu hau hbu hno hig
    have hsierp : HasLiftingProperty i sierpToPt.{u} :=
      hasLiftingProperty_sierpToPt_of_lambda3ToPt i hlam
    have hclpt : HasLiftingProperty i closedPtToSierp.{u} :=
      hasLiftingProperty_closedPtToSierp_of_not_isClopen_range i g hg_closed hnc hig
    have hind : Topology.IsInducing i :=
      (hasLiftingProperty_sierpToPt_left_iff_isInducing i).mp hsierp
    have hdense : DenseRange i :=
      (hasLiftingProperty_closedPtToSierp_left_iff_denseRange i).mp hclpt
    rw [hasLiftingProperty_toPt_iff]
    intro t
    let A' : Type u := Set.range i
    let q : A ⟶ TopCat.of A' :=
      TopCat.ofHom ⟨Set.rangeFactorization i, i.hom.continuous.rangeFactorization⟩
    let j : TopCat.of A' ⟶ B := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hj_emb : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal
    have hj_dense : DenseRange j := by
      rw [DenseRange]
      have : Set.range j = Set.range i := Subtype.range_coe
      rw [this]; exact hdense
    have hj_lam : HasLiftingProperty j lambda3ToPt.{u} := by
      rw [toPt_eq lambda3ToPt.{u}, hasLiftingProperty_toPt_iff] at hlam ⊢
      intro χ
      obtain ⟨h, hh⟩ := hlam (q ≫ χ)
      refine ⟨h, fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨a₀, rfl⟩ := hx
      exact hh a₀
    have hj_gen : compactGenProp.{u}.llp j := by
      rw [llp_compactGenProp_iff, llp_denseEmbeddingGenProp_iff]
      exact ⟨⟨hj_emb, hj_dense⟩, hj_lam⟩
    have ht_eq : ∀ a₁ a₂ : A, i a₁ = i a₂ → t a₁ = t a₂ := by
      intro a₁ a₂ hia
      have hinsep : Inseparable a₁ a₂ := by
        rw [inseparable_iff_forall_isOpen]
        intro U hU
        rw [Topology.isInducing_iff] at hind
        rw [hind, isOpen_induced_iff] at hU
        obtain ⟨V, -, rfl⟩ := hU
        simp [hia]
      exact (hinsep.map t.hom.continuous).eq
    let t'Fun : A' → K := fun y ↦ t y.2.choose
    have ht'comp : ∀ a₀ : A, t'Fun (q a₀) = t a₀ := fun a₀ ↦
      ht_eq (q a₀).2.choose a₀ (q a₀).2.choose_spec
    have ht'cont : Continuous t'Fun := by
      rw [continuous_def]
      intro U hU
      have hpre : IsOpen (t ⁻¹' U) := hU.preimage t.hom.continuous
      rw [Topology.isInducing_iff] at hind
      rw [hind, isOpen_induced_iff] at hpre
      obtain ⟨V, hV, hVi⟩ := hpre
      have heq : t'Fun ⁻¹' U = j ⁻¹' V := by
        ext ⟨x, a₀, rfl⟩
        have h1 : t'Fun ⟨i a₀, a₀, rfl⟩ = t a₀ := ht'comp a₀
        have h2 : a₀ ∈ i ⁻¹' V ↔ a₀ ∈ t ⁻¹' U := by rw [hVi]
        change t'Fun ⟨i a₀, a₀, rfl⟩ ∈ U ↔ i a₀ ∈ V
        rw [h1]
        exact h2.symm
      rw [heq]
      exact hV.preimage continuous_subtype_val
    let t' : TopCat.of A' ⟶ TopCat.of K := TopCat.ofHom ⟨t'Fun, ht'cont⟩
    have hK_lift : HasLiftingProperty j (toPt (TopCat.of K)) :=
      (compactSpace_iff_mem_rlp_llp_compactGenProp K).mp inferInstance j hj_gen
    rw [hasLiftingProperty_toPt_iff] at hK_lift
    obtain ⟨h, hh⟩ := hK_lift t'
    refine ⟨h, fun a₀ ↦ ?_⟩
    have hq := hh (q a₀)
    change h (i a₀) = t'Fun (q a₀) at hq
    rw [hq, ht'comp a₀]
  · intro h
    have hg_prop : IsProperMap g := isProperMap_of_isClosedMap_of_finite g hg_closed
    have hg_rlp : ultrafilterInclusions.{u}.rlp g :=
      (mem_rlp_ultrafilterInclusions_iff_isProperMap g).mpr hg_prop
    have hK_rlp : ultrafilterInclusions.{u}.rlp (toPt (TopCat.of K)) := by
      intro A B i hi
      refine h i fun C D f hf ↦ ?_
      rcases hf with ⟨⟨⟩⟩
      exact hg_rlp i hi
    exact (compactSpace_iff_mem_rlp_ultrafilterInclusions K).mpr hK_rlp

end Papers.arxiv_2409_20464
