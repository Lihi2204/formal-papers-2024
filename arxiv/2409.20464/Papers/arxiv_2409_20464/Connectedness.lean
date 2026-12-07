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

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2409_20464.Defs

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Connectedness, Total Disconnectedness, and Profinite Retracts via Lifting Properties

This module formalizes the lifting-property characterizations around the morphism
`{a, b} → {•}` (`disc2ToPt`) from arXiv:2409.20464:

1. **Double Quillen negations of `{a, b} → {•}`** (Section 1.1.3, equations `(DefQuo)` and
   `(DefCoQuo)`): `{a, b} → {•}` has right orthogonal equal to injective maps, its right-then-left
   orthogonal is the class of quotient maps (`mem_rlp_llp_disc2ToPt_iff_isQuotientMap`), and its
   double right orthogonal is the class of surjective inducing maps
   (`mem_rlp_rlp_disc2ToPt_iff_surjective_and_isInducing`).
2. **Connectedness and total disconnectedness** (Section 2.1, Propositions `(DefCon)` and
   `propDefDisCon`): Bourbaki's characterization of connectedness via maps to `{a, b}`,
   reformulated as a lifting property, and the double-diagram characterization of totally
   disconnected spaces.
3. **Orthogonal classes and factorization for `{a, b} → {•}`** (Section 2.2, Proposition
   `propConnDisconn`, items (1)–(5)): left lifting against `{a, b} → {•}` via clopen preimages and
   `π₀`, characterization of `{a, b} → {•}^{lr}` as retracts of Cantor cubes `2^κ`, coincidence
   with totally disconnected compact Hausdorff spaces for nonempty metrizable spaces (proved via
   a closed embedding into `2^ℕ` and a continuous nearest-prefix retraction), and the
   `(P^l, P^{lr})` factorization of arbitrary continuous maps.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology Set Filter

universe u

/-! ### The singleton morphism property `{a, b} → {•}` -/

/-- The singleton morphism property consisting of `{a, b} → {•}` in `TopCat.{u}`. -/
def disc2ToPtProp : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})

lemma disc2ToPtProp_def :
    disc2ToPtProp.{u} = MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u}) := by
  rfl

@[simp]
lemma llp_disc2ToPtProp_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    disc2ToPtProp.{u}.llp f ↔ HasLiftingProperty f disc2ToPt.{u} := by
  constructor
  · intro h
    exact h _ (MorphismProperty.ofHoms.mk ())
  · intro h _ _ _ hg
    rcases hg with ⟨⟨⟩⟩
    exact h

@[simp]
lemma rlp_disc2ToPtProp_iff {X Y : TopCat.{u}} (g : X ⟶ Y) :
    disc2ToPtProp.{u}.rlp g ↔ HasLiftingProperty disc2ToPt.{u} g := by
  constructor
  · intro h
    exact h _ (MorphismProperty.ofHoms.mk ())
  · intro h _ _ _ hf
    rcases hf with ⟨⟨⟩⟩
    exact h

private lemma rlp_ofHoms_disc2ToPt_iff_injective {X Y : TopCat.{u}} (g : X ⟶ Y) :
    (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp g ↔ Function.Injective g := by
  rw [← disc2ToPtProp_def, rlp_disc2ToPtProp_iff, hasLiftingProperty_disc2ToPt_iff_injective]

/-- Auxiliary type wrapper carrying a chosen topology without clashing with an existing instance. -/
private structure WithTopo (α : Type u) (t : TopologicalSpace α) : Type u where
  val : α

private instance instTopologicalSpaceWithTopo {α : Type u} (t : TopologicalSpace α) :
    TopologicalSpace (WithTopo α t) :=
  TopologicalSpace.induced WithTopo.val t

private lemma continuous_withTopo_val_of_le {α : Type u} {t₁ t₂ : TopologicalSpace α}
    (hle : t₁ ≤ t₂) : @Continuous (WithTopo α t₁) α _ t₂ WithTopo.val :=
  @continuous_def (WithTopo α t₁) α _ t₂ WithTopo.val |>.mpr fun s hs ↦ ⟨s, hle s hs, rfl⟩

private lemma isOpen_withTopo_preimage {α : Type u} {t : TopologicalSpace α} {s : Set α}
    (hs : @IsOpen α t s) : IsOpen ((WithTopo.val : WithTopo α t → α) ⁻¹' s) :=
  ⟨s, hs, rfl⟩

private lemma continuous_comp_withTopo_val {α β : Type u} {t : TopologicalSpace α}
    [TopologicalSpace β] {g : α → β} (hg : @Continuous α β t _ g) :
    Continuous (fun x : WithTopo α t ↦ g x.val) :=
  continuous_def.mpr fun s hs ↦ ⟨g ⁻¹' s, hg.isOpen_preimage s hs, rfl⟩

private lemma isOpen_of_isOpen_withTopo_preimage {α : Type u} {t : TopologicalSpace α}
    {s : Set α} (hs : IsOpen ((WithTopo.val : WithTopo α t → α) ⁻¹' s)) : @IsOpen α t s := by
  rcases hs with ⟨u, hu, heq⟩
  have hus : u = s := by
    ext a
    have := Set.ext_iff.mp heq ⟨a⟩
    simpa using this
  exact hus ▸ hu

/-! ### Double Quillen negations: quotient maps and surjective inducing maps -/

/-- Right-then-left lifting orthogonal of `{a, b} → {•}` is the class of quotient maps. -/
theorem mem_rlp_llp_disc2ToPt_iff_isQuotientMap {A B : TopCat.{u}} (q : A ⟶ B) :
    (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp.llp q ↔
      Topology.IsQuotientMap q := by
  classical
  constructor
  · intro hllp
    have hsurj : Function.Surjective q := by
      let X : TopCat.{u} := TopCat.of (Set.range q)
      let f : X ⟶ B := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      have hf : (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp f := by
        rw [rlp_ofHoms_disc2ToPt_iff_injective]
        exact Subtype.val_injective
      have hlift := (hasLiftingProperty_topCat_iff q f).mp (hllp f hf)
      let t : A ⟶ X :=
        TopCat.ofHom ⟨Set.rangeFactorization q, q.hom.continuous.subtype_mk _⟩
      obtain ⟨h, -, hright⟩ := hlift t (𝟙 B) (fun _ ↦ rfl)
      intro b
      exact (h b).2.imp fun a ha ↦ ha.trans (hright b)
    rw [Topology.isQuotientMap_iff]
    refine ⟨?_, hsurj⟩
    rw [Topology.isCoinducing_iff]
    intro s
    refine ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage q.hom.continuous⟩
    let B' : TopCat.{u} := TopCat.of (WithTopo B (TopologicalSpace.coinduced q A.str))
    have hcont_f : Continuous (WithTopo.val : B' → B) :=
      continuous_withTopo_val_of_le (continuous_iff_coinduced_le.mp q.hom.continuous)
    let f : B' ⟶ B := TopCat.ofHom ⟨WithTopo.val, hcont_f⟩
    have hf : (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp f := by
      rw [rlp_ofHoms_disc2ToPt_iff_injective]
      intro x y hxy
      cases x; cases y; exact congrArg WithTopo.mk hxy
    have hlift := (hasLiftingProperty_topCat_iff q f).mp (hllp f hf)
    have hcont_t : Continuous (fun a : A ↦ (⟨q a⟩ : B')) := by
      rw [continuous_induced_rng]
      exact continuous_coinduced_rng
    let t : A ⟶ B' := TopCat.ofHom ⟨fun a ↦ ⟨q a⟩, hcont_t⟩
    obtain ⟨h, -, hright⟩ := hlift t (𝟙 B) (fun _ ↦ rfl)
    have hs_B' : IsOpen ((WithTopo.val : B' → B) ⁻¹' s) :=
      isOpen_withTopo_preimage (t := TopologicalSpace.coinduced q A.str) hs
    have hpre : h ⁻¹' ((WithTopo.val : B' → B) ⁻¹' s) = s := by
      ext b
      have hrb : (h b).val = b := hright b
      simp only [Set.mem_preimage, hrb]
    exact hpre ▸ hs_B'.preimage h.hom.continuous
  · intro hq X Y f hf
    rw [rlp_ofHoms_disc2ToPt_iff_injective] at hf
    rw [hasLiftingProperty_topCat_iff]
    intro t b hsq
    let hfun : B → X := fun y ↦ t (hq.surjective y).choose
    have hleft : ∀ a : A, hfun (q a) = t a := fun a ↦ by
      apply hf
      change f (t (hq.surjective (q a)).choose) = f (t a)
      rw [hsq, (hq.surjective (q a)).choose_spec, hsq]
    have hcont : Continuous hfun := by
      rw [hq.continuous_iff]
      have heq : hfun ∘ q = t := funext hleft
      rw [heq]
      exact t.hom.continuous
    refine ⟨TopCat.ofHom ⟨hfun, hcont⟩, hleft, fun y ↦ ?_⟩
    change f (t (hq.surjective y).choose) = b y
    rw [hsq, (hq.surjective y).choose_spec]

/-- Double right lifting orthogonal of `{a, b} → {•}` is the class of surjective inducing maps. -/
theorem mem_rlp_rlp_disc2ToPt_iff_surjective_and_isInducing {A B : TopCat.{u}} (q : A ⟶ B) :
    (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp.rlp q ↔
      Function.Surjective q ∧ Topology.IsInducing q := by
  classical
  constructor
  · intro hrlp
    have hsurj : Function.Surjective q := by
      rw [← hasLiftingProperty_emptyToPt_iff_surjective]
      apply hrlp
      rw [rlp_ofHoms_disc2ToPt_iff_injective]
      intro x
      exact PEmpty.elim x
    refine ⟨hsurj, ?_⟩
    let A' : TopCat.{u} := TopCat.of (WithTopo A (TopologicalSpace.induced q B.str))
    have hcont_f : Continuous (fun a : A ↦ (⟨a⟩ : A')) := by
      rw [continuous_induced_rng]
      exact continuous_id_iff_le.mpr (continuous_iff_le_induced.mp q.hom.continuous)
    let f : A ⟶ A' := TopCat.ofHom ⟨fun a ↦ ⟨a⟩, hcont_f⟩
    have hf : (MorphismProperty.ofHoms (fun _ : Unit ↦ disc2ToPt.{u})).rlp f := by
      rw [rlp_ofHoms_disc2ToPt_iff_injective]
      intro x y hxy
      exact congrArg WithTopo.val hxy
    have hlift := (hasLiftingProperty_topCat_iff f q).mp (hrlp f hf)
    have hcont_b : Continuous (fun x : A' ↦ q x.val) :=
      continuous_comp_withTopo_val (t := TopologicalSpace.induced q B.str)
        (@continuous_induced_dom A B q B.str)
    let b : A' ⟶ B := TopCat.ofHom ⟨fun x ↦ q x.val, hcont_b⟩
    obtain ⟨h, hleft, -⟩ := hlift (𝟙 A) b (fun _ ↦ rfl)
    rw [Topology.isInducing_iff]
    refine le_antisymm (continuous_iff_le_induced.mp q.hom.continuous) ?_
    rw [← continuous_id_iff_le, continuous_def]
    intro s hs
    have hpre : (WithTopo.val : A' → A) ⁻¹' s = h ⁻¹' s := by
      ext ⟨a⟩
      have hla : h ⟨a⟩ = a := hleft a
      simp only [Set.mem_preimage, hla]
    exact isOpen_of_isOpen_withTopo_preimage (hpre ▸ hs.preimage h.hom.continuous)
  · rintro ⟨hsurj, hind⟩ X Y f hf
    rw [rlp_ofHoms_disc2ToPt_iff_injective] at hf
    rw [hasLiftingProperty_topCat_iff]
    intro t b hsq
    let hfun : Y → A := fun y ↦
      if hy : ∃ x : X, f x = y then t hy.choose else (hsurj (b y)).choose
    have hleft : ∀ x : X, hfun (f x) = t x := fun x ↦ by
      have hex : ∃ x' : X, f x' = f x := ⟨x, rfl⟩
      dsimp only [hfun]
      split_ifs with h
      · congr 1
        exact hf h.choose_spec
      · exact False.elim (h hex)
    have hright : ∀ y : Y, q (hfun y) = b y := fun y ↦ by
      dsimp only [hfun]
      split_ifs with hy
      · rw [hsq, hy.choose_spec]
      · exact (hsurj (b y)).choose_spec
    have hcont : Continuous hfun := by
      rw [hind.continuous_iff]
      have heq : q ∘ hfun = b := funext hright
      rw [heq]
      exact b.hom.continuous
    exact ⟨TopCat.ofHom ⟨hfun, hcont⟩, hleft, hright⟩

/-! ### Connectedness and total disconnectedness via lifting properties -/

/-- Helper indicator map `X → Disc2` associated with a clopen subset `U ⊆ X`. -/
private noncomputable def clopenToDisc2 {X : Type*} [TopologicalSpace X] (U : Set X)
    (hU : IsClopen U) : C(X, Disc2) := by
  classical
  refine ⟨fun x ↦ if x ∈ U then Disc2.a else Disc2.b, ?_⟩
  rw [continuous_def]
  intro s _
  have hpre : (fun x : X ↦ if x ∈ U then Disc2.a else Disc2.b) ⁻¹' s =
      (if Disc2.a ∈ s then U else ∅) ∪ (if Disc2.b ∈ s then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hpre]
  apply IsOpen.union
  · split_ifs <;> [exact hU.isOpen; exact isOpen_empty]
  · split_ifs <;> [exact hU.isClosed.isOpen_compl; exact isOpen_empty]

private lemma clopenToDisc2_apply_of_mem {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) {x : X} (hx : x ∈ U) : clopenToDisc2 U hU x = Disc2.a := by
  classical
  dsimp [clopenToDisc2]
  split_ifs
  rfl

private lemma clopenToDisc2_apply_of_not_mem {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) {x : X} (hx : x ∉ U) : clopenToDisc2 U hU x = Disc2.b := by
  classical
  dsimp [clopenToDisc2]
  split_ifs
  rfl

/-- A topological space is preconnected iff it admits no continuous surjection onto `Disc2`. -/
theorem preconnectedSpace_iff_no_surjective_disc2 {X : Type u} [TopologicalSpace X] :
    PreconnectedSpace X ↔ ¬ ∃ f : C(X, Disc2), Function.Surjective f := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · rintro hcl ⟨f, hsurj⟩
    have hU : IsClopen (f ⁻¹' {Disc2.a}) := (isClopen_discrete {Disc2.a}).preimage f.continuous
    rcases hcl _ hU with hemp | huniv
    · obtain ⟨x, hx⟩ := hsurj Disc2.a
      have : x ∈ (∅ : Set X) := hemp ▸ hx
      exact this
    · obtain ⟨x, hx⟩ := hsurj Disc2.b
      have hmem : x ∈ f ⁻¹' {Disc2.a} := huniv.symm ▸ Set.mem_univ x
      have : Disc2.b = Disc2.a := hx.symm.trans hmem
      exact Disc2.noConfusion this
  · intro hno U hU
    by_contra hne
    push Not at hne
    obtain ⟨hU0, hU1⟩ := hne
    obtain ⟨x, hx⟩ := hU0
    obtain ⟨y, hy⟩ : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa [compl_empty_iff])
    refine hno ⟨clopenToDisc2 U hU, fun d ↦ ?_⟩
    cases d
    · exact ⟨x, clopenToDisc2_apply_of_mem hU hx⟩
    · exact ⟨y, clopenToDisc2_apply_of_not_mem hU hy⟩

/-- A topological space is preconnected iff `X → {•}` has the left lifting property against
`{a, b} → {•}`. -/
theorem preconnectedSpace_iff_hasLiftingProperty_disc2ToPt {X : Type u} [TopologicalSpace X] :
    PreconnectedSpace X ↔ HasLiftingProperty (toPt (TopCat.of X)) disc2ToPt.{u} := by
  rw [preconnectedSpace_iff_no_surjective_disc2, toPt_eq disc2ToPt.{u},
    hasLiftingProperty_toPt_iff]
  constructor
  · intro hno t
    by_cases ha : ∃ x : X, t x = ULift.up Disc2.a
    · by_cases hb : ∃ x : X, t x = ULift.up Disc2.b
      · exfalso
        refine hno ⟨⟨fun x ↦ (t x).down, continuous_uliftDown.comp t.hom.continuous⟩, fun d ↦ ?_⟩
        cases d
        · exact ha.imp fun x hx ↦ congrArg ULift.down hx
        · exact hb.imp fun x hx ↦ congrArg ULift.down hx
      · refine ⟨TopCat.ofHom ⟨fun _ ↦ ULift.up Disc2.a, continuous_const⟩, fun x ↦ ?_⟩
        cases htx : (t x).down
        · exact (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx.symm
        · exfalso
          exact hb ⟨x, (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx⟩
    · refine ⟨TopCat.ofHom ⟨fun _ ↦ ULift.up Disc2.b, continuous_const⟩, fun x ↦ ?_⟩
      cases htx : (t x).down
      · exfalso
        exact ha ⟨x, (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx⟩
      · exact (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx.symm
  · rintro hlift ⟨f, hsurj⟩
    let t : TopCat.of X ⟶ disc2Top.{u} :=
      TopCat.ofHom ⟨fun x ↦ ULift.up (f x), continuous_uliftUp.comp f.continuous⟩
    obtain ⟨h, hh⟩ := hlift t
    obtain ⟨xa, hxa⟩ := hsurj Disc2.a
    obtain ⟨xb, hxb⟩ := hsurj Disc2.b
    have heq : t xa = t xb := (hh xa).symm.trans (hh xb)
    have : Disc2.a = Disc2.b := hxa.symm.trans ((congrArg ULift.down heq).trans hxb)
    exact Disc2.noConfusion this

/-- A nonempty topological space is connected iff `X → {•}` lifts on the left against
`{a, b} → {•}`. -/
theorem connectedSpace_iff_hasLiftingProperty_disc2ToPt {X : Type u} [TopologicalSpace X]
    [Nonempty X] :
    ConnectedSpace X ↔ HasLiftingProperty (toPt (TopCat.of X)) disc2ToPt.{u} := by
  rw [← preconnectedSpace_iff_hasLiftingProperty_disc2ToPt]
  exact ⟨fun h ↦ h.toPreconnectedSpace,
    fun h ↦ { toPreconnectedSpace := h, toNonempty := inferInstance }⟩

/-- Double-diagram characterization of totally disconnected nonempty spaces. -/
theorem totallyDisconnectedSpace_iff_forall_connected_lifts {Q : Type u} [TopologicalSpace Q]
    [Nonempty Q] :
    TotallyDisconnectedSpace Q ↔
      ∀ (X : TopCat.{u}), HasLiftingProperty (toPt X) disc2ToPt.{u} →
        HasLiftingProperty (toPt X) (toPt (TopCat.of Q)) := by
  constructor
  · intro hQ X hX
    have hpre : PreconnectedSpace X :=
      (preconnectedSpace_iff_hasLiftingProperty_disc2ToPt (X := X)).mpr hX
    rw [hasLiftingProperty_toPt_iff]
    intro t
    by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      refine ⟨TopCat.ofHom ⟨fun _ ↦ t x₀, continuous_const⟩, fun x ↦ ?_⟩
      have himg : IsPreconnected (t '' Set.univ) :=
        hpre.isPreconnected_univ.image t t.hom.continuous.continuousOn
      have hsub : (t '' Set.univ).Subsingleton :=
        hQ.isTotallyDisconnected_univ _ (subset_univ _) himg
      exact hsub ⟨x₀, mem_univ x₀, rfl⟩ ⟨x, mem_univ x, rfl⟩
    · obtain ⟨q₀⟩ := ‹Nonempty Q›
      refine ⟨TopCat.ofHom ⟨fun _ ↦ q₀, continuous_const⟩, fun x ↦ False.elim (hne ⟨x⟩)⟩
  · intro h
    refine ⟨fun s _ hs ↦ ?_⟩
    have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
    have hX : HasLiftingProperty (toPt (TopCat.of s)) disc2ToPt.{u} :=
      (preconnectedSpace_iff_hasLiftingProperty_disc2ToPt (X := s)).mp this
    have hlift := (hasLiftingProperty_toPt_iff (toPt (TopCat.of s))).mp (h (TopCat.of s) hX)
    let incl : TopCat.of s ⟶ TopCat.of Q :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨l, hl⟩ := hlift incl
    intro x hx y hy
    exact (hl ⟨x, hx⟩).symm.trans (hl ⟨y, hy⟩)

/-- Counterexample to the literal unguarded statement of Proposition `propDefDisCon` (§2.1.2,
`YetAnotherNotAgain.tex:2622-2640`) when `Q` may be empty: `PEmpty` is vacuously totally
disconnected, yet taking `X = emptyTop` shows the lifting implication fails. -/
theorem propDefDisCon_counterexample_empty :
    TotallyDisconnectedSpace PEmpty.{u + 1} ∧
      ¬ ∀ (X : TopCat.{u}), HasLiftingProperty (toPt X) disc2ToPt.{u} →
        HasLiftingProperty (toPt X) (toPt (TopCat.of PEmpty.{u + 1})) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hX : HasLiftingProperty (toPt emptyTop.{u}) disc2ToPt.{u} := by
    rw [toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff]
    intro _
    exact ⟨TopCat.ofHom ⟨fun _ ↦ ULift.up Disc2.a, continuous_const⟩, fun x ↦ PEmpty.elim x⟩
  have hlift := (hasLiftingProperty_toPt_iff (toPt emptyTop.{u})).mp (h emptyTop.{u} hX)
  obtain ⟨l, -⟩ := hlift (𝟙 emptyTop.{u})
  exact PEmpty.elim (l PUnit.unit)

/-- When `X` ranges over nonempty connected spaces (`ConnectedSpace X`), the characterization of
Proposition `propDefDisCon` (§2.1.2) holds unconditionally for every topological space `Q`,
including `Q = ∅`. -/
theorem totallyDisconnectedSpace_iff_forall_nonempty_connected_lifts
    {Q : Type u} [TopologicalSpace Q] :
    TotallyDisconnectedSpace Q ↔
      ∀ (X : TopCat.{u}), Nonempty X → HasLiftingProperty (toPt X) disc2ToPt.{u} →
        HasLiftingProperty (toPt X) (toPt (TopCat.of Q)) := by
  constructor
  · intro hQ X hne hX
    have hpre : PreconnectedSpace X :=
      (preconnectedSpace_iff_hasLiftingProperty_disc2ToPt (X := X)).mpr hX
    rw [hasLiftingProperty_toPt_iff]
    intro t
    obtain ⟨x₀⟩ := hne
    refine ⟨TopCat.ofHom ⟨fun _ ↦ t x₀, continuous_const⟩, fun x ↦ ?_⟩
    have himg : IsPreconnected (t '' Set.univ) :=
      hpre.isPreconnected_univ.image t t.hom.continuous.continuousOn
    have hsub : (t '' Set.univ).Subsingleton :=
      hQ.isTotallyDisconnected_univ _ (subset_univ _) himg
    exact hsub ⟨x₀, mem_univ x₀, rfl⟩ ⟨x, mem_univ x, rfl⟩
  · intro h
    refine ⟨fun s _ hs ↦ ?_⟩
    rcases Set.eq_empty_or_nonempty s with rfl | hne
    · exact Set.subsingleton_empty
    · have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
      have hX : HasLiftingProperty (toPt (TopCat.of s)) disc2ToPt.{u} :=
        (preconnectedSpace_iff_hasLiftingProperty_disc2ToPt (X := s)).mp this
      have hlift := (hasLiftingProperty_toPt_iff (toPt (TopCat.of s))).mp
        (h (TopCat.of s) hne.to_subtype hX)
      let incl : TopCat.of s ⟶ TopCat.of Q :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨l, hl⟩ := hlift incl
      intro x hx y hy
      exact (hl ⟨x, hx⟩).symm.trans (hl ⟨y, hy⟩)

/-! ### Orthogonal classes and factorization for `{a, b} → {•}` -/

/-- Item (1): `X` is preconnected iff `X → {•}` lies in `disc2ToPtProp.llp`. -/
theorem propConnDisconn_one {X : Type u} [TopologicalSpace X] :
    PreconnectedSpace X ↔ disc2ToPtProp.{u}.llp (toPt (TopCat.of X)) := by
  rw [llp_disc2ToPtProp_iff, preconnectedSpace_iff_hasLiftingProperty_disc2ToPt]

/-- Item (2): a continuous map `f : X ⟶ Q` lies in `disc2ToPtProp.llp` iff every clopen subset of
`X` is the preimage of a clopen subset of `Q`. -/
theorem propConnDisconn_two {X Q : TopCat.{u}} (f : X ⟶ Q) :
    disc2ToPtProp.{u}.llp f ↔
      ∀ U : Set X, IsClopen U → ∃ V : Set Q, IsClopen V ∧ f ⁻¹' V = U := by
  classical
  rw [llp_disc2ToPtProp_iff, toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff]
  constructor
  · intro hlift U hU
    let t : X ⟶ disc2Top.{u} :=
      TopCat.ofHom ⟨fun x ↦ ULift.up (clopenToDisc2 U hU x),
        continuous_uliftUp.comp (clopenToDisc2 U hU).continuous⟩
    obtain ⟨h, hh⟩ := hlift t
    refine ⟨h ⁻¹' {ULift.up Disc2.a},
      (isClopen_discrete {ULift.up Disc2.a}).preimage h.hom.continuous, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hh x]
    change ULift.up (clopenToDisc2 U hU x) = ULift.up Disc2.a ↔ x ∈ U
    by_cases hx : x ∈ U
    · simp [hx, clopenToDisc2_apply_of_mem hU hx]
    · simp [hx, clopenToDisc2_apply_of_not_mem hU hx]
  · intro hcl t
    let U : Set X := t ⁻¹' {ULift.up Disc2.a}
    have hU : IsClopen U := (isClopen_discrete {ULift.up Disc2.a}).preimage t.hom.continuous
    obtain ⟨V, hV, hpre⟩ := hcl U hU
    let h : Q ⟶ disc2Top.{u} :=
      TopCat.ofHom ⟨fun q ↦ ULift.up (clopenToDisc2 V hV q),
        continuous_uliftUp.comp (clopenToDisc2 V hV).continuous⟩
    refine ⟨h, fun x ↦ ?_⟩
    change ULift.up (clopenToDisc2 V hV (f x)) = t x
    have hmem : f x ∈ V ↔ t x = ULift.up Disc2.a := by
      change x ∈ f ⁻¹' V ↔ x ∈ U
      rw [hpre]
    cases htx : (t x).down
    · have htx' : t x = ULift.up Disc2.a := (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx
      rw [htx', clopenToDisc2_apply_of_mem hV (hmem.mpr htx')]
    · have htx' : t x = ULift.up Disc2.b := (ULift.up_down (t x)).symm ▸ congrArg ULift.up htx
      have hnot : f x ∉ V := fun hVfx ↦ by
        have := (hmem.mp hVfx).symm.trans htx'
        exact Disc2.noConfusion (congrArg ULift.down this)
      rw [htx', clopenToDisc2_apply_of_not_mem hV hnot]

/-- Item (2), first special case: any map out of a preconnected space lies in `disc2ToPtProp.llp`.
-/
theorem propConnDisconn_two_of_preconnected {X Q : TopCat.{u}} (f : X ⟶ Q)
    (hX : PreconnectedSpace X) : disc2ToPtProp.{u}.llp f := by
  rw [propConnDisconn_two]
  intro U hU
  rcases preconnectedSpace_iff_clopen.mp hX U hU with rfl | rfl
  · exact ⟨∅, isClopen_empty, Set.preimage_empty⟩
  · exact ⟨Set.univ, isClopen_univ, Set.preimage_univ⟩

/-- Item (2), second special case: any quotient map with preconnected fibres lies in
`disc2ToPtProp.llp`. -/
theorem propConnDisconn_two_of_quotient_connected_fibres {X Q : TopCat.{u}} (f : X ⟶ Q)
    (hq : Topology.IsQuotientMap f) (hfib : ∀ q : Q, IsPreconnected (f ⁻¹' {q})) :
    disc2ToPtProp.{u}.llp f := by
  rw [propConnDisconn_two]
  intro U hU
  have hpre : f ⁻¹' (f '' U) = U := by
    apply subset_antisymm _ (Set.subset_preimage_image f U)
    intro x hx
    obtain ⟨x', hx'U, hfx⟩ := hx
    have hsub : f ⁻¹' {f x} ⊆ U := by
      have hcov : f ⁻¹' {f x} ⊆ U ∪ Uᶜ := by simp
      rcases (hfib (f x)).subset_or_subset hU.isOpen hU.isClosed.isOpen_compl
          disjoint_compl_right hcov with h1 | h2
      · exact h1
      · exfalso
        have : x' ∈ Uᶜ := h2 (show f x' = f x from hfx)
        exact this hx'U
    exact hsub rfl
  refine ⟨f '' U, ⟨?_, ?_⟩, hpre⟩
  · rw [← hq.isClosed_preimage, hpre]
    exact hU.isClosed
  · rw [← hq.isOpen_preimage, hpre]
    exact hU.isOpen

/-- Item (2), discrete `π₀(Q)` case: `f` lies in `disc2ToPtProp.llp` iff the induced map on
`ConnectedComponents` is injective. -/
theorem propConnDisconn_two_iff_injective_pi0 {X Q : TopCat.{u}} (f : X ⟶ Q)
    [DiscreteTopology (ConnectedComponents Q)] :
    disc2ToPtProp.{u}.llp f ↔ Function.Injective f.hom.continuous.connectedComponentsMap := by
  rw [propConnDisconn_two]
  constructor
  · intro hcl c₁ c₂ heq
    obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    have hmk : ConnectedComponents.mk (f x₁) = ConnectedComponents.mk (f x₂) := by
      simpa [Continuous.connectedComponentsMap_mk] using heq
    let C : Set Q := connectedComponent (f x₁)
    have hC_eq : C = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (f x₁)} := by
      ext y
      simp only [C, Set.mem_preimage, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe]
      exact connectedComponent_eq_iff_mem.symm
    have hC_clopen : IsClopen C := by
      rw [hC_eq]
      let S₀ : Set (ConnectedComponents Q) := {ConnectedComponents.mk (f x₁)}
      exact (isClopen_discrete S₀).preimage continuous_quotient_mk'
    let W : Set X := f ⁻¹' C
    have hW_clopen : IsClopen W := hC_clopen.preimage f.hom.continuous
    have hW_pre : IsPreconnected W := by
      rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen]
      intro s hs
      let A : Set X := Subtype.val '' s
      have hA_clopen : IsClopen A :=
        ⟨hW_clopen.isClosed.isClosedMap_subtype_val _ hs.isClosed,
          hW_clopen.isOpen.isOpenMap_subtype_val _ hs.isOpen⟩
      obtain ⟨V, hV, hpre⟩ := hcl A hA_clopen
      have hcov : C ⊆ V ∪ Vᶜ := by simp
      rcases isPreconnected_connectedComponent.subset_or_subset hV.isOpen
          hV.isClosed.isOpen_compl disjoint_compl_right hcov with hCV | hCVc
      · right
        ext ⟨x, hxW⟩
        simp only [Set.mem_univ, iff_true]
        have hxA : x ∈ A := hpre ▸ hCV hxW
        obtain ⟨y, hys, hyx⟩ := hxA
        have hy_eq : y = ⟨x, hxW⟩ := Subtype.ext hyx
        exact hy_eq ▸ hys
      · left
        ext ⟨x, hxW⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxs
        have hxA : x ∈ A := ⟨⟨x, hxW⟩, hxs, rfl⟩
        have hxV : x ∈ f ⁻¹' V := hpre.symm ▸ hxA
        exact hCVc hxW hxV
    have hx₁W : x₁ ∈ W := mem_connectedComponent
    have hx₂W : x₂ ∈ W := by
      change f x₂ ∈ connectedComponent (f x₁)
      have := ConnectedComponents.coe_eq_coe.mp hmk
      rw [this]
      exact mem_connectedComponent
    have hsub : W ⊆ connectedComponent x₁ := hW_pre.subset_connectedComponent hx₁W
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub hx₂W))
  · intro hinj U hU
    let S : Set (ConnectedComponents Q) :=
      f.hom.continuous.connectedComponentsMap '' (ConnectedComponents.mk '' U)
    refine ⟨ConnectedComponents.mk ⁻¹' S,
      (isClopen_discrete S).preimage continuous_quotient_mk', ?_⟩
    ext x
    simp only [Set.mem_preimage, S, Set.mem_image]
    constructor
    · rintro ⟨c, ⟨u, huU, rfl⟩, hce⟩
      have hmk_eq : ConnectedComponents.mk u = ConnectedComponents.mk x := by
        apply hinj
        simpa [Continuous.connectedComponentsMap_mk] using hce
      have hx_comp : x ∈ connectedComponent u := by
        have := ConnectedComponents.coe_eq_coe.mp hmk_eq
        rw [this]
        exact mem_connectedComponent
      have hcov : connectedComponent u ⊆ U ∪ Uᶜ := by simp
      rcases isPreconnected_connectedComponent.subset_or_subset hU.isOpen
          hU.isClosed.isOpen_compl disjoint_compl_right hcov with h1 | h2
      · exact h1 hx_comp
      · exact False.elim (h2 mem_connectedComponent huU)
    · intro hxU
      exact ⟨ConnectedComponents.mk x, ⟨x, hxU, rfl⟩,
        by simp [Continuous.connectedComponentsMap_mk]⟩

/-- Item (3): `Q → {•}` lies in `disc2ToPtProp.llp.rlp` iff `Q` is a retract of a Cantor cube
`κ → ULift Disc2` for some index type `κ : Type u`. -/
theorem propConnDisconn_three {Q : Type u} [TopologicalSpace Q] :
    disc2ToPtProp.{u}.llp.rlp (toPt (TopCat.of Q)) ↔
      ∃ (κ : Type u), TopologicalSpace.IsRetract Q (κ → ULift.{u} Disc2) := by
  constructor
  · intro hrlp
    let κ : Type u := C(Q, ULift.{u} Disc2)
    let I : TopCat.{u} := TopCat.of (κ → ULift.{u} Disc2)
    let ι : TopCat.of Q ⟶ I :=
      TopCat.ofHom ⟨fun q g ↦ g q, continuous_pi fun g ↦ g.continuous⟩
    have hι : disc2ToPtProp.{u}.llp ι := by
      rw [llp_disc2ToPtProp_iff, toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff]
      intro t
      exact ⟨TopCat.ofHom ⟨fun x ↦ x t.hom, continuous_apply t.hom⟩, fun _ ↦ rfl⟩
    have hlift := (hasLiftingProperty_toPt_iff ι).mp (hrlp ι hι)
    obtain ⟨r, hr⟩ := hlift (𝟙 (TopCat.of Q))
    refine ⟨κ, TopologicalSpace.isRetract_iff.mpr ⟨ι.hom, r.hom, ?_⟩⟩
    ext q
    exact hr q
  · rintro ⟨κ, hret⟩
    obtain ⟨i, r, hri⟩ := TopologicalSpace.isRetract_iff.mp hret
    intro A B f hf
    rw [llp_disc2ToPtProp_iff, toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff] at hf
    rw [hasLiftingProperty_toPt_iff]
    intro t
    have hk : ∀ k : κ, ∃ hk : B ⟶ disc2Top.{u}, ∀ a : A, hk (f a) = i (t a) k := fun k ↦
      hf (TopCat.ofHom ⟨fun a ↦ i (t a) k,
        (continuous_apply k).comp (i.continuous.comp t.hom.continuous)⟩)
    choose g hg using hk
    let H : B ⟶ TopCat.of (κ → ULift.{u} Disc2) :=
      TopCat.ofHom ⟨fun b k ↦ g k b, continuous_pi fun k ↦ (g k).hom.continuous⟩
    refine ⟨H ≫ TopCat.ofHom r, fun a ↦ ?_⟩
    have hHa : H (f a) = i (t a) := funext fun k ↦ hg k a
    change r (H (f a)) = t a
    rw [hHa]
    exact DFunLike.congr_fun hri (t a)

/-- Consequence of Item (3): any space `Q` with `Q → {•}` in `disc2ToPtProp.llp.rlp` is totally
disconnected, compact, and Hausdorff. -/
theorem propConnDisconn_three_properties {Q : Type u} [TopologicalSpace Q]
    (h : disc2ToPtProp.{u}.llp.rlp (toPt (TopCat.of Q))) :
    TotallyDisconnectedSpace Q ∧ CompactSpace Q ∧ T2Space Q := by
  obtain ⟨κ, hret⟩ := propConnDisconn_three.mp h
  have hcomp : CompactSpace Q := hret.compactSpace
  have ht2 : T2Space Q := hret.t2Space
  have htd : TotallyDisconnectedSpace Q := by
    obtain ⟨i, r, hri⟩ := TopologicalSpace.isRetract_iff.mp hret
    have hemb : Topology.IsEmbedding i := TopologicalSpace.isEmbedding_of_comp_eq_id hri
    refine ⟨hemb.isTotallyDisconnected fun t _ ht ↦
      TotallyDisconnectedSpace.isTotallyDisconnected_univ t (subset_univ _) ht⟩
  exact ⟨htd, hcomp, ht2⟩

/-! ### Retraction of Cantor space `ℕ → Disc2` onto nonempty closed subsets -/

private def flipDisc2 : Disc2 → Disc2
  | .a => .b
  | .b => .a

private def hasPrefixExt (S : Set (ℕ → Disc2)) {n : ℕ} (p : Fin n → Disc2) : Prop :=
  ∃ s ∈ S, ∀ i : Fin n, s i.val = p i

private noncomputable def retractPrefix (S : Set (ℕ → Disc2)) (x : ℕ → Disc2) :
    (n : ℕ) → (Fin n → Disc2)
  | 0 => Fin.elim0
  | n + 1 =>
    let _ := Classical.propDecidable
    let p := retractPrefix S x n
    Fin.snoc p (if hasPrefixExt S (Fin.snoc p (x n)) then x n else flipDisc2 (x n))

private noncomputable def cantorRetract (S : Set (ℕ → Disc2)) (x : ℕ → Disc2) (n : ℕ) : Disc2 :=
  retractPrefix S x (n + 1) (Fin.last n)

private lemma retractPrefix_hasExt {S : Set (ℕ → Disc2)} (hS : S.Nonempty) (x : ℕ → Disc2) :
    ∀ n : ℕ, hasPrefixExt S (retractPrefix S x n)
  | 0 => hS.imp fun s hs ↦ ⟨hs, fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
    classical
    obtain ⟨s, hsS, hs⟩ := retractPrefix_hasExt hS x n
    dsimp only [retractPrefix]
    split_ifs with hex
    · exact hex
    · refine ⟨s, hsS, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        have hne : s n ≠ x n := fun heq ↦ hex ⟨s, hsS, fun k ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp [heq]
          · simp [hs j]⟩
        cases hsn : s n <;> cases hxn : x n <;> simp_all [flipDisc2]
      · simp [hs j]

private lemma retractPrefix_eq_cantorRetract (S : Set (ℕ → Disc2)) (x : ℕ → Disc2) :
    ∀ (n : ℕ) (i : Fin n), retractPrefix S x n i = cantorRetract S x i.val
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rfl
    · have hcast : retractPrefix S x (n + 1) j.castSucc = retractPrefix S x n j := by
        dsimp only [retractPrefix]
        exact Fin.snoc_castSucc _ _ j
      rw [hcast]
      exact retractPrefix_eq_cantorRetract S x n j

private lemma cantorRetract_mem {S : Set (ℕ → Disc2)} (hSne : S.Nonempty) (hScl : IsClosed S)
    (x : ℕ → Disc2) : cantorRetract S x ∈ S := by
  have hExt : ∀ n, ∃ s ∈ S, ∀ i : Fin n, s i.val = cantorRetract S x i.val := fun n ↦ by
    obtain ⟨s, hsS, hs⟩ := retractPrefix_hasExt hSne x n
    exact ⟨s, hsS, fun i ↦ (hs i).trans (retractPrefix_eq_cantorRetract S x n i)⟩
  choose s hsS hs using hExt
  have htend : Filter.Tendsto s Filter.atTop (nhds (cantorRetract S x)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    exact (hs n ⟨k, hn⟩).symm
  exact hScl.mem_of_tendsto htend (Filter.Eventually.of_forall hsS)

private lemma retractPrefix_eq_self {S : Set (ℕ → Disc2)} {x : ℕ → Disc2} (hx : x ∈ S) :
    ∀ (n : ℕ) (i : Fin n), retractPrefix S x n i = x i.val
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    classical
    have ih := retractPrefix_eq_self hx n
    have hex : hasPrefixExt S (Fin.snoc (retractPrefix S x n) (x n)) := by
      refine ⟨x, hx, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · simp [ih j]
    dsimp only [retractPrefix]
    split_ifs
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [ih j]

private lemma cantorRetract_eq_self {S : Set (ℕ → Disc2)} {x : ℕ → Disc2} (hx : x ∈ S) :
    cantorRetract S x = x :=
  funext fun n ↦ retractPrefix_eq_self hx (n + 1) (Fin.last n)

private lemma retractPrefix_congr (S : Set (ℕ → Disc2)) {x y : ℕ → Disc2} :
    ∀ n : ℕ, (∀ k < n, x k = y k) → retractPrefix S x n = retractPrefix S y n
  | 0, _ => rfl
  | n + 1, hxy => by
    have ih := retractPrefix_congr S n fun k hk ↦ hxy k (Nat.lt_succ_of_lt hk)
    have hxn : x n = y n := hxy n (Nat.lt_succ_self n)
    dsimp only [retractPrefix]
    rw [ih, hxn]

private lemma continuous_cantorRetract (S : Set (ℕ → Disc2)) :
    Continuous (cantorRetract S) := by
  rw [continuous_pi_iff]
  intro n
  rw [continuous_iff_continuousAt]
  intro x
  refine (continuousAt_const (y := cantorRetract S x n)).congr ?_
  have hU_open : IsOpen {y : ℕ → Disc2 | ∀ k < n + 1, y k = x k} := by
    have heq : {y : ℕ → Disc2 | ∀ k < n + 1, y k = x k} =
        ⋂ k ∈ Finset.range (n + 1), (fun y : ℕ → Disc2 ↦ y k) ⁻¹' {x k} := by
      ext y
      simp [Finset.mem_range]
    rw [heq]
    exact isOpen_biInter_finset fun k _ ↦
      (isOpen_discrete {x k}).preimage (continuous_apply k)
  filter_upwards [hU_open.mem_nhds fun _ _ ↦ rfl] with y hy
  exact congrFun (retractPrefix_congr S (n + 1) fun k hk ↦ (hy k hk).symm) (Fin.last n)

private lemma exists_isClopen_subset_ball_of_compact_totallyDisconnected {Q : Type u}
    [MetricSpace Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (x : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Q, IsClopen U ∧ x ∈ U ∧ U ⊆ Metric.ball x ε := by
  have : TotallySeparatedSpace Q :=
    (totallyDisconnectedSpace_iff_totallySeparatedSpace (X := Q)).mp inferInstance
  let K : Set Q := (Metric.ball x ε)ᶜ
  have hK : IsCompact K := Metric.isOpen_ball.isClosed_compl.isCompact
  have hsep : ∀ y ∈ K, ∃ V : Set Q, IsClopen V ∧ x ∈ V ∧ y ∉ V := fun y hy ↦ by
    have hne : x ≠ y := fun hxy ↦ hy (hxy ▸ Metric.mem_ball_self hε)
    obtain ⟨V, hV, hxV, hyV⟩ := exists_isClopen_of_totally_separated hne
    exact ⟨V, hV, hxV, hyV⟩
  choose V hV hxV hyV using hsep
  have hcov : K ⊆ ⋃ y : K, (V y.1 y.2)ᶜ := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV y hy⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun y : K ↦ (V y.1 y.2)ᶜ)
    (fun y ↦ (hV y.1 y.2).isClosed.isOpen_compl) hcov
  refine ⟨⋂ y ∈ F, V y.1 y.2, ?_, ?_, ?_⟩
  · exact ⟨isClosed_biInter fun y _ ↦ (hV y.1 y.2).isClosed,
      isOpen_biInter_finset fun y _ ↦ (hV y.1 y.2).isOpen⟩
  · simp only [Set.mem_iInter]
    exact fun y _ ↦ hxV y.1 y.2
  · intro z hz
    by_contra hzK
    have hzF := hF hzK
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hzF
    obtain ⟨y, hyF, hzy⟩ := hzF
    exact hzy (Set.mem_iInter₂.mp hz y hyF)

private lemma exists_isClosedEmbedding_cantor {Q : Type u} [TopologicalSpace Q]
    [TopologicalSpace.MetrizableSpace Q] [Nonempty Q] [CompactSpace Q]
    [TotallyDisconnectedSpace Q] :
    ∃ e : Q → (ℕ → Disc2), Topology.IsClosedEmbedding e := by
  classical
  let _ : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric Q
  have hball : ∀ (n : ℕ) (x : Q),
      ∃ U : Set Q, IsClopen U ∧ x ∈ U ∧ U ⊆ Metric.ball x ((1 / 2 : ℝ) ^ (n + 1)) :=
    fun n x ↦ exists_isClopen_subset_ball_of_compact_totallyDisconnected x (by positivity)
  choose U hUcl hxU hUball using hball
  have hfin : ∀ n : ℕ, ∃ s : Finset Q, ∀ y : Q, ∃ x ∈ s, y ∈ U n x := fun n ↦ by
    have hcov : (Set.univ : Set Q) ⊆ ⋃ x : Q, U n x := fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, hxU n y⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (U n) (fun x ↦ (hUcl n x).isOpen) hcov
    refine ⟨s, fun y ↦ ?_⟩
    have hy := hs (Set.mem_univ y)
    simpa only [Set.mem_iUnion, exists_prop] using hy
  choose s hs using hfin
  let ι := Σ n : ℕ, {x : Q // x ∈ s n}
  have : Nonempty ι := by
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    obtain ⟨x, hx, -⟩ := hs 0 q₀
    exact ⟨⟨0, ⟨x, hx⟩⟩⟩
  have : Countable ι := inferInstance
  obtain ⟨φ, hφ⟩ := exists_surjective_nat ι
  let W : ℕ → Set Q := fun k ↦ U (φ k).1 (φ k).2.1
  have hWcl : ∀ k, IsClopen (W k) := fun k ↦ hUcl (φ k).1 (φ k).2.1
  let e : Q → (ℕ → Disc2) := fun q k ↦ clopenToDisc2 (W k) (hWcl k) q
  have hcont : Continuous e := continuous_pi fun k ↦ (clopenToDisc2 (W k) (hWcl k)).continuous
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨z, hzs, hxz⟩ := hs n x
    have hyz : y ∉ U n z := by
      intro hyU
      have hxdist : dist x z < (1 / 2 : ℝ) ^ (n + 1) := hUball n z hxz
      have hydist : dist y z < (1 / 2 : ℝ) ^ (n + 1) := hUball n z hyU
      have htri : dist x y < (1 / 2 : ℝ) ^ n := by
        calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ = dist x z + dist y z := by rw [dist_comm z y]
          _ < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) := add_lt_add hxdist hydist
          _ = (1 / 2 : ℝ) ^ n := by ring
      linarith
    obtain ⟨k, hk⟩ := hφ ⟨n, ⟨z, hzs⟩⟩
    have hWk : W k = U n z := by
      dsimp only [W]
      rw [hk]
    have hek : e x k = e y k := congrFun hxy k
    have hxWk : x ∈ W k := hWk.symm ▸ hxz
    have hyWk : y ∉ W k := hWk.symm ▸ hyz
    have hxa : e x k = Disc2.a := clopenToDisc2_apply_of_mem (hWcl k) hxWk
    have hyb : e y k = Disc2.b := clopenToDisc2_apply_of_not_mem (hWcl k) hyWk
    exact Disc2.noConfusion (hxa.symm.trans (hek.trans hyb))
  exact ⟨e, hcont.isClosedEmbedding hinj⟩

/-- Item (4): a nonempty metrizable space is totally disconnected, compact, and Hausdorff iff
`Q → {•}` lies in `disc2ToPtProp.llp.rlp`. -/
theorem propConnDisconn_four {Q : Type u} [TopologicalSpace Q] [TopologicalSpace.MetrizableSpace Q]
    [Nonempty Q] :
    (TotallyDisconnectedSpace Q ∧ CompactSpace Q ∧ T2Space Q) ↔
      disc2ToPtProp.{u}.llp.rlp (toPt (TopCat.of Q)) := by
  constructor
  · rintro ⟨hTD, hComp, -⟩
    obtain ⟨e, he⟩ := exists_isClosedEmbedding_cantor (Q := Q)
    let S : Set (ℕ → Disc2) := Set.range e
    have hSne : S.Nonempty := Set.range_nonempty e
    have hScl : IsClosed S := he.isClosed_range
    let eHomeo : Q ≃ₜ S := he.isEmbedding.toHomeomorph
    let rS : C(ℕ → Disc2, S) :=
      ⟨fun x ↦ ⟨cantorRetract S x, cantorRetract_mem hSne hScl x⟩,
        (continuous_cantorRetract S).subtype_mk _⟩
    let rQ : C(ℕ → Disc2, Q) := (⟨eHomeo.symm, eHomeo.symm.continuous⟩ : C(S, Q)).comp rS
    have hret_cantor : TopologicalSpace.IsRetract Q (ℕ → Disc2) := by
      rw [TopologicalSpace.isRetract_iff]
      refine ⟨⟨e, he.continuous⟩, rQ, ?_⟩
      ext q
      change eHomeo.symm ⟨cantorRetract S (e q), _⟩ = q
      have hself : cantorRetract S (e q) = e q := cantorRetract_eq_self ⟨q, rfl⟩
      have hsub : (⟨cantorRetract S (e q), cantorRetract_mem hSne hScl (e q)⟩ : S) = eHomeo q :=
        Subtype.ext hself
      rw [hsub]
      exact eHomeo.symm_apply_apply q
    let hCantorEquiv : (ℕ → Disc2) ≃ₜ (ULift.{u} ℕ → ULift.{u} Disc2) :=
      Homeomorph.piCongr Equiv.ulift.symm fun _ ↦ Homeomorph.ulift.symm
    have hret_ulift : TopologicalSpace.IsRetract Q (ULift.{u} ℕ → ULift.{u} Disc2) :=
      hret_cantor.trans (TopologicalSpace.IsRetract.of_homeomorph hCantorEquiv)
    exact propConnDisconn_three.mpr ⟨ULift.{u} ℕ, hret_ulift⟩
  · exact propConnDisconn_three_properties

/-- Counterexample to the literal unguarded statement of Proposition `propConnDisconn` (4)
(§2.3.1, `YetAnotherNotAgain.tex:2834-2837`) when `Q` may be empty: `PEmpty` is metrizable,
totally disconnected, compact, and Hausdorff, yet `PEmpty → {•}` does not lie in
`{a, b} → {•}^{lr}`. -/
theorem propConnDisconn_four_counterexample_empty :
    TopologicalSpace.MetrizableSpace PEmpty.{u + 1} ∧
      TotallyDisconnectedSpace PEmpty.{u + 1} ∧
      CompactSpace PEmpty.{u + 1} ∧
      T2Space PEmpty.{u + 1} ∧
      ¬ disc2ToPtProp.{u}.llp.rlp (toPt (TopCat.of PEmpty.{u + 1})) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hrlp ↦ ?_⟩
  obtain ⟨κ, hret⟩ := propConnDisconn_three.mp hrlp
  obtain ⟨_, r, _⟩ := TopologicalSpace.isRetract_iff.mp hret
  exact PEmpty.elim (r (fun _ ↦ ULift.up Disc2.a))

/-- Item (5): every continuous map `f : X ⟶ Y` in `TopCat.{u}` factors as `fl ≫ flr` with
`fl ∈ disc2ToPtProp.llp` and `flr ∈ disc2ToPtProp.llp.rlp`. -/
theorem propConnDisconn_five {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∃ (Q : TopCat.{u}) (fl : X ⟶ Q) (flr : Q ⟶ Y),
      fl ≫ flr = f ∧ disc2ToPtProp.{u}.llp fl ∧ disc2ToPtProp.{u}.llp.rlp flr := by
  let κ : Type u := C(X, ULift.{u} Disc2)
  let I : TopCat.{u} := TopCat.of (κ → ULift.{u} Disc2)
  let Q : TopCat.{u} := TopCat.of (I × Y)
  let fl : X ⟶ Q :=
    TopCat.ofHom ⟨fun x ↦ (fun g ↦ g x, f x),
      (continuous_pi fun g ↦ g.continuous).prodMk f.hom.continuous⟩
  let flr : Q ⟶ Y := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  have hI_rlp : disc2ToPtProp.{u}.llp.rlp (toPt I) :=
    propConnDisconn_three.mpr ⟨κ, TopologicalSpace.IsRetract.refl _⟩
  refine ⟨Q, fl, flr, ?_, ?_, ?_⟩
  · ext x; rfl
  · rw [llp_disc2ToPtProp_iff, toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff]
    intro t
    exact ⟨TopCat.ofHom ⟨fun p ↦ p.1 t.hom, (continuous_apply t.hom).comp continuous_fst⟩,
      fun _ ↦ rfl⟩
  · intro A B g hg
    rw [hasLiftingProperty_topCat_iff]
    intro t b hsq
    have hliftI := (hasLiftingProperty_toPt_iff g).mp (hI_rlp g hg)
    let tI : A ⟶ I := TopCat.ofHom ⟨fun a ↦ (t a).1, continuous_fst.comp t.hom.continuous⟩
    obtain ⟨u, hu⟩ := hliftI tI
    refine ⟨TopCat.ofHom ⟨fun y ↦ (u y, b y), u.hom.continuous.prodMk b.hom.continuous⟩,
      fun a ↦ ?_, fun _ ↦ rfl⟩
    exact Prod.ext (hu a) (hsq a).symm

end Papers.arxiv_2409_20464
