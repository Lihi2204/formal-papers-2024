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

public import Papers.arxiv_2409_20464.Defs
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Basic

/-!
# Connected Components and Quotients via Lifting Properties

This module formalizes Section 2.4 of arXiv:2409.20464, characterizing quotient maps
(`PropQuotientl`), the `T₁` separation axiom (`propTone` and its quotient corollary),
connected fibres (`ConnTOfibresl`), totally disconnected spaces (`lem:totDisc`), and the
Bourbaki connected-components factorization (`prop9`) as `(P₁^l, P₁^{lr})` and `(P₂^l, P₂^{lr})`
lifting factorizations in `TopCat`, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology Set

universe u

/-! ### Private classifying-map constructors for `Sierp` and `Lambda3` -/

private def toSierpOfIsOpen {A : TopCat.{u}} {U : Set A} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) : A ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun a ↦ ULift.up (if a ∈ U then Sierp.o else Sierp.c), by
    refine continuous_uliftUp.comp ((continuous_to_sierp_iff _).mpr ?_)
    have hpre : (fun a : A ↦ if a ∈ U then Sierp.o else Sierp.c) ⁻¹' {Sierp.o} = U := by
      ext a
      by_cases ha : a ∈ U <;> simp [ha]
    rwa [hpre]⟩

private lemma toSierpOfIsOpen_apply {A : TopCat.{u}} {U : Set A} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) (a : A) :
    toSierpOfIsOpen hU a = ULift.up (if a ∈ U then Sierp.o else Sierp.c) :=
  rfl

private def toSierpOfIsClosed {A : TopCat.{u}} {F : Set A} [DecidablePred (· ∈ F)]
    (hF : IsClosed F) : A ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun a ↦ ULift.up (if a ∈ F then Sierp.c else Sierp.o), by
    refine continuous_uliftUp.comp ((continuous_to_sierp_iff_isClosed _).mpr ?_)
    have hpre : (fun a : A ↦ if a ∈ F then Sierp.c else Sierp.o) ⁻¹' {Sierp.c} = F := by
      ext a
      by_cases ha : a ∈ F <;> simp [ha]
    rwa [hpre]⟩

private lemma toSierpOfIsClosed_apply {A : TopCat.{u}} {F : Set A} [DecidablePred (· ∈ F)]
    (hF : IsClosed F) (a : A) :
    toSierpOfIsClosed hF a = ULift.up (if a ∈ F then Sierp.c else Sierp.o) :=
  rfl

private def toLambda3OfDisjointClosed {A : TopCat.{u}} {F₁ F₂ : Set A}
    [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂) : A ⟶ lambda3Top.{u} :=
  TopCat.ofHom ⟨fun a ↦ ULift.up (if a ∈ F₁ then Lambda3.a
      else if a ∈ F₂ then Lambda3.b else Lambda3.u), by
    refine continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)
    · have hpre : (fun a : A ↦ if a ∈ F₁ then Lambda3.a
          else if a ∈ F₂ then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.a} = F₁ := by
        ext a
        by_cases h1 : a ∈ F₁ <;> by_cases h2 : a ∈ F₂ <;> simp [h1, h2]
      rwa [hpre]
    · have hpre : (fun a : A ↦ if a ∈ F₁ then Lambda3.a
          else if a ∈ F₂ then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.b} = F₂ := by
        ext a
        by_cases h1 : a ∈ F₁
        · have h2 : a ∉ F₂ := Set.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · by_cases h2 : a ∈ F₂ <;> simp [h1, h2]
      rwa [hpre]⟩

private lemma toLambda3OfDisjointClosed_apply {A : TopCat.{u}} {F₁ F₂ : Set A}
    [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂) (a : A) :
    toLambda3OfDisjointClosed hF₁ hF₂ hdisj a =
      ULift.up (if a ∈ F₁ then Lambda3.a else if a ∈ F₂ then Lambda3.b else Lambda3.u) :=
  rfl

/-! ### Quotient maps via left lifting properties (`PropQuotientl`) -/

/-- A continuous map `f : A ⟶ B` has the left lifting property against `{a} → {a ↔ b}` if and
only if `f` is surjective. -/
theorem hasLiftingProperty_ptToIndisc2_iff_surjective {A B : TopCat.{u}} (f : A ⟶ B) :
    HasLiftingProperty f ptToIndisc2.{u} ↔ Function.Surjective f := by
  classical
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h y
    let t : A ⟶ ptTop.{u} := toPt A
    let b : B ⟶ indisc2Top.{u} :=
      TopCat.ofHom ⟨fun z ↦ ULift.up (if z ∈ Set.range f then Indisc2.a else Indisc2.b),
        continuous_uliftUp.comp continuous_top⟩
    obtain ⟨l, -, hr⟩ := h t b fun a ↦ by
      rw [ptToIndisc2_apply]
      change ULift.up Indisc2.a =
        ULift.up (if f a ∈ Set.range f then Indisc2.a else Indisc2.b)
      simp
    have hy := hr y
    rw [ptToIndisc2_apply] at hy
    change ULift.up Indisc2.a =
      ULift.up (if y ∈ Set.range f then Indisc2.a else Indisc2.b) at hy
    by_contra hny
    simp [hny] at hy
  · intro hsurj t b hsq
    refine ⟨toPt B, fun a ↦ by cases t a; rfl, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hsurj y
    rw [ptToIndisc2_apply]
    have ha := hsq a
    rw [ptToIndisc2_apply] at ha
    exact ha

/-- A continuous map `f : A ⟶ B` has the left lifting property against `{o → c} → {o ↔ c}` if
and only if a subset of `B` is open whenever its preimage is open. -/
theorem hasLiftingProperty_sierpToIndisc2_iff_isOpen_preimage {A B : TopCat.{u}} (f : A ⟶ B) :
    HasLiftingProperty f sierpToIndisc2.{u} ↔ ∀ Z : Set B, IsOpen Z ↔ IsOpen (f ⁻¹' Z) := by
  classical
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h Z
    refine ⟨fun hZ ↦ hZ.preimage f.hom.continuous, fun hfZ ↦ ?_⟩
    let t : A ⟶ sierpTop.{u} := toSierpOfIsOpen hfZ
    let b : B ⟶ indisc2Top.{u} :=
      TopCat.ofHom ⟨fun y ↦ ULift.up (if y ∈ Z then Indisc2.a else Indisc2.b),
        continuous_uliftUp.comp continuous_top⟩
    obtain ⟨l, -, hr⟩ := h t b fun a ↦ by
      rw [sierpToIndisc2_apply]
      change ULift.up (match (toSierpOfIsOpen hfZ a).down with
        | .o => Indisc2.a | .c => Indisc2.b) = b (f a)
      rw [toSierpOfIsOpen_apply]
      by_cases ha : f a ∈ Z <;> simp [b, ha]
    have hZeq : Z = (fun y : B ↦ (l y).down) ⁻¹' {Sierp.o} := by
      ext y
      have hy := hr y
      rw [sierpToIndisc2_apply] at hy
      have hy' := congrArg ULift.down hy
      change (match (l y).down with | .o => Indisc2.a | .c => Indisc2.b) =
        (if y ∈ Z then Indisc2.a else Indisc2.b) at hy'
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases hl : (l y).down <;> by_cases hmem : y ∈ Z <;> simp [hl, hmem] at hy' ⊢
    rw [hZeq]
    exact (continuous_to_sierp_iff _).mp (continuous_uliftDown.comp l.hom.continuous)
  · intro hopen t b hsq
    let Z : Set B := {y : B | (b y).down = Indisc2.a}
    have hfZ : f ⁻¹' Z = (fun a : A ↦ (t a).down) ⁻¹' {Sierp.o} := by
      ext a
      have ha := hsq a
      rw [sierpToIndisc2_apply] at ha
      have ha' := congrArg ULift.down ha
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Z]
      cases ht : (t a).down <;> simp [ht] at ha' ⊢ <;> simp [← ha']
    have hZ_open : IsOpen Z := by
      rw [hopen Z, hfZ]
      exact (continuous_to_sierp_iff _).mp (continuous_uliftDown.comp t.hom.continuous)
    refine ⟨toSierpOfIsOpen hZ_open, fun a ↦ ?_, fun y ↦ ?_⟩
    · have ha := hsq a
      rw [sierpToIndisc2_apply] at ha
      have ha' := congrArg ULift.down ha
      rw [toSierpOfIsOpen_apply]
      apply ULift.ext
      change (if f a ∈ Z then Sierp.o else Sierp.c) = (t a).down
      simp only [Z, Set.mem_ofPred_eq]
      cases ht : (t a).down <;> simp [ht] at ha' ⊢ <;> simp [← ha']
    · rw [sierpToIndisc2_apply, toSierpOfIsOpen_apply]
      apply ULift.ext
      change (match (if y ∈ Z then Sierp.o else Sierp.c) with
        | .o => Indisc2.a | .c => Indisc2.b) = (b y).down
      split_ifs with h
      · exact h.symm
      · cases hb : (b y).down
        · exact False.elim (h hb)
        · rfl

/-- If `f : A ⟶ B` has the left lifting property against `{o → c} → {o ↔ c}`, then the range of
`f` is both open and closed in `B`. -/
theorem isClopen_range_of_hasLiftingProperty_sierpToIndisc2 {A B : TopCat.{u}} {f : A ⟶ B}
    (hf : HasLiftingProperty f sierpToIndisc2.{u}) : IsClopen (Set.range f) := by
  have hopen := (hasLiftingProperty_sierpToIndisc2_iff_isOpen_preimage f).mp hf
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, hopen]
    have hpre : f ⁻¹' (Set.range f)ᶜ = ∅ := by ext a; simp
    rw [hpre]
    exact isOpen_empty
  · rw [hopen]
    have hpre : f ⁻¹' Set.range f = Set.univ := by ext a; simp
    rw [hpre]
    exact isOpen_univ

/-- The generating class `{{a} → {a ↔ b}, {o → c} → {o ↔ c}}` for quotient maps in `TopCat`. -/
def quotientGenProp : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ ptToIndisc2.{u}) ⊔
    MorphismProperty.ofHoms (fun _ : Unit ↦ sierpToIndisc2.{u})

lemma quotientGenProp_def :
    quotientGenProp.{u} =
      MorphismProperty.ofHoms (fun _ : Unit ↦ ptToIndisc2.{u}) ⊔
        MorphismProperty.ofHoms (fun _ : Unit ↦ sierpToIndisc2.{u}) := by
  rfl

@[simp]
lemma llp_quotientGenProp_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    quotientGenProp.{u}.llp f ↔
      HasLiftingProperty f ptToIndisc2.{u} ∧ HasLiftingProperty f sierpToIndisc2.{u} := by
  constructor
  · intro h
    exact ⟨h _ (Or.inl (MorphismProperty.ofHoms.mk ())),
      h _ (Or.inr (MorphismProperty.ofHoms.mk ()))⟩
  · rintro ⟨h1, h2⟩ _ _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact h1
    · exact h2

/-- A morphism in `TopCat` lies in the left lifting class of `quotientGenProp` if and only if it
is a quotient map. -/
theorem mem_llp_quotientGenProp_iff_isQuotientMap {A B : TopCat.{u}} (f : A ⟶ B) :
    quotientGenProp.{u}.llp f ↔ Topology.IsQuotientMap f := by
  rw [llp_quotientGenProp_iff, hasLiftingProperty_ptToIndisc2_iff_surjective,
    hasLiftingProperty_sierpToIndisc2_iff_isOpen_preimage, Topology.isQuotientMap_iff,
    Topology.isCoinducing_iff]
  exact ⟨fun ⟨hsurj, hopen⟩ ↦ ⟨fun s ↦ (hopen s).symm, hsurj⟩,
    fun ⟨hopen, hsurj⟩ ↦ ⟨hsurj, fun s ↦ (hopen s).symm⟩⟩

/-! ### Separation axiom `T₁` via lifting against Sierpiński space (`propTone`) -/

/-- A topological space `X` is `T₁` if and only if `({o → c} → {•}) ⋧ (X → {•})`. -/
theorem hasLiftingProperty_sierpToPt_iff_t1Space (X : TopCat.{u}) :
    HasLiftingProperty sierpToPt.{u} (toPt X) ↔ T1Space X := by
  rw [hasLiftingProperty_toPt_iff]
  constructor
  · intro h
    refine T1Space.mk fun y ↦ ?_
    have hcl : closure ({y} : Set X) = {y} := by
      refine Set.Subset.antisymm ?_ subset_closure
      intro x hx
      let f₀ : Sierp → X := fun s ↦ match s with | .o => y | .c => x
      let t : sierpTop.{u} ⟶ X :=
        TopCat.ofHom ⟨f₀ ∘ ULift.down,
          ((continuous_from_sierp_iff f₀).mpr hx).comp continuous_uliftDown⟩
      obtain ⟨l, hl⟩ := h t
      have ho := hl (ULift.up Sierp.o)
      have hc := hl (ULift.up Sierp.c)
      rw [sierpToPt_apply] at ho hc
      exact hc.symm.trans ho
    rw [← hcl]
    exact isClosed_closure
  · intro _ t
    have hcont : Continuous (fun s : Sierp ↦ t (ULift.up s)) :=
      t.hom.continuous.comp continuous_uliftUp
    have hmem : t (ULift.up Sierp.c) ∈ closure ({t (ULift.up Sierp.o)} : Set X) :=
      (continuous_from_sierp_iff _).mp hcont
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    refine ⟨TopCat.ofHom ⟨fun _ ↦ t (ULift.up Sierp.o), continuous_const⟩, fun ⟨s⟩ ↦ ?_⟩
    cases s
    · rfl
    · exact hmem.symm

/-- An equivalence relation on `X` has closed equivalence classes if and only if the quotient space
is `T₁`, equivalently `({o → c} → {•}) ⋧ (Quotient s → {•})`. -/
theorem t1Space_quotient_iff_closed_classes {X : Type u} [TopologicalSpace X] (s : Setoid X) :
    (∀ x : X, IsClosed {y : X | s.r x y}) ↔
      T1Space (Quotient s) ∧
        HasLiftingProperty sierpToPt.{u} (toPt (TopCat.of (Quotient s))) := by
  have hiff : T1Space (Quotient s) ↔
      HasLiftingProperty sierpToPt.{u} (toPt (TopCat.of (Quotient s))) :=
    (hasLiftingProperty_sierpToPt_iff_t1Space (TopCat.of (Quotient s))).symm
  rw [← hiff, and_self]
  have hpre : ∀ x : X,
      Quotient.mk' ⁻¹' ({Quotient.mk s x} : Set (Quotient s)) = {y : X | s.r x y} := by
    intro x
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    change Quotient.mk s y = Quotient.mk s x ↔ s.r x y
    rw [Quotient.eq]
    exact ⟨fun hxy ↦ s.symm hxy, fun hxy ↦ s.symm hxy⟩
  constructor
  · intro h
    refine T1Space.mk fun q ↦ ?_
    induction q using Quotient.inductionOn with
    | h x =>
      rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage, hpre x]
      exact h x
  · intro _ x
    have hcl : IsClosed ({Quotient.mk s x} : Set (Quotient s)) := isClosed_singleton
    rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage, hpre x] at hcl
    exact hcl

/-! ### Connected fibres via lifting against `Λ → Sierp` (`ConnTOfibresl`) -/

/-- Without assuming `T₁` on the codomain, lifting against `Λ → Sierp` implies that the preimage
of the closure of every point is preconnected. -/
theorem isPreconnected_preimage_closure_singleton_of_hasLiftingProperty_lambda3ToSierp
    {A B : TopCat.{u}} {f : A ⟶ B} (hf : HasLiftingProperty f lambda3ToSierp.{u}) (b : B) :
    IsPreconnected (f ⁻¹' closure ({b} : Set B)) := by
  classical
  set Z : Set B := closure ({b} : Set B)
  set W : Set A := f ⁻¹' Z
  have hW_closed : IsClosed W := isClosed_closure.preimage f.hom.continuous
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hW_closed]
  intro F₁ F₂ hF₁ hF₂ hsub hdisj
  let W₁ : Set A := W ∩ F₁
  let W₂ : Set A := W ∩ F₂
  have hW₁₂_disj : Disjoint W₁ W₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1.2 h2.2
  let t : A ⟶ lambda3Top.{u} :=
    toLambda3OfDisjointClosed (hW_closed.inter hF₁) (hW_closed.inter hF₂) hW₁₂_disj
  let g : B ⟶ sierpTop.{u} := toSierpOfIsClosed (F := Z) isClosed_closure
  have hsq : ∀ a : A, lambda3ToSierp.{u} (t a) = g (f a) := by
    intro a
    rw [lambda3ToSierp_apply]
    change ULift.up (match (toLambda3OfDisjointClosed (hW_closed.inter hF₁)
      (hW_closed.inter hF₂) hW₁₂_disj a).down with | .u => .o | .a => .c | .b => .c) =
      toSierpOfIsClosed (F := Z) isClosed_closure (f a)
    rw [toLambda3OfDisjointClosed_apply, toSierpOfIsClosed_apply]
    split_ifs with h1 hZ1 h2 hZ2 hZ3
    · rfl
    · exact False.elim (hZ1 h1.1)
    · rfl
    · exact False.elim (hZ2 h2.1)
    · exfalso
      rcases hsub hZ3 with hF1 | hF2
      · exact h1 ⟨hZ3, hF1⟩
      · exact h2 ⟨hZ3, hF2⟩
    · rfl
  obtain ⟨l, hl1, hl2⟩ := (hasLiftingProperty_topCat_iff f lambda3ToSierp.{u}).mp hf t g hsq
  have hl_cont : Continuous (fun y : B ↦ (l y).down) :=
    continuous_uliftDown.comp l.hom.continuous
  have hZ₁_closed : IsClosed ((fun y : B ↦ (l y).down) ⁻¹' {Lambda3.a}) :=
    ((continuous_to_lambda3_iff _).mp hl_cont).1
  have hZ₂_closed : IsClosed ((fun y : B ↦ (l y).down) ⁻¹' {Lambda3.b}) :=
    ((continuous_to_lambda3_iff _).mp hl_cont).2
  have hlb := hl2 b
  rw [lambda3ToSierp_apply] at hlb
  have hlb' := congrArg ULift.down hlb
  have hbZ : b ∈ Z := subset_closure (Set.mem_singleton b)
  rw [show (g b).down = if b ∈ Z then Sierp.c else Sierp.o from
    congrArg ULift.down (toSierpOfIsClosed_apply _ b)] at hlb'
  rw [ite_eq_left_iff.mpr fun h ↦ (h hbZ).elim] at hlb'
  cases hcases : (l b).down
  · left
    have hsubZ : Z ⊆ (fun y : B ↦ (l y).down) ⁻¹' {Lambda3.a} :=
      closure_minimal (Set.singleton_subset_iff.mpr hcases) hZ₁_closed
    intro a haW
    rcases hsub haW with ha1 | ha2
    · exact ha1
    · exfalso
      have h1 : (l (f a)).down = Lambda3.a := hsubZ haW
      have h2 := congrArg ULift.down (hl1 a)
      rw [show (t a).down = if a ∈ W₁ then Lambda3.a
        else if a ∈ W₂ then Lambda3.b else Lambda3.u from
        congrArg ULift.down (toLambda3OfDisjointClosed_apply _ _ _ a)] at h2
      have ha1' : a ∉ W₁ := fun h ↦ Set.disjoint_left.mp hdisj h.2 ha2
      have hW2a : a ∈ W₂ := ⟨haW, ha2⟩
      have h2' : (l (f a)).down = Lambda3.b := by simpa [ha1', hW2a] using h2
      rw [h1] at h2'
      exact Lambda3.noConfusion h2'
  · simp [hcases] at hlb'
  · right
    have hsubZ : Z ⊆ (fun y : B ↦ (l y).down) ⁻¹' {Lambda3.b} :=
      closure_minimal (Set.singleton_subset_iff.mpr hcases) hZ₂_closed
    intro a haW
    rcases hsub haW with ha1 | ha2
    · exfalso
      have h1 : (l (f a)).down = Lambda3.b := hsubZ haW
      have h2 := congrArg ULift.down (hl1 a)
      rw [show (t a).down = if a ∈ W₁ then Lambda3.a
        else if a ∈ W₂ then Lambda3.b else Lambda3.u from
        congrArg ULift.down (toLambda3OfDisjointClosed_apply _ _ _ a)] at h2
      have hW1a : a ∈ W₁ := ⟨haW, ha1⟩
      have h2' : (l (f a)).down = Lambda3.a := by simpa [hW1a] using h2
      rw [h1] at h2'
      exact Lambda3.noConfusion h2'
    · exact ha2

/-- Over a `T₁` codomain, a quotient map has the left lifting property against `Λ → Sierp` if and
only if all of its fibres are connected. -/
theorem hasLiftingProperty_lambda3ToSierp_iff_connected_fibres
    {A B : TopCat.{u}} [T1Space B] {f : A ⟶ B} (hf : Topology.IsQuotientMap f) :
    HasLiftingProperty f lambda3ToSierp.{u} ↔ ∀ b : B, IsConnected (f ⁻¹' {b}) := by
  classical
  constructor
  · intro hlp b
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hf.surjective b
      exact ⟨a, ha⟩
    · have hpre :=
        isPreconnected_preimage_closure_singleton_of_hasLiftingProperty_lambda3ToSierp hlp b
      rwa [isClosed_singleton.closure_eq] at hpre
  · intro hconn
    rw [hasLiftingProperty_topCat_iff]
    intro t g hsq
    let T₁ : Set A := (fun a : A ↦ (t a).down) ⁻¹' {Lambda3.a}
    let T₂ : Set A := (fun a : A ↦ (t a).down) ⁻¹' {Lambda3.b}
    have ht_cont : Continuous (fun a : A ↦ (t a).down) :=
      continuous_uliftDown.comp t.hom.continuous
    have hT₁_closed : IsClosed T₁ := ((continuous_to_lambda3_iff _).mp ht_cont).1
    have hT₂_closed : IsClosed T₂ := ((continuous_to_lambda3_iff _).mp ht_cont).2
    have hT₁₂_disj : Disjoint T₁ T₂ :=
      Set.disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [T₁, T₂, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
        rw [h1] at h2
        exact Lambda3.noConfusion h2
    let Z : Set B := (fun y : B ↦ (g y).down) ⁻¹' {Sierp.c}
    have hfZ : f ⁻¹' Z = T₁ ∪ T₂ := by
      ext a
      have ha := hsq a
      rw [lambda3ToSierp_apply] at ha
      have ha' := congrArg ULift.down ha
      simp only [Z, T₁, T₂, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
      cases ht : (t a).down <;> simp [ht] at ha' ⊢ <;> simp [← ha']
    have hfibre_split : ∀ y ∈ Z, f ⁻¹' {y} ⊆ T₁ ∨ f ⁻¹' {y} ⊆ T₂ := by
      intro y hy
      have hsub : f ⁻¹' {y} ⊆ T₁ ∪ T₂ := by
        intro a ha
        have : a ∈ f ⁻¹' Z := by simp only [Set.mem_preimage] at ha ⊢; rwa [ha]
        rwa [hfZ] at this
      have hclosed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage f.hom.continuous
      exact (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed).mp
        (hconn y).isPreconnected T₁ T₂ hT₁_closed hT₂_closed hsub hT₁₂_disj
    let Z₁ : Set B := f '' T₁
    let Z₂ : Set B := f '' T₂
    have hfZ₁ : f ⁻¹' Z₁ = T₁ := by
      ext a
      refine ⟨?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
      rintro ⟨a', ha', hfa⟩
      have hyZ : f a ∈ Z := by
        have : a' ∈ f ⁻¹' Z := by rw [hfZ]; exact Or.inl ha'
        simpa [hfa] using this
      rcases hfibre_split (f a) hyZ with h1 | h2
      · exact h1 rfl
      · exact False.elim (Set.disjoint_left.mp hT₁₂_disj ha' (h2 hfa))
    have hfZ₂ : f ⁻¹' Z₂ = T₂ := by
      ext a
      refine ⟨?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
      rintro ⟨a', ha', hfa⟩
      have hyZ : f a ∈ Z := by
        have : a' ∈ f ⁻¹' Z := by rw [hfZ]; exact Or.inr ha'
        simpa [hfa] using this
      rcases hfibre_split (f a) hyZ with h1 | h2
      · exact False.elim (Set.disjoint_left.mp hT₁₂_disj (h1 hfa) ha')
      · exact h2 rfl
    have hZ₁_closed : IsClosed Z₁ := by rw [← hf.isClosed_preimage, hfZ₁]; exact hT₁_closed
    have hZ₂_closed : IsClosed Z₂ := by rw [← hf.isClosed_preimage, hfZ₂]; exact hT₂_closed
    have hZ₁₂_disj : Disjoint Z₁ Z₂ :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        obtain ⟨a, rfl⟩ := hf.surjective y
        have ha1 : a ∈ T₁ := by rw [← hfZ₁]; exact hy1
        have ha2 : a ∈ T₂ := by rw [← hfZ₂]; exact hy2
        exact Set.disjoint_left.mp hT₁₂_disj ha1 ha2
    refine ⟨toLambda3OfDisjointClosed hZ₁_closed hZ₂_closed hZ₁₂_disj, fun a ↦ ?_, fun y ↦ ?_⟩
    · rw [toLambda3OfDisjointClosed_apply]
      apply ULift.ext
      change (if f a ∈ Z₁ then Lambda3.a else if f a ∈ Z₂ then Lambda3.b else Lambda3.u) =
        (t a).down
      have h1 : f a ∈ Z₁ ↔ (t a).down = Lambda3.a := by change a ∈ f ⁻¹' Z₁ ↔ a ∈ T₁; rw [hfZ₁]
      have h2 : f a ∈ Z₂ ↔ (t a).down = Lambda3.b := by change a ∈ f ⁻¹' Z₂ ↔ a ∈ T₂; rw [hfZ₂]
      cases ht : (t a).down <;> simp [h1, h2, ht]
    · obtain ⟨a, rfl⟩ := hf.surjective y
      have h1 : f a ∈ Z₁ ↔ (t a).down = Lambda3.a := by change a ∈ f ⁻¹' Z₁ ↔ a ∈ T₁; rw [hfZ₁]
      have h2 : f a ∈ Z₂ ↔ (t a).down = Lambda3.b := by change a ∈ f ⁻¹' Z₂ ↔ a ∈ T₂; rw [hfZ₂]
      have ha := hsq a
      rw [lambda3ToSierp_apply] at ha
      have ha' := congrArg ULift.down ha
      rw [lambda3ToSierp_apply, toLambda3OfDisjointClosed_apply]
      apply ULift.ext
      change (match (if f a ∈ Z₁ then Lambda3.a
        else if f a ∈ Z₂ then Lambda3.b else Lambda3.u) with
        | .u => Sierp.o | .a => Sierp.c | .b => Sierp.c) = (g (f a)).down
      cases ht : (t a).down
      · simpa [h1, ht] using ha'
      · simpa [h1, h2, ht] using ha'
      · simpa [h1, h2, ht] using ha'

/-! ### Classes `P₁` and `P₂` and equivalence `P₁^l = P₂^l` (`prop9`) -/

/-- The three-morphism class `P₁` consisting of `{a} → {a ↔ b}`, `{o → c} → {o ↔ c}`, and
`Λ → Sierp`. -/
def prop9ClassP1 : MorphismProperty TopCat.{u} :=
  quotientGenProp.{u} ⊔ MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToSierp.{u})

lemma prop9ClassP1_def :
    prop9ClassP1.{u} =
      quotientGenProp.{u} ⊔ MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToSierp.{u}) := by
  rfl

/-- The singleton class `P₂` consisting of `Λ → {u ↔ (a = b) ↔ x}`. -/
def prop9ClassP2 : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToIndisc3.{u})

lemma prop9ClassP2_def :
    prop9ClassP2.{u} = MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToIndisc3.{u}) := by
  rfl

@[simp]
lemma llp_prop9ClassP1_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    prop9ClassP1.{u}.llp f ↔
      HasLiftingProperty f ptToIndisc2.{u} ∧
      HasLiftingProperty f sierpToIndisc2.{u} ∧
      HasLiftingProperty f lambda3ToSierp.{u} := by
  constructor
  · intro h
    exact ⟨h _ (Or.inl (Or.inl (MorphismProperty.ofHoms.mk ()))),
      h _ (Or.inl (Or.inr (MorphismProperty.ofHoms.mk ()))),
      h _ (Or.inr (MorphismProperty.ofHoms.mk ()))⟩
  · rintro ⟨h1, h2, h3⟩ _ _ _ ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    · exact h1
    · exact h2
    · exact h3

@[simp]
lemma llp_prop9ClassP2_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    prop9ClassP2.{u}.llp f ↔ HasLiftingProperty f lambda3ToIndisc3.{u} := by
  constructor
  · intro h
    exact h _ (MorphismProperty.ofHoms.mk ())
  · intro h _ _ _ hg
    rcases hg with ⟨⟨⟩⟩
    exact h

/-- Inclusion `{a ↔ b} → {u ↔ c ↔ x}` sending `a ↦ u` and `b ↦ c`. -/
private def indisc2ToIndisc3 : indisc2Top.{u} ⟶ indisc3Top.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (match x.down with | .a => .u | .b => .c),
    continuous_uliftUp.comp continuous_top⟩

private lemma indisc2ToIndisc3_apply (x : indisc2Top.{u}) :
    indisc2ToIndisc3 x = ULift.up (match x.down with | .a => .u | .b => .c) :=
  rfl

private lemma lambda3ToIndisc3_eq_comp :
    lambda3ToIndisc3.{u} = lambda3ToSierp.{u} ≫ sierpToIndisc2.{u} ≫ indisc2ToIndisc3.{u} := by
  apply ConcreteCategory.hom_ext
  intro ⟨z⟩
  change lambda3ToIndisc3.{u} (ULift.up z) =
    indisc2ToIndisc3.{u} (sierpToIndisc2.{u} (lambda3ToSierp.{u} (ULift.up z)))
  rw [lambda3ToIndisc3_apply, lambda3ToSierp_apply, sierpToIndisc2_apply, indisc2ToIndisc3_apply]
  cases z <;> rfl

private lemma hasLiftingProperty_indisc2ToIndisc3_of_ptToIndisc2
    {A B : TopCat.{u}} {f : A ⟶ B} (hf : HasLiftingProperty f ptToIndisc2.{u}) :
    HasLiftingProperty f indisc2ToIndisc3.{u} := by
  let qX : indisc2Top.{u} ⟶ ptTop.{u} := toPt indisc2Top.{u}
  let qY : indisc3Top.{u} ⟶ indisc2Top.{u} :=
    TopCat.ofHom ⟨fun y ↦ ULift.up (match y.down with | .u => .a | .c => .a | .x => .b),
      continuous_uliftUp.comp continuous_top⟩
  refine hasLiftingProperty_of_pullback_right qX qY (fun Z u v hcomm ↦ ?_) ?_ ?_ hf
  · refine ⟨TopCat.ofHom ⟨fun z ↦ ULift.up (match (v z).down with | .u => .a | _ => .b),
        continuous_uliftUp.comp continuous_top⟩, fun z ↦ by cases u z; rfl,
      fun z ↦ ?_⟩
    have hz := hcomm z
    rw [ptToIndisc2_apply] at hz
    have hz' := congrArg ULift.down hz
    rw [indisc2ToIndisc3_apply]
    apply ULift.ext
    cases hv : (v z).down
    · simp [hv]
    · simp [hv]
    · simp [qY, hv] at hz'
  · intro ⟨x₁⟩ ⟨x₂⟩ _ h
    rw [indisc2ToIndisc3_apply, indisc2ToIndisc3_apply] at h
    have h' := congrArg ULift.down h
    cases x₁ <;> cases x₂ <;> simp at h' ⊢
  · intro ⟨x⟩
    rw [ptToIndisc2_apply, indisc2ToIndisc3_apply]
    cases x <;> rfl

/-- The left lifting classes of `P₁` and `P₂` coincide: `P₁^l = P₂^l`. -/
theorem llp_prop9ClassP1_eq_llp_prop9ClassP2 :
    prop9ClassP1.{u}.llp = prop9ClassP2.{u}.llp := by
  ext A B f
  rw [llp_prop9ClassP1_iff, llp_prop9ClassP2_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hj : HasLiftingProperty f indisc2ToIndisc3.{u} :=
      hasLiftingProperty_indisc2ToIndisc3_of_ptToIndisc2 h1
    rw [lambda3ToIndisc3_eq_comp]
    infer_instance
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · -- `ptToIndisc2` is a retract of `lambda3ToIndisc3`.
      let iX : ptTop.{u} ⟶ lambda3Top.{u} :=
        TopCat.ofHom ⟨fun _ ↦ ULift.up Lambda3.u, continuous_const⟩
      let rX : lambda3Top.{u} ⟶ ptTop.{u} := toPt lambda3Top.{u}
      let iY : indisc2Top.{u} ⟶ indisc3Top.{u} :=
        TopCat.ofHom ⟨fun y ↦ ULift.up (match y.down with | .a => .u | .b => .x),
          continuous_uliftUp.comp continuous_top⟩
      let rY : indisc3Top.{u} ⟶ indisc2Top.{u} :=
        TopCat.ofHom ⟨fun y ↦ ULift.up (match y.down with | .u => .a | .c => .a | .x => .b),
          continuous_uliftUp.comp continuous_top⟩
      refine hasLiftingProperty_of_retract_right iX rX iY rY
        (fun x ↦ by cases x; rw [toPt_apply])
        (fun ⟨y⟩ ↦ by cases y <;> rfl)
        (fun _ ↦ ?_)
        (fun ⟨x⟩ ↦ ?_)
        h
      · rw [lambda3ToIndisc3_apply, ptToIndisc2_apply]; rfl
      · rw [ptToIndisc2_apply, lambda3ToIndisc3_apply]; cases x <;> rfl
    · -- `sierpToIndisc2` is a retract of `lambda3ToIndisc3`.
      let iX : sierpTop.{u} ⟶ lambda3Top.{u} :=
        TopCat.ofHom ⟨fun s ↦ ULift.up (match s.down with | .o => .u | .c => .a), by
          refine continuous_uliftUp.comp ((continuous_to_lambda3_iff _).mpr ⟨?_, ?_⟩)
          · have hpre : (fun s : ULift.{u} Sierp ↦
                match s.down with | .o => Lambda3.u | .c => Lambda3.a) ⁻¹' {Lambda3.a} =
                ULift.down ⁻¹' {Sierp.c} := by ext ⟨z⟩; cases z <;> simp
            rw [hpre]
            exact ((isClosed_sierp_iff _).mpr (by simp)).preimage continuous_uliftDown
          · have hpre : (fun s : ULift.{u} Sierp ↦
                match s.down with | .o => Lambda3.u | .c => Lambda3.a) ⁻¹' {Lambda3.b} = ∅ := by
              ext ⟨z⟩; cases z <;> simp
            rw [hpre]
            exact isClosed_empty⟩
      let rX : lambda3Top.{u} ⟶ sierpTop.{u} := lambda3ToSierp.{u}
      let iY : indisc2Top.{u} ⟶ indisc3Top.{u} := indisc2ToIndisc3.{u}
      let rY : indisc3Top.{u} ⟶ indisc2Top.{u} :=
        TopCat.ofHom ⟨fun y ↦ ULift.up (match y.down with | .u => .a | .c => .b | .x => .b),
          continuous_uliftUp.comp continuous_top⟩
      refine hasLiftingProperty_of_retract_right iX rX iY rY
        (fun ⟨s⟩ ↦ ?_) (fun ⟨y⟩ ↦ ?_) (fun ⟨s⟩ ↦ ?_) (fun ⟨x⟩ ↦ ?_) h
      · change lambda3ToSierp.{u} (iX (ULift.up s)) = ULift.up s
        rw [lambda3ToSierp_apply]; cases s <;> rfl
      · change rY (indisc2ToIndisc3.{u} (ULift.up y)) = ULift.up y
        rw [indisc2ToIndisc3_apply]; cases y <;> rfl
      · change lambda3ToIndisc3.{u} (iX (ULift.up s)) =
          indisc2ToIndisc3.{u} (sierpToIndisc2.{u} (ULift.up s))
        rw [lambda3ToIndisc3_apply, sierpToIndisc2_apply, indisc2ToIndisc3_apply]
        cases s <;> rfl
      · change sierpToIndisc2.{u} (lambda3ToSierp.{u} (ULift.up x)) =
          rY (lambda3ToIndisc3.{u} (ULift.up x))
        rw [lambda3ToSierp_apply, sierpToIndisc2_apply, lambda3ToIndisc3_apply]
        cases x <;> rfl
    · -- `lambda3ToSierp` via composing on the bottom with the injection `sierpToIndisc3`.
      rw [hasLiftingProperty_topCat_iff] at h ⊢
      intro t b hsq
      let k : sierpTop.{u} ⟶ indisc3Top.{u} := sierpToIndisc2.{u} ≫ indisc2ToIndisc3.{u}
      have hk_inj : Function.Injective k := by
        intro ⟨s₁⟩ ⟨s₂⟩ heq
        change indisc2ToIndisc3.{u} (sierpToIndisc2.{u} (ULift.up s₁)) =
          indisc2ToIndisc3.{u} (sierpToIndisc2.{u} (ULift.up s₂)) at heq
        rw [sierpToIndisc2_apply, sierpToIndisc2_apply, indisc2ToIndisc3_apply,
          indisc2ToIndisc3_apply] at heq
        have heq' := congrArg ULift.down heq
        cases s₁ <;> cases s₂ <;> simp at heq' ⊢
      obtain ⟨l, hl1, hl2⟩ := h t (b ≫ k) fun a ↦ by
        have hcomp : lambda3ToIndisc3.{u} (t a) = k (lambda3ToSierp.{u} (t a)) := by
          rw [lambda3ToIndisc3_eq_comp]; rfl
        rw [hcomp, hsq a]
        rfl
      refine ⟨l, hl1, fun y ↦ hk_inj ?_⟩
      have hcomp : k (lambda3ToSierp.{u} (l y)) = lambda3ToIndisc3.{u} (l y) := by
        rw [lambda3ToIndisc3_eq_comp]; rfl
      rw [hcomp]
      exact hl2 y

/-! ### Connected components quotient and totally disconnected spaces (`lem:totDisc`, `prop9`) -/

/-- Canonical quotient morphism from a space `X` to its space of connected components. -/
def connectedComponentsMk (X : TopCat.{u}) : X ⟶ TopCat.of (ConnectedComponents X) :=
  TopCat.ofHom ⟨ConnectedComponents.mk, continuous_quotient_mk'⟩

lemma connectedComponentsMk_def (X : TopCat.{u}) :
    connectedComponentsMk X =
      TopCat.ofHom ⟨ConnectedComponents.mk, continuous_quotient_mk'⟩ := by
  rfl

@[simp]
lemma connectedComponentsMk_apply (X : TopCat.{u}) (x : X) :
    connectedComponentsMk X x = ConnectedComponents.mk x := by
  rfl

/-- The quotient map `X → ConnectedComponents X` belongs to `P₁^l`. -/
theorem connectedComponentsMk_mem_llp_prop9ClassP1 (X : TopCat.{u}) :
    prop9ClassP1.{u}.llp (connectedComponentsMk X) := by
  have hquot : Topology.IsQuotientMap (connectedComponentsMk X) :=
    isQuotientMap_quotient_mk'
  have hquot_llp := (mem_llp_quotientGenProp_iff_isQuotientMap (connectedComponentsMk X)).mpr hquot
  rw [llp_quotientGenProp_iff] at hquot_llp
  rw [llp_prop9ClassP1_iff]
  refine ⟨hquot_llp.1, hquot_llp.2, ?_⟩
  have : T1Space (ConnectedComponents X) :=
    ((t1Space_quotient_iff_closed_classes (connectedComponentSetoid X)).mp fun x ↦ by
      have heq : {y : X | (connectedComponentSetoid X).r x y} = connectedComponent x := by
        ext y
        change connectedComponent x = connectedComponent y ↔ y ∈ connectedComponent x
        exact ⟨fun h ↦ h ▸ mem_connectedComponent, fun h ↦ connectedComponent_eq h⟩
      rw [heq]
      exact isClosed_connectedComponent).1
  rw [hasLiftingProperty_lambda3ToSierp_iff_connected_fibres hquot]
  intro c
  obtain ⟨x, rfl⟩ := hquot.surjective c
  have hpre : (connectedComponentsMk X) ⁻¹' ({connectedComponentsMk X x} :
      Set (ConnectedComponents X)) = connectedComponent x := by
    ext y
    change connectedComponentsMk X y = connectedComponentsMk X x ↔ y ∈ connectedComponent x
    rw [connectedComponentsMk_apply, connectedComponentsMk_apply, ConnectedComponents.coe_eq_coe]
    exact ⟨fun h ↦ h ▸ mem_connectedComponent, fun h ↦ (connectedComponent_eq h).symm⟩
  rw [hpre]
  exact isConnected_connectedComponent

/-- The constant map `{o → c} → {•}` lies in `P₁^l`. -/
theorem sierpToPt_mem_llp_prop9ClassP1 : prop9ClassP1.{u}.llp sierpToPt.{u} := by
  have hquot : Topology.IsQuotientMap sierpToPt.{u} := by
    rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
    refine ⟨fun s ↦ ⟨fun _ ↦ isOpen_discrete s,
      fun hs ↦ hs.preimage sierpToPt.hom.continuous⟩,
      fun ⟨⟩ ↦ ⟨ULift.up Sierp.o, by rw [sierpToPt_apply]⟩⟩
  have hquot_llp := (mem_llp_quotientGenProp_iff_isQuotientMap sierpToPt.{u}).mpr hquot
  rw [llp_quotientGenProp_iff] at hquot_llp
  rw [llp_prop9ClassP1_iff]
  refine ⟨hquot_llp.1, hquot_llp.2, ?_⟩
  rw [hasLiftingProperty_lambda3ToSierp_iff_connected_fibres hquot]
  intro ⟨⟩
  have hpre : sierpToPt.{u} ⁻¹' ({PUnit.unit} : Set ptTop.{u}) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ]
  rw [hpre]
  refine ⟨⟨ULift.up Sierp.o, trivial⟩, ?_⟩
  intro U V hU hV _ hneU hneV
  obtain ⟨⟨u⟩, -, hu⟩ := hneU
  obtain ⟨⟨v⟩, -, hv⟩ := hneV
  have huo : ULift.up Sierp.o ∈ U := by
    cases u
    · exact hu
    · exact (isOpen_sierp_iff _).mp (hU.preimage continuous_uliftUp) hu
  have hvo : ULift.up Sierp.o ∈ V := by
    cases v
    · exact hv
    · exact (isOpen_sierp_iff _).mp (hV.preimage continuous_uliftUp) hv
  exact ⟨ULift.up Sierp.o, trivial, huo, hvo⟩

/-- A topological space `Q` is totally disconnected if and only if `Q → {•}` lies in `P₁^{lr}`. -/
theorem totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1
    (Q : Type u) [TopologicalSpace Q] :
    TotallyDisconnectedSpace Q ↔ prop9ClassP1.{u}.llp.rlp (toPt (TopCat.of Q)) := by
  constructor
  · intro htd A B f hf
    rw [hasLiftingProperty_toPt_iff]
    intro t
    have hfl := (llp_prop9ClassP1_iff f).mp hf
    have hquot : Topology.IsQuotientMap f :=
      (mem_llp_quotientGenProp_iff_isQuotientMap f).mp
        ((llp_quotientGenProp_iff f).mpr ⟨hfl.1, hfl.2.1⟩)
    have hconst : ∀ a₁ a₂ : A, f a₁ = f a₂ → t a₁ = t a₂ := by
      intro a₁ a₂ hfa
      have hpre :=
        isPreconnected_preimage_closure_singleton_of_hasLiftingProperty_lambda3ToSierp
          hfl.2.2 (f a₁)
      have himg : IsPreconnected (t '' (f ⁻¹' closure ({f a₁} : Set B))) :=
        hpre.image t t.hom.continuous.continuousOn
      have ha₁ : a₁ ∈ f ⁻¹' closure ({f a₁} : Set B) := subset_closure (Set.mem_singleton _)
      have ha₂ : a₂ ∈ f ⁻¹' closure ({f a₁} : Set B) := by
        change f a₂ ∈ closure ({f a₁} : Set B)
        rw [← hfa]
        exact subset_closure (Set.mem_singleton _)
      exact htd.isTotallyDisconnected_univ _ (Set.subset_univ _) himg
        ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    let hfun : B → Q := fun b ↦ t (hquot.surjective b).choose
    have hcomp : ∀ a : A, hfun (f a) = t a := fun a ↦
      hconst _ a (hquot.surjective (f a)).choose_spec
    have hcont : Continuous hfun := by
      rw [hquot.continuous_iff]
      have heq : hfun ∘ f = t := funext hcomp
      rw [heq]
      exact t.hom.continuous
    exact ⟨TopCat.ofHom ⟨hfun, hcont⟩, hcomp⟩
  · intro hQ
    have hlp : HasLiftingProperty (connectedComponentsMk (TopCat.of Q)) (toPt (TopCat.of Q)) :=
      hQ _ (connectedComponentsMk_mem_llp_prop9ClassP1 (TopCat.of Q))
    obtain ⟨r, hr⟩ := (hasLiftingProperty_toPt_iff _).mp hlp (𝟙 (TopCat.of Q))
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
    intro x
    ext y
    constructor
    · intro hy
      have hmk : ConnectedComponents.mk y = ConnectedComponents.mk x :=
        ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hy).symm
      have h1 := hr y
      have h2 := hr x
      change r (ConnectedComponents.mk y) = y at h1
      change r (ConnectedComponents.mk x) = x at h2
      rw [hmk, h2] at h1
      exact h1.symm
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact mem_connectedComponent

/-- A topological space `Q` is totally disconnected if and only if `Q → {•}` lies in `P₂^{lr}`. -/
theorem totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP2
    (Q : Type u) [TopologicalSpace Q] :
    TotallyDisconnectedSpace Q ↔ prop9ClassP2.{u}.llp.rlp (toPt (TopCat.of Q)) := by
  rw [← llp_prop9ClassP1_eq_llp_prop9ClassP2]
  exact totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1 Q

/-- Existence of the `(P₁^l, P₁^{lr})` and `(P₂^l, P₂^{lr})` factorization of `X → {•}` through
`ConnectedComponents X` (Bourbaki's connected-components quotient). -/
theorem exists_prop9_factorization (X : TopCat.{u}) :
    connectedComponentsMk X ≫ toPt (TopCat.of (ConnectedComponents X)) = toPt X ∧
    prop9ClassP1.{u}.llp (connectedComponentsMk X) ∧
    prop9ClassP1.{u}.llp.rlp (toPt (TopCat.of (ConnectedComponents X))) ∧
    prop9ClassP2.{u}.llp (connectedComponentsMk X) ∧
    prop9ClassP2.{u}.llp.rlp (toPt (TopCat.of (ConnectedComponents X))) := by
  have h1 : prop9ClassP1.{u}.llp (connectedComponentsMk X) :=
    connectedComponentsMk_mem_llp_prop9ClassP1 X
  have h2 : prop9ClassP1.{u}.llp.rlp (toPt (TopCat.of (ConnectedComponents X))) :=
    (totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1 (ConnectedComponents X)).mp
      inferInstance
  refine ⟨toPt_eq _, h1, h2, ?_, ?_⟩
  · rwa [← llp_prop9ClassP1_eq_llp_prop9ClassP2]
  · rwa [← llp_prop9ClassP1_eq_llp_prop9ClassP2]

/-- Any `(P₁^l, P₁^{lr})` factorization `X → Q → {•}` has `Q` totally disconnected, `q` a quotient
map whose fibres are the connected components of `X`, and a canonical homeomorphism
`Q ≃ₜ ConnectedComponents X` commuting with the quotient projections. -/
theorem prop9_factorization_unique_homeomorph {X Q : TopCat.{u}} (q : X ⟶ Q)
    (hq : prop9ClassP1.{u}.llp q) (hQ : prop9ClassP1.{u}.llp.rlp (toPt Q)) :
    TotallyDisconnectedSpace Q ∧
    Topology.IsQuotientMap q ∧
    (∀ x : X, q ⁻¹' {q x} = connectedComponent x) ∧
    ∃ e : Q ≃ₜ ConnectedComponents X, ∀ x : X, e (q x) = ConnectedComponents.mk x := by
  have htd : TotallyDisconnectedSpace Q :=
    (totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1 Q).mpr hQ
  have hql := (llp_prop9ClassP1_iff q).mp hq
  have hquot : Topology.IsQuotientMap q :=
    (mem_llp_quotientGenProp_iff_isQuotientMap q).mp
      ((llp_quotientGenProp_iff q).mpr ⟨hql.1, hql.2.1⟩)
  have ht1 : T1Space Q :=
    (hasLiftingProperty_sierpToPt_iff_t1Space Q).mp (hQ _ sierpToPt_mem_llp_prop9ClassP1)
  have hfibres : ∀ x : X, q ⁻¹' {q x} = connectedComponent x := by
    intro x
    refine Set.Subset.antisymm ?_ ?_
    · have hconn : IsConnected (q ⁻¹' {q x}) :=
        (hasLiftingProperty_lambda3ToSierp_iff_connected_fibres hquot).mp hql.2.2 (q x)
      exact hconn.isPreconnected.subset_connectedComponent rfl
    · intro y hy
      have himg : IsPreconnected (q '' connectedComponent x) :=
        isPreconnected_connectedComponent.image q q.hom.continuous.continuousOn
      exact htd.isTotallyDisconnected_univ _ (Set.subset_univ _) himg
        ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponent, rfl⟩
  have hcc_rlp : prop9ClassP1.{u}.llp.rlp (toPt (TopCat.of (ConnectedComponents X))) :=
    (totallyDisconnectedSpace_iff_mem_rlp_llp_prop9ClassP1 (ConnectedComponents X)).mp
      inferInstance
  obtain ⟨toFun, hto⟩ :=
    (hasLiftingProperty_toPt_iff q).mp (hcc_rlp q hq) (connectedComponentsMk X)
  obtain ⟨invFun, hinv⟩ :=
    (hasLiftingProperty_toPt_iff (connectedComponentsMk X)).mp
      (hQ _ (connectedComponentsMk_mem_llp_prop9ClassP1 X)) q
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    obtain ⟨x, rfl⟩ := hquot.surjective y
    rw [hto x]
    exact hinv x
  have hright : Function.RightInverse invFun toFun := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      change toFun (invFun (connectedComponentsMk X x)) = ConnectedComponents.mk x
      rw [hinv x]
      exact hto x
  refine ⟨htd, hquot, hfibres, ⟨⟨toFun, invFun, hleft, hright⟩, toFun.hom.continuous,
    invFun.hom.continuous⟩, hto⟩

end Papers.arxiv_2409_20464
