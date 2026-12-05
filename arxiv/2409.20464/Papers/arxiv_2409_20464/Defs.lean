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

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Foundations for Finite Combinatorics in Topology

This module defines the basic Quillen lifting property helpers in `TopCat`, the specialization
preorder characterization of finite topological spaces (Section 6 of arXiv:2409.20464), and the
small finite topological spaces and morphisms appearing throughout the paper.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology Set

universe u v

/-! ### TopCat lifting-property helpers and basic morphisms -/

/-- Canonical morphism from a space `X` to the terminal singleton `PUnit`. -/
def toPt (X : TopCat.{u}) : X ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

@[simp]
lemma toPt_apply (X : TopCat.{u}) (x : X) : toPt X x = PUnit.unit := by rfl

/-- Canonical morphism from the initial empty space `PEmpty` to `X`. -/
def fromEmpty (X : TopCat.{u}) : TopCat.of PEmpty.{u + 1} ⟶ X :=
  TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩

lemma toPt_eq {X : TopCat.{u}} (f : X ⟶ TopCat.of PUnit.{u + 1}) : f = toPt X := by
  ext x

lemma fromEmpty_eq {X : TopCat.{u}} (f : TopCat.of PEmpty.{u + 1} ⟶ X) : f = fromEmpty X := by
  ext x; exact PEmpty.elim x

/-- Explicit characterization of `HasLiftingProperty` in `TopCat`. -/
theorem hasLiftingProperty_topCat_iff {A B X Y : TopCat.{u}} (f : A ⟶ B) (g : X ⟶ Y) :
    HasLiftingProperty f g ↔
      ∀ (t : A ⟶ X) (b : B ⟶ Y), (∀ a, g (t a) = b (f a)) →
        ∃ h : B ⟶ X, (∀ a, h (f a) = t a) ∧ ∀ x, g (h x) = b x := by
  constructor
  · intro h t b hsq
    have sq : CommSq t f g b := ⟨by ext a; exact hsq a⟩
    have hl : sq.HasLift := h.sq_hasLift sq
    obtain ⟨⟨l, hl1, hl2⟩⟩ := hl
    exact ⟨l, fun a ↦ ConcreteCategory.congr_hom hl1 a, fun x ↦ ConcreteCategory.congr_hom hl2 x⟩
  · intro h
    refine ⟨fun {t} {b} sq ↦ ?_⟩
    obtain ⟨l, hl, hr⟩ := h t b fun a ↦ ConcreteCategory.congr_hom sq.w a
    exact ⟨⟨l, by ext a; exact hl a, by ext x; exact hr x⟩⟩

/-- Lifting property against a morphism into `PUnit` simplifies to extending continuous maps. -/
theorem hasLiftingProperty_toPt_iff {A B X : TopCat.{u}} (f : A ⟶ B) :
    HasLiftingProperty f (toPt X) ↔
      ∀ t : A ⟶ X, ∃ h : B ⟶ X, ∀ a, h (f a) = t a := by
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h t
    obtain ⟨l, hl, -⟩ := h t (toPt B) (fun _ ↦ rfl)
    exact ⟨l, hl⟩
  · intro h t b _
    obtain ⟨l, hl⟩ := h t
    exact ⟨l, hl, fun _ ↦ rfl⟩

/-- Lifting property of `fromEmpty X` against `g : E ⟶ B` is lifting global sections. -/
theorem hasLiftingProperty_fromEmpty_iff {X E B : TopCat.{u}} (g : E ⟶ B) :
    HasLiftingProperty (fromEmpty X) g ↔
      ∀ b : X ⟶ B, ∃ h : X ⟶ E, ∀ x, g (h x) = b x := by
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h b
    obtain ⟨l, -, hr⟩ := h (fromEmpty E) b (fun a ↦ PEmpty.elim a)
    exact ⟨l, hr⟩
  · intro h t b _
    obtain ⟨l, hr⟩ := h b
    exact ⟨l, fun a ↦ PEmpty.elim a, hr⟩

/-- Left lifting property of a morphism with respect to a set of morphisms (Definition 2.2). -/
def llpOf {C : Type*} [Category C] (P : MorphismProperty C) : MorphismProperty C :=
  P.llp

/-- Right lifting property of a morphism with respect to a set of morphisms (Definition 2.2). -/
def rlpOf {C : Type*} [Category C] (P : MorphismProperty C) : MorphismProperty C :=
  P.rlp

lemma llpOf_def {C : Type*} [Category C] (P : MorphismProperty C) : llpOf P = P.llp := by rfl

lemma rlpOf_def {C : Type*} [Category C] (P : MorphismProperty C) : rlpOf P = P.rlp := by rfl

@[simp]
lemma llpOf_iff {C : Type*} [Category C] {P : MorphismProperty C} {A B : C} (f : A ⟶ B) :
    llpOf P f ↔ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), P g → HasLiftingProperty f g := by
  rfl

@[simp]
lemma rlpOf_iff {C : Type*} [Category C] {P : MorphismProperty C} {X Y : C} (g : X ⟶ Y) :
    rlpOf P g ↔ ∀ ⦃A B : C⦄ (f : A ⟶ B), P f → HasLiftingProperty f g := by
  rfl

/-- Section 2.2.1 remark: in any category, `f ⋧ f` if and only if `f` is an isomorphism. -/
theorem hasLiftingProperty_self_iff_isIso {C : Type*} [Category C] {A B : C} (f : A ⟶ B) :
    HasLiftingProperty f f ↔ IsIso f := by
  constructor
  · intro h
    have sq : CommSq (𝟙 A) f f (𝟙 B) := ⟨by simp⟩
    have hl : sq.HasLift := h.sq_hasLift sq
    obtain ⟨⟨inv, hinv1, hinv2⟩⟩ := hl
    exact ⟨inv, hinv1, hinv2⟩
  · intro _
    infer_instance

/-- Section 2.2.1 remark: `P ∩ P^l` consists only of isomorphisms. -/
theorem isIso_of_mem_inter_llp {C : Type*} [Category C] {P : MorphismProperty C}
    {A B : C} {f : A ⟶ B} (hf : P f) (hfl : llpOf P f) : IsIso f :=
  (hasLiftingProperty_self_iff_isIso f).mp (hfl f hf)

/-- Section 2.2.1 remark: `P ∩ P^r` consists only of isomorphisms. -/
theorem isIso_of_mem_inter_rlp {C : Type*} [Category C] {P : MorphismProperty C}
    {A B : C} {f : A ⟶ B} (hf : P f) (hfr : rlpOf P f) : IsIso f :=
  (hasLiftingProperty_self_iff_isIso f).mp (hfr f hf)

/-- Section 2.2.1 remark: `P ≤ P^{lr}`. -/
theorem le_rlpOf_llpOf {C : Type*} [Category C] (P : MorphismProperty C) :
    P ≤ rlpOf (llpOf P) :=
  fun _ _ _ hf _ _ _ hfl ↦ hfl _ hf

/-- Section 2.2.1 remark: `P ≤ P^{rl}`. -/
theorem le_llpOf_rlpOf {C : Type*} [Category C] (P : MorphismProperty C) :
    P ≤ llpOf (rlpOf P) :=
  MorphismProperty.le_llp_rlp P

/-- Section 2.2.1 remark: `P^{lrl} = P^l`. -/
theorem llpOf_rlpOf_llpOf_eq {C : Type*} [Category C] (P : MorphismProperty C) :
    llpOf (rlpOf (llpOf P)) = llpOf P :=
  MorphismProperty.llp_rlp_llp P

/-- Section 2.2.1 remark: `P^{rlr} = P^r`. -/
theorem rlpOf_llpOf_rlpOf_eq {C : Type*} [Category C] (P : MorphismProperty C) :
    rlpOf (llpOf (rlpOf P)) = rlpOf P :=
  MorphismProperty.rlp_llp_rlp P

/-- Transfer a lifting property across a morphism retract on the right. -/
theorem hasLiftingProperty_of_retract_right {A B X Y X' Y' : TopCat.{u}}
    {f : A ⟶ B} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (iX : X' ⟶ X) (rX : X ⟶ X') (iY : Y' ⟶ Y) (rY : Y ⟶ Y')
    (hX : ∀ x, rX (iX x) = x) (hY : ∀ y, rY (iY y) = y)
    (hi : ∀ x, g (iX x) = iY (g' x)) (hr : ∀ x, g' (rX x) = rY (g x))
    (hfg : HasLiftingProperty f g) : HasLiftingProperty f g' := by
  rw [hasLiftingProperty_topCat_iff] at hfg ⊢
  intro t b hsq
  obtain ⟨h, hh1, hh2⟩ := hfg (t ≫ iX) (b ≫ iY) fun a ↦ by
    change g (iX (t a)) = iY (b (f a))
    rw [hi, hsq]
  refine ⟨h ≫ rX, fun a ↦ ?_, fun y ↦ ?_⟩
  · change rX (h (f a)) = t a
    rw [hh1 a]; exact hX (t a)
  · change g' (rX (h y)) = b y
    rw [hr, hh2 y]; exact hY (b y)

/-- Transfer a lifting property across a pullback square on the right. -/
theorem hasLiftingProperty_of_pullback_right {A B X Y X' Y' : TopCat.{u}}
    {f : A ⟶ B} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (qX : X' ⟶ X) (qY : Y' ⟶ Y)
    (hpb : ∀ (Z : TopCat.{u}) (u : Z ⟶ X) (v : Z ⟶ Y'),
      (∀ z, g (u z) = qY (v z)) → ∃ w : Z ⟶ X',
        (∀ z, qX (w z) = u z) ∧ (∀ z, g' (w z) = v z))
    (huniq : ∀ {x₁ x₂ : X'}, qX x₁ = qX x₂ → g' x₁ = g' x₂ → x₁ = x₂)
    (hcomm : ∀ x', g (qX x') = qY (g' x'))
    (hfg : HasLiftingProperty f g) : HasLiftingProperty f g' := by
  rw [hasLiftingProperty_topCat_iff] at hfg ⊢
  intro t b hsq
  obtain ⟨h, hh1, hh2⟩ := hfg (t ≫ qX) (b ≫ qY) fun a ↦ by
    change g (qX (t a)) = qY (b (f a))
    rw [hcomm, hsq]
  obtain ⟨w, hw1, hw2⟩ := hpb B h b hh2
  refine ⟨w, fun a ↦ huniq ?_ ?_, hw2⟩
  · rw [hw1, hh1]; rfl
  · rw [hw2, hsq]

/-! ### Finite topological spaces via specialization preorders (Section 6) -/

/-- The Alexandrov topology on a type defined by a specialization relation `r x y` meaning
`y ∈ closure {x}`: a set is open iff it is upward-closed (`r x y → y ∈ s → x ∈ s`). -/
@[implicit_reducible]
def specializationTopology {α : Type*} (r : α → α → Prop) : TopologicalSpace α where
  IsOpen s := ∀ ⦃x y⦄, r x y → y ∈ s → x ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht _ _ hxy hy := ⟨hs hxy hy.1, ht hxy hy.2⟩
  isOpen_sUnion _ hS _ _ hxy := fun ⟨t, ht, hyt⟩ ↦ ⟨t, ht, hS t ht hxy hyt⟩

@[simp]
lemma isOpen_specializationTopology_iff {α : Type*} (r : α → α → Prop) (s : Set α) :
    @IsOpen α (specializationTopology r) s ↔ ∀ ⦃x y⦄, r x y → y ∈ s → x ∈ s := by
  rfl

lemma isClosed_specializationTopology_iff {α : Type*} (r : α → α → Prop) (s : Set α) :
    @IsClosed α (specializationTopology r) s ↔ ∀ ⦃x y⦄, r x y → x ∈ s → y ∈ s := by
  let _ : TopologicalSpace α := specializationTopology r
  rw [← isOpen_compl_iff, isOpen_specializationTopology_iff]
  constructor
  · intro h x y hxy hx
    by_contra hy
    exact h hxy hy hx
  · intro h x y hxy hy hx
    exact hy (h hxy hx)

/-- Section 6.1: in any finite topological space, a set is closed iff it is closed under the
specialization relation `y ∈ closure {x}`. -/
theorem isClosed_iff_specialization_of_finite {X : Type*} [TopologicalSpace X] [Finite X]
    (s : Set X) : IsClosed s ↔ ∀ x ∈ s, ∀ y ∈ closure ({x} : Set X), y ∈ s := by
  constructor
  · intro hs x hx y hy
    exact closure_minimal (singleton_subset_iff.mpr hx) hs hy
  · intro h
    have heq : s = ⋃ x ∈ s, closure ({x} : Set X) := by
      ext y
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun hy ↦ ⟨y, hy, subset_closure rfl⟩, fun ⟨x, hx, hy⟩ ↦ h x hx y hy⟩
    rw [heq]
    exact Set.Finite.isClosed_biUnion (Set.toFinite s) fun _ _ ↦ isClosed_closure

/-- Section 6.1: a map between finite topological spaces is continuous iff it preserves the
specialization preorder `y ∈ closure {x}`. -/
theorem continuous_iff_specialization_of_finite {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite X] (f : X → Y) :
    Continuous f ↔ ∀ x y : X, y ∈ closure ({x} : Set X) → f y ∈ closure ({f x} : Set Y) := by
  constructor
  · intro hf x y hy
    have hsub : f '' closure ({x} : Set X) ⊆ closure (f '' ({x} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hsub
    exact hsub ⟨y, hy, rfl⟩
  · intro h
    rw [continuous_iff_isClosed]
    intro s hs
    rw [isClosed_iff_specialization_of_finite]
    intro x hx y hy
    exact closure_minimal (singleton_subset_iff.mpr (show f x ∈ s from hx)) hs (h x y hy)

/-- Characterization of continuity into a specialization-preorder topology. -/
theorem continuous_to_specializationTopology_iff {X α : Type*} [TopologicalSpace X]
    (r : α → α → Prop) (f : X → α) :
    @Continuous X α _ (specializationTopology r) f ↔
      ∀ s : Set α, (∀ ⦃x y⦄, r x y → y ∈ s → x ∈ s) → IsOpen (f ⁻¹' s) := by
  exact @continuous_def X α _ (specializationTopology r) f

/-- Characterization of continuity between two specialization-preorder topologies when `r'` is
reflexive and transitive. -/
theorem continuous_specializationTopology_iff {α β : Type*} (r : α → α → Prop)
    (r' : β → β → Prop) (htrans' : ∀ ⦃x y z⦄, r' x y → r' y z → r' x z)
    (hrefl' : ∀ y, r' y y) (f : α → β) :
    @Continuous α β (specializationTopology r) (specializationTopology r') f ↔
      ∀ x y, r x y → r' (f x) (f y) := by
  let _ : TopologicalSpace α := specializationTopology r
  let _ : TopologicalSpace β := specializationTopology r'
  constructor
  · intro hf x y hxy
    have hcl : IsClosed {z : β | r' (f x) z} := by
      rw [isClosed_specializationTopology_iff]
      exact fun u v huv hxu ↦ htrans' hxu huv
    have hpre := hcl.preimage hf
    rw [isClosed_specializationTopology_iff] at hpre
    exact hpre hxy (hrefl' (f x))
  · intro h
    rw [continuous_def]
    intro s hs x y hxy hy
    exact hs (h x y hxy) hy

/-! ### Concrete finite topological spaces of the paper -/

/-- The 2-point discrete space `{a, b}` (Section 2). -/
inductive Disc2 : Type
  | a | b
  deriving DecidableEq

instance : Fintype Disc2 := ⟨{.a, .b}, fun z ↦ by cases z <;> simp⟩

instance : TopologicalSpace Disc2 := ⊥

instance : DiscreteTopology Disc2 := ⟨rfl⟩

/-- The 2-point indiscrete space `{a ↔ b}` (Sections 2 and 4). -/
inductive Indisc2 : Type
  | a | b
  deriving DecidableEq

instance : Fintype Indisc2 := ⟨{.a, .b}, fun z ↦ by cases z <;> simp⟩

instance : TopologicalSpace Indisc2 := ⊤

instance : IndiscreteTopology Indisc2 := ⟨rfl⟩

instance : IndiscreteTopology (ULift.{u} Indisc2) :=
  ⟨by change TopologicalSpace.induced ULift.down ⊤ = ⊤; exact induced_top⟩

/-- The 3-point indiscrete space `{u ↔ c ↔ x}` (Section 2, Proposition `prop9`). -/
inductive Indisc3 : Type
  | u | c | x
  deriving DecidableEq

instance : Fintype Indisc3 := ⟨{.u, .c, .x}, fun z ↦ by cases z <;> simp⟩

instance : TopologicalSpace Indisc3 := ⊤

instance : IndiscreteTopology Indisc3 := ⟨rfl⟩

instance : IndiscreteTopology (ULift.{u} Indisc3) :=
  ⟨by change TopologicalSpace.induced ULift.down ⊤ = ⊤; exact induced_top⟩

/-- The Sierpiński space `{o → c}` with open point `o` and closed point `c` (`c ∈ cl(o)`). -/
inductive Sierp : Type
  | o | c
  deriving DecidableEq

instance : Fintype Sierp := ⟨{.o, .c}, fun z ↦ by cases z <;> simp⟩

/-- Specialization relation on `Sierp`: `o → c` and reflexive. -/
def sierpRel : Sierp → Sierp → Prop
  | .o, _ => True
  | .c, .c => True
  | .c, .o => False

instance : TopologicalSpace Sierp := specializationTopology sierpRel

lemma isOpen_sierp_iff (s : Set Sierp) :
    IsOpen s ↔ (Sierp.c ∈ s → Sierp.o ∈ s) := by
  change (∀ ⦃x y⦄, sierpRel x y → y ∈ s → x ∈ s) ↔ _
  constructor
  · intro h hc; exact h trivial hc
  · intro h x y hxy hy
    cases x <;> cases y
    · exact hy
    · exact h hy
    · exact False.elim hxy
    · exact hy

lemma isClosed_sierp_iff (s : Set Sierp) :
    IsClosed s ↔ (Sierp.o ∈ s → Sierp.c ∈ s) := by
  rw [← isOpen_compl_iff, isOpen_sierp_iff]
  simp only [Set.mem_compl_iff]
  tauto

/-- Continuous maps `X → Sierp` correspond bijectively to open subsets `f⁻¹({o})` (equivalently
closed subsets `f⁻¹({c})`). -/
theorem continuous_to_sierp_iff {X : Type*} [TopologicalSpace X] (f : X → Sierp) :
    Continuous f ↔ IsOpen (f ⁻¹' {Sierp.o}) := by
  rw [continuous_def]
  constructor
  · intro h
    exact h {Sierp.o} ((isOpen_sierp_iff _).mpr (by simp))
  · intro h s hs
    rw [isOpen_sierp_iff] at hs
    by_cases hc : Sierp.c ∈ s
    · have ho : Sierp.o ∈ s := hs hc
      have : s = Set.univ := by ext z; cases z <;> simp [ho, hc]
      rw [this]; exact isOpen_univ
    · by_cases ho : Sierp.o ∈ s
      · have : s = {Sierp.o} := by ext z; cases z <;> simp [ho, hc]
        rw [this]; exact h
      · have : s = ∅ := by ext z; cases z <;> simp [ho, hc]
        rw [this]; exact isOpen_empty

theorem continuous_to_sierp_iff_isClosed {X : Type*} [TopologicalSpace X] (f : X → Sierp) :
    Continuous f ↔ IsClosed (f ⁻¹' {Sierp.c}) := by
  rw [continuous_to_sierp_iff, ← isClosed_compl_iff]
  have : (f ⁻¹' {Sierp.o})ᶜ = f ⁻¹' {Sierp.c} := by
    ext x; cases h : f x <;> simp [h]
  rw [this]

/-- Continuous maps `Sierp → X` correspond to pairs `(y, x)` with `x ∈ closure {y}`. -/
theorem continuous_from_sierp_iff {X : Type*} [TopologicalSpace X] (f : Sierp → X) :
    Continuous f ↔ f Sierp.c ∈ closure ({f Sierp.o} : Set X) := by
  rw [continuous_iff_isClosed]
  constructor
  · intro h
    have hcl := h (closure {f Sierp.o}) isClosed_closure
    rw [isClosed_sierp_iff] at hcl
    exact hcl (subset_closure rfl)
  · intro h s hs
    rw [isClosed_sierp_iff]
    intro ho
    exact closure_minimal (singleton_subset_iff.mpr (show f Sierp.o ∈ s from ho)) hs h

/-- The 3-point space `Λ = {a ← u → b}` with open point `u` and two closed points `a, b`. -/
inductive Lambda3 : Type
  | a | u | b
  deriving DecidableEq

instance : Fintype Lambda3 := ⟨{.a, .u, .b}, fun x ↦ by cases x <;> simp⟩

/-- Specialization relation on `Lambda3`: `u → a`, `u → b`, plus reflexivity. -/
def lambda3Rel : Lambda3 → Lambda3 → Prop
  | .u, _ => True
  | .a, .a => True
  | .b, .b => True
  | _, _ => False

instance : TopologicalSpace Lambda3 := specializationTopology lambda3Rel

lemma isOpen_lambda3_iff (s : Set Lambda3) :
    IsOpen s ↔ ((Lambda3.a ∈ s ∨ Lambda3.b ∈ s) → Lambda3.u ∈ s) := by
  change (∀ ⦃x y⦄, lambda3Rel x y → y ∈ s → x ∈ s) ↔ _
  constructor
  · intro h hor
    rcases hor with ha | hb
    · exact h (x := .u) (y := .a) trivial ha
    · exact h (x := .u) (y := .b) trivial hb
  · intro h x y hxy hy
    cases x <;> cases y <;> try exact hy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact h (Or.inl hy)
    · exact h (Or.inr hy)
    · exact False.elim hxy
    · exact False.elim hxy

/-- Continuous maps `X → Lambda3` correspond to pairs of disjoint closed subsets
`f⁻¹({a})` and `f⁻¹({b})`. -/
theorem continuous_to_lambda3_iff {X : Type*} [TopologicalSpace X] (f : X → Lambda3) :
    Continuous f ↔ IsClosed (f ⁻¹' {Lambda3.a}) ∧ IsClosed (f ⁻¹' {Lambda3.b}) := by
  classical
  rw [continuous_def]
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {Lambda3.a})ᶜ = f ⁻¹' {Lambda3.u, Lambda3.b} := by
        ext x; cases h : f x <;> simp [h]
      rw [this]
      exact hf _ ((isOpen_lambda3_iff _).mpr (by simp))
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {Lambda3.b})ᶜ = f ⁻¹' {Lambda3.a, Lambda3.u} := by
        ext x; cases h : f x <;> simp [h]
      rw [this]
      exact hf _ ((isOpen_lambda3_iff _).mpr (by simp))
  · rintro ⟨ha, hb⟩ s hs
    rw [isOpen_lambda3_iff] at hs
    by_cases hu : Lambda3.u ∈ s
    · have h1 : f ⁻¹' s = (if Lambda3.a ∈ s then Set.univ else (f ⁻¹' {Lambda3.a})ᶜ) ∩
          (if Lambda3.b ∈ s then Set.univ else (f ⁻¹' {Lambda3.b})ᶜ) := by
        ext x
        cases h : f x <;> simp [h, hu]
      rw [h1]
      apply IsOpen.inter
      · split_ifs
        · exact isOpen_univ
        · exact ha.isOpen_compl
      · split_ifs
        · exact isOpen_univ
        · exact hb.isOpen_compl
    · have hna : Lambda3.a ∉ s := fun h ↦ hu (hs (Or.inl h))
      have hnb : Lambda3.b ∉ s := fun h ↦ hu (hs (Or.inr h))
      have : s = ∅ := by ext z; cases z <;> simp [hu, hna, hnb]
      rw [this]; exact isOpen_empty

/-- The 3-point space `V = {u → x ← v}` with open points `u, v` and closed point `x`. -/
inductive Vee3 : Type
  | u | x | v
  deriving DecidableEq

instance : Fintype Vee3 := ⟨{.u, .x, .v}, fun z ↦ by cases z <;> simp⟩

/-- Specialization relation on `Vee3`: `u → x`, `v → x`, plus reflexivity. -/
def vee3Rel : Vee3 → Vee3 → Prop
  | _, .x => True
  | .u, .u => True
  | .v, .v => True
  | _, _ => False

instance : TopologicalSpace Vee3 := specializationTopology vee3Rel

/-- The 5-point space `M = {a ← u → x ← v → b}` (Section 3, barycentric subdivision of `[0,1]`). -/
inductive M5 : Type
  | a | u | x | v | b
  deriving DecidableEq

instance : Fintype M5 := ⟨{.a, .u, .x, .v, .b}, fun z ↦ by cases z <;> simp⟩

/-- Specialization relation on `M5`: `u → a`, `u → x`, `v → x`, `v → b`, plus reflexivity. -/
def m5Rel : M5 → M5 → Prop
  | .u, .a => True
  | .u, .u => True
  | .u, .x => True
  | .v, .x => True
  | .v, .v => True
  | .v, .b => True
  | .a, .a => True
  | .x, .x => True
  | .b, .b => True
  | _, _ => False

instance : TopologicalSpace M5 := specializationTopology m5Rel

lemma isOpen_m5_iff (s : Set M5) :
    IsOpen s ↔
      (M5.a ∈ s → M5.u ∈ s) ∧ (M5.b ∈ s → M5.v ∈ s) ∧
      (M5.x ∈ s → M5.u ∈ s ∧ M5.v ∈ s) := by
  change (∀ ⦃y z⦄, m5Rel y z → z ∈ s → y ∈ s) ↔ _
  constructor
  · intro h
    refine ⟨fun ha ↦ h (y := .u) (z := .a) trivial ha,
      fun hb ↦ h (y := .v) (z := .b) trivial hb,
      fun hx ↦ ⟨h (y := .u) (z := .x) trivial hx, h (y := .v) (z := .x) trivial hx⟩⟩
  · rintro ⟨ha, hb, hx⟩ y z hyz hz
    cases y <;> cases z <;> try exact hz
    all_goals first | exact False.elim hyz | exact ha hz | exact hb hz |
      exact (hx hz).1 | exact (hx hz).2

/-- Continuous maps `X → M5` correspond to disjoint closed sets `A = f⁻¹({a})`, `B = f⁻¹({b})`
together with disjoint open neighborhoods `U = f⁻¹({a, u}) ⊇ A` and `V = f⁻¹({b, v}) ⊇ B`. -/
theorem continuous_to_m5_iff {X : Type*} [TopologicalSpace X] (f : X → M5) :
    Continuous f ↔
      IsClosed (f ⁻¹' {M5.a}) ∧ IsClosed (f ⁻¹' {M5.b}) ∧
      IsOpen (f ⁻¹' {M5.a, M5.u}) ∧ IsOpen (f ⁻¹' {M5.b, M5.v}) := by
  classical
  rw [continuous_def]
  constructor
  · intro hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {M5.a})ᶜ = f ⁻¹' {M5.u, M5.x, M5.v, M5.b} := by
        ext z; cases h : f z <;> simp [h]
      rw [this]
      exact hf _ ((isOpen_m5_iff _).mpr (by simp))
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {M5.b})ᶜ = f ⁻¹' {M5.a, M5.u, M5.x, M5.v} := by
        ext z; cases h : f z <;> simp [h]
      rw [this]
      exact hf _ ((isOpen_m5_iff _).mpr (by simp))
    · exact hf _ ((isOpen_m5_iff _).mpr (by simp))
    · exact hf _ ((isOpen_m5_iff _).mpr (by simp))
  · rintro ⟨ha, hb, hau, hbv⟩ s hs
    rw [isOpen_m5_iff] at hs
    have hu_open : IsOpen (f ⁻¹' {M5.u}) := by
      have : f ⁻¹' {M5.u} = f ⁻¹' {M5.a, M5.u} ∩ (f ⁻¹' {M5.a})ᶜ := by
        ext z; cases h : f z <;> simp [h]
      rw [this]; exact hau.inter ha.isOpen_compl
    have hv_open : IsOpen (f ⁻¹' {M5.v}) := by
      have : f ⁻¹' {M5.v} = f ⁻¹' {M5.b, M5.v} ∩ (f ⁻¹' {M5.b})ᶜ := by
        ext z; cases h : f z <;> simp [h]
      rw [this]; exact hbv.inter hb.isOpen_compl
    have hx_open : IsOpen (f ⁻¹' {M5.u, M5.x, M5.v}) := by
      have : f ⁻¹' {M5.u, M5.x, M5.v} = (f ⁻¹' {M5.a} ∪ f ⁻¹' {M5.b})ᶜ := by
        ext z; cases h : f z <;> simp [h]
      rw [this]; exact (ha.union hb).isOpen_compl
    have hpre : f ⁻¹' s =
        (if M5.a ∈ s then f ⁻¹' {M5.a, M5.u} else ∅) ∪
        (if M5.b ∈ s then f ⁻¹' {M5.b, M5.v} else ∅) ∪
        (if M5.x ∈ s then f ⁻¹' {M5.u, M5.x, M5.v} else ∅) ∪
        (if M5.u ∈ s then f ⁻¹' {M5.u} else ∅) ∪
        (if M5.v ∈ s then f ⁻¹' {M5.v} else ∅) := by
      ext z
      cases hz : f z
      · by_cases hma : M5.a ∈ s <;> simp [hz, hma]
      · by_cases hmu : M5.u ∈ s
        · simp [hz, hmu]
        · have hma : M5.a ∉ s := fun h ↦ hmu (hs.1 h)
          have hmx : M5.x ∉ s := fun h ↦ hmu (hs.2.2 h).1
          simp [hz, hmu, hma, hmx]
      · by_cases hmx : M5.x ∈ s <;> simp [hz, hmx]
      · by_cases hmv : M5.v ∈ s
        · simp [hz, hmv]
        · have hmb : M5.b ∉ s := fun h ↦ hmv (hs.2.1 h)
          have hmx : M5.x ∉ s := fun h ↦ hmv (hs.2.2 h).2
          simp [hz, hmv, hmb, hmx]
      · by_cases hmb : M5.b ∈ s <;> simp [hz, hmb]
    rw [hpre]
    repeat apply IsOpen.union
    · split_ifs <;> [exact hau; exact isOpen_empty]
    · split_ifs <;> [exact hbv; exact isOpen_empty]
    · split_ifs <;> [exact hx_open; exact isOpen_empty]
    · split_ifs <;> [exact hu_open; exact isOpen_empty]
    · split_ifs <;> [exact hv_open; exact isOpen_empty]

/-- The 4-point space `{a ← u → b ↔ x}` from Corollary `coro:KtoOlr` eq. (KtoOlrSimplified). -/
inductive Compact4 : Type
  | a | u | b | x
  deriving DecidableEq

instance : Fintype Compact4 := ⟨{.a, .u, .b, .x}, fun z ↦ by cases z <;> simp⟩

/-- Specialization relation on `Compact4`: `u → a, b, x` and `b ↔ x`, plus reflexivity. -/
def compact4Rel : Compact4 → Compact4 → Prop
  | .u, _ => True
  | .a, .a => True
  | .b, .b => True
  | .b, .x => True
  | .x, .b => True
  | .x, .x => True
  | _, _ => False

instance : TopologicalSpace Compact4 := specializationTopology compact4Rel

lemma isOpen_compact4_iff (s : Set Compact4) :
    IsOpen s ↔
      (Compact4.a ∈ s → Compact4.u ∈ s) ∧
      (Compact4.b ∈ s → Compact4.u ∈ s ∧ Compact4.x ∈ s) ∧
      (Compact4.x ∈ s → Compact4.u ∈ s ∧ Compact4.b ∈ s) := by
  change (∀ ⦃y z⦄, compact4Rel y z → z ∈ s → y ∈ s) ↔ _
  constructor
  · intro h
    refine ⟨fun ha ↦ h (y := .u) (z := .a) trivial ha,
      fun hb ↦ ⟨h (y := .u) (z := .b) trivial hb, h (y := .x) (z := .b) trivial hb⟩,
      fun hx ↦ ⟨h (y := .u) (z := .x) trivial hx, h (y := .b) (z := .x) trivial hx⟩⟩
  · rintro ⟨ha, hb, hx⟩ y z hyz hz
    cases y <;> cases z <;> try exact hz
    all_goals first | exact False.elim hyz | exact ha hz |
      exact (hb hz).1 | exact (hb hz).2 | exact (hx hz).1 | exact (hx hz).2

/-- Continuous maps `X → Compact4` correspond to disjoint closed sets `f⁻¹({a})` and
`f⁻¹({b, x})`. -/
theorem continuous_to_compact4_iff {X : Type*} [TopologicalSpace X] (f : X → Compact4) :
    Continuous f ↔ IsClosed (f ⁻¹' {Compact4.a}) ∧ IsClosed (f ⁻¹' {Compact4.b, Compact4.x}) := by
  classical
  rw [continuous_def]
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {Compact4.a})ᶜ = f ⁻¹' {Compact4.u, Compact4.b, Compact4.x} := by
        ext z; cases h : f z <;> simp [h]
      rw [this]; exact hf _ ((isOpen_compact4_iff _).mpr (by simp))
    · rw [← isOpen_compl_iff]
      have : (f ⁻¹' {Compact4.b, Compact4.x})ᶜ = f ⁻¹' {Compact4.a, Compact4.u} := by
        ext z; cases h : f z <;> simp [h]
      rw [this]; exact hf _ ((isOpen_compact4_iff _).mpr (by simp))
  · rintro ⟨ha, hbx⟩ s hs
    rw [isOpen_compact4_iff] at hs
    by_cases hu : Compact4.u ∈ s
    · have hb_iff : Compact4.b ∈ s ↔ Compact4.x ∈ s :=
        ⟨fun h ↦ (hs.2.1 h).2, fun h ↦ (hs.2.2 h).2⟩
      have hpre : f ⁻¹' s =
          (if Compact4.a ∈ s then Set.univ else (f ⁻¹' {Compact4.a})ᶜ) ∩
          (if Compact4.b ∈ s then Set.univ else (f ⁻¹' {Compact4.b, Compact4.x})ᶜ) := by
        ext z
        cases h : f z <;> simp [h, hu, hb_iff]
      rw [hpre]
      apply IsOpen.inter
      · split_ifs <;> [exact isOpen_univ; exact ha.isOpen_compl]
      · split_ifs <;> [exact isOpen_univ; exact hbx.isOpen_compl]
    · have hna : Compact4.a ∉ s := fun h ↦ hu (hs.1 h)
      have hnb : Compact4.b ∉ s := fun h ↦ hu (hs.2.1 h).1
      have hnx : Compact4.x ∉ s := fun h ↦ hu (hs.2.2 h).1
      have : s = ∅ := by ext z; cases z <;> simp [hu, hna, hnb, hnx]
      rw [this]; exact isOpen_empty

/-! ### Universe-lifted `TopCat.{u}` objects and canonical morphisms -/

/-- Terminal singleton space `{•}` in `TopCat.{u}`. -/
abbrev ptTop : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- Empty space `∅` in `TopCat.{u}`. -/
abbrev emptyTop : TopCat.{u} := TopCat.of PEmpty.{u + 1}

/-- 2-point discrete space `{a, b}` in `TopCat.{u}`. -/
abbrev disc2Top : TopCat.{u} := TopCat.of (ULift.{u} Disc2)

/-- 2-point indiscrete space `{a ↔ b}` in `TopCat.{u}`. -/
abbrev indisc2Top : TopCat.{u} := TopCat.of (ULift.{u} Indisc2)

/-- 3-point indiscrete space `{u ↔ c ↔ x}` in `TopCat.{u}`. -/
abbrev indisc3Top : TopCat.{u} := TopCat.of (ULift.{u} Indisc3)

/-- Sierpiński space `{o → c}` in `TopCat.{u}`. -/
abbrev sierpTop : TopCat.{u} := TopCat.of (ULift.{u} Sierp)

/-- 3-point space `Λ = {a ← u → b}` in `TopCat.{u}`. -/
abbrev lambda3Top : TopCat.{u} := TopCat.of (ULift.{u} Lambda3)

/-- 3-point space `V = {u → x ← v}` in `TopCat.{u}`. -/
abbrev vee3Top : TopCat.{u} := TopCat.of (ULift.{u} Vee3)

/-- 5-point space `M = {a ← u → x ← v → b}` in `TopCat.{u}`. -/
abbrev m5Top : TopCat.{u} := TopCat.of (ULift.{u} M5)

/-- 4-point space `{a ← u → b ↔ x}` in `TopCat.{u}`. -/
abbrev compact4Top : TopCat.{u} := TopCat.of (ULift.{u} Compact4)

/-- `{a, b} → {•}` (discrete 2-point space to singleton). -/
def disc2ToPt : disc2Top.{u} ⟶ ptTop.{u} := toPt disc2Top

/-- `{a} → {a ↔ b}` (point to 2-point indiscrete space, sending `• ↦ a`). -/
def ptToIndisc2 : ptTop.{u} ⟶ indisc2Top.{u} :=
  TopCat.ofHom ⟨fun _ ↦ ULift.up Indisc2.a, continuous_const⟩

/-- `{o → c} → {o ↔ c}` (Sierpiński space to 2-point indiscrete space). -/
def sierpToIndisc2 : sierpTop.{u} ⟶ indisc2Top.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (match x.down with | .o => .a | .c => .b),
    continuous_uliftUp.comp continuous_top⟩

/-- `{o → c} → {•}` (Sierpiński space to singleton). -/
def sierpToPt : sierpTop.{u} ⟶ ptTop.{u} := toPt sierpTop

/-- `{a ↔ b} → {•}` (2-point indiscrete space to singleton). -/
def indisc2ToPt : indisc2Top.{u} ⟶ ptTop.{u} := toPt indisc2Top

/-- `{c} → {o → c}` (inclusion of the closed point into Sierpiński space). -/
def closedPtToSierp : ptTop.{u} ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun _ ↦ ULift.up Sierp.c, continuous_const⟩

/-- `{o} → {o → c}` (inclusion of the open point into Sierpiński space). -/
def openPtToSierp : ptTop.{u} ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun _ ↦ ULift.up Sierp.o, continuous_const⟩

/-- `{a ← u → b} → {u → (a = b)}` (gluing the two closed points of `Λ`). -/
def lambda3ToSierp : lambda3Top.{u} ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (match x.down with | .u => .o | .a => .c | .b => .c), by
    refine continuous_uliftUp.comp ?_
    rw [continuous_to_sierp_iff]
    have hpre : (fun x : ULift.{u} Lambda3 ↦
        match x.down with | .u => Sierp.o | .a => Sierp.c | .b => Sierp.c) ⁻¹' {Sierp.o} =
        ULift.down ⁻¹' {Lambda3.u} := by
      ext ⟨z⟩; cases z <;> simp
    rw [hpre]
    exact ((isOpen_lambda3_iff _).mpr (by simp)).preimage continuous_uliftDown⟩

/-- `{a ← u → b} → {u ↔ (a = b) ↔ x}` (the single morphism `P₂` in Proposition `prop9`). -/
def lambda3ToIndisc3 : lambda3Top.{u} ⟶ indisc3Top.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (match x.down with | .u => .u | .a => .c | .b => .c),
    continuous_uliftUp.comp continuous_top⟩

/-- `Λ → {•}`. -/
def lambda3ToPt : lambda3Top.{u} ⟶ ptTop.{u} := toPt lambda3Top

/-- `M → Λ` (barycentric subdivision map: `a ↦ a`, `b ↦ b`, `u, x, v ↦ u`). -/
def m5ToLambda3 : m5Top.{u} ⟶ lambda3Top.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (match x.down with
      | .a => .a | .b => .b | .u => .u | .x => .u | .v => .u), by
    refine continuous_uliftUp.comp ?_
    rw [continuous_to_lambda3_iff]
    constructor
    · have hpre : (fun x : ULift.{u} M5 ↦ match x.down with
          | .a => Lambda3.a | .b => .b | .u => .u | .x => .u | .v => .u) ⁻¹' {Lambda3.a} =
          ULift.down ⁻¹' {M5.a} := by
        ext ⟨z⟩; cases z <;> simp
      rw [hpre]
      have hcl : IsClosed ({M5.a} : Set M5) := by
        rw [← isOpen_compl_iff, isOpen_m5_iff]; simp
      exact hcl.preimage continuous_uliftDown
    · have hpre : (fun x : ULift.{u} M5 ↦ match x.down with
          | .a => Lambda3.a | .b => .b | .u => .u | .x => .u | .v => .u) ⁻¹' {Lambda3.b} =
          ULift.down ⁻¹' {M5.b} := by
        ext ⟨z⟩; cases z <;> simp
      rw [hpre]
      have hcl : IsClosed ({M5.b} : Set M5) := by
        rw [← isOpen_compl_iff, isOpen_m5_iff]; simp
      exact hcl.preimage continuous_uliftDown⟩

/-- `{a ← u → b ↔ x} → {o → c}` sending every point to the closed point `c`. -/
def compact4ToSierp : compact4Top.{u} ⟶ sierpTop.{u} :=
  TopCat.ofHom ⟨fun _ ↦ ULift.up Sierp.c, continuous_const⟩

@[simp] lemma disc2ToPt_apply (x : disc2Top.{u}) : disc2ToPt x = PUnit.unit := by rfl
@[simp] lemma ptToIndisc2_apply (x : ptTop.{u}) : ptToIndisc2 x = ULift.up Indisc2.a := by rfl
@[simp] lemma sierpToIndisc2_apply (x : sierpTop.{u}) :
    sierpToIndisc2 x = ULift.up (match x.down with | .o => .a | .c => .b) := by rfl
@[simp] lemma sierpToPt_apply (x : sierpTop.{u}) : sierpToPt x = PUnit.unit := by rfl
@[simp] lemma indisc2ToPt_apply (x : indisc2Top.{u}) : indisc2ToPt x = PUnit.unit := by rfl
@[simp] lemma closedPtToSierp_apply (x : ptTop.{u}) :
    closedPtToSierp x = ULift.up Sierp.c := by rfl
@[simp] lemma openPtToSierp_apply (x : ptTop.{u}) :
    openPtToSierp x = ULift.up Sierp.o := by rfl
@[simp] lemma lambda3ToSierp_apply (x : lambda3Top.{u}) :
    lambda3ToSierp x = ULift.up (match x.down with | .u => .o | .a => .c | .b => .c) := by rfl
@[simp] lemma lambda3ToIndisc3_apply (x : lambda3Top.{u}) :
    lambda3ToIndisc3 x = ULift.up (match x.down with | .u => .u | .a => .c | .b => .c) := by rfl
@[simp] lemma lambda3ToPt_apply (x : lambda3Top.{u}) : lambda3ToPt x = PUnit.unit := by rfl
@[simp] lemma m5ToLambda3_apply (x : m5Top.{u}) :
    m5ToLambda3 x = ULift.up (match x.down with
      | .a => .a | .b => .b | .u => .u | .x => .u | .v => .u) := by rfl
@[simp] lemma compact4ToSierp_apply (x : compact4Top.{u}) :
    compact4ToSierp x = ULift.up Sierp.c := by rfl

/-- The singleton morphism property `{M → Λ}` in `TopCat.{u}` (Section 3). -/
def m5ToLambda3Prop : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ m5ToLambda3.{u})

lemma llp_m5ToLambda3Prop_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    m5ToLambda3Prop.{u}.llp f ↔ HasLiftingProperty f m5ToLambda3.{u} := by
  constructor
  · intro h
    exact h _ (MorphismProperty.ofHoms.mk ())
  · intro h _ _ _ hg
    rcases hg with ⟨⟨⟩⟩
    exact h

/-- The two-morphism generating property `{M → Λ, Λ → •}` in `TopCat.{u}` (Section 3). -/
def contractibleGenProp : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ m5ToLambda3.{u}) ⊔
    MorphismProperty.ofHoms (fun _ : Unit ↦ lambda3ToPt.{u})

lemma llp_contractibleGenProp_iff {A B : TopCat.{u}} (f : A ⟶ B) :
    contractibleGenProp.{u}.llp f ↔
      HasLiftingProperty f m5ToLambda3.{u} ∧ HasLiftingProperty f lambda3ToPt.{u} := by
  constructor
  · intro h
    exact ⟨h _ (Or.inl (MorphismProperty.ofHoms.mk ())),
      h _ (Or.inr (MorphismProperty.ofHoms.mk ()))⟩
  · rintro ⟨h1, h2⟩ _ _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact h1
    · exact h2

lemma m5ToLambda3Prop_le_contractibleGenProp :
    m5ToLambda3Prop.{u} ≤ contractibleGenProp.{u} :=
  le_sup_left

/-! ### Elementary lifting characterizations (Section 2.2.1 & Appendix 8.3) -/

/-- Section 2.2.1 remark: `(∅ → {•}) ⋧ g` iff `g` is surjective. -/
theorem hasLiftingProperty_emptyToPt_iff_surjective {X Y : TopCat.{u}} (g : X ⟶ Y) :
    HasLiftingProperty (fromEmpty ptTop.{u}) g ↔ Function.Surjective g := by
  rw [hasLiftingProperty_fromEmpty_iff]
  constructor
  · intro h y
    obtain ⟨l, hl⟩ := h (TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩)
    exact ⟨l PUnit.unit, hl PUnit.unit⟩
  · intro h b
    obtain ⟨x, hx⟩ := h (b PUnit.unit)
    exact ⟨TopCat.ofHom ⟨fun _ ↦ x, continuous_const⟩, fun _ ↦ hx⟩

/-- Section 2.2.1 & Section 1.1.2 eq. `(DefInjR)`: `({a, b} → {•}) ⋧ g` iff `g` is injective. -/
theorem hasLiftingProperty_disc2ToPt_iff_injective {X Y : TopCat.{u}} (g : X ⟶ Y) :
    HasLiftingProperty disc2ToPt.{u} g ↔ Function.Injective g := by
  rw [hasLiftingProperty_topCat_iff]
  constructor
  · intro h x₁ x₂ hgx
    let t : disc2Top.{u} ⟶ X := TopCat.ofHom ⟨fun d ↦ match d.down with | .a => x₁ | .b => x₂,
      continuous_of_discreteTopology⟩
    let b : ptTop.{u} ⟶ Y := TopCat.ofHom ⟨fun _ ↦ g x₁, continuous_const⟩
    obtain ⟨l, hl, -⟩ := h t b fun ⟨d⟩ ↦ by cases d <;> simp [t, b, hgx]
    have ha := hl (ULift.up Disc2.a)
    have hb := hl (ULift.up Disc2.b)
    exact ha.symm.trans hb
  · intro h t b hsq
    refine ⟨TopCat.ofHom ⟨fun _ ↦ t (ULift.up Disc2.a), continuous_const⟩, fun ⟨d⟩ ↦ ?_,
      fun _ ↦ ?_⟩
    · cases d
      · rfl
      · exact h ((hsq (ULift.up Disc2.a)).trans (hsq (ULift.up Disc2.b)).symm)
    · exact hsq (ULift.up Disc2.a)

/-- Appendix 8.3.2 (Kolmogoroff spaces, axiom `T₀`): `({x ↔ x'} → {•}) ⋧ (X → {•})` iff
`X` is a `T0Space`. -/
theorem hasLiftingProperty_indisc2ToPt_iff_t0Space (X : TopCat.{u}) :
    HasLiftingProperty indisc2ToPt.{u} (toPt X) ↔ T0Space X := by
  rw [hasLiftingProperty_toPt_iff, t0Space_iff_inseparable]
  constructor
  · intro h x y hxy
    let t : indisc2Top.{u} ⟶ X :=
      TopCat.ofHom ⟨fun d ↦ match d.down with | .a => x | .b => y, by
        rw [continuous_def]
        intro U hU
        by_cases hx : x ∈ U
        · have hy : y ∈ U := (hxy.mem_open_iff hU).mp hx
          have : (fun d : ULift.{u} Indisc2 ↦ match d.down with | .a => x | .b => y) ⁻¹' U =
              Set.univ := by ext ⟨d⟩; cases d <;> simp [hx, hy]
          rw [this]; exact isOpen_univ
        · have hy : y ∉ U := fun h ↦ hx ((hxy.mem_open_iff hU).mpr h)
          have : (fun d : ULift.{u} Indisc2 ↦ match d.down with | .a => x | .b => y) ⁻¹' U =
              ∅ := by ext ⟨d⟩; cases d <;> simp [hx, hy]
          rw [this]; exact isOpen_empty⟩
    obtain ⟨l, hl⟩ := h t
    exact (hl (ULift.up Indisc2.a)).symm.trans (hl (ULift.up Indisc2.b))
  · intro h t
    have hinsep : Inseparable (t (ULift.up Indisc2.a)) (t (ULift.up Indisc2.b)) := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      have hpre := hU.preimage t.hom.continuous
      rw [IndiscreteTopology.isOpen_iff] at hpre
      rcases hpre with h0 | huniv
      · have ha : ULift.up Indisc2.a ∉ t ⁻¹' U := by simp [h0]
        have hb : ULift.up Indisc2.b ∉ t ⁻¹' U := by simp [h0]
        exact ⟨fun hx ↦ False.elim (ha hx), fun hy ↦ False.elim (hb hy)⟩
      · have ha : ULift.up Indisc2.a ∈ t ⁻¹' U := by simp [huniv]
        have hb : ULift.up Indisc2.b ∈ t ⁻¹' U := by simp [huniv]
        exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
    have heq : t (ULift.up Indisc2.a) = t (ULift.up Indisc2.b) := h _ _ hinsep
    refine ⟨TopCat.ofHom ⟨fun _ ↦ t (ULift.up Indisc2.a), continuous_const⟩, fun ⟨d⟩ ↦ ?_⟩
    cases d
    · rfl
    · exact heq

end Papers.arxiv_2409_20464
