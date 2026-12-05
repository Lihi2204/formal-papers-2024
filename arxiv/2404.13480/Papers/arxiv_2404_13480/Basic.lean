module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.Subdirect

/-!
# Conditional Algebras, Ternary Hybrid Frames, and Complex Algebras

This module formalizes conditional algebras, consequent sets and filters, ternary hybrid frames
(`TFrame`), complex conditional algebras, upward closures of ternary hybrid relations, and a formal
counterexample and repair for the complex-algebra closure gap.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalAlgebra`, `ConditionalAlgebra.condi`: Boolean algebras with
  a conditional operator `▷` satisfying `(C1)`, `(C2)`, and `(C3)`.
- `ConditionalAlgebra.sup_condi_le_iff_antitone`, `mkConditionalAlgebraOfAntitone`: equivalence of
  `(C3)` with left antitonicity.
- `ConditionalAlgebra.condi_mono_right`, `ConditionalAlgebra.condi_anti_left`,
  `ConditionalAlgebra.inf_condi_inf_le`, `ConditionalAlgebra.condi_le_condi`: order laws for `▷`.
- `ConditionalAlgebra.conseqSet`, `ConditionalAlgebra.isUpperSet_conseqSet`,
  `ConditionalAlgebra.isPFilter_conseqSet`, `ConditionalAlgebra.conseqFilter`: consequent sets
  $D_X^{\rightarrowtriangle}(Y)$ and consequent order filters
  $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F})$.
- `TFrame`, `TFrame.sectionAt`, `TFrame.tCondi`, `TFrame.fullTCondi`,
  `TFrame.conditionalAlgebraOfClosed`, `TFrame.ComplexAlgebra`: ternary hybrid frames, relational
  conditionals, closed-subalgebra conditional algebras, and full complex conditional algebras.
- `TFrame.nonClosedSubalgFrame`, `TFrame.not_mem_bot_tCondi_nonClosedSubalgRel`,
  `TFrame.exists_booleanSubalgebra_tFrame_not_closed`: counterexample showing that an arbitrary
  family (even a Boolean subalgebra) need not be closed under `tCondi`.
- `TFrame.IsUpwardClosedIn`, `TFrame.upwardClosure`, `TFrame.tCondi_eq_of_isUpwardClosedIn`,
  `TFrame.fullTCondi_upwardClosure`: upward closure in the middle coordinate and preservation of
  full complex algebras.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27):

- Definition 1.1: `ConditionalAlgebra`,
  `ConditionalAlgebra.condi`, `ConditionalAlgebra.condi_top`, `ConditionalAlgebra.condi_inf`,
  `ConditionalAlgebra.sup_condi_le`, `ConditionalAlgebra.sup_condi_le_iff_antitone`,
  `mkConditionalAlgebraOfAntitone`.
- Lemma 2.1:
  `ConditionalAlgebra.condi_mono_right` (`\eqref{eq:cond-order-preserving}`),
  `ConditionalAlgebra.condi_anti_left` (`\eqref{eq:cond-order-reversing}`),
  `ConditionalAlgebra.inf_condi_inf_le` (`\eqref{eq:cond-conjunction-twice}`).
- Consequent set $D_X^{\rightarrowtriangle}(Y)$ and Lemma 2.2:
  `ConditionalAlgebra.conseqSet`, `ConditionalAlgebra.conseqSet_mono_right`,
  `ConditionalAlgebra.isUpperSet_conseqSet`, `ConditionalAlgebra.isPFilter_conseqSet`,
  `ConditionalAlgebra.conseqFilter`.
- Section 2.1, Definition 2.5, Proposition 2.6,
  Definition 2.7: `TFrame`, `TFrame.sectionAt`, `TFrame.tCondi`, `TFrame.fullTCondi`,
  `TFrame.conditionalAlgebraOfClosed`, `TFrame.ComplexAlgebra`.
- Section 4, Definition 4.2, Lemma 4.3,
  Lemma 4.4: `TFrame.IsUpwardClosedIn`,
  `TFrame.upwardClosure`, `TFrame.tCondi_eq_of_isUpwardClosedIn`,
  `TFrame.fullTCondi_upwardClosure`.

## Formalization Notes

- **Proposition 2.6**: The literal statement claims that for
  any t-frame $\mathfrak{X} = \langle X, T \rangle$ and any family $\mathcal{F}_X \subseteq
  \mathcal{P}(X)$, the structure $\langle \mathcal{F}_X, \rightarrowtriangle_T \rangle$ is a
  conditional algebra. This fails unless $\mathcal{F}_X$ is a Boolean subalgebra of
  $\mathcal{P}(X)$ closed under $\rightarrowtriangle_T$: even when $\mathcal{F}_X =
  \{\emptyset, \mathrm{Bool}\}$ is the minimal Boolean subalgebra of $\mathcal{P}(\mathrm{Bool})$
  and $T(x, Z, y) \iff (x = \mathrm{true} \land Z = \emptyset \land y = \mathrm{true})$, we have
  $\emptyset \rightarrowtriangle_T \emptyset = \{\mathrm{false}\} \notin \mathcal{F}_X$
  (`TFrame.not_mem_bot_tCondi_nonClosedSubalgRel`). The repaired formulations are
  `TFrame.conditionalAlgebraOfClosed` (requiring closure of a `BooleanSubalgebra (Set X)` under
  `tCondi`) and `TFrame.ComplexAlgebra` (for $\mathcal{F}_X = \mathcal{P}(X)$).
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Conditional algebras and monotonicity laws -/

/-- A conditional algebra is a Boolean algebra equipped with a binary conditional operator `condi`
satisfying `(C1)` (`condi a ⊤ = ⊤`), `(C2)` (`condi a b ⊓ condi a c = condi a (b ⊓ c)`), and
`(C3)` (`condi (a ⊔ b) c ≤ condi a c ⊓ condi b c`). -/
class ConditionalAlgebra (A : Type*) extends BooleanAlgebra A where
  /-- The binary conditional operator $a \rightarrowtriangle b$ on `A`. -/
  condi : A → A → A
  /-- Condition `(C1)`: every conditional with top consequent equals top. -/
  condi_top (a : A) : condi a ⊤ = ⊤
  /-- Condition `(C2)`: the conditional distributes over binary meets in the consequent. -/
  condi_inf (a b c : A) : condi a b ⊓ condi a c = condi a (b ⊓ c)
  /-- Condition `(C3)`: a disjunctive antecedent yields the meet of individual conditionals. -/
  sup_condi_le (a b c : A) : condi (a ⊔ b) c ≤ condi a c ⊓ condi b c

namespace ConditionalAlgebra

/-- Scoped infix notation `a ▷ b` for `ConditionalAlgebra.condi a b`. -/
scoped infixr:60 " ▷ " => ConditionalAlgebra.condi

attribute [simp, grind =] condi_top condi_inf

section OrderLaws

variable {A : Type*} [ConditionalAlgebra A]

/-- Condition `(C2)` oriented from a meet in the consequent to the meet of conditionals. -/
lemma condi_inf_eq (a b c : A) : a ▷ (b ⊓ c) = (a ▷ b) ⊓ (a ▷ c) :=
  (condi_inf a b c).symm

/-- On any conditional algebra, `▷` is monotone in its second argument. -/
theorem condi_mono_right {a b x : A} (h : a ≤ b) : x ▷ a ≤ x ▷ b := by
  have hinf : x ▷ a = (x ▷ a) ⊓ (x ▷ b) := by
    rw [condi_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp hinf.symm

/-- On any conditional algebra, `▷` is antitone in its first argument. -/
theorem condi_anti_left {a b x : A} (h : a ≤ b) : b ▷ x ≤ a ▷ x := by
  have hsup : b ▷ x ≤ (a ▷ x) ⊓ (b ▷ x) := by
    simpa [sup_eq_right.mpr h] using sup_condi_le a b x
  exact hsup.trans inf_le_left

/-- Joint meet compatibility of `▷`: `(a ▷ b) ⊓ (x ▷ y) ≤ (a ⊓ x) ▷ (b ⊓ y)`. -/
theorem inf_condi_inf_le (a b x y : A) : (a ▷ b) ⊓ (x ▷ y) ≤ (a ⊓ x) ▷ (b ⊓ y) := by
  rw [← condi_inf]
  exact inf_le_inf (condi_anti_left inf_le_left) (condi_anti_left inf_le_right)

/-- Congruence monotonicity lemma for `▷` (antitone on the left, monotone on the right). -/
@[gcongr]
lemma condi_le_condi {a a' b b' : A} (ha : a' ≤ a) (hb : b ≤ b') : a ▷ b ≤ a' ▷ b' :=
  (condi_anti_left ha).trans (condi_mono_right hb)

/-- The map `a ↦ x ▷ a` is monotone for every `x : A`. -/
lemma monotone_condi_right (x : A) : Monotone (fun a : A ↦ x ▷ a) :=
  fun _ _ h ↦ condi_mono_right h

/-- The map `a ↦ a ▷ x` is antitone for every `x : A`. -/
lemma antitone_condi_left (x : A) : Antitone (fun a : A ↦ a ▷ x) :=
  fun _ _ h ↦ condi_anti_left h

end OrderLaws

/-- Over a Boolean algebra, condition `(C3)` for a binary operation `condi` is equivalent to
antitonicity in the first argument. -/
theorem sup_condi_le_iff_antitone {A : Type*} [BooleanAlgebra A] (condi : A → A → A) :
    (∀ a b c : A, condi (a ⊔ b) c ≤ condi a c ⊓ condi b c) ↔
      ∀ c : A, Antitone (fun a : A ↦ condi a c) := by
  refine ⟨fun h c a b hab ↦ ?_, fun h a b c ↦ le_inf (h c le_sup_left) (h c le_sup_right)⟩
  have hsup : condi b c ≤ condi a c ⊓ condi b c := by
    simpa [sup_eq_right.mpr hab] using h a b c
  exact hsup.trans inf_le_left

end ConditionalAlgebra

/-- Construct a `ConditionalAlgebra` on a `BooleanAlgebra` from a binary operation satisfying
`(C1)`, `(C2)`, and left antitonicity. -/
@[instance_reducible]
def mkConditionalAlgebraOfAntitone {A : Type*} [BooleanAlgebra A] (condi : A → A → A)
    (condi_top : ∀ a : A, condi a ⊤ = ⊤)
    (condi_inf : ∀ a b c : A, condi a b ⊓ condi a c = condi a (b ⊓ c))
    (condi_anti : ∀ c : A, Antitone (fun a : A ↦ condi a c)) : ConditionalAlgebra A where
  condi := condi
  condi_top := condi_top
  condi_inf := condi_inf
  sup_condi_le _ _ c := le_inf (condi_anti c le_sup_left) (condi_anti c le_sup_right)

/-- Evaluating the conditional operator of `mkConditionalAlgebraOfAntitone` recovers `condi`. -/
lemma mkConditionalAlgebraOfAntitone_condi {A : Type*} [BooleanAlgebra A] (condi : A → A → A)
    (condi_top : ∀ a : A, condi a ⊤ = ⊤)
    (condi_inf : ∀ a b c : A, condi a b ⊓ condi a c = condi a (b ⊓ c))
    (condi_anti : ∀ c : A, Antitone (fun a : A ↦ condi a c)) (a b : A) :
    @ConditionalAlgebra.condi A
        (mkConditionalAlgebraOfAntitone condi condi_top condi_inf condi_anti) a b =
      condi a b := rfl

/-! ### Consequent sets and consequent filters -/

namespace ConditionalAlgebra

section ConsequentSet

variable {A : Type*} [ConditionalAlgebra A]

/-- The consequent set $D_X^{\rightarrowtriangle}(Y) = \{b \in A \mid \exists a \in Y,\,
a \rightarrowtriangle b \in X\}$ of consequents of conditionals in `X` with antecedents in `Y`. -/
def conseqSet (X Y : Set A) : Set A := {b : A | ∃ a ∈ Y, a ▷ b ∈ X}

/-- Definitional unfolding of `ConditionalAlgebra.conseqSet`. -/
lemma conseqSet_def (X Y : Set A) :
    conseqSet X Y = {b : A | ∃ a ∈ Y, a ▷ b ∈ X} := rfl

@[simp, grind =]
lemma mem_conseqSet_iff {X Y : Set A} {b : A} :
    b ∈ conseqSet X Y ↔ ∃ a ∈ Y, a ▷ b ∈ X := Iff.rfl

/-- `conseqSet X` is monotone in its antecedent set argument. -/
theorem conseqSet_mono_right {X Y₁ Y₂ : Set A} (h : Y₁ ⊆ Y₂) :
    conseqSet X Y₁ ⊆ conseqSet X Y₂ :=
  fun _ ⟨a, ha, hax⟩ ↦ ⟨a, h ha, hax⟩

/-- `conseqSet` is monotone in its outer set argument. -/
theorem conseqSet_mono_left {X₁ X₂ Y : Set A} (h : X₁ ⊆ X₂) :
    conseqSet X₁ Y ⊆ conseqSet X₂ Y :=
  fun _ ⟨a, ha, hax⟩ ↦ ⟨a, ha, h hax⟩

/-- If `Y` is upward closed, then `conseqSet Y X` is upward closed for every `X`. -/
theorem isUpperSet_conseqSet {Y X : Set A} (hY : IsUpperSet Y) :
    IsUpperSet (conseqSet Y X) := by
  rintro b₁ b₂ hb ⟨a, ha, hab₁⟩
  exact ⟨a, ha, hY (condi_mono_right hb) hab₁⟩

/-- When `H` and `F` are order filters on a conditional algebra `A`, the consequent set
`conseqSet H F` is an order filter. -/
theorem isPFilter_conseqSet (H F : Order.PFilter A) :
    Order.IsPFilter (conseqSet (H : Set A) (F : Set A)) := by
  refine Order.IsPFilter.of_def ⟨⊤, ⊤, F.top_mem, by rw [condi_top]; exact H.top_mem⟩ ?_ ?_
  · rintro a ⟨c₁, hc₁, ha⟩ b ⟨c₂, hc₂, hb⟩
    refine ⟨a ⊓ b, ⟨c₁ ⊓ c₂, F.inf_mem hc₁ hc₂, ?_⟩, inf_le_left, inf_le_right⟩
    exact H.mem_of_le (inf_condi_inf_le c₁ a c₂ b) (H.inf_mem ha hb)
  · exact fun {_ _} hle hx ↦ isUpperSet_conseqSet (fun _ _ h hmem ↦ H.mem_of_le h hmem) hle hx

/-- The bundled order filter $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F})$ on a conditional
algebra `A` induced by two order filters `H` and `F`. -/
def conseqFilter (H F : Order.PFilter A) : Order.PFilter A :=
  (isPFilter_conseqSet H F).toPFilter

/-- Definitional unfolding of `ConditionalAlgebra.conseqFilter`. -/
lemma conseqFilter_def (H F : Order.PFilter A) :
    conseqFilter H F = (isPFilter_conseqSet H F).toPFilter := rfl

@[simp, norm_cast]
lemma coe_conseqFilter (H F : Order.PFilter A) :
    (conseqFilter H F : Set A) = conseqSet (H : Set A) (F : Set A) := rfl

@[simp, grind =]
lemma mem_conseqFilter_iff {H F : Order.PFilter A} {b : A} :
    b ∈ conseqFilter H F ↔ ∃ a ∈ F, a ▷ b ∈ H := Iff.rfl

/-- `conseqFilter H` is monotone in its second filter argument. -/
theorem conseqFilter_mono_right {H F₁ F₂ : Order.PFilter A} (h : F₁ ≤ F₂) :
    conseqFilter H F₁ ≤ conseqFilter H F₂ :=
  fun _ ⟨a, ha, hax⟩ ↦ ⟨a, h ha, hax⟩

/-- `conseqFilter` is monotone in its first filter argument. -/
theorem conseqFilter_mono_left {H₁ H₂ F : Order.PFilter A} (h : H₁ ≤ H₂) :
    conseqFilter H₁ F ≤ conseqFilter H₂ F :=
  fun _ ⟨a, ha, hax⟩ ↦ ⟨a, ha, h hax⟩

/-- Congruence monotonicity lemma for `ConditionalAlgebra.conseqFilter`. -/
@[gcongr]
lemma conseqFilter_le_conseqFilter {H₁ H₂ F₁ F₂ : Order.PFilter A}
    (hH : H₁ ≤ H₂) (hF : F₁ ≤ F₂) : conseqFilter H₁ F₁ ≤ conseqFilter H₂ F₂ :=
  (conseqFilter_mono_left hH).trans (conseqFilter_mono_right hF)

/-- Applying `conseqFilter` with the improper top filter `⊤` on the left yields `⊤`. -/
@[simp, grind =]
theorem conseqFilter_top_left (F : Order.PFilter A) :
    conseqFilter (⊤ : Order.PFilter A) F = ⊤ :=
  le_antisymm le_top fun _ _ ↦ ⟨⊤, F.top_mem, Order.PFilter.mem_top _⟩

end ConsequentSet

end ConditionalAlgebra

/-! ### Ternary hybrid frames, complex conditional algebras, and upward closure -/

/-- A ternary hybrid frame (t-frame) on a set `X` consists of a family `carrierSet` of subsets of
`X` and a ternary relation `rel : X → Set X → X → Prop` whose middle argument always belongs to
`carrierSet`. -/
@[ext]
structure TFrame (X : Type*) where
  /-- The family $\mathcal{F}_X \subseteq \mathcal{P}(X)$ of admissible middle sets. -/
  carrierSet : Set (Set X)
  /-- The ternary hybrid accessibility relation $T \subseteq X \times \mathcal{F}_X \times X$. -/
  rel : X → Set X → X → Prop
  /-- Every middle argument occurring in `rel` belongs to `carrierSet`. -/
  mid_mem : ∀ {x : X} {Z : Set X} {y : X}, rel x Z y → Z ∈ carrierSet

namespace TFrame

section FramesAndOperators

variable {X : Type*}

/-- View an arbitrary ternary hybrid relation `T : X → Set X → X → Prop` as a `TFrame X` with
admissible family `Set.univ`. -/
def ofRel (T : X → Set X → X → Prop) : TFrame X where
  carrierSet := Set.univ
  rel := T
  mid_mem _ := Set.mem_univ _

@[simp] lemma carrierSet_ofRel (T : X → Set X → X → Prop) : (ofRel T).carrierSet = Set.univ := rfl
@[simp] lemma rel_ofRel (T : X → Set X → X → Prop) : (ofRel T).rel = T := rfl

/-- The target section $T(x, Z) = \{y \in X \mid T(x, Z, y)\}$ of a `TFrame`. -/
def sectionAt (F : TFrame X) (x : X) (Z : Set X) : Set X := {y : X | F.rel x Z y}

/-- Definitional unfolding of `TFrame.sectionAt`. -/
lemma sectionAt_def (F : TFrame X) (x : X) (Z : Set X) :
    F.sectionAt x Z = {y : X | F.rel x Z y} := rfl

@[simp, grind =]
lemma mem_sectionAt {F : TFrame X} {x y : X} {Z : Set X} :
    y ∈ F.sectionAt x Z ↔ F.rel x Z y := Iff.rfl

/-- Relational conditional operator $\rightarrowtriangle_T$ relative to a family `F : Set (Set X)`:
`tCondi T F U V = {x | ∀ Z ⊆ U, Z ∈ F → ∀ y, T x Z y → y ∈ V}`. -/
def tCondi (T : X → Set X → X → Prop) (F : Set (Set X)) (U V : Set X) : Set X :=
  {x : X | ∀ Z ⊆ U, Z ∈ F → ∀ y, T x Z y → y ∈ V}

/-- Definitional unfolding of `TFrame.tCondi`. -/
lemma tCondi_def (T : X → Set X → X → Prop) (F : Set (Set X)) (U V : Set X) :
    tCondi T F U V = {x : X | ∀ Z ⊆ U, Z ∈ F → ∀ y, T x Z y → y ∈ V} := rfl

@[simp, grind =]
lemma mem_tCondi_iff {T : X → Set X → X → Prop} {F : Set (Set X)} {U V : Set X} {x : X} :
    x ∈ tCondi T F U V ↔ ∀ Z ⊆ U, Z ∈ F → ∀ y, T x Z y → y ∈ V := Iff.rfl

/-- Full relational conditional operator over all subsets of `U`:
`fullTCondi T U V = {x | ∀ Z ⊆ U, ∀ y, T x Z y → y ∈ V}`. -/
def fullTCondi (T : X → Set X → X → Prop) (U V : Set X) : Set X :=
  {x : X | ∀ Z ⊆ U, ∀ y, T x Z y → y ∈ V}

/-- Definitional unfolding of `TFrame.fullTCondi`. -/
lemma fullTCondi_def (T : X → Set X → X → Prop) (U V : Set X) :
    fullTCondi T U V = {x : X | ∀ Z ⊆ U, ∀ y, T x Z y → y ∈ V} := rfl

@[simp, grind =]
lemma mem_fullTCondi_iff {T : X → Set X → X → Prop} {U V : Set X} {x : X} :
    x ∈ fullTCondi T U V ↔ ∀ Z ⊆ U, ∀ y, T x Z y → y ∈ V := Iff.rfl

/-- When `F = Set.univ`, `tCondi T Set.univ` coincides with `fullTCondi T`. -/
@[simp, grind =]
theorem tCondi_univ (T : X → Set X → X → Prop) : tCondi T Set.univ = fullTCondi T := by
  funext U V
  ext x
  simp

/-- For any `F : TFrame X`, restricting the middle quantifier to `F.carrierSet` agrees with
`fullTCondi F.rel` because `F.mid_mem` guarantees admissibility. -/
theorem tCondi_carrierSet_eq_fullTCondi (F : TFrame X) :
    tCondi F.rel F.carrierSet = fullTCondi F.rel := by
  funext U V
  ext x
  exact ⟨fun h Z hZU y hT ↦ h Z hZU (F.mid_mem hT) y hT,
    fun h Z hZU _ y hT ↦ h Z hZU y hT⟩

/-- Condition `(C1)` for `tCondi`: `tCondi T F U Set.univ = Set.univ`. -/
@[simp, grind =]
theorem tCondi_univ_right (T : X → Set X → X → Prop) (F : Set (Set X)) (U : Set X) :
    tCondi T F U Set.univ = Set.univ := by
  ext x
  simp

/-- Condition `(C2)` for `tCondi`:
`tCondi T F U V ∩ tCondi T F U W = tCondi T F U (V ∩ W)`. -/
@[simp, grind =]
theorem tCondi_inter (T : X → Set X → X → Prop) (F : Set (Set X)) (U V W : Set X) :
    tCondi T F U V ∩ tCondi T F U W = tCondi T F U (V ∩ W) := by
  ext x
  simp only [Set.mem_inter_iff, mem_tCondi_iff]
  exact ⟨fun ⟨hV, hW⟩ Z hZU hZF y hT ↦ ⟨hV Z hZU hZF y hT, hW Z hZU hZF y hT⟩,
    fun h ↦ ⟨fun Z hZU hZF y hT ↦ (h Z hZU hZF y hT).1,
      fun Z hZU hZF y hT ↦ (h Z hZU hZF y hT).2⟩⟩

/-- Condition `(C3)` for `tCondi`:
`tCondi T F (U ∪ V) W ⊆ tCondi T F U W ∩ tCondi T F V W`. -/
theorem union_tCondi_subset (T : X → Set X → X → Prop) (F : Set (Set X)) (U V W : Set X) :
    tCondi T F (U ∪ V) W ⊆ tCondi T F U W ∩ tCondi T F V W := by
  intro x hx
  exact ⟨fun Z hZU hZF y hT ↦ hx Z (hZU.trans Set.subset_union_left) hZF y hT,
    fun Z hZV hZF y hT ↦ hx Z (hZV.trans Set.subset_union_right) hZF y hT⟩

/-- `tCondi T F` is monotone in its right set argument. -/
theorem tCondi_mono_right {T : X → Set X → X → Prop} {F : Set (Set X)} {U V₁ V₂ : Set X}
    (h : V₁ ⊆ V₂) : tCondi T F U V₁ ⊆ tCondi T F U V₂ :=
  fun _ hx Z hZU hZF y hT ↦ h (hx Z hZU hZF y hT)

/-- `tCondi T F` is antitone in its left set argument. -/
theorem tCondi_anti_left {T : X → Set X → X → Prop} {F : Set (Set X)} {U₁ U₂ V : Set X}
    (h : U₁ ⊆ U₂) : tCondi T F U₂ V ⊆ tCondi T F U₁ V :=
  fun _ hx Z hZU hZF y hT ↦ hx Z (hZU.trans h) hZF y hT

/-- Condition `(C1)` for `fullTCondi`. -/
@[simp, grind =]
theorem fullTCondi_univ_right (T : X → Set X → X → Prop) (U : Set X) :
    fullTCondi T U Set.univ = Set.univ := by
  rw [← tCondi_univ, tCondi_univ_right]

/-- Condition `(C2)` for `fullTCondi`. -/
@[simp, grind =]
theorem fullTCondi_inter (T : X → Set X → X → Prop) (U V W : Set X) :
    fullTCondi T U V ∩ fullTCondi T U W = fullTCondi T U (V ∩ W) := by
  rw [← tCondi_univ, tCondi_inter]

/-- Condition `(C3)` for `fullTCondi`. -/
theorem union_fullTCondi_subset (T : X → Set X → X → Prop) (U V W : Set X) :
    fullTCondi T (U ∪ V) W ⊆ fullTCondi T U W ∩ fullTCondi T V W := by
  rw [← tCondi_univ]
  exact union_tCondi_subset T Set.univ U V W

/-- `fullTCondi T` is monotone in its right set argument. -/
theorem fullTCondi_mono_right {T : X → Set X → X → Prop} {U V₁ V₂ : Set X} (h : V₁ ⊆ V₂) :
    fullTCondi T U V₁ ⊆ fullTCondi T U V₂ := by
  rw [← tCondi_univ]
  exact tCondi_mono_right h

/-- `fullTCondi T` is antitone in its left set argument. -/
theorem fullTCondi_anti_left {T : X → Set X → X → Prop} {U₁ U₂ V : Set X} (h : U₁ ⊆ U₂) :
    fullTCondi T U₂ V ⊆ fullTCondi T U₁ V := by
  rw [← tCondi_univ]
  exact tCondi_anti_left h

end FramesAndOperators

/-! ### Non-closure counterexample and closed-subalgebra / full complex algebras -/

section ComplexAlgebraConstruction

/-- Counterexample relation on `Bool`: `nonClosedSubalgRel x Z y` holds iff
`x = true ∧ Z = ∅ ∧ y = true`. -/
def nonClosedSubalgRel (x : Bool) (Z : Set Bool) (y : Bool) : Prop :=
  x = true ∧ Z = ∅ ∧ y = true

/-- Definitional unfolding of `TFrame.nonClosedSubalgRel`. -/
lemma nonClosedSubalgRel_def (x : Bool) (Z : Set Bool) (y : Bool) :
    nonClosedSubalgRel x Z y = (x = true ∧ Z = ∅ ∧ y = true) := rfl

/-- Genuine `TFrame Bool` whose admissible family is `(⊥ : BooleanSubalgebra (Set Bool))` and
whose relation is `nonClosedSubalgRel`. -/
def nonClosedSubalgFrame : TFrame Bool where
  carrierSet := (⊥ : BooleanSubalgebra (Set Bool))
  rel := nonClosedSubalgRel
  mid_mem h := h.2.1 ▸ BooleanSubalgebra.bot_mem

/-- Computing `tCondi` on `nonClosedSubalgRel` over `⊥ : BooleanSubalgebra (Set Bool)` gives
`∅ ▷ ∅ = {false}`. -/
theorem tCondi_nonClosedSubalgRel_empty :
    tCondi nonClosedSubalgRel ((⊥ : BooleanSubalgebra (Set Bool)) : Set (Set Bool)) ∅ ∅ =
      {false} := by
  ext x
  cases x with
  | false =>
    simp only [mem_tCondi_iff, nonClosedSubalgRel_def, Set.mem_singleton_iff, iff_true]
    intro _ _ _ _ hT
    exact Bool.false_ne_true hT.1
  | true =>
    simp only [mem_tCondi_iff, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
    intro h
    exact Set.notMem_empty true (h ∅ Set.Subset.rfl BooleanSubalgebra.bot_mem true ⟨rfl, rfl, rfl⟩)

/-- Non-closure counterexample: even when the admissible family is the Boolean subalgebra
`⊥ : BooleanSubalgebra (Set Bool)`, `tCondi` need not preserve membership in the subalgebra. -/
theorem not_mem_bot_tCondi_nonClosedSubalgRel :
    tCondi nonClosedSubalgRel ((⊥ : BooleanSubalgebra (Set Bool)) : Set (Set Bool)) ∅ ∅ ∉
      (⊥ : BooleanSubalgebra (Set Bool)) := by
  rw [tCondi_nonClosedSubalgRel_empty, BooleanSubalgebra.mem_bot, Set.bot_eq_empty,
    Set.top_eq_univ]
  rintro (h | h)
  · have hmem : false ∈ (∅ : Set Bool) := h ▸ rfl
    exact Set.notMem_empty false hmem
  · have hmem : true ∈ ({false} : Set Bool) := h.symm ▸ trivial
    simp at hmem

/-- Existential witness that a `TFrame Bool` whose `carrierSet` is a `BooleanSubalgebra (Set Bool)`
need not be closed under `tCondi`. -/
theorem exists_booleanSubalgebra_tFrame_not_closed :
    ∃ (B : BooleanSubalgebra (Set Bool)) (F : TFrame Bool),
      F.carrierSet = B ∧ ∃ U ∈ B, ∃ V ∈ B, tCondi F.rel F.carrierSet U V ∉ B :=
  ⟨⊥, nonClosedSubalgFrame, rfl, ∅, BooleanSubalgebra.bot_mem, ∅, BooleanSubalgebra.bot_mem,
    not_mem_bot_tCondi_nonClosedSubalgRel⟩

/-- Repaired complex-algebra construction for a closed Boolean subalgebra: whenever a
`BooleanSubalgebra (Set X)` `B` is closed under `tCondi T B`, `B` inherits a `ConditionalAlgebra`
structure with conditional `tCondi T B`. -/
@[instance_reducible]
def conditionalAlgebraOfClosed {X : Type*} (T : X → Set X → X → Prop)
    (B : BooleanSubalgebra (Set X))
    (hclosed : ∀ U ∈ B, ∀ V ∈ B, tCondi T (B : Set (Set X)) U V ∈ B) :
    ConditionalAlgebra B where
  condi U V := ⟨tCondi T (B : Set (Set X)) U V, hclosed U.1 U.2 V.1 V.2⟩
  condi_top U := Subtype.ext (tCondi_univ_right T (B : Set (Set X)) U)
  condi_inf U V W := Subtype.ext (tCondi_inter T (B : Set (Set X)) U V W)
  sup_condi_le U V W := union_tCondi_subset T (B : Set (Set X)) U V W

@[simp, norm_cast]
lemma val_conditionalAlgebraOfClosed_condi {X : Type*} (T : X → Set X → X → Prop)
    (B : BooleanSubalgebra (Set X))
    (hclosed : ∀ U ∈ B, ∀ V ∈ B, tCondi T (B : Set (Set X)) U V ∈ B)
    (U V : B) :
    ((let _ := conditionalAlgebraOfClosed T B hclosed
      ConditionalAlgebra.condi U V : B) : Set X) =
      tCondi T (B : Set (Set X)) U V := rfl

/-- The full complex conditional algebra $(\mathcal{P}(X), \rightarrowtriangle_T)$ associated with
a ternary hybrid relation `T : X → Set X → X → Prop`, defined as a type synonym of `Set X`. -/
def ComplexAlgebra {X : Type*} : (X → Set X → X → Prop) → Type _ := fun _ ↦ Set X

namespace ComplexAlgebra

open scoped ConditionalAlgebra

variable {X : Type*}

/-- Canonical equivalence identifying `Set X` with `ComplexAlgebra T`. -/
def ofSet {T : X → Set X → X → Prop} : Set X ≃ ComplexAlgebra T := Equiv.refl (Set X)

/-- Power-set `BooleanAlgebra` structure on `ComplexAlgebra T`. -/
instance instBooleanAlgebra (T : X → Set X → X → Prop) : BooleanAlgebra (ComplexAlgebra T) :=
  inferInstanceAs (BooleanAlgebra (Set X))

/-- Point membership on `ComplexAlgebra T` inherited from `Set X`. -/
instance instMembership (T : X → Set X → X → Prop) : Membership X (ComplexAlgebra T) :=
  inferInstanceAs (Membership X (Set X))

/-- `ComplexAlgebra T` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] (T : X → Set X → X → Prop) :
    Nontrivial (ComplexAlgebra T) :=
  inferInstanceAs (Nontrivial (Set X))

/-- Conditional algebra structure on `ComplexAlgebra T` with `U ▷ V = fullTCondi T U V`. -/
instance instConditionalAlgebra (T : X → Set X → X → Prop) :
    ConditionalAlgebra (ComplexAlgebra T) where
  condi U V := ofSet (fullTCondi T (ofSet.symm U) (ofSet.symm V))
  condi_top U := fullTCondi_univ_right T U
  condi_inf U V W := fullTCondi_inter T U V W
  sup_condi_le U V W := union_fullTCondi_subset T U V W

section API

variable {T : X → Set X → X → Prop}

@[ext] theorem ext {U V : ComplexAlgebra T} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := Set.ext h
@[simp, grind =] lemma mem_ofSet_iff {U : Set X} {x : X} :
    x ∈ ofSet (T := T) U ↔ x ∈ U := Iff.rfl
@[simp, grind =] lemma mem_ofSet_symm_iff {U : ComplexAlgebra T} {x : X} :
    x ∈ ofSet.symm U ↔ x ∈ U := Iff.rfl
@[simp] lemma mem_top_iff {x : X} : x ∈ (⊤ : ComplexAlgebra T) ↔ True := Iff.rfl
@[simp] lemma mem_bot_iff {x : X} : x ∈ (⊥ : ComplexAlgebra T) ↔ False := Iff.rfl
@[simp, grind =] lemma mem_compl_iff {U : ComplexAlgebra T} {x : X} :
    x ∈ Uᶜ ↔ x ∉ U := Iff.rfl
@[simp, grind =] lemma mem_sup_iff {U V : ComplexAlgebra T} {x : X} :
    x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl
@[simp, grind =] lemma mem_inf_iff {U V : ComplexAlgebra T} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp, grind =] lemma mem_himp_iff {U V : ComplexAlgebra T} {x : X} :
    x ∈ U ⇨ V ↔ (x ∈ U → x ∈ V) := Set.mem_himp_iff
@[simp, grind =] lemma mem_sdiff_iff {U V : ComplexAlgebra T} {x : X} :
    x ∈ U \ V ↔ x ∈ U ∧ x ∉ V := Iff.rfl
lemma le_iff_subset {U V : ComplexAlgebra T} : U ≤ V ↔ ∀ x, x ∈ U → x ∈ V := Iff.rfl
@[simp, grind =] lemma ofSet_top : ofSet (T := T) Set.univ = ⊤ := rfl
@[simp, grind =] lemma ofSet_bot : ofSet (T := T) ∅ = ⊥ := rfl
@[simp, grind =] lemma ofSet_compl (U : Set X) : ofSet (T := T) Uᶜ = (ofSet U)ᶜ := rfl
@[simp, grind =] lemma ofSet_union (U V : Set X) :
    ofSet (T := T) (U ∪ V) = ofSet U ⊔ ofSet V := rfl
@[simp, grind =] lemma ofSet_inter (U V : Set X) :
    ofSet (T := T) (U ∩ V) = ofSet U ⊓ ofSet V := rfl
@[simp, grind =] lemma ofSet_le_ofSet {U V : Set X} :
    ofSet (T := T) U ≤ ofSet V ↔ U ⊆ V := Iff.rfl
@[simp] lemma ofSet_symm_top : ofSet.symm (⊤ : ComplexAlgebra T) = Set.univ := rfl
@[simp] lemma ofSet_symm_bot : ofSet.symm (⊥ : ComplexAlgebra T) = ∅ := rfl
@[simp, grind =] lemma ofSet_symm_compl (U : ComplexAlgebra T) :
    ofSet.symm Uᶜ = (ofSet.symm U)ᶜ := rfl
@[simp, grind =] lemma ofSet_symm_sup (U V : ComplexAlgebra T) :
    ofSet.symm (U ⊔ V) = ofSet.symm U ∪ ofSet.symm V := rfl
@[simp, grind =] lemma ofSet_symm_inf (U V : ComplexAlgebra T) :
    ofSet.symm (U ⊓ V) = ofSet.symm U ∩ ofSet.symm V := rfl
@[simp, grind =] lemma ofSet_symm_le_ofSet_symm {U V : ComplexAlgebra T} :
    ofSet.symm U ⊆ ofSet.symm V ↔ U ≤ V := Iff.rfl
@[simp, grind =] lemma condi_ofSet (U V : Set X) :
    (ofSet (T := T) U ▷ ofSet V) = ofSet (fullTCondi T U V) := rfl
@[simp, grind =] lemma ofSet_symm_condi (U V : ComplexAlgebra T) :
    ofSet.symm (U ▷ V) = fullTCondi T (ofSet.symm U) (ofSet.symm V) := rfl
@[simp, grind =] lemma mem_condi_iff {U V : ComplexAlgebra T} {x : X} :
    x ∈ U ▷ V ↔ ∀ Z : Set X, (∀ z ∈ Z, z ∈ U) → ∀ y, T x Z y → y ∈ V := Iff.rfl

end API

end ComplexAlgebra

end ComplexAlgebraConstruction

/-! ### Upward closure of ternary hybrid relations -/

section UpwardClosure

variable {X : Type*}

/-- A ternary hybrid relation `T` is upward closed in `F` in the middle coordinate if `T x Z y`,
`Z ⊆ U`, and `U ∈ F` imply `T x U y`. -/
def IsUpwardClosedIn (T : X → Set X → X → Prop) (F : Set (Set X)) : Prop :=
  ∀ ⦃x : X⦄ ⦃Z U : Set X⦄ ⦃y : X⦄, T x Z y → Z ⊆ U → U ∈ F → T x U y

/-- Definitional unfolding of `TFrame.IsUpwardClosedIn`. -/
lemma isUpwardClosedIn_def (T : X → Set X → X → Prop) (F : Set (Set X)) :
    IsUpwardClosedIn T F =
      ∀ ⦃x : X⦄ ⦃Z U : Set X⦄ ⦃y : X⦄, T x Z y → Z ⊆ U → U ∈ F → T x U y := rfl

@[simp, grind =]
lemma isUpwardClosedIn_iff {T : X → Set X → X → Prop} {F : Set (Set X)} :
    IsUpwardClosedIn T F ↔
      ∀ ⦃x : X⦄ ⦃Z U : Set X⦄ ⦃y : X⦄, T x Z y → Z ⊆ U → U ∈ F → T x U y := Iff.rfl

/-- The upward closure of a ternary hybrid relation `T` in the middle coordinate:
`upwardClosure T x U y ↔ ∃ Z ⊆ U, T x Z y`. -/
def upwardClosure (T : X → Set X → X → Prop) (x : X) (U : Set X) (y : X) : Prop :=
  ∃ Z ⊆ U, T x Z y

/-- Definitional unfolding of `TFrame.upwardClosure`. -/
lemma upwardClosure_def (T : X → Set X → X → Prop) (x : X) (U : Set X) (y : X) :
    upwardClosure T x U y = ∃ Z ⊆ U, T x Z y := rfl

@[simp, grind =]
lemma upwardClosure_iff {T : X → Set X → X → Prop} {x : X} {U : Set X} {y : X} :
    upwardClosure T x U y ↔ ∃ Z ⊆ U, T x Z y := Iff.rfl

/-- Every triple related by `T` is also related by `upwardClosure T`. -/
lemma rel_le_upwardClosure {T : X → Set X → X → Prop} {x : X} {U : Set X} {y : X}
    (h : T x U y) : upwardClosure T x U y :=
  ⟨U, Set.Subset.rfl, h⟩

/-- The upward closure `upwardClosure T` is upward closed in every family `F`. -/
theorem isUpwardClosedIn_upwardClosure (T : X → Set X → X → Prop) (F : Set (Set X)) :
    IsUpwardClosedIn (upwardClosure T) F :=
  fun _ _ _ _ ⟨Z₀, hZ₀, hT⟩ hZU _ ↦ ⟨Z₀, hZ₀.trans hZU, hT⟩

/-- When `T` is upward closed in `F` and `U ∈ F`, `tCondi T F U V` simplifies to
`{x | ∀ y, T x U y → y ∈ V}`. -/
theorem tCondi_eq_of_isUpwardClosedIn {T : X → Set X → X → Prop} {F : Set (Set X)}
    (hT : IsUpwardClosedIn T F) {U : Set X} (hU : U ∈ F) (V : Set X) :
    tCondi T F U V = {x : X | ∀ y, T x U y → y ∈ V} := by
  ext x
  refine ⟨fun hx y hxy ↦ hx U Set.Subset.rfl hU y hxy, fun hx Z hZU _ y hxy ↦ ?_⟩
  exact hx y (hT hxy hZU hU)

/-- When `T` is upward closed in `Set.univ`, `fullTCondi T U V` simplifies to
`{x | ∀ y, T x U y → y ∈ V}`. -/
theorem fullTCondi_eq_of_isUpwardClosed {T : X → Set X → X → Prop}
    (hT : IsUpwardClosedIn T Set.univ) (U V : Set X) :
    fullTCondi T U V = {x : X | ∀ y, T x U y → y ∈ V} := by
  rw [← tCondi_univ]
  exact tCondi_eq_of_isUpwardClosedIn hT (Set.mem_univ U) V

/-- A ternary hybrid relation `T` and its upward closure `upwardClosure T` induce the same full
complex conditional operator. -/
@[simp, grind =]
theorem fullTCondi_upwardClosure (T : X → Set X → X → Prop) (U V : Set X) :
    fullTCondi (upwardClosure T) U V = fullTCondi T U V := by
  rw [fullTCondi_eq_of_isUpwardClosed (isUpwardClosedIn_upwardClosure T Set.univ)]
  ext x
  simp only [Set.mem_ofPred_eq, upwardClosure_iff, mem_fullTCondi_iff]
  exact ⟨fun h Z hZU y hT ↦ h y ⟨Z, hZU, hT⟩, fun h y ⟨Z, hZU, hT⟩ ↦ h Z hZU y hT⟩

end UpwardClosure

end TFrame

end Papers.arxiv_2404_13480
