module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.TeamSemantics.FirstOrder

/-!
# Domain-Tracked Teams and Team Quantifiers

Foundational definitions for team semantics with explicit finite variable domains
$\mathrm{dom}(X) \subseteq V$ (`quantifiers_by_teams_arxiv.tex`, Section 1.1), bridged to
`FirstOrder.Team` from `PaperLib.Logic.TeamSemantics.FirstOrder`.

## Main declarations

- `HasDom`, `DomTeam`: partial assignments and domain-tracked teams distinguishing `∅_V` on
  different domains and distinguishing `{ε}` (`DomTeam.singletonEmpty`) from `∅_∅`.
- `DomTeam.empty`, `DomTeam.singletonEmpty`, `DomTeam.full`, `DomTeam.compl`, `DomTeam.union`,
  `DomTeam.inter`, `DomTeam.toFirstOrderTeam`.
- `DomTeam.restrict`, `DomTeam.teamEx`, `DomTeam.teamAll`, `DomTeam.extendUniv`,
  `DomTeam.extendFun`, `DomTeam.extendRel`, `DomTeam.relOf`, `DomTeam.teamExList`,
  `DomTeam.teamAllList`, `DomTeam.extendUnivList`.

## Source correspondence

- `quantifiers_by_teams_arxiv.tex` Section 1.1 (lines 192–307): domain-tracked teams, `{ε}` vs
  `∅_∅`, restriction, arity-reducing quantifiers `∃ x X`, `∀ x X`, arity-increasing extensions
  `X[M/x]`, `X[f/x]`, `X[F/x]`, and tuple relations `X(xs)`.
-/

namespace Papers.arxiv_2404_17295

open FirstOrder

universe u v

@[expose] public section

/-- A partial assignment `s : V → Option M` has finite domain `d : Finset V` when `s x` is
`some` if and only if `x ∈ d`. -/
def HasDom {V : Type u} {M : Type v} (s : V → Option M) (d : Finset V) : Prop :=
  ∀ x, (s x).isSome ↔ x ∈ d

/-- A team over variable universe `V` and model universe `M` with an explicit finite domain
`dom : Finset V`, distinguishing empty teams `∅_V` on different variable domains and distinguishing
`{ε}` (`DomTeam.singletonEmpty`) from `∅_∅`. -/
structure DomTeam (V : Type u) (M : Type v) where
  /-- The finite set of variables in the domain of every assignment in the team. -/
  dom : Finset V
  /-- The set of partial assignments belonging to the team. -/
  carrier : Set (V → Option M)
  /-- Every assignment in `carrier` is defined precisely on `dom`. -/
  mem_dom : ∀ s ∈ carrier, HasDom s dom

end

public section

variable {V : Type u} {M : Type v}

@[simp]
lemma hasDom_iff {s : V → Option M} {d : Finset V} :
    HasDom s d ↔ ∀ x, (s x).isSome ↔ x ∈ d := Iff.rfl

instance instMembershipDomTeam : Membership (V → Option M) (DomTeam V M) where
  mem X s := s ∈ X.carrier

lemma mem_domTeam_iff {s : V → Option M} {X : DomTeam V M} : s ∈ X ↔ s ∈ X.carrier := Iff.rfl

/-- Extensionality for domain-tracked teams: two teams are equal iff they share `dom` and
membership. -/
@[ext]
theorem DomTeam.ext {X Y : DomTeam V M} (hdom : X.dom = Y.dom)
    (hmem : ∀ s, s ∈ X ↔ s ∈ Y) : X = Y := by
  cases X; cases Y; simp only at hdom
  subst hdom
  congr 1
  exact Set.ext hmem

instance instHasSubsetDomTeam : HasSubset (DomTeam V M) where
  Subset X Y := X.dom = Y.dom ∧ ∀ s, s ∈ X → s ∈ Y

@[simp]
lemma subset_domTeam_iff {X Y : DomTeam V M} :
    X ⊆ Y ↔ X.dom = Y.dom ∧ ∀ s, s ∈ X → s ∈ Y := Iff.rfl

lemma subset_domTeam_refl (X : DomTeam V M) : X ⊆ X := ⟨rfl, fun _ h ↦ h⟩

lemma subset_domTeam_trans {X Y Z : DomTeam V M} (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) : X ⊆ Z :=
  ⟨h₁.1.trans h₂.1, fun s hs ↦ h₂.2 s (h₁.2 s hs)⟩

lemma subset_domTeam_antisymm {X Y : DomTeam V M} (h₁ : X ⊆ Y) (h₂ : Y ⊆ X) : X = Y :=
  DomTeam.ext h₁.1 fun s ↦ ⟨h₁.2 s, h₂.2 s⟩

/-- The empty team `∅_d` with finite domain `d`. -/
@[expose] def DomTeam.empty (d : Finset V) : DomTeam V M where
  dom := d
  carrier := ∅
  mem_dom _ h := False.elim h

@[simp] lemma DomTeam.empty_dom (d : Finset V) : (DomTeam.empty d : DomTeam V M).dom = d := rfl
@[simp] lemma DomTeam.empty_carrier (d : Finset V) :
    (DomTeam.empty d : DomTeam V M).carrier = ∅ := rfl
@[simp] lemma DomTeam.mem_empty_iff (d : Finset V) (s : V → Option M) :
    s ∈ (DomTeam.empty d : DomTeam V M) ↔ False := Iff.rfl

lemma DomTeam.eq_empty_iff {X : DomTeam V M} {d : Finset V} :
    X = DomTeam.empty d ↔ X.dom = d ∧ ∀ s, s ∉ X := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ h ↦ h⟩
  · rintro ⟨hd, hc⟩; exact DomTeam.ext hd fun s ↦ ⟨fun hs ↦ False.elim (hc s hs), False.elim⟩

/-- The team `{ε}` consisting solely of the empty assignment with empty domain. -/
@[expose] def DomTeam.singletonEmpty : DomTeam V M where
  dom := ∅
  carrier := {fun _ ↦ none}
  mem_dom s hs x := by
    rw [Set.mem_singleton_iff.mp hs]
    simp

@[simp] lemma DomTeam.singletonEmpty_dom : (DomTeam.singletonEmpty : DomTeam V M).dom = ∅ := rfl
@[simp] lemma DomTeam.mem_singletonEmpty_iff {s : V → Option M} :
    s ∈ (DomTeam.singletonEmpty : DomTeam V M) ↔ s = fun _ ↦ none := Iff.rfl

theorem DomTeam.singletonEmpty_ne_empty :
    (DomTeam.singletonEmpty : DomTeam V M) ≠ DomTeam.empty ∅ := by
  intro h
  have : (fun _ : V ↦ (none : Option M)) ∈ (DomTeam.empty ∅ : DomTeam V M) := by
    rw [← h]
    exact rfl
  exact this

/-- The full team of all assignments with domain `d`. -/
@[expose] def DomTeam.full (d : Finset V) : DomTeam V M where
  dom := d
  carrier := { s | HasDom s d }
  mem_dom _ hs := hs

@[simp] lemma DomTeam.full_dom (d : Finset V) : (DomTeam.full d : DomTeam V M).dom = d := rfl
@[simp] lemma DomTeam.mem_full_iff {d : Finset V} {s : V → Option M} :
    s ∈ (DomTeam.full d : DomTeam V M) ↔ HasDom s d := Iff.rfl

/-- The complement team `X^c` on `X.dom`: all assignments with domain `X.dom` not in `X`. -/
@[expose] def DomTeam.compl (X : DomTeam V M) : DomTeam V M where
  dom := X.dom
  carrier := { s | HasDom s X.dom ∧ s ∉ X.carrier }
  mem_dom _ hs := hs.1

@[simp] lemma DomTeam.compl_dom (X : DomTeam V M) : X.compl.dom = X.dom := rfl
@[simp] lemma DomTeam.mem_compl_iff {X : DomTeam V M} {s : V → Option M} :
    s ∈ X.compl ↔ HasDom s X.dom ∧ s ∉ X := Iff.rfl

/-- `DomTeam.IsUnion X Y Z` means `X = Y ∪ Z` with `dom(X) = dom(Y) = dom(Z)`. -/
@[expose] def DomTeam.IsUnion (X Y Z : DomTeam V M) : Prop :=
  Y.dom = X.dom ∧ Z.dom = X.dom ∧ ∀ s, s ∈ X ↔ s ∈ Y ∨ s ∈ Z

lemma DomTeam.isUnion_def (X Y Z : DomTeam V M) :
    DomTeam.IsUnion X Y Z = (Y.dom = X.dom ∧ Z.dom = X.dom ∧ ∀ s, s ∈ X ↔ s ∈ Y ∨ s ∈ Z) :=
  rfl

/-- `DomTeam.IsInter X Y Z` means `X = Y ∩ Z` with `dom(X) = dom(Y) = dom(Z)`. -/
@[expose] def DomTeam.IsInter (X Y Z : DomTeam V M) : Prop :=
  Y.dom = X.dom ∧ Z.dom = X.dom ∧ ∀ s, s ∈ X ↔ s ∈ Y ∧ s ∈ Z

lemma DomTeam.isInter_def (X Y Z : DomTeam V M) :
    DomTeam.IsInter X Y Z = (Y.dom = X.dom ∧ Z.dom = X.dom ∧ ∀ s, s ∈ X ↔ s ∈ Y ∧ s ∈ Z) :=
  rfl

/-- Union of two teams with matching domain. -/
@[expose] def DomTeam.union (Y Z : DomTeam V M) (hdom : Y.dom = Z.dom) : DomTeam V M where
  dom := Y.dom
  carrier := Y.carrier ∪ Z.carrier
  mem_dom s hs := by
    rcases hs with hs | hs
    · exact Y.mem_dom s hs
    · rw [hdom]; exact Z.mem_dom s hs

@[simp] lemma DomTeam.union_dom {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom) :
    (DomTeam.union Y Z hdom).dom = Y.dom := rfl

@[simp] lemma DomTeam.mem_union_iff {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom)
    {s : V → Option M} : s ∈ DomTeam.union Y Z hdom ↔ s ∈ Y ∨ s ∈ Z := Iff.rfl

/-- Intersection of two teams with matching domain. -/
@[expose] def DomTeam.inter (Y Z : DomTeam V M) (_hdom : Y.dom = Z.dom) : DomTeam V M where
  dom := Y.dom
  carrier := Y.carrier ∩ Z.carrier
  mem_dom s hs := Y.mem_dom s hs.1

@[simp] lemma DomTeam.inter_dom {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom) :
    (DomTeam.inter Y Z hdom).dom = Y.dom := rfl

@[simp] lemma DomTeam.mem_inter_iff {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom)
    {s : V → Option M} : s ∈ DomTeam.inter Y Z hdom ↔ s ∈ Y ∧ s ∈ Z := Iff.rfl

lemma DomTeam.isUnion_union {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom) :
    (DomTeam.union Y Z hdom).IsUnion Y Z :=
  ⟨rfl, hdom.symm, fun _ ↦ Iff.rfl⟩

lemma DomTeam.isInter_inter {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom) :
    (DomTeam.inter Y Z hdom).IsInter Y Z :=
  ⟨rfl, hdom.symm, fun _ ↦ Iff.rfl⟩

/-- Totalization of a partial assignment `s : V → Option M` using a default element in `M`. -/
@[expose] noncomputable def toTotal [Nonempty M] (s : V → Option M) : V → M :=
  fun x ↦ (s x).getD (Classical.arbitrary M)

@[simp]
lemma toTotal_apply [Nonempty M] (s : V → Option M) (x : V) :
    toTotal s x = (s x).getD (Classical.arbitrary M) := rfl

lemma toTotal_apply_eq_of_eq_some [Nonempty M] {s : V → Option M} {x : V} {a : M}
    (h : s x = some a) : toTotal s x = a := by
  simp [h]

@[simp]
lemma toTotal_update [Nonempty M] [DecidableEq V] (s : V → Option M) (x : V) (a : M) :
    toTotal (Function.update s x (some a)) = Function.update (toTotal s) x a := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [Function.update_of_ne hy]

/-- Canonical view of a `DomTeam` as a `FirstOrder.Team V M` (`PaperLib` carrier). -/
@[expose] def DomTeam.toFirstOrderTeam (X : DomTeam V M) : FirstOrder.Team V M :=
  { f : FirstOrder.Assignment V M | ∃ s ∈ X, ∀ x ∈ X.dom, s x = some (f x) }

lemma DomTeam.mem_toFirstOrderTeam_iff {X : DomTeam V M} {f : FirstOrder.Assignment V M} :
    f ∈ X.toFirstOrderTeam ↔ ∃ s ∈ X, ∀ x ∈ X.dom, s x = some (f x) := Iff.rfl

section Operations

variable [DecidableEq V]

/-- Restriction `s ↾ A` of a partial assignment `s : V → Option M` to `A : Finset V`. -/
@[expose] def restrictAssign (s : V → Option M) (A : Finset V) : V → Option M :=
  fun y ↦ if y ∈ A then s y else none

@[simp]
lemma restrictAssign_apply (s : V → Option M) (A : Finset V) (y : V) :
    restrictAssign s A y = if y ∈ A then s y else none := rfl

lemma hasDom_restrictAssign {s : V → Option M} {d : Finset V} (hs : HasDom s d) (A : Finset V) :
    HasDom (restrictAssign s A) (d ∩ A) := by
  intro y
  by_cases hy : y ∈ A
  · simp [hy, hs y]
  · simp [hy]

@[simp]
lemma restrictAssign_update_erase (s : V → Option M) (d : Finset V) (x : V) (a : M) :
    restrictAssign (Function.update s x (some a)) (d.erase x) = restrictAssign s (d.erase x) := by
  ext y
  by_cases hy : y ∈ d.erase x
  · have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    simp [hy, Function.update_of_ne hyx]
  · simp [hy]

/-- Restriction `X ↾ A` of a team `X` to `A : Finset V` (`dom(X ↾ A) = dom(X) ∩ A`). -/
@[expose] def DomTeam.restrict (X : DomTeam V M) (A : Finset V) : DomTeam V M where
  dom := X.dom ∩ A
  carrier := { t | ∃ s ∈ X.carrier, t = restrictAssign s A }
  mem_dom _ := by rintro ⟨s, hs, rfl⟩; exact hasDom_restrictAssign (X.mem_dom s hs) A

@[simp]
lemma DomTeam.restrict_dom (X : DomTeam V M) (A : Finset V) :
    (X.restrict A).dom = X.dom ∩ A := rfl

@[simp]
lemma DomTeam.mem_restrict_iff {X : DomTeam V M} {A : Finset V} {t : V → Option M} :
    t ∈ X.restrict A ↔ ∃ s ∈ X, t = restrictAssign s A := Iff.rfl

/-- Arity-reducing existential team quantifier `∃ x X` (Section 1.1, lines 231–241).
When `x ∉ X.dom`, `∃ x X = X`. -/
@[expose] def DomTeam.teamEx (x : V) (X : DomTeam V M) : DomTeam V M :=
  if _hx : x ∈ X.dom then
    { dom := X.dom.erase x
      carrier := { s | HasDom s (X.dom.erase x) ∧ ∃ a : M, Function.update s x (some a) ∈ X }
      mem_dom := fun _ h ↦ h.1 }
  else X

lemma DomTeam.teamEx_of_notMem {x : V} {X : DomTeam V M} (hx : x ∉ X.dom) :
    X.teamEx x = X := by
  simp [DomTeam.teamEx, hx]

@[simp]
lemma DomTeam.teamEx_dom (x : V) (X : DomTeam V M) : (X.teamEx x).dom = X.dom.erase x := by
  by_cases hx : x ∈ X.dom
  · simp [DomTeam.teamEx, hx]
  · simp [DomTeam.teamEx, hx]

lemma DomTeam.mem_teamEx_iff_of_mem {x : V} {X : DomTeam V M} (hx : x ∈ X.dom)
    {s : V → Option M} :
    s ∈ X.teamEx x ↔ HasDom s (X.dom.erase x) ∧ ∃ a : M, Function.update s x (some a) ∈ X := by
  simp [DomTeam.teamEx, hx, mem_domTeam_iff]

lemma DomTeam.mem_teamEx_iff {x : V} {X : DomTeam V M} {s : V → Option M} :
    s ∈ X.teamEx x ↔ HasDom s (X.dom.erase x) ∧
      (if x ∈ X.dom then ∃ a : M, Function.update s x (some a) ∈ X else s ∈ X) := by
  by_cases hx : x ∈ X.dom
  · simp [DomTeam.teamEx, hx, mem_domTeam_iff]
  · simp only [DomTeam.teamEx, hx, ↓reduceDIte, ↓reduceIte]
    rw [Finset.erase_eq_self.mpr hx]
    exact ⟨fun hs ↦ ⟨X.mem_dom s hs, hs⟩, fun h ↦ h.2⟩

/-- Arity-reducing universal team quantifier `∀ x X` (Section 1.1, lines 233–241).
When `x ∉ X.dom`, `∀ x X = X`. -/
@[expose] def DomTeam.teamAll (x : V) (X : DomTeam V M) : DomTeam V M :=
  if _hx : x ∈ X.dom then
    { dom := X.dom.erase x
      carrier := { s | HasDom s (X.dom.erase x) ∧ ∀ a : M, Function.update s x (some a) ∈ X }
      mem_dom := fun _ h ↦ h.1 }
  else X

lemma DomTeam.teamAll_of_notMem {x : V} {X : DomTeam V M} (hx : x ∉ X.dom) :
    X.teamAll x = X := by
  simp [DomTeam.teamAll, hx]

@[simp]
lemma DomTeam.teamAll_dom (x : V) (X : DomTeam V M) : (X.teamAll x).dom = X.dom.erase x := by
  by_cases hx : x ∈ X.dom
  · simp [DomTeam.teamAll, hx]
  · simp [DomTeam.teamAll, hx]

lemma DomTeam.mem_teamAll_iff_of_mem {x : V} {X : DomTeam V M} (hx : x ∈ X.dom)
    {s : V → Option M} :
    s ∈ X.teamAll x ↔ HasDom s (X.dom.erase x) ∧ ∀ a : M, Function.update s x (some a) ∈ X := by
  simp [DomTeam.teamAll, hx, mem_domTeam_iff]

lemma DomTeam.teamAll_subset_teamEx (x : V) (X : DomTeam V M) [Nonempty M] :
    X.teamAll x ⊆ X.teamEx x := by
  refine ⟨by simp, fun s hs ↦ ?_⟩
  by_cases hx : x ∈ X.dom
  · rw [DomTeam.mem_teamAll_iff_of_mem hx] at hs
    rw [DomTeam.mem_teamEx_iff_of_mem hx]
    exact ⟨hs.1, Classical.arbitrary M, hs.2 _⟩
  · simpa [DomTeam.teamAll_of_notMem hx, DomTeam.teamEx_of_notMem hx] using hs

@[simp]
lemma DomTeam.teamEx_empty (x : V) (d : Finset V) :
    (DomTeam.empty d : DomTeam V M).teamEx x = DomTeam.empty (d.erase x) := by
  ext s
  · simp
  · by_cases hx : x ∈ d
    · have hmem : x ∈ (DomTeam.empty d : DomTeam V M).dom := hx
      simp [DomTeam.mem_teamEx_iff_of_mem hmem]
    · have hnot : x ∉ (DomTeam.empty d : DomTeam V M).dom := hx
      simp [DomTeam.teamEx_of_notMem hnot]

@[simp]
lemma DomTeam.teamAll_empty (x : V) (d : Finset V) [Nonempty M] :
    (DomTeam.empty d : DomTeam V M).teamAll x = DomTeam.empty (d.erase x) := by
  ext s
  · simp
  · by_cases hx : x ∈ d
    · have hmem : x ∈ (DomTeam.empty d : DomTeam V M).dom := hx
      simp [DomTeam.mem_teamAll_iff_of_mem hmem]
    · have hnot : x ∉ (DomTeam.empty d : DomTeam V M).dom := hx
      simp [DomTeam.teamAll_of_notMem hnot]

lemma DomTeam.teamEx_mono {x : V} {X Y : DomTeam V M} (h : X ⊆ Y) :
    X.teamEx x ⊆ Y.teamEx x := by
  refine ⟨by simp [h.1], fun s hs ↦ ?_⟩
  by_cases hx : x ∈ X.dom
  · have hy : x ∈ Y.dom := h.1 ▸ hx
    rw [DomTeam.mem_teamEx_iff_of_mem hx] at hs
    rw [DomTeam.mem_teamEx_iff_of_mem hy]
    rcases hs with ⟨hdom, a, ha⟩
    exact ⟨h.1 ▸ hdom, a, h.2 _ ha⟩
  · have hy : x ∉ Y.dom := h.1 ▸ hx
    rw [DomTeam.teamEx_of_notMem hx] at hs
    rw [DomTeam.teamEx_of_notMem hy]
    exact h.2 _ hs

lemma DomTeam.teamAll_mono {x : V} {X Y : DomTeam V M} (h : X ⊆ Y) :
    X.teamAll x ⊆ Y.teamAll x := by
  refine ⟨by simp [h.1], fun s hs ↦ ?_⟩
  by_cases hx : x ∈ X.dom
  · have hy : x ∈ Y.dom := h.1 ▸ hx
    rw [DomTeam.mem_teamAll_iff_of_mem hx] at hs
    rw [DomTeam.mem_teamAll_iff_of_mem hy]
    exact ⟨h.1 ▸ hs.1, fun a ↦ h.2 _ (hs.2 a)⟩
  · have hy : x ∉ Y.dom := h.1 ▸ hx
    rw [DomTeam.teamAll_of_notMem hx] at hs
    rw [DomTeam.teamAll_of_notMem hy]
    exact h.2 _ hs

lemma DomTeam.teamEx_union {x : V} {Y Z : DomTeam V M} (hdom : Y.dom = Z.dom) :
    (DomTeam.union Y Z hdom).teamEx x =
      DomTeam.union (Y.teamEx x) (Z.teamEx x) (by simp [hdom]) := by
  ext s
  · simp
  · by_cases hx : x ∈ Y.dom
    · have hz : x ∈ Z.dom := hdom ▸ hx
      have hu : x ∈ (DomTeam.union Y Z hdom).dom := hx
      simp only [DomTeam.mem_union_iff, DomTeam.mem_teamEx_iff_of_mem hu,
        DomTeam.mem_teamEx_iff_of_mem hx, DomTeam.mem_teamEx_iff_of_mem hz,
        DomTeam.union_dom, ← hdom]
      constructor
      · rintro ⟨hd, a, ha | ha⟩
        · exact Or.inl ⟨hd, a, ha⟩
        · exact Or.inr ⟨hd, a, ha⟩
      · rintro (⟨hd, a, ha⟩ | ⟨hd, a, ha⟩)
        · exact ⟨hd, a, Or.inl ha⟩
        · exact ⟨hd, a, Or.inr ha⟩
    · have hz : x ∉ Z.dom := hdom ▸ hx
      have hu : x ∉ (DomTeam.union Y Z hdom).dom := hx
      simp [DomTeam.teamEx_of_notMem hu, DomTeam.teamEx_of_notMem hx,
        DomTeam.teamEx_of_notMem hz]

/-- Arity-increasing universal extension `X[M/x]` (Section 1.1, line 298). -/
@[expose] def DomTeam.extendUniv (x : V) (X : DomTeam V M) : DomTeam V M where
  dom := insert x X.dom
  carrier := { t | ∃ s ∈ X.carrier, ∃ a : M, t = Function.update s x (some a) }
  mem_dom t := by
    rintro ⟨s, hs, a, rfl⟩ y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, X.mem_dom s hs y]

@[simp] lemma DomTeam.extendUniv_dom (x : V) (X : DomTeam V M) :
    (X.extendUniv x).dom = insert x X.dom := rfl

@[simp] lemma DomTeam.mem_extendUniv_iff {x : V} {X : DomTeam V M} {t : V → Option M} :
    t ∈ X.extendUniv x ↔ ∃ s ∈ X, ∃ a : M, t = Function.update s x (some a) := Iff.rfl

/-- Arity-increasing Skolem extension `X[f/x]` for `f : (V → Option M) → M` (line 299). -/
@[expose] def DomTeam.extendFun (x : V) (f : (V → Option M) → M) (X : DomTeam V M) :
    DomTeam V M where
  dom := insert x X.dom
  carrier := { t | ∃ s ∈ X.carrier, t = Function.update s x (some (f s)) }
  mem_dom t := by
    rintro ⟨s, hs, rfl⟩ y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, X.mem_dom s hs y]

@[simp] lemma DomTeam.extendFun_dom (x : V) (f : (V → Option M) → M) (X : DomTeam V M) :
    (X.extendFun x f).dom = insert x X.dom := rfl

@[simp] lemma DomTeam.mem_extendFun_iff {x : V} {f : (V → Option M) → M} {X : DomTeam V M}
    {t : V → Option M} :
    t ∈ X.extendFun x f ↔ ∃ s ∈ X, t = Function.update s x (some (f s)) := Iff.rfl

/-- Arity-increasing multi-valued extension `X[F/x]` for `F : (V → Option M) → Set M` (line 300). -/
@[expose] def DomTeam.extendRel (x : V) (F : (V → Option M) → Set M) (X : DomTeam V M) :
    DomTeam V M where
  dom := insert x X.dom
  carrier := { t | ∃ s ∈ X.carrier, ∃ a ∈ F s, t = Function.update s x (some a) }
  mem_dom t := by
    rintro ⟨s, hs, a, _, rfl⟩ y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, X.mem_dom s hs y]

@[simp] lemma DomTeam.extendRel_dom (x : V) (F : (V → Option M) → Set M) (X : DomTeam V M) :
    (X.extendRel x F).dom = insert x X.dom := rfl

@[simp] lemma DomTeam.mem_extendRel_iff {x : V} {F : (V → Option M) → Set M} {X : DomTeam V M}
    {t : V → Option M} :
    t ∈ X.extendRel x F ↔ ∃ s ∈ X, ∃ a ∈ F s, t = Function.update s x (some a) := Iff.rfl

lemma hasDom_update_of_mem {s : V → Option M} {d : Finset V} {x : V} (hx : x ∈ d)
    (hs : HasDom s d) (a : M) :
    HasDom (Function.update s x (some a)) d := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy, hs y]

lemma update_erase_restore {s : V → Option M} {d : Finset V} (hs : HasDom s d)
    {x : V} (hx : x ∈ d) :
    ∃ a : M, Function.update (restrictAssign s (d.erase x)) x (some a) = s := by
  have hsome : (s x).isSome := (hs x).mpr hx
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨a, ?_⟩
  ext y
  by_cases hy : y = x
  · subst hy; simp [ha]
  · have hyd : (y ∈ d.erase x) ↔ (y ∈ d) := by simp [Finset.mem_erase, hy]
    by_cases hy' : y ∈ d
    · simp [hy, hyd.mpr hy']
    · have hnone : s y = none := Option.not_isSome_iff_eq_none.mp (mt (hs y).mp hy')
      simp [hy, hyd, hy', hnone]

lemma restrictAssign_update_self {s : V → Option M} {d : Finset V} {x : V}
    (hs : HasDom s (d.erase x)) (a : M) :
    restrictAssign (Function.update s x (some a)) (d.erase x) = s := by
  ext y
  by_cases hy : y ∈ d.erase x
  · have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    simp [hy, Function.update_of_ne hyx]
  · have hnone : s y = none := Option.not_isSome_iff_eq_none.mp (mt (hs y).mp hy)
    simp [hy, hnone]

private lemma eq_restrictAssign_of_update_eq {s t : V → Option M} {d : Finset V}
    {x : V} {a b : M} (hs : HasDom s ((insert x d).erase x))
    (h : Function.update s x (some a) = Function.update t x (some b)) :
    s = restrictAssign t (d.erase x) := by
  have hdom : (insert x d).erase x = d.erase x := by simp
  have hres := congrArg (fun f ↦ restrictAssign f (d.erase x)) h
  rw [restrictAssign_update_self (hdom ▸ hs) a] at hres
  rw [hres]
  ext y
  by_cases hy : y ∈ d.erase x
  · simp [hy, Function.update_of_ne (Finset.mem_erase.mp hy).1]
  · simp [hy]

private lemma mem_of_update_eq_of_notMem {s t : V → Option M} {X : DomTeam V M}
    {x : V} {a b : M} (hx : x ∉ X.dom) (hs : HasDom s ((insert x X.dom).erase x))
    (ht : t ∈ X) (h : Function.update s x (some a) = Function.update t x (some b)) :
    s ∈ X := by
  have hdom : (insert x X.dom).erase x = X.dom := Finset.erase_insert hx
  have hts : s = t := by
    funext y
    by_cases hy : y = x
    · have hnone : t x = none :=
        Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom t ht x).mp hx)
      have hsnone : s x = none :=
        Option.not_isSome_iff_eq_none.mp (mt ((hdom ▸ hs) x).mp hx)
      rw [hy, hnone, hsnone]
    · have hEq := congrFun h y
      rw [Function.update_of_ne hy, Function.update_of_ne hy] at hEq
      exact hEq
  rwa [hts]

@[simp]
lemma DomTeam.teamEx_extendUniv (x : V) (X : DomTeam V M) [Nonempty M] :
    (X.extendUniv x).teamEx x = X.teamEx x := by
  have hmem : x ∈ (X.extendUniv x).dom := by simp
  ext s
  · simp
  · rw [DomTeam.mem_teamEx_iff_of_mem hmem]
    by_cases hx : x ∈ X.dom
    · rw [DomTeam.mem_teamEx_iff_of_mem hx]
      constructor
      · rintro ⟨hd, a, t, ht, b, htab⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        obtain ⟨c, hc⟩ := update_erase_restore (X.mem_dom t ht) hx
        exact ⟨hdom ▸ hd, c, by
          rwa [eq_restrictAssign_of_update_eq hd htab, hc]⟩
      · rintro ⟨hd, a, ha⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        refine ⟨hdom ▸ hd, a, Function.update s x (some a), ha, a, ?_⟩
        ext y; by_cases hy : y = x <;> simp [hy]
    · rw [DomTeam.teamEx_of_notMem hx]
      have hdom : (insert x X.dom).erase x = X.dom := Finset.erase_insert hx
      constructor
      · rintro ⟨hd, _, t, ht, _, htab⟩
        exact mem_of_update_eq_of_notMem hx hd ht htab
      · intro hs
        refine ⟨hdom ▸ X.mem_dom s hs, Classical.arbitrary M, s, hs, Classical.arbitrary M, rfl⟩

@[simp]
lemma DomTeam.teamAll_extendUniv (x : V) (X : DomTeam V M) [Nonempty M] :
    (X.extendUniv x).teamAll x = X.teamEx x := by
  have hmem : x ∈ (X.extendUniv x).dom := by simp
  ext s
  · simp
  · rw [DomTeam.mem_teamAll_iff_of_mem hmem]
    by_cases hx : x ∈ X.dom
    · rw [DomTeam.mem_teamEx_iff_of_mem hx]
      constructor
      · rintro ⟨hd, ha⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        obtain ⟨t, ht, _, htab⟩ := ha (Classical.arbitrary M)
        obtain ⟨c, hc⟩ := update_erase_restore (X.mem_dom t ht) hx
        exact ⟨hdom ▸ hd, c, by
          rwa [eq_restrictAssign_of_update_eq hd htab, hc]⟩
      · rintro ⟨hd, c, hc⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        refine ⟨hdom ▸ hd, fun a ↦ ⟨Function.update s x (some c), hc, a, ?_⟩⟩
        ext y; by_cases hy : y = x <;> simp [hy]
    · rw [DomTeam.teamEx_of_notMem hx]
      have hdom : (insert x X.dom).erase x = X.dom := Finset.erase_insert hx
      constructor
      · rintro ⟨hd, ha⟩
        obtain ⟨t, ht, _, htab⟩ := ha (Classical.arbitrary M)
        exact mem_of_update_eq_of_notMem hx hd ht htab
      · intro hs
        refine ⟨hdom ▸ X.mem_dom s hs, fun a ↦ ⟨s, hs, a, rfl⟩⟩

@[simp]
lemma DomTeam.extendUniv_teamEx (x : V) (X : DomTeam V M) :
    (X.teamEx x).extendUniv x = X.extendUniv x := by
  ext t
  · by_cases hx : x ∈ X.dom <;> simp [hx]
  · by_cases hx : x ∈ X.dom
    · simp only [DomTeam.mem_extendUniv_iff, DomTeam.mem_teamEx_iff_of_mem hx]
      constructor
      · rintro ⟨s, ⟨_, b, hsb⟩, a, rfl⟩
        refine ⟨Function.update s x (some b), hsb, a, ?_⟩
        ext y; by_cases hy : y = x <;> simp [hy]
      · rintro ⟨s, hs, a, rfl⟩
        refine ⟨restrictAssign s (X.dom.erase x), ⟨?_, ?_⟩, a, ?_⟩
        · simpa [Finset.inter_eq_right.mpr (Finset.erase_subset _ _)] using
            hasDom_restrictAssign (X.mem_dom s hs) (X.dom.erase x)
        · obtain ⟨b, hb⟩ := update_erase_restore (X.mem_dom s hs) hx
          exact ⟨b, hb.symm ▸ hs⟩
        · ext y
          by_cases hy : y = x
          · rw [hy]; simp
          · have hy' : y ∈ X.dom.erase x ↔ y ∈ X.dom := by simp [Finset.mem_erase, hy]
            by_cases hyd : y ∈ X.dom
            · simp [hy, hy'.mpr hyd]
            · have hnone : s y = none :=
                Option.not_isSome_iff_eq_none.mp (mt (X.mem_dom s hs y).mp hyd)
              simp [hy, hy', hyd, hnone]
    · simp [DomTeam.teamEx_of_notMem hx]

lemma DomTeam.teamEx_extendFun (x : V) (f : (V → Option M) → M) (X : DomTeam V M) :
    (X.extendFun x f).teamEx x = X.teamEx x := by
  have hmem : x ∈ (X.extendFun x f).dom := by simp
  ext s
  · simp
  · rw [DomTeam.mem_teamEx_iff_of_mem hmem]
    by_cases hx : x ∈ X.dom
    · rw [DomTeam.mem_teamEx_iff_of_mem hx]
      constructor
      · rintro ⟨hd, _, t, ht, hta⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        obtain ⟨c, hc⟩ := update_erase_restore (X.mem_dom t ht) hx
        exact ⟨hdom ▸ hd, c, by
          rwa [eq_restrictAssign_of_update_eq hd hta, hc]⟩
      · rintro ⟨hd, a, ha⟩
        have hdom : (insert x X.dom).erase x = X.dom.erase x := by simp
        refine ⟨hdom ▸ hd, f (Function.update s x (some a)),
          Function.update s x (some a), ha, ?_⟩
        ext y; by_cases hy : y = x <;> simp [hy]
    · rw [DomTeam.teamEx_of_notMem hx]
      have hdom : (insert x X.dom).erase x = X.dom := Finset.erase_insert hx
      constructor
      · rintro ⟨hd, _, t, ht, hta⟩
        exact mem_of_update_eq_of_notMem hx hd ht hta
      · intro hs
        exact ⟨hdom ▸ X.mem_dom s hs, f s, s, hs, rfl⟩

/-- Iterated `teamEx` over a list of variables. -/
@[expose] def DomTeam.teamExList (xs : List V) (X : DomTeam V M) : DomTeam V M :=
  xs.foldr DomTeam.teamEx X

@[simp] lemma DomTeam.teamExList_nil (X : DomTeam V M) : X.teamExList [] = X := rfl
@[simp] lemma DomTeam.teamExList_cons (x : V) (xs : List V) (X : DomTeam V M) :
    X.teamExList (x :: xs) = (X.teamExList xs).teamEx x := rfl

@[simp] lemma DomTeam.teamExList_dom (xs : List V) (X : DomTeam V M) :
    (X.teamExList xs).dom = xs.foldr (fun x d ↦ d.erase x) X.dom := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Iterated `teamAll` over a list of variables. -/
@[expose] def DomTeam.teamAllList (xs : List V) (X : DomTeam V M) : DomTeam V M :=
  xs.foldr DomTeam.teamAll X

@[simp] lemma DomTeam.teamAllList_nil (X : DomTeam V M) : X.teamAllList [] = X := rfl
@[simp] lemma DomTeam.teamAllList_cons (x : V) (xs : List V) (X : DomTeam V M) :
    X.teamAllList (x :: xs) = (X.teamAllList xs).teamAll x := rfl

/-- Iterated universal extension `X[M/xs]` over a list of variables. -/
@[expose] def DomTeam.extendUnivList (xs : List V) (X : DomTeam V M) : DomTeam V M :=
  xs.foldr DomTeam.extendUniv X

@[simp] lemma DomTeam.extendUnivList_nil (X : DomTeam V M) : X.extendUnivList [] = X := rfl
@[simp] lemma DomTeam.extendUnivList_cons (x : V) (xs : List V) (X : DomTeam V M) :
    X.extendUnivList (x :: xs) = (X.extendUnivList xs).extendUniv x := rfl

@[simp] lemma DomTeam.extendUnivList_dom (xs : List V) (X : DomTeam V M) :
    (X.extendUnivList xs).dom = xs.foldr insert X.dom := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

end Operations

section Relations

/-- `s(xs)` as a tuple `Fin n → M` when `xs : Fin n → V` lies in `s`'s domain (`[Nonempty M]`). -/
@[expose] noncomputable def evalVarTuple [Nonempty M] (s : V → Option M) {n : ℕ}
    (xs : Fin n → V) : Fin n → M :=
  fun i ↦ toTotal s (xs i)

/-- Relation `X(xs)` corresponding to a team `X` along tuple `xs : Fin n → V`. -/
@[expose] def DomTeam.relOf (X : DomTeam V M) {n : ℕ} (xs : Fin n → V) : Set (Fin n → M) :=
  { a : Fin n → M | ∃ s ∈ X, ∀ i, s (xs i) = some (a i) }

@[simp]
lemma DomTeam.mem_relOf_iff {X : DomTeam V M} {n : ℕ} {xs : Fin n → V} {a : Fin n → M} :
    a ∈ X.relOf xs ↔ ∃ s ∈ X, ∀ i, s (xs i) = some (a i) := Iff.rfl

end Relations

end

end Papers.arxiv_2404_17295
