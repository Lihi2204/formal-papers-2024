module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Predicative Sup-Lattices and Small Bases

Develops the predicative universe-polymorphic theory of $\mathcal{V}$-sup-lattices and
$\mathcal{V}$-bases from Section 4 of Ian Ray, *Tarski's least fixed point theorem: A predicative
type theoretic formulation* (`arXiv:2401.00841`).

## Main declarations

- `Papers.arxiv_2401_00841.HasSmallSup`: typeclass equipping a partial order
  $L : \mathrm{Type}\ u$ with suprema for all $\mathcal{V}$-indexed families (`smallSup`).
- `Papers.arxiv_2401_00841.SmallBasis`: a $\mathcal{V}$-small generating family
  $\beta : B \to L$ recovering every element $x : L$ as the join of its principal down-set
  `downSet β x`.
- `Papers.arxiv_2401_00841.singletonBasis`, `Papers.arxiv_2401_00841.listBasis`: the singleton
  and finite-list bases for `Set A` ($A : \mathrm{Type}\ v$).
- `Papers.arxiv_2401_00841.smallSup_mono_of_subset`: monotonicity of subset-indexed suprema.
- `Papers.arxiv_2401_00841.isGLB_smallInf`: existence of greatest lower bounds for all
  $\mathcal{V}$-indexed families in a $\mathcal{V}$-generated sup-lattice.
- `Papers.arxiv_2401_00841.isLUB_comp_of_surjective`,
  `Papers.arxiv_2401_00841.isLUB_comp_equiv`: invariance of suprema under reindexing along
  surjections and equivalences across arbitrary universes.

## Source correspondence

- `main.tex` (`sec:4`, `arXiv:2401.00841`):
  - `def:poset`, `def:endomap`: standard Mathlib `PartialOrder` and `Monotone`.
  - `def:sup-lattice`: `HasSmallSup`.
  - `def:basis`: `SmallBasis`, `downSet`.
  - `ex:pow-basis`: `singletonBasis`, `listBasis`.
  - `prop:subset-preserve-sup`: `smallSup_mono_of_subset`.
  - Unlabelled Proposition (`sec:4`, existence of infima): `lowerBoundSet`, `smallInf`,
    `isGLB_smallInf`.
  - `prop:surj-same-sup`: `isLUB_comp_of_surjective`, `smallSup_comp_surjective`.
  - `cor:equiv-same-sup`: `isLUB_comp_equiv`, `smallSup_comp_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_00841

universe u v t

/-! ### $\mathcal{V}$-Sup-Lattices -/

/-- A partial order $L : \mathrm{Type}\ u$ is a $\mathcal{V}$-sup-lattice when it admits least
upper bounds (`smallSup`) for all families indexed by types in $\mathrm{Type}\ v$. -/
class HasSmallSup (L : Type u) [PartialOrder L] where
  /-- Supremum of a $\mathcal{V}$-indexed family. -/
  smallSup : {I : Type v} → (I → L) → L
  /-- Every member of a $\mathcal{V}$-indexed family lies below its `smallSup`. -/
  le_smallSup : ∀ {I : Type v} (α : I → L) (i : I), α i ≤ smallSup α
  /-- Any upper bound of a $\mathcal{V}$-indexed family lies above its `smallSup`. -/
  smallSup_le : ∀ {I : Type v} (α : I → L) {x : L}, (∀ i, α i ≤ x) → smallSup α ≤ x

open HasSmallSup

/-- The bottom element of a $\mathcal{V}$-sup-lattice, defined as the supremum of the empty
family. -/
def smallBot (L : Type u) [PartialOrder L] [HasSmallSup.{u, v} L] : L :=
  smallSup (PEmpty.elim : PEmpty.{v + 1} → L)

section HasSmallSup

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- Pointwise monotonicity of `smallSup` over a fixed $\mathcal{V}$-small index type. -/
theorem smallSup_mono {I : Type v} {α β : I → L} (h : ∀ i, α i ≤ β i) :
    smallSup α ≤ smallSup β :=
  smallSup_le α fun i ↦ (h i).trans (le_smallSup β i)

/-- Congruence of `smallSup` under pointwise equality of families. -/
theorem smallSup_congr {I : Type v} {α β : I → L} (h : ∀ i, α i = β i) :
    smallSup α = smallSup β :=
  le_antisymm (smallSup_mono fun i ↦ (h i).le) (smallSup_mono fun i ↦ (h i).ge)

/-- The `smallSup` of a constant family over a nonempty index type equals that constant. -/
@[simp]
theorem smallSup_const {I : Type v} [Nonempty I] (x : L) :
    smallSup (fun _ : I ↦ x) = x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact le_antisymm (smallSup_le _ fun _ ↦ le_rfl) (le_smallSup (fun _ : I ↦ x) i₀)

/-- Every element of a $\mathcal{V}$-sup-lattice lies above `smallBot`. -/
@[simp]
theorem smallBot_le (x : L) : smallBot.{u, v} L ≤ x :=
  smallSup_le _ fun e ↦ PEmpty.elim e

/-- `smallSup α` is the least upper bound of `Set.range α`. -/
theorem isLUB_smallSup {I : Type v} (α : I → L) : IsLUB (Set.range α) (smallSup α) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_smallSup α i
  · intro x hx
    exact smallSup_le α fun i ↦ hx ⟨i, rfl⟩

/-- Any least upper bound of `Set.range α` equals `smallSup α`. -/
theorem smallSup_eq_of_isLUB {I : Type v} {α : I → L} {x : L} (hx : IsLUB (Set.range α) x) :
    smallSup α = x :=
  (isLUB_smallSup α).unique hx

end HasSmallSup

/-- Every Mathlib `CompleteSemilatticeSup` canonically forms a `HasSmallSup.{u, v}` for every
universe `v` via `iSup`. -/
instance instHasSmallSupOfCompleteSemilatticeSup (L : Type u) [CompleteSemilatticeSup L] :
    HasSmallSup.{u, v} L where
  smallSup α := ⨆ i, α i
  le_smallSup _ i := le_sSup ⟨i, rfl⟩
  smallSup_le _ _ h := sSup_le (Set.forall_mem_range.mpr h)

@[simp]
theorem smallSup_eq_iSup {L : Type u} [CompleteSemilatticeSup L] {I : Type v} (α : I → L) :
    smallSup α = ⨆ i, α i :=
  rfl

/-! ### Small Bases -/

/-- A $\mathcal{V}$-basis for a $\mathcal{V}$-sup-lattice $L$ consists of a type
$B : \mathrm{Type}\ v$ and a map $\beta : B \to L$ such that each comparison $\beta(b) \leq x$ is
$\mathcal{V}$-small and every $x : L$ equals the join of $\{b : B \mid \beta(b) \leq x\}$. -/
structure SmallBasis (L : Type u) [PartialOrder L] [HasSmallSup.{u, v} L] where
  /-- The small carrier type of basic elements. -/
  Carrier : Type v
  /-- The embedding of basic elements into $L$. -/
  toFun : Carrier → L
  /-- Each order comparison $\beta(b) \leq x$ is $\mathcal{V}$-small. -/
  le_small_of_apply : ∀ (b : Carrier) (x : L), Small.{v} (PLift (toFun b ≤ x))
  /-- Every element $x : L$ is the supremum of all basic elements below $x$. -/
  smallSup_downSet_eq :
    ∀ x : L, smallSup (fun p : {b : Carrier // toFun b ≤ x} ↦ toFun p.1) = x

instance {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L] :
    CoeFun (SmallBasis.{u, v} L) (fun β ↦ β.Carrier → L) where
  coe := SmallBasis.toFun

section SmallBasis

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L] (β : SmallBasis.{u, v} L)

/-- The principal down-set $\downarrow^B x = \{b \in B \mid \beta(b) \leq x\}$ of $x : L$ in
the basis `β`. -/
def downSet (x : L) : Set β.Carrier :=
  {b : β.Carrier | β b ≤ x}

@[simp]
theorem mem_downSet_iff {x : L} {b : β.Carrier} : b ∈ downSet β x ↔ β b ≤ x :=
  Iff.rfl

/-- `downSet β` is monotone in $x : L$. -/
theorem downSet_mono {x y : L} (hxy : x ≤ y) : downSet β x ⊆ downSet β y :=
  fun _ hb ↦ le_trans hb hxy

/-- Every $x : L$ equals the `smallSup` of its basis down-set `downSet β x`. -/
@[simp]
theorem smallSup_downSet (x : L) :
    smallSup (fun p : downSet β x ↦ β p.1) = x :=
  β.smallSup_downSet_eq x

/-- Order in $L$ is characterized by inclusion of basis down-sets. -/
theorem le_iff_downSet_subset {x y : L} : x ≤ y ↔ downSet β x ⊆ downSet β y := by
  refine ⟨downSet_mono β, fun h ↦ ?_⟩
  calc
    x = smallSup (fun p : downSet β x ↦ β p.1) := (smallSup_downSet β x).symm
    _ ≤ smallSup (fun p : downSet β y ↦ β p.1) :=
      smallSup_le _ fun p ↦ le_smallSup (fun q : downSet β y ↦ β q.1) ⟨p.1, h p.2⟩
    _ = y := smallSup_downSet β y

/-- Two elements of $L$ with the same basis down-set are equal. -/
theorem ext_downSet {x y : L} (h : downSet β x = downSet β y) : x = y :=
  le_antisymm ((le_iff_downSet_subset β).mpr h.subset)
    ((le_iff_downSet_subset β).mpr h.symm.subset)

end SmallBasis

/-! ### Bases for Powerset Lattices -/

/-- The singleton basis $a \mapsto \{a\} : A \to \mathrm{Set}\ A$ on the powerset lattice of a
type $A : \mathrm{Type}\ v$. -/
def singletonBasis (A : Type v) : SmallBasis.{v, v} (Set A) where
  Carrier := A
  toFun a := {a}
  le_small_of_apply _ _ := small_zero _
  smallSup_downSet_eq X := by
    ext x
    simp only [smallSup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_singleton_iff,
      Set.singleton_subset_iff, Subtype.exists, exists_prop]
    exact ⟨fun ⟨a, haX, hxa⟩ ↦ hxa ▸ haX, fun hxX ↦ ⟨x, hxX, rfl⟩⟩

@[simp]
theorem singletonBasis_apply (A : Type v) (a : A) : singletonBasis A a = {a} :=
  rfl

/-- The finite-list basis $l \mapsto \{x \mid x \in l\} : \mathrm{List}\ A \to \mathrm{Set}\ A$
on the powerset lattice of a type $A : \mathrm{Type}\ v$. -/
def listBasis (A : Type v) : SmallBasis.{v, v} (Set A) where
  Carrier := List A
  toFun l := {x : A | x ∈ l}
  le_small_of_apply _ _ := small_zero _
  smallSup_downSet_eq X := by
    ext x
    simp only [smallSup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_ofPred_eq,
      Subtype.exists, exists_prop]
    refine ⟨fun ⟨l, hlX, hxl⟩ ↦ hlX hxl, fun hxX ↦ ?_⟩
    exact ⟨[x], fun y hy ↦ by simp only [List.mem_singleton] at hy; exact hy ▸ hxX,
      List.mem_singleton.mpr rfl⟩

@[simp]
theorem mem_listBasis_iff (A : Type v) (l : List A) (x : A) :
    x ∈ listBasis A l ↔ x ∈ l :=
  Iff.rfl

@[simp]
theorem listBasis_nil (A : Type v) : listBasis A [] = ∅ := by
  ext x
  simp

@[simp]
theorem listBasis_cons (A : Type v) (x : A) (l : List A) :
    listBasis A (x :: l) = {x} ∪ listBasis A l := by
  ext y
  simp

/-! ### Subset Monotonicity, Small Infima, and Surjective Reindexing -/

/-- Monotonicity of subset-indexed suprema: if $S \subseteq R$ in $\mathrm{Set}\ A$
($A : \mathrm{Type}\ v$) and $m : A \to L$, then
$\bigvee_{a \in S} m(a) \leq \bigvee_{a \in R} m(a)$. -/
theorem smallSup_mono_of_subset {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    {A : Type v} (m : A → L) {S R : Set A} (hSR : S ⊆ R) :
    smallSup (fun p : S ↦ m p.1) ≤ smallSup (fun p : R ↦ m p.1) :=
  smallSup_le _ fun p ↦ le_smallSup (fun q : R ↦ m q.1) ⟨p.1, hSR p.2⟩

/-- The set of basis lower bounds of a $\mathcal{V}$-indexed family $\alpha : I \to L$. -/
def lowerBoundSet {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} (α : I → L) : Set β.Carrier :=
  {b : β.Carrier | ∀ i : I, β b ≤ α i}

@[simp]
theorem mem_lowerBoundSet_iff {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} {α : I → L} {b : β.Carrier} :
    b ∈ lowerBoundSet β α ↔ ∀ i : I, β b ≤ α i :=
  Iff.rfl

/-- The infimum of a $\mathcal{V}$-indexed family $\alpha : I \to L$ in a $\mathcal{V}$-generated
sup-lattice, constructed as the supremum of all basis elements below every $\alpha(i)$. -/
def smallInf {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} (α : I → L) : L :=
  smallSup (fun p : lowerBoundSet β α ↦ β p.1)

/-- Every $\mathcal{V}$-generated sup-lattice has all $\mathcal{V}$-indexed infima: `smallInf β α`
is the greatest lower bound of `Set.range α`. -/
theorem isGLB_smallInf {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} (α : I → L) :
    IsGLB (Set.range α) (smallInf β α) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact smallSup_le _ fun p ↦ p.2 i
  · intro l hl
    have hsub : downSet β l ⊆ lowerBoundSet β α := fun b hb i ↦
      le_trans hb (hl ⟨i, rfl⟩)
    calc
      l = smallSup (fun p : downSet β l ↦ β p.1) := (smallSup_downSet β l).symm
      _ ≤ smallSup (fun p : lowerBoundSet β α ↦ β p.1) :=
        smallSup_mono_of_subset β hsub
      _ = smallInf β α := rfl

theorem smallInf_le {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} (α : I → L) (i : I) :
    smallInf β α ≤ α i :=
  (isGLB_smallInf β α).1 ⟨i, rfl⟩

theorem le_smallInf {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) {I : Type v} (α : I → L) {l : L} (hl : ∀ i, l ≤ α i) :
    l ≤ smallInf β α := by
  refine (isGLB_smallInf β α).2 ?_
  rintro _ ⟨i, rfl⟩
  exact hl i

/-- Reindexing a family $m : Y \to L$ ($Y : \mathrm{Type}\ t$) along a surjection
$s : X \twoheadrightarrow Y$ from $X : \mathrm{Type}\ v$ yields a $\mathcal{V}$-indexed family
whose `smallSup` is the least upper bound of `Set.range m`. -/
theorem isLUB_comp_of_surjective {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    {X : Type v} {Y : Type t} (m : Y → L) {s : X → Y} (hs : Function.Surjective s) :
    IsLUB (Set.range m) (smallSup (m ∘ s)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact le_smallSup (m ∘ s) x
  · intro u hu
    exact smallSup_le (m ∘ s) fun x ↦ hu ⟨s x, rfl⟩

/-- Reindexing along an equivalence $e : X \simeq Y$ ($X : \mathrm{Type}\ v$,
$Y : \mathrm{Type}\ t$) preserves the least upper bound property. -/
theorem isLUB_comp_equiv {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    {X : Type v} {Y : Type t} (m : Y → L) (e : X ≃ Y) :
    IsLUB (Set.range m) (smallSup (m ∘ e)) :=
  isLUB_comp_of_surjective m e.surjective

/-- When both index types lie in $\mathrm{Type}\ v$, reindexing along a surjection preserves
`smallSup`. -/
theorem smallSup_comp_surjective {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    {X Y : Type v} (m : Y → L) {s : X → Y} (hs : Function.Surjective s) :
    smallSup (m ∘ s) = smallSup m :=
  (isLUB_comp_of_surjective m hs).unique (isLUB_smallSup m)

/-- When both index types lie in $\mathrm{Type}\ v$, reindexing along an equivalence preserves
`smallSup`. -/
theorem smallSup_comp_equiv {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    {X Y : Type v} (m : Y → L) (e : X ≃ Y) :
    smallSup (m ∘ e) = smallSup m :=
  smallSup_comp_surjective m e.surjective

end Papers.arxiv_2401_00841
