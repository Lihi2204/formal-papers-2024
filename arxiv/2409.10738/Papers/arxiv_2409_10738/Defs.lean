module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.Lattice.ModularIntervalLength
public import Mathlib.Order.Cover
public import Mathlib.Order.PFilter
public import Mathlib.Order.Sublattice

import Mathlib.Tactic.FinCases

/-!
# Section 1: Finite-Length Lattices and $S$-Glued Systems

This module formalizes Section 1 of Christian Herrmann, *S-Glued sums of lattices*
(`arXiv:2409.10738`, translated by Dale R. Worley), together with Definition T.1 from
Translator's Note 2, using standard Lean axioms:

1. **Finite-length lattices**: chain-induction and well-foundedness helpers for
   `FiniteDimensionalOrder`.
2. **$S$-glued systems (`SGluedSystem`)**: families $L_x\ (x \in S)$ of bounded lattices in a
   common carrier satisfying axioms (1)–(4) (expressed via Mathlib's `Order.IsPFilter` and
   `Order.IsIdeal`), weak and strong (self-dual) monotonicity, and the two Section 1
   non-examples violating (1) and (4) respectively.
3. **Elementary properties (5)–(9)**: interval characterization $L_x \cap L_y = [0_y, 1_x]$,
   monotonicity along intervals $x \le z \le y$, $L_x \cap L_y = L_{x \wedge y} \cap L_{x \vee y}$,
   agreement of order, join, and meet on $L_x \cap L_y$, and upward transfer (9).

## Main declarations

- `Papers.«arxiv-2409.10738».wellFoundedLT_of_finiteDimensionalOrder`,
  `Papers.«arxiv-2409.10738».wellFoundedGT_of_finiteDimensionalOrder`,
  `Papers.«arxiv-2409.10738».exists_covBy_le_of_lt`,
  `Papers.«arxiv-2409.10738».exists_le_covBy_of_lt`,
  `Papers.«arxiv-2409.10738».covBy_induction_right`,
  `Papers.«arxiv-2409.10738».covBy_induction_left`: chain conditions and covering induction.
- `Papers.«arxiv-2409.10738».Order.isPFilter_of_forall_inf`,
  `Papers.«arxiv-2409.10738».Order.isIdeal_of_forall_sup`: semilattice filter/ideal constructors.
- `Papers.«arxiv-2409.10738».SGluedSystem`: $S$-glued system of bounded lattices (axioms (1)–(4)).
- `Papers.«arxiv-2409.10738».SGluedSystem.IsWeaklyMonotone`,
  `Papers.«arxiv-2409.10738».SGluedSystem.IsStronglyMonotone`: weak and self-dual monotonicity.
- `Papers.«arxiv-2409.10738».SGluedSystem.inter_eq_Icc`,
  `Papers.«arxiv-2409.10738».SGluedSystem.inter_subset_of_le_of_le`,
  `Papers.«arxiv-2409.10738».SGluedSystem.inter_eq_inf_sup`,
  `Papers.«arxiv-2409.10738».SGluedSystem.inter_isInterval_and_ops`,
  `Papers.«arxiv-2409.10738».SGluedSystem.le_sup_of_mem`: properties (5)–(9).
- `Papers.«arxiv-2409.10738».Ex2Elem`, `Papers.«arxiv-2409.10738».not_sGluedSystem_ex1`,
  `Papers.«arxiv-2409.10738».not_sGluedSystem_ex2`: faithful Section 1 counterexamples.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 1 (pp. 2–4), conditions (1)–(4), non-examples (p. 3), and
  statements (5)–(9).
- `Herr1973a-en.v3.tex`, Translator's Note 2 (p. 22), Definition T.1.

## Formalization notes

See `Papers/arxiv-2409.10738/README.md` (`## Formalization Notes`) for Translator's Notes 1–3.
-/

public section

namespace Papers.arxiv_2409_10738

section FiniteLengthHelpers

/-- Every `FiniteDimensionalOrder` satisfies the descending chain condition `WellFoundedLT`. -/
lemma wellFoundedLT_of_finiteDimensionalOrder (α : Type*) [Preorder α]
    [FiniteDimensionalOrder α] : WellFoundedLT α :=
  SetRel.IsWellFounded.of_finiteDimensional {(x, y) : α × α | x < y}

/-- Every `FiniteDimensionalOrder` satisfies the ascending chain condition `WellFoundedGT`. -/
lemma wellFoundedGT_of_finiteDimensionalOrder (α : Type*) [Preorder α]
    [FiniteDimensionalOrder α] : WellFoundedGT α :=
  SetRel.IsWellFounded.inv_of_finiteDimensional {(x, y) : α × α | x < y}

/-- In a `FiniteDimensionalOrder`, `x < y` implies the existence of `z` with `x ⋖ z ≤ y`. -/
lemma exists_covBy_le_of_lt {α : Type*} [PartialOrder α] [FiniteDimensionalOrder α]
    {x y : α} (hxy : x < y) : ∃ z : α, x ⋖ z ∧ z ≤ y := by
  have : WellFoundedLT α := wellFoundedLT_of_finiteDimensionalOrder α
  exact _root_.exists_covBy_le_of_lt hxy

/-- In a `FiniteDimensionalOrder`, `x < y` implies the existence of `z` with `x ≤ z ⋖ y`. -/
lemma exists_le_covBy_of_lt {α : Type*} [PartialOrder α] [FiniteDimensionalOrder α]
    {x y : α} (hxy : x < y) : ∃ z : α, x ≤ z ∧ z ⋖ y := by
  have : WellFoundedGT α := wellFoundedGT_of_finiteDimensionalOrder α
  exact _root_.exists_le_covBy_of_lt hxy

/-- Induction along covering steps in a `FiniteDimensionalOrder`: if `P x` holds and `P` is
preserved from `u` to `v` whenever `x ≤ u ⋖ v ≤ y`, then `P y` holds for all `y ≥ x`. -/
lemma covBy_induction_right {α : Type*} [PartialOrder α] [FiniteDimensionalOrder α]
    {P : α → Prop} {x y : α} (hx : P x)
    (hstep : ∀ ⦃u v : α⦄, x ≤ u → u ⋖ v → v ≤ y → P u → P v) (hxy : x ≤ y) : P y := by
  have hwf : WellFounded (· < · : α → α → Prop) :=
    let _ : WellFoundedLT α := wellFoundedLT_of_finiteDimensionalOrder α
    wellFounded_lt
  induction y using hwf.induction with
  | h y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hx
    · obtain ⟨u, hxu, huy⟩ := exists_le_covBy_of_lt hlt
      exact hstep hxu huy le_rfl
        (ih u huy.1 (fun a b hau hab hbu ↦ hstep hau hab (hbu.trans huy.le)) hxu)

/-- Downward induction along covering steps in a `FiniteDimensionalOrder`: if `P y` holds and `P`
is preserved from `v` to `u` whenever `x ≤ u ⋖ v ≤ y`, then `P x` holds for all `x ≤ y`. -/
lemma covBy_induction_left {α : Type*} [PartialOrder α] [FiniteDimensionalOrder α]
    {P : α → Prop} {x y : α} (hy : P y)
    (hstep : ∀ ⦃u v : α⦄, x ≤ u → u ⋖ v → v ≤ y → P v → P u) (hxy : x ≤ y) : P x := by
  have hwf : WellFounded (· > · : α → α → Prop) :=
    let _ : WellFoundedGT α := wellFoundedGT_of_finiteDimensionalOrder α
    wellFounded_gt
  induction x using hwf.induction with
  | h x ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hy
    · obtain ⟨v, hxv, hvy⟩ := exists_covBy_le_of_lt hlt
      exact hstep le_rfl hxv hvy
        (ih v hxv.1 (fun a b hva hab hby ↦ hstep (hxv.le.trans hva) hab hby) hvy)

end FiniteLengthHelpers

section FilterIdealConstructors

/-- Construct `Order.IsPFilter` on a meet-semilattice from nonemptiness, upward closure, and
closure under binary meets. -/
lemma Order.isPFilter_of_forall_inf {L : Type*} [SemilatticeInf L] {F : Set L}
    (hne : F.Nonempty) (hup : ∀ ⦃a b : L⦄, a ∈ F → a ≤ b → b ∈ F)
    (hinf : ∀ ⦃a b : L⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F) : _root_.Order.IsPFilter F :=
  _root_.Order.IsPFilter.of_def hne
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩)
    (fun {_ _} hab ha ↦ hup ha hab)

/-- Construct `Order.IsIdeal` on a join-semilattice from nonemptiness, downward closure, and
closure under binary joins. -/
lemma Order.isIdeal_of_forall_sup {L : Type*} [SemilatticeSup L] {I : Set L}
    (hne : I.Nonempty) (hdown : ∀ ⦃a b : L⦄, a ≤ b → b ∈ I → a ∈ I)
    (hsup : ∀ ⦃a b : L⦄, a ∈ I → b ∈ I → a ⊔ b ∈ I) : _root_.Order.IsIdeal I :=
  ⟨fun {_ _} hab hb ↦ hdown hab hb, hne,
    fun a ha b hb ↦ ⟨a ⊔ b, hsup ha hb, le_sup_left, le_sup_right⟩⟩

end FilterIdealConstructors

section SGluedSystemDefs

/-- An **$S$-glued system** of bounded lattices $L_x\ (x \in S)$ inside an ambient carrier type
`α` indexed by a lattice `S`, satisfying Herrmann's conditions (1)–(4). -/
structure SGluedSystem (S : Type*) [Lattice S] (α : Type*) where
  /-- Underlying subset $L_x \subseteq \alpha$ for each $x \in S$. -/
  carrier : S → Set α
  /-- Lattice structure on each fiber $L_x$. -/
  instLattice : ∀ x : S, Lattice (carrier x)
  /-- Bounded order structure $(0_x, 1_x)$ on each fiber $L_x$. -/
  instBoundedOrder : ∀ x : S, BoundedOrder (carrier x)
  /-- Condition (1): for $x \le y$, if $L_x \cap L_y \neq \emptyset$, then $L_x \cap L_y$ is a
  filter of $L_x$ and an ideal of $L_y$. -/
  glued_filter_ideal : ∀ x y : S, x ≤ y → (carrier x ∩ carrier y).Nonempty →
    @_root_.Order.IsPFilter (carrier x)
      (@PartialOrder.toPreorder _ (@SemilatticeInf.toPartialOrder _
        (@Lattice.toSemilatticeInf _ (instLattice x))))
      {a : carrier x | a.1 ∈ carrier y} ∧
    @_root_.Order.IsIdeal (carrier y)
      (@Preorder.toLE _ (@PartialOrder.toPreorder _ (@SemilatticeInf.toPartialOrder _
        (@Lattice.toSemilatticeInf _ (instLattice y)))))
      {b : carrier y | b.1 ∈ carrier x}
  /-- Condition (2): for $x \le y$ and $a, b \in L_x \cap L_y$, $a \le_x b \iff a \le_y b$. -/
  glued_order_compat : ∀ x y : S, x ≤ y →
    ∀ (a b : α) (hax : a ∈ carrier x) (hay : a ∈ carrier y)
      (hbx : b ∈ carrier x) (hby : b ∈ carrier y),
      @LE.le (carrier x) (@Preorder.toLE _ (@PartialOrder.toPreorder _
        (@SemilatticeInf.toPartialOrder _ (@Lattice.toSemilatticeInf _ (instLattice x)))))
        ⟨a, hax⟩ ⟨b, hbx⟩ ↔
      @LE.le (carrier y) (@Preorder.toLE _ (@PartialOrder.toPreorder _
        (@SemilatticeInf.toPartialOrder _ (@Lattice.toSemilatticeInf _ (instLattice y)))))
        ⟨a, hay⟩ ⟨b, hby⟩
  /-- Condition (3): if $x \prec y$ in $S$, then $L_x \cap L_y \neq \emptyset$. -/
  glued_covBy_nonempty : ∀ x y : S, x ⋖ y → (carrier x ∩ carrier y).Nonempty
  /-- Condition (4): $L_x \cap L_y \subseteq L_{x \wedge y} \cap L_{x \vee y}$ for all
  $x, y \in S$. -/
  glued_inter_subset : ∀ x y : S, carrier x ∩ carrier y ⊆ carrier (x ⊓ y) ∩ carrier (x ⊔ y)

namespace SGluedSystem

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

/-- Scoped `Lattice` instance on each fiber `sys.carrier x`. -/
scoped instance instFiberLattice (x : S) : Lattice (sys.carrier x) :=
  sys.instLattice x

/-- Scoped `BoundedOrder` instance on each fiber `sys.carrier x`. -/
scoped instance instFiberBoundedOrder (x : S) : BoundedOrder (sys.carrier x) :=
  sys.instBoundedOrder x

/-- The ambient union $L = \bigcup_{x \in S} L_x$ of the fibers of an $S$-glued system. -/
def unionCarrier : Set α := ⋃ x : S, sys.carrier x

/-- Definitional equation for `unionCarrier`. -/
lemma unionCarrier_def : sys.unionCarrier = ⋃ x : S, sys.carrier x := by rfl

/-- Membership characterization for `unionCarrier`. -/
@[simp]
lemma mem_unionCarrier {a : α} : a ∈ sys.unionCarrier ↔ ∃ x : S, a ∈ sys.carrier x :=
  Set.mem_iUnion

/-- Partial order $\le_x$ inside the fiber $L_x$ lifted to `α`. -/
def fiberLe (x : S) (a b : α) : Prop :=
  ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) ≤ ⟨b, hb⟩

/-- Definitional characterization of `fiberLe`. -/
lemma fiberLe_def (x : S) (a b : α) :
    sys.fiberLe x a b ↔
      ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) ≤ ⟨b, hb⟩ :=
  Iff.rfl

/-- Strict order $<_x$ inside the fiber $L_x$ lifted to `α`. -/
def fiberLt (x : S) (a b : α) : Prop :=
  ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) < ⟨b, hb⟩

/-- Definitional characterization of `fiberLt`. -/
lemma fiberLt_def (x : S) (a b : α) :
    sys.fiberLt x a b ↔
      ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) < ⟨b, hb⟩ :=
  Iff.rfl

/-- Covering relation $\prec_x$ inside the fiber $L_x$ lifted to `α`. -/
def fiberCovBy (x : S) (a b : α) : Prop :=
  ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) ⋖ ⟨b, hb⟩

/-- Definitional characterization of `fiberCovBy`. -/
lemma fiberCovBy_def (x : S) (a b : α) :
    sys.fiberCovBy x a b ↔
      ∃ (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x), (⟨a, ha⟩ : sys.carrier x) ⋖ ⟨b, hb⟩ :=
  Iff.rfl

/-- Smallest element $0_x \in L_x$ in `α`. -/
def fiberBot (x : S) : α := (⊥ : sys.carrier x).1

/-- Definitional equation for `fiberBot`. -/
lemma fiberBot_def (x : S) : sys.fiberBot x = (⊥ : sys.carrier x).1 := by rfl

/-- Largest element $1_x \in L_x$ in `α`. -/
def fiberTop (x : S) : α := (⊤ : sys.carrier x).1

/-- Definitional equation for `fiberTop`. -/
lemma fiberTop_def (x : S) : sys.fiberTop x = (⊤ : sys.carrier x).1 := by rfl

/-- Binary join $a \sqcup_x b \in L_x$ for $a, b \in L_x$. -/
def fiberSup (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) : α :=
  ((⟨a, ha⟩ : sys.carrier x) ⊔ ⟨b, hb⟩).1

/-- Definitional equation for `fiberSup`. -/
lemma fiberSup_def (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberSup x ha hb = ((⟨a, ha⟩ : sys.carrier x) ⊔ ⟨b, hb⟩).1 := by rfl

/-- Binary meet $a \sqcap_x b \in L_x$ for $a, b \in L_x$. -/
def fiberInf (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) : α :=
  ((⟨a, ha⟩ : sys.carrier x) ⊓ ⟨b, hb⟩).1

/-- Definitional equation for `fiberInf`. -/
lemma fiberInf_def (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberInf x ha hb = ((⟨a, ha⟩ : sys.carrier x) ⊓ ⟨b, hb⟩).1 := by rfl

/-- Membership of `fiberBot x` in `sys.carrier x`. -/
@[simp]
lemma fiberBot_mem (x : S) : sys.fiberBot x ∈ sys.carrier x := (⊥ : sys.carrier x).2

/-- Membership of `fiberTop x` in `sys.carrier x`. -/
@[simp]
lemma fiberTop_mem (x : S) : sys.fiberTop x ∈ sys.carrier x := (⊤ : sys.carrier x).2

/-- Membership of `fiberSup x ha hb` in `sys.carrier x`. -/
@[simp]
lemma fiberSup_mem (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberSup x ha hb ∈ sys.carrier x :=
  ((⟨a, ha⟩ : sys.carrier x) ⊔ ⟨b, hb⟩).2

/-- Membership of `fiberInf x ha hb` in `sys.carrier x`. -/
@[simp]
lemma fiberInf_mem (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberInf x ha hb ∈ sys.carrier x :=
  ((⟨a, ha⟩ : sys.carrier x) ⊓ ⟨b, hb⟩).2

/-- Left fiber membership from `sys.fiberLe x a b`. -/
lemma fiberLe_mem_left {x : S} {a b : α} (h : sys.fiberLe x a b) : a ∈ sys.carrier x := h.1

/-- Right fiber membership from `sys.fiberLe x a b`. -/
lemma fiberLe_mem_right {x : S} {a b : α} (h : sys.fiberLe x a b) : b ∈ sys.carrier x := h.2.1

/-- Lifting a fiber inequality `(⟨a, ha⟩ : sys.carrier x) ≤ ⟨b, hb⟩` to `sys.fiberLe x a b`. -/
lemma fiberLe_of_subtype_le {x : S} {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x)
    (h : (⟨a, ha⟩ : sys.carrier x) ≤ ⟨b, hb⟩) : sys.fiberLe x a b :=
  ⟨ha, hb, h⟩

/-- Extracting a fiber inequality from `sys.fiberLe x a b`. -/
lemma subtype_le_of_fiberLe {x : S} {a b : α} (h : sys.fiberLe x a b) (ha : a ∈ sys.carrier x)
    (hb : b ∈ sys.carrier x) : (⟨a, ha⟩ : sys.carrier x) ≤ ⟨b, hb⟩ :=
  h.2.2

/-- Left fiber membership from `sys.fiberLt x a b`. -/
lemma fiberLt_mem_left {x : S} {a b : α} (h : sys.fiberLt x a b) : a ∈ sys.carrier x := h.1

/-- Right fiber membership from `sys.fiberLt x a b`. -/
lemma fiberLt_mem_right {x : S} {a b : α} (h : sys.fiberLt x a b) : b ∈ sys.carrier x := h.2.1

/-- Lifting a strict fiber inequality to `sys.fiberLt x a b`. -/
lemma fiberLt_of_subtype_lt {x : S} {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x)
    (h : (⟨a, ha⟩ : sys.carrier x) < ⟨b, hb⟩) : sys.fiberLt x a b :=
  ⟨ha, hb, h⟩

/-- Extracting a strict fiber inequality from `sys.fiberLt x a b`. -/
lemma subtype_lt_of_fiberLt {x : S} {a b : α} (h : sys.fiberLt x a b) (ha : a ∈ sys.carrier x)
    (hb : b ∈ sys.carrier x) : (⟨a, ha⟩ : sys.carrier x) < ⟨b, hb⟩ :=
  h.2.2

/-- Left fiber membership from `sys.fiberCovBy x a b`. -/
lemma fiberCovBy_mem_left {x : S} {a b : α} (h : sys.fiberCovBy x a b) : a ∈ sys.carrier x := h.1

/-- Right fiber membership from `sys.fiberCovBy x a b`. -/
lemma fiberCovBy_mem_right {x : S} {a b : α} (h : sys.fiberCovBy x a b) : b ∈ sys.carrier x := h.2.1

/-- Lifting a fiber covering relation to `sys.fiberCovBy x a b`. -/
lemma fiberCovBy_of_subtype_covBy {x : S} {a b : α} (ha : a ∈ sys.carrier x)
    (hb : b ∈ sys.carrier x) (h : (⟨a, ha⟩ : sys.carrier x) ⋖ ⟨b, hb⟩) :
    sys.fiberCovBy x a b :=
  ⟨ha, hb, h⟩

/-- Extracting a fiber covering relation from `sys.fiberCovBy x a b`. -/
lemma subtype_covBy_of_fiberCovBy {x : S} {a b : α} (h : sys.fiberCovBy x a b)
    (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    (⟨a, ha⟩ : sys.carrier x) ⋖ ⟨b, hb⟩ :=
  h.2.2

/-- Condition (1), filter upward-closure: for $x \le y$, if $a \in L_x \cap L_y$ and
$a \le_x b$, then $b \in L_y$. -/
lemma glued_filter_mem_of_le {x y : S} (hxy : x ≤ y) {a b : α}
    (hay : a ∈ sys.carrier y) (hab : sys.fiberLe x a b) : b ∈ sys.carrier y := by
  rcases hab with ⟨hax, hbx, hle⟩
  obtain ⟨hf, _⟩ := sys.glued_filter_ideal x y hxy ⟨a, hax, hay⟩
  exact hf.toPFilter.mem_of_le (x := ⟨a, hax⟩) (y := ⟨b, hbx⟩) hle hay

/-- Condition (1), filter meet-closure: for $x \le y$ and $a, b \in L_x \cap L_y$,
$a \sqcap_x b \in L_y$. -/
lemma glued_filter_inf_mem {x y : S} (hxy : x ≤ y) {a b : α}
    (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y)
    (hbx : b ∈ sys.carrier x) (hby : b ∈ sys.carrier y) :
    sys.fiberInf x hax hbx ∈ sys.carrier y := by
  obtain ⟨hf, _⟩ := sys.glued_filter_ideal x y hxy ⟨a, hax, hay⟩
  exact hf.toPFilter.inf_mem (x := ⟨a, hax⟩) (y := ⟨b, hbx⟩) hay hby

/-- Condition (1), ideal downward-closure: for $x \le y$, if $b \in L_x \cap L_y$ and
$a \le_y b$, then $a \in L_x$. -/
lemma glued_ideal_mem_of_le {x y : S} (hxy : x ≤ y) {a b : α}
    (hbx : b ∈ sys.carrier x) (hab : sys.fiberLe y a b) : a ∈ sys.carrier x := by
  rcases hab with ⟨hay, hby, hle⟩
  obtain ⟨_, hi⟩ := sys.glued_filter_ideal x y hxy ⟨b, hbx, hby⟩
  exact hi.toIdeal.lower hle hbx

/-- Condition (1), ideal join-closure: for $x \le y$ and $a, b \in L_x \cap L_y$,
$a \sqcup_y b \in L_x$. -/
lemma glued_ideal_sup_mem {x y : S} (hxy : x ≤ y) {a b : α}
    (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y)
    (hbx : b ∈ sys.carrier x) (hby : b ∈ sys.carrier y) :
    sys.fiberSup y hay hby ∈ sys.carrier x := by
  obtain ⟨_, hi⟩ := sys.glued_filter_ideal x y hxy ⟨a, hax, hay⟩
  exact hi.toIdeal.sup_mem (x := ⟨a, hay⟩) (y := ⟨b, hby⟩) hax hbx

/-- Condition (2) restated directly in terms of `sys.fiberLe`. -/
lemma fiberLe_iff_of_le {x y : S} (hxy : x ≤ y) {a b : α}
    (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y)
    (hbx : b ∈ sys.carrier x) (hby : b ∈ sys.carrier y) :
    sys.fiberLe x a b ↔ sys.fiberLe y a b :=
  ⟨fun h ↦ ⟨hay, hby, (sys.glued_order_compat x y hxy a b hax hay hbx hby).mp
      (sys.subtype_le_of_fiberLe h hax hbx)⟩,
   fun h ↦ ⟨hax, hbx, (sys.glued_order_compat x y hxy a b hax hay hbx hby).mpr
      (sys.subtype_le_of_fiberLe h hay hby)⟩⟩

/-- Reflexivity of `fiberLe x` on `sys.carrier x`. -/
lemma fiberLe_refl {x : S} {a : α} (ha : a ∈ sys.carrier x) : sys.fiberLe x a a :=
  ⟨ha, ha, le_rfl⟩

/-- Transitivity of `fiberLe x`. -/
lemma fiberLe_trans {x : S} {a b c : α} (hab : sys.fiberLe x a b) (hbc : sys.fiberLe x b c) :
    sys.fiberLe x a c := by
  rcases hab with ⟨ha, hb, hab'⟩
  rcases hbc with ⟨_, hc, hbc'⟩
  exact ⟨ha, hc, hab'.trans hbc'⟩

/-- Antisymmetry of `fiberLe x`. -/
lemma fiberLe_antisymm {x : S} {a b : α} (hab : sys.fiberLe x a b) (hba : sys.fiberLe x b a) :
    a = b := by
  rcases hab with ⟨ha, hb, hab'⟩
  rcases hba with ⟨_, _, hba'⟩
  exact congrArg Subtype.val (le_antisymm hab' hba')

/-- `fiberBot x ≤_x a` for every `a ∈ sys.carrier x`. -/
lemma fiberBot_fiberLe {x : S} {a : α} (ha : a ∈ sys.carrier x) :
    sys.fiberLe x (sys.fiberBot x) a :=
  ⟨sys.fiberBot_mem x, ha, bot_le⟩

/-- `a ≤_x fiberTop x` for every `a ∈ sys.carrier x`. -/
lemma fiberLe_fiberTop {x : S} {a : α} (ha : a ∈ sys.carrier x) :
    sys.fiberLe x a (sys.fiberTop x) :=
  ⟨ha, sys.fiberTop_mem x, le_top⟩

/-- Left bound for `fiberSup`. -/
lemma fiberLe_fiberSup_left (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberLe x a (sys.fiberSup x ha hb) :=
  ⟨ha, sys.fiberSup_mem x ha hb, le_sup_left⟩

/-- Right bound for `fiberSup`. -/
lemma fiberLe_fiberSup_right (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberLe x b (sys.fiberSup x ha hb) :=
  ⟨hb, sys.fiberSup_mem x ha hb, le_sup_right⟩

/-- Least upper bound property for `fiberSup` in `L_x`. -/
lemma fiberSup_fiberLe {x : S} {a b c : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x)
    (hac : sys.fiberLe x a c) (hbc : sys.fiberLe x b c) :
    sys.fiberLe x (sys.fiberSup x ha hb) c := by
  rcases hac with ⟨_, hc, hac'⟩
  rcases hbc with ⟨_, _, hbc'⟩
  exact ⟨sys.fiberSup_mem x ha hb, hc, sup_le hac' hbc'⟩

/-- Left bound for `fiberInf`. -/
lemma fiberInf_fiberLe_left (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberLe x (sys.fiberInf x ha hb) a :=
  ⟨sys.fiberInf_mem x ha hb, ha, inf_le_left⟩

/-- Right bound for `fiberInf`. -/
lemma fiberInf_fiberLe_right (x : S) {a b : α} (ha : a ∈ sys.carrier x) (hb : b ∈ sys.carrier x) :
    sys.fiberLe x (sys.fiberInf x ha hb) b :=
  ⟨sys.fiberInf_mem x ha hb, hb, inf_le_right⟩

/-- Greatest lower bound property for `fiberInf` in `L_x`. -/
lemma fiberLe_fiberInf {x : S} {a b c : α} (hb : b ∈ sys.carrier x) (hc : c ∈ sys.carrier x)
    (hab : sys.fiberLe x a b) (hac : sys.fiberLe x a c) :
    sys.fiberLe x a (sys.fiberInf x hb hc) := by
  rcases hab with ⟨ha, _, hab'⟩
  rcases hac with ⟨_, _, hac'⟩
  exact ⟨ha, sys.fiberInf_mem x hb hc, le_inf hab' hac'⟩

/-- Original one-sided monotonicity condition from Section 2 (Addendum 2.2): for all $x \prec y$,
$L_y \not\subseteq L_x$. -/
def IsWeaklyMonotone : Prop :=
  ∀ ⦃x y : S⦄, x ⋖ y → ¬ sys.carrier y ⊆ sys.carrier x

/-- Definitional characterization of `IsWeaklyMonotone`. -/
lemma isWeaklyMonotone_iff :
    sys.IsWeaklyMonotone ↔ ∀ ⦃x y : S⦄, x ⋖ y → ¬ sys.carrier y ⊆ sys.carrier x :=
  Iff.rfl

/-- Self-dual (strong) monotonicity condition from Translator's Note 2 (Definition T.1): for all
$x \prec y$, $L_y \not\subseteq L_x$ and $L_x \not\subseteq L_y$. -/
def IsStronglyMonotone : Prop :=
  ∀ ⦃x y : S⦄, x ⋖ y → ¬ sys.carrier y ⊆ sys.carrier x ∧ ¬ sys.carrier x ⊆ sys.carrier y

/-- Definitional characterization of `IsStronglyMonotone`. -/
lemma isStronglyMonotone_iff :
    sys.IsStronglyMonotone ↔
      ∀ ⦃x y : S⦄, x ⋖ y → ¬ sys.carrier y ⊆ sys.carrier x ∧ ¬ sys.carrier x ⊆ sys.carrier y :=
  Iff.rfl

/-- Every strongly monotone $S$-glued system is weakly monotone. -/
lemma IsStronglyMonotone.isWeaklyMonotone (h : sys.IsStronglyMonotone) : sys.IsWeaklyMonotone :=
  fun _ _ hxy ↦ (h hxy).1

/-! ### Statements (5)–(9) of Section 1 -/

/-- **Statement (5)**: If $x \le y$ and $L_x \cap L_y \neq \emptyset$, then
$0_y, 1_x \in L_x \cap L_y$ and $L_x \cap L_y = [0_y, 1_x]_x = [0_y, 1_x]_y$. -/
theorem inter_eq_Icc {x y : S} (hxy : x ≤ y) (hne : (sys.carrier x ∩ sys.carrier y).Nonempty) :
    sys.fiberBot y ∈ sys.carrier x ∩ sys.carrier y ∧
    sys.fiberTop x ∈ sys.carrier x ∩ sys.carrier y ∧
    sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe x (sys.fiberBot y) a ∧ sys.fiberLe x a (sys.fiberTop x)} ∧
    sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe y (sys.fiberBot y) a ∧ sys.fiberLe y a (sys.fiberTop x)} := by
  obtain ⟨a₀, ha₀x, ha₀y⟩ := hne
  have h0y_x : sys.fiberBot y ∈ sys.carrier x :=
    sys.glued_ideal_mem_of_le hxy ha₀x (sys.fiberBot_fiberLe ha₀y)
  have h1x_y : sys.fiberTop x ∈ sys.carrier y :=
    sys.glued_filter_mem_of_le hxy ha₀y (sys.fiberLe_fiberTop ha₀x)
  refine ⟨⟨h0y_x, sys.fiberBot_mem y⟩, ⟨sys.fiberTop_mem x, h1x_y⟩, ?_, ?_⟩
  · ext a
    refine ⟨fun ⟨hax, hay⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ ?_⟩
    · refine ⟨?_, sys.fiberLe_fiberTop hax⟩
      exact (sys.fiberLe_iff_of_le hxy h0y_x (sys.fiberBot_mem y) hax hay).mpr
        (sys.fiberBot_fiberLe hay)
    · exact ⟨h1.2.1, sys.glued_filter_mem_of_le hxy (sys.fiberBot_mem y) h1⟩
  · ext a
    refine ⟨fun ⟨hax, hay⟩ ↦ ?_, fun ⟨_, h2⟩ ↦ ?_⟩
    · refine ⟨sys.fiberBot_fiberLe hay, ?_⟩
      exact (sys.fiberLe_iff_of_le hxy hax hay
        (sys.fiberTop_mem x) h1x_y).mp (sys.fiberLe_fiberTop hax)
    · exact ⟨sys.glued_ideal_mem_of_le hxy (sys.fiberTop_mem x) h2, h2.1⟩

/-- Covering-step case of Statement (6): if $x \prec z \le y$, then $L_x \cap L_y \subseteq L_z$. -/
private lemma inter_subset_of_covBy_of_le {x z y : S} (hxz : x ⋖ z) (hzy : z ≤ y) :
    sys.carrier x ∩ sys.carrier y ⊆ sys.carrier z := by
  intro a ⟨hax, hay⟩
  have hxy : x ≤ y := hxz.le.trans hzy
  obtain ⟨⟨h0y_x, h0y_y⟩, ⟨_, h1x_y⟩, hIcc_xy, _⟩ := sys.inter_eq_Icc hxy ⟨a, hax, hay⟩
  obtain ⟨w, hwx, hwz⟩ := sys.glued_covBy_nonempty x z hxz
  obtain ⟨⟨h0z_x, h0z_z⟩, ⟨_, h1x_z⟩, hIcc_xz, _⟩ := sys.inter_eq_Icc hxz.le ⟨w, hwx, hwz⟩
  obtain ⟨⟨h0y_z, _⟩, _, _, _⟩ := sys.inter_eq_Icc hzy ⟨sys.fiberTop x, h1x_z, h1x_y⟩
  have h0z_le_0y_z : sys.fiberLe z (sys.fiberBot z) (sys.fiberBot y) := sys.fiberBot_fiberLe h0y_z
  have h0z_le_0y_x : sys.fiberLe x (sys.fiberBot z) (sys.fiberBot y) :=
    (sys.fiberLe_iff_of_le hxz.le h0z_x h0z_z h0y_x h0y_z).mpr h0z_le_0y_z
  have ha_Icc_xy : a ∈ {b | sys.fiberLe x (sys.fiberBot y) b ∧
      sys.fiberLe x b (sys.fiberTop x)} := by
    rw [← hIcc_xy]; exact ⟨hax, hay⟩
  have ha_Icc_xz : a ∈ {b | sys.fiberLe x (sys.fiberBot z) b ∧
      sys.fiberLe x b (sys.fiberTop x)} :=
    ⟨sys.fiberLe_trans h0z_le_0y_x ha_Icc_xy.1, ha_Icc_xy.2⟩
  rw [← hIcc_xz] at ha_Icc_xz
  exact ha_Icc_xz.2

/-- **Statement (6)**: In a finite-length lattice `S`, if $x \le z \le y$, then
$L_x \cap L_y \subseteq L_z$. -/
theorem inter_subset_of_le_of_le [FiniteDimensionalOrder S] {x z y : S}
    (hxz : x ≤ z) (hzy : z ≤ y) :
    sys.carrier x ∩ sys.carrier y ⊆ sys.carrier z := by
  refine covBy_induction_right (P := fun u ↦ sys.carrier x ∩ sys.carrier y ⊆ sys.carrier u)
    (fun _ h ↦ h.1) (fun u v _ huv hvz ih a ha ↦ ?_) hxz
  exact sys.inter_subset_of_covBy_of_le huv (hvz.trans hzy) ⟨ih ha, ha.2⟩

/-- **Statement (7)**: In a finite-length lattice `S`, $L_x \cap L_y = L_{x \wedge y} \cap
L_{x \vee y}$ for all $x, y \in S$. -/
theorem inter_eq_inf_sup [FiniteDimensionalOrder S] (x y : S) :
    sys.carrier x ∩ sys.carrier y = sys.carrier (x ⊓ y) ∩ sys.carrier (x ⊔ y) := by
  apply Set.Subset.antisymm (sys.glued_inter_subset x y)
  intro a ha
  exact ⟨sys.inter_subset_of_le_of_le inf_le_left le_sup_left ha,
    sys.inter_subset_of_le_of_le inf_le_right le_sup_right ha⟩

/-- **Statement (8)**: In a finite-length lattice `S`, if $L_x \cap L_y \neq \emptyset$, then
$L_x \cap L_y$ is an interval in $L_x$ and in $L_y$, and for all $a, b \in L_x \cap L_y$,
$a \le_x b \iff a \le_y b$, $a \sqcup_x b = a \sqcup_y b$, and $a \sqcap_x b = a \sqcap_y b$. -/
theorem inter_isInterval_and_ops [FiniteDimensionalOrder S] {x y : S}
    (hne : (sys.carrier x ∩ sys.carrier y).Nonempty) :
    (sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe x (sys.fiberBot (x ⊔ y)) a ∧ sys.fiberLe x a (sys.fiberTop (x ⊓ y))}) ∧
    (sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe y (sys.fiberBot (x ⊔ y)) a ∧ sys.fiberLe y a (sys.fiberTop (x ⊓ y))}) ∧
    (∀ a ∈ sys.carrier x ∩ sys.carrier y, ∀ b ∈ sys.carrier x ∩ sys.carrier y,
      sys.fiberLe x a b ↔ sys.fiberLe y a b) ∧
    (∀ (a b : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y)
      (hbx : b ∈ sys.carrier x) (hby : b ∈ sys.carrier y),
      sys.fiberSup x hax hbx = sys.fiberSup y hay hby ∧
      sys.fiberInf x hax hbx = sys.fiberInf y hay hby) := by
  have hne_inf_sup : (sys.carrier (x ⊓ y) ∩ sys.carrier (x ⊔ y)).Nonempty := by
    rwa [← sys.inter_eq_inf_sup x y]
  obtain ⟨⟨h0_inf, h0_sup⟩, ⟨h1_inf, h1_sup⟩, _, _⟩ :=
    sys.inter_eq_Icc (inf_le_sup (a := x) (b := y)) hne_inf_sup
  have h0_xy : sys.fiberBot (x ⊔ y) ∈ sys.carrier x ∩ sys.carrier y := by
    rw [sys.inter_eq_inf_sup]; exact ⟨h0_inf, h0_sup⟩
  have h1_xy : sys.fiberTop (x ⊓ y) ∈ sys.carrier x ∩ sys.carrier y := by
    rw [sys.inter_eq_inf_sup]; exact ⟨h1_inf, h1_sup⟩
  have hord : ∀ a ∈ sys.carrier x ∩ sys.carrier y, ∀ b ∈ sys.carrier x ∩ sys.carrier y,
      sys.fiberLe x a b ↔ sys.fiberLe y a b := by
    intro a ha b hb
    have ha_sup : a ∈ sys.carrier (x ⊔ y) := (sys.glued_inter_subset x y ha).2
    have hb_sup : b ∈ sys.carrier (x ⊔ y) := (sys.glued_inter_subset x y hb).2
    rw [sys.fiberLe_iff_of_le le_sup_left ha.1 ha_sup hb.1 hb_sup,
      sys.fiberLe_iff_of_le le_sup_right ha.2 ha_sup hb.2 hb_sup]
  have hIcc_x : sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe x (sys.fiberBot (x ⊔ y)) a ∧ sys.fiberLe x a (sys.fiberTop (x ⊓ y))} := by
    ext a
    refine ⟨fun ha ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · refine ⟨(hord _ h0_xy _ ha).mpr ?_, (hord _ ha _ h1_xy).mpr ?_⟩
      · exact (sys.fiberLe_iff_of_le le_sup_right h0_xy.2 h0_sup ha.2
          (sys.glued_inter_subset x y ha).2).mpr
            (sys.fiberBot_fiberLe (sys.glued_inter_subset x y ha).2)
      · exact (sys.fiberLe_iff_of_le inf_le_right
          (sys.glued_inter_subset x y ha).1 ha.2 h1_inf h1_xy.2).mp
            (sys.fiberLe_fiberTop (sys.glued_inter_subset x y ha).1)
    · rw [sys.inter_eq_inf_sup]
      exact ⟨sys.glued_ideal_mem_of_le inf_le_left h1_inf h2,
        sys.glued_filter_mem_of_le le_sup_left h0_sup h1⟩
  have hIcc_y : sys.carrier x ∩ sys.carrier y =
      {a | sys.fiberLe y (sys.fiberBot (x ⊔ y)) a ∧ sys.fiberLe y a (sys.fiberTop (x ⊓ y))} := by
    ext a
    refine ⟨fun ha ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · refine ⟨(hord _ h0_xy _ ha).mp ?_, (hord _ ha _ h1_xy).mp ?_⟩
      · exact (sys.fiberLe_iff_of_le le_sup_left h0_xy.1 h0_sup ha.1
          (sys.glued_inter_subset x y ha).2).mpr
            (sys.fiberBot_fiberLe (sys.glued_inter_subset x y ha).2)
      · exact (sys.fiberLe_iff_of_le inf_le_left
          (sys.glued_inter_subset x y ha).1 ha.1 h1_inf h1_xy.1).mp
            (sys.fiberLe_fiberTop (sys.glued_inter_subset x y ha).1)
    · rw [sys.inter_eq_inf_sup]
      exact ⟨sys.glued_ideal_mem_of_le inf_le_right h1_inf h2,
        sys.glued_filter_mem_of_le le_sup_right h0_sup h1⟩
  refine ⟨hIcc_x, hIcc_y, hord, fun a b hax hay hbx hby ↦ ?_⟩
  have ha_x : a ∈ {c | sys.fiberLe x (sys.fiberBot (x ⊔ y)) c ∧
      sys.fiberLe x c (sys.fiberTop (x ⊓ y))} := by rw [← hIcc_x]; exact ⟨hax, hay⟩
  have hb_x : b ∈ {c | sys.fiberLe x (sys.fiberBot (x ⊔ y)) c ∧
      sys.fiberLe x c (sys.fiberTop (x ⊓ y))} := by rw [← hIcc_x]; exact ⟨hbx, hby⟩
  have ha_y : a ∈ {c | sys.fiberLe y (sys.fiberBot (x ⊔ y)) c ∧
      sys.fiberLe y c (sys.fiberTop (x ⊓ y))} := by rw [← hIcc_y]; exact ⟨hax, hay⟩
  have hb_y : b ∈ {c | sys.fiberLe y (sys.fiberBot (x ⊔ y)) c ∧
      sys.fiberLe y c (sys.fiberTop (x ⊓ y))} := by rw [← hIcc_y]; exact ⟨hbx, hby⟩
  have hsup_x : sys.fiberSup x hax hbx ∈ sys.carrier x ∩ sys.carrier y := by
    rw [hIcc_x]
    exact ⟨sys.fiberLe_trans ha_x.1 (sys.fiberLe_fiberSup_left x hax hbx),
      sys.fiberSup_fiberLe hax hbx ha_x.2 hb_x.2⟩
  have hinf_x : sys.fiberInf x hax hbx ∈ sys.carrier x ∩ sys.carrier y := by
    rw [hIcc_x]
    exact ⟨sys.fiberLe_fiberInf hax hbx ha_x.1 hb_x.1,
      sys.fiberLe_trans (sys.fiberInf_fiberLe_left x hax hbx) ha_x.2⟩
  have hsup_y : sys.fiberSup y hay hby ∈ sys.carrier x ∩ sys.carrier y := by
    rw [hIcc_y]
    exact ⟨sys.fiberLe_trans ha_y.1 (sys.fiberLe_fiberSup_left y hay hby),
      sys.fiberSup_fiberLe hay hby ha_y.2 hb_y.2⟩
  have hinf_y : sys.fiberInf y hay hby ∈ sys.carrier x ∩ sys.carrier y := by
    rw [hIcc_y]
    exact ⟨sys.fiberLe_fiberInf hay hby ha_y.1 hb_y.1,
      sys.fiberLe_trans (sys.fiberInf_fiberLe_left y hay hby) ha_y.2⟩
  refine ⟨sys.fiberLe_antisymm (x := x) ?_ ?_, sys.fiberLe_antisymm (x := x) ?_ ?_⟩
  · exact sys.fiberSup_fiberLe hax hbx
      ((hord _ ⟨hax, hay⟩ _ hsup_y).mpr (sys.fiberLe_fiberSup_left y hay hby))
      ((hord _ ⟨hbx, hby⟩ _ hsup_y).mpr (sys.fiberLe_fiberSup_right y hay hby))
  · exact (hord _ hsup_y _ hsup_x).mpr (sys.fiberSup_fiberLe hay hby
      ((hord _ ⟨hax, hay⟩ _ hsup_x).mp (sys.fiberLe_fiberSup_left x hax hbx))
      ((hord _ ⟨hbx, hby⟩ _ hsup_x).mp (sys.fiberLe_fiberSup_right x hax hbx)))
  · exact (hord _ hinf_x _ hinf_y).mpr (sys.fiberLe_fiberInf hay hby
      ((hord _ hinf_x _ ⟨hax, hay⟩).mp (sys.fiberInf_fiberLe_left x hax hbx))
      ((hord _ hinf_x _ ⟨hbx, hby⟩).mp (sys.fiberInf_fiberLe_right x hax hbx)))
  · exact sys.fiberLe_fiberInf hax hbx
      ((hord _ hinf_y _ ⟨hax, hay⟩).mpr (sys.fiberInf_fiberLe_left y hay hby))
      ((hord _ hinf_y _ ⟨hbx, hby⟩).mpr (sys.fiberInf_fiberLe_right y hay hby))

/-- **Statement (9)**: If $a \le_x b$ and $a \in L_y$, then $a, b \in L_{x \vee y}$ and
$a \le_{x \vee y} b$. -/
theorem le_sup_of_mem {x y : S} {a b : α} (hab : sys.fiberLe x a b) (hay : a ∈ sys.carrier y) :
    sys.fiberLe (x ⊔ y) a b := by
  rcases hab with ⟨hax, hbx, hle⟩
  have ha_sup : a ∈ sys.carrier (x ⊔ y) := (sys.glued_inter_subset x y ⟨hax, hay⟩).2
  have hb_sup : b ∈ sys.carrier (x ⊔ y) :=
    sys.glued_filter_mem_of_le le_sup_left ha_sup ⟨hax, hbx, hle⟩
  exact (sys.fiberLe_iff_of_le le_sup_left hax ha_sup hbx hb_sup).mp ⟨hax, hbx, hle⟩

end SGluedSystem

/-! ### Section 1 Counterexamples (p. 3, `Herr1973a.1.png` and `Herr1973a.2.png`) -/

@[instance_reducible]
private def boundedOrderOfEquiv {α β : Type*} [Lattice β] [BoundedOrder β] (e : α ≃ β) :
    @BoundedOrder α e.lattice.toLE :=
  let _ : Lattice α := e.lattice
  { top := e.symm ⊤
    le_top := fun x ↦ show e x ≤ e (e.symm ⊤) by rw [e.apply_symm_apply]; exact le_top
    bot := e.symm ⊥
    bot_le := fun x ↦ show e (e.symm ⊥) ≤ e x by rw [e.apply_symm_apply]; exact bot_le }

private def ex1Carrier : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 0}

private def ex1Mem (x e : Fin 3) : Bool := decide (e = x ∨ e = x + 1)

private lemma mem_ex1Carrier_iff (x e : Fin 3) :
    e ∈ ex1Carrier x ↔ ex1Mem x e = true := by
  fin_cases x <;> fin_cases e <;> simp [ex1Carrier, ex1Mem]

private def ex1Equiv (x : Fin 3) : ex1Carrier x ≃ Bool where
  toFun p := p.1 != x
  invFun b := ⟨if b then x + 1 else x, by fin_cases x <;> cases b <;> simp [ex1Carrier]⟩
  left_inv p := by
    rcases p with ⟨v, hv⟩
    rw [mem_ex1Carrier_iff] at hv
    apply Subtype.ext
    fin_cases x <;> fin_cases v <;> first | rfl | exact absurd hv (by decide)
  right_inv b := by fin_cases x <;> cases b <;> rfl

@[instance_reducible]
private def ex1Lattice (x : Fin 3) : Lattice (ex1Carrier x) :=
  (ex1Equiv x).lattice

@[instance_reducible]
private def ex1BoundedOrder (x : Fin 3) :
    @BoundedOrder (ex1Carrier x) (ex1Lattice x).toLE :=
  boundedOrderOfEquiv (ex1Equiv x)

private lemma ex1_unique_of_lt : ∀ x y e₁ e₂ : Fin 3, x < y →
    ex1Mem x e₁ = true → ex1Mem y e₁ = true →
    ex1Mem x e₂ = true → ex1Mem y e₂ = true → e₁ = e₂ := by
  decide

private lemma ex1_order_compat (x y : Fin 3) (hxy : x ≤ y) (e₁ e₂ : Fin 3)
    (hax : e₁ ∈ ex1Carrier x) (hay : e₁ ∈ ex1Carrier y)
    (hbx : e₂ ∈ ex1Carrier x) (hby : e₂ ∈ ex1Carrier y) :
    @LE.le (ex1Carrier x) (ex1Lattice x).toLE ⟨e₁, hax⟩ ⟨e₂, hbx⟩ ↔
    @LE.le (ex1Carrier y) (ex1Lattice y).toLE ⟨e₁, hay⟩ ⟨e₂, hby⟩ := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact Iff.rfl
  · obtain rfl := ex1_unique_of_lt x y e₁ e₂ hlt
      ((mem_ex1Carrier_iff x e₁).mp hax) ((mem_ex1Carrier_iff y e₁).mp hay)
      ((mem_ex1Carrier_iff x e₂).mp hbx) ((mem_ex1Carrier_iff y e₂).mp hby)
    exact ⟨fun _ ↦ @le_refl (ex1Carrier y) (ex1Lattice y).toPreorder ⟨e₁, hay⟩,
      fun _ ↦ @le_refl (ex1Carrier x) (ex1Lattice x).toPreorder ⟨e₁, hax⟩⟩

/-- First Section 1 non-example (`Herr1973a-en.v3.tex`, p. 3, `Herr1973a.1.png`): over the
three-element chain $S = \mathrm{Fin}\ 3$ ($0 < 1 < 2$), the cyclic family $L_0 = \{0, 1\}$
($0 < 1$), $L_1 = \{1, 2\}$ ($1 < 2$), $L_2 = \{2, 0\}$ ($2 < 0$) satisfies conditions (2), (3),
and (4) on all indices yet violates condition (1) at $(0, 2)$ because $L_0 \cap L_2 = \{0\}$ is
nonempty and not a filter of $L_0$. -/
theorem not_sGluedSystem_ex1 :
    let c : Fin 3 → Set (Fin 3)
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {2, 0}
    ∃ (instL : ∀ x : Fin 3, Lattice (c x))
      (_ : ∀ x : Fin 3, @BoundedOrder (c x) (instL x).toLE),
      (@LT.lt (c 0) (instL 0).toLT ⟨0, by simp [c]⟩ ⟨1, by simp [c]⟩ ∧
       @LT.lt (c 1) (instL 1).toLT ⟨1, by simp [c]⟩ ⟨2, by simp [c]⟩ ∧
       @LT.lt (c 2) (instL 2).toLT ⟨2, by simp [c]⟩ ⟨0, by simp [c]⟩) ∧
      (∀ x y : Fin 3, x ≤ y →
        ∀ (e₁ e₂ : Fin 3) (hax : e₁ ∈ c x) (hay : e₁ ∈ c y)
          (hbx : e₂ ∈ c x) (hby : e₂ ∈ c y),
          @LE.le (c x) (instL x).toLE ⟨e₁, hax⟩ ⟨e₂, hbx⟩ ↔
          @LE.le (c y) (instL y).toLE ⟨e₁, hay⟩ ⟨e₂, hby⟩) ∧
      (∀ x y : Fin 3, x ⋖ y → (c x ∩ c y).Nonempty) ∧
      (∀ x y : Fin 3, c x ∩ c y ⊆ c (x ⊓ y) ∩ c (x ⊔ y)) ∧
      ((0 : Fin 3) ≤ 2 ∧ (c 0 ∩ c 2).Nonempty ∧
        ¬ @_root_.Order.IsPFilter (c 0) (instL 0).toPreorder {p : c 0 | p.1 ∈ c 2}) := by
  intro c
  refine ⟨ex1Lattice, ex1BoundedOrder, ⟨?_, ?_, ?_⟩, ex1_order_compat, ?_, ?_, ?_⟩
  · exact (by decide : false < true)
  · exact (by decide : false < true)
  · exact (by decide : false < true)
  · intro x y hxy
    refine ⟨y, ?_, ?_⟩ <;>
      (fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | simp [c])
  · intro x y e ⟨hax, hay⟩
    rcases le_total x y with h | h
    · simp [inf_eq_left.mpr h, sup_eq_right.mpr h, hax, hay]
    · simp [inf_eq_right.mpr h, sup_eq_left.mpr h, hax, hay]
  · refine ⟨by decide, ⟨0, by simp [c], by simp [c]⟩, fun hf ↦ ?_⟩
    have h0 : (⟨0, by simp [c]⟩ : c 0) ∈ {p : c 0 | p.1 ∈ c 2} := by simp [c]
    have hle : @LE.le (c 0) (ex1Lattice 0).toLE ⟨0, by simp [c]⟩ ⟨1, by simp [c]⟩ :=
      (by decide : false ≤ true)
    have hmem : (⟨1, by simp [c]⟩ : c 0) ∈ {p : c 0 | p.1 ∈ c 2} :=
      @Order.PFilter.mem_of_le (c 0) (ex1Lattice 0).toPreorder
        ⟨0, by simp [c]⟩ ⟨1, by simp [c]⟩
        (@Order.IsPFilter.toPFilter (c 0) (ex1Lattice 0).toPreorder _ hf) hle h0
    simp [c] at hmem

/-- Eight-element ambient carrier `{u₀, uₓ, u_y, u₁, a, vₓ, v_y, v₁}` for the second Section 1
non-example (`Herr1973a-en.v3.tex`, p. 3, `Herr1973a.2.png`). -/
inductive Ex2Elem : Type
  | u0 | ux | uy | u1 | a | vx | vy | v1
  deriving DecidableEq

private def ex2Carrier : Bool × Bool → Set Ex2Elem
  | (false, false) => {.u0, .ux, .uy, .u1}
  | (true,  false) => {.ux, .a,  .u1, .vx}
  | (false, true)  => {.uy, .a,  .u1, .vy}
  | (true,  true)  => {.u1, .vx, .vy, .v1}

private def ex2Mem : Bool × Bool → Ex2Elem → Bool
  | (false, false), .u0 | (false, false), .ux => true
  | (false, false), .uy | (false, false), .u1 => true
  | (true,  false), .ux | (true,  false), .a  => true
  | (true,  false), .u1 | (true,  false), .vx => true
  | (false, true),  .uy | (false, true),  .a  => true
  | (false, true),  .u1 | (false, true),  .vy => true
  | (true,  true),  .u1 | (true,  true),  .vx => true
  | (true,  true),  .vy | (true,  true),  .v1 => true
  | _, _ => false

private lemma mem_ex2Carrier_iff (s : Bool × Bool) (e : Ex2Elem) :
    e ∈ ex2Carrier s ↔ ex2Mem s e = true := by
  rcases s with ⟨_ | _, _ | _⟩ <;> cases e <;> simp [ex2Carrier, ex2Mem]

private def ex2ToBoolProd : Bool × Bool → Ex2Elem → Bool × Bool
  | (false, false), .u0 => (false, false)
  | (false, false), .ux => (true,  false)
  | (false, false), .uy => (false, true)
  | (false, false), .u1 => (true,  true)
  | (true,  false), .ux => (false, false)
  | (true,  false), .a  => (true,  false)
  | (true,  false), .u1 => (false, true)
  | (true,  false), .vx => (true,  true)
  | (false, true),  .uy => (false, false)
  | (false, true),  .a  => (true,  false)
  | (false, true),  .u1 => (false, true)
  | (false, true),  .vy => (true,  true)
  | (true,  true),  .u1 => (false, false)
  | (true,  true),  .vx => (true,  false)
  | (true,  true),  .vy => (false, true)
  | (true,  true),  .v1 => (true,  true)
  | _, _ => (false, false)

private def ex2OfBoolProd : Bool × Bool → Bool × Bool → Ex2Elem
  | (false, false), (false, false) => .u0
  | (false, false), (true,  false) => .ux
  | (false, false), (false, true)  => .uy
  | (false, false), (true,  true)  => .u1
  | (true,  false), (false, false) => .ux
  | (true,  false), (true,  false) => .a
  | (true,  false), (false, true)  => .u1
  | (true,  false), (true,  true)  => .vx
  | (false, true),  (false, false) => .uy
  | (false, true),  (true,  false) => .a
  | (false, true),  (false, true)  => .u1
  | (false, true),  (true,  true)  => .vy
  | (true,  true),  (false, false) => .u1
  | (true,  true),  (true,  false) => .vx
  | (true,  true),  (false, true)  => .vy
  | (true,  true),  (true,  true)  => .v1

private lemma ex2Mem_u1 : ∀ s : Bool × Bool, ex2Mem s .u1 = true := by decide

private lemma ex2Mem_ofBoolProd :
    ∀ s q : Bool × Bool, ex2Mem s (ex2OfBoolProd s q) = true := by decide

private lemma ex2ToBoolProd_ofBoolProd :
    ∀ s q : Bool × Bool, ex2ToBoolProd s (ex2OfBoolProd s q) = q := by decide

private def ex2Equiv (s : Bool × Bool) : ex2Carrier s ≃ Bool × Bool where
  toFun p := ex2ToBoolProd s p.1
  invFun q := ⟨ex2OfBoolProd s q, (mem_ex2Carrier_iff s _).mpr (ex2Mem_ofBoolProd s q)⟩
  left_inv p := by
    rcases p with ⟨e, he⟩
    rw [mem_ex2Carrier_iff] at he
    apply Subtype.ext
    rcases s with ⟨_ | _, _ | _⟩ <;> cases e <;> simp_all [ex2Mem, ex2ToBoolProd, ex2OfBoolProd]
  right_inv := ex2ToBoolProd_ofBoolProd s

@[instance_reducible]
private def ex2Lattice (s : Bool × Bool) : Lattice (ex2Carrier s) :=
  (ex2Equiv s).lattice

@[instance_reducible]
private def ex2BoundedOrder (s : Bool × Bool) :
    @BoundedOrder (ex2Carrier s) (ex2Lattice s).toLE :=
  boundedOrderOfEquiv (ex2Equiv s)

private def ex2OrderIso (s : Bool × Bool) :
    @OrderIso (ex2Carrier s) (Bool × Bool) (ex2Lattice s).toLE inferInstance where
  toEquiv := ex2Equiv s
  map_rel_iff' := Iff.rfl

private lemma ex2_mem_up : ∀ x y u v : Bool × Bool, x ≤ y → u ≤ v →
    ex2Mem y (ex2OfBoolProd x u) = true → ex2Mem y (ex2OfBoolProd x v) = true := by decide

private lemma ex2_mem_inf : ∀ x y u v : Bool × Bool, x ≤ y →
    ex2Mem y (ex2OfBoolProd x u) = true → ex2Mem y (ex2OfBoolProd x v) = true →
    ex2Mem y (ex2OfBoolProd x (u ⊓ v)) = true := by decide

private lemma ex2_mem_down : ∀ x y u v : Bool × Bool, x ≤ y → u ≤ v →
    ex2Mem x (ex2OfBoolProd y v) = true → ex2Mem x (ex2OfBoolProd y u) = true := by decide

private lemma ex2_mem_sup : ∀ x y u v : Bool × Bool, x ≤ y →
    ex2Mem x (ex2OfBoolProd y u) = true → ex2Mem x (ex2OfBoolProd y v) = true →
    ex2Mem x (ex2OfBoolProd y (u ⊔ v)) = true := by decide

private lemma ex2_compat_bool : ∀ x y u v : Bool × Bool, x ≤ y →
    ex2Mem y (ex2OfBoolProd x u) = true → ex2Mem y (ex2OfBoolProd x v) = true →
    (u ≤ v ↔ ex2ToBoolProd y (ex2OfBoolProd x u) ≤ ex2ToBoolProd y (ex2OfBoolProd x v)) := by
  decide

private lemma ex2_filter_ideal (x y : Bool × Bool) (hxy : x ≤ y) :
    @_root_.Order.IsPFilter (ex2Carrier x) (ex2Lattice x).toPreorder
      {p : ex2Carrier x | p.1 ∈ ex2Carrier y} ∧
    @_root_.Order.IsIdeal (ex2Carrier y) (ex2Lattice y).toLE
      {q : ex2Carrier y | q.1 ∈ ex2Carrier x} := by
  let _ : Lattice (ex2Carrier x) := ex2Lattice x
  let _ : Lattice (ex2Carrier y) := ex2Lattice y
  have hu1x : Ex2Elem.u1 ∈ ex2Carrier x := (mem_ex2Carrier_iff x .u1).mpr (ex2Mem_u1 x)
  have hu1y : Ex2Elem.u1 ∈ ex2Carrier y := (mem_ex2Carrier_iff y .u1).mpr (ex2Mem_u1 y)
  refine ⟨Order.isPFilter_of_forall_inf ⟨⟨.u1, hu1x⟩, hu1y⟩ ?_ ?_,
      Order.isIdeal_of_forall_sup ⟨⟨.u1, hu1y⟩, hu1x⟩ ?_ ?_⟩
  · intro p q hp hpq
    obtain ⟨u, rfl⟩ := (ex2Equiv x).symm.surjective p
    obtain ⟨v, rfl⟩ := (ex2Equiv x).symm.surjective q
    change ex2ToBoolProd x (ex2OfBoolProd x u) ≤ ex2ToBoolProd x (ex2OfBoolProd x v) at hpq
    rw [ex2ToBoolProd_ofBoolProd, ex2ToBoolProd_ofBoolProd] at hpq
    rw [Set.mem_ofPred_eq, mem_ex2Carrier_iff] at hp ⊢
    exact ex2_mem_up x y u v hxy hpq hp
  · intro p q hp hq
    obtain ⟨u, rfl⟩ := (ex2Equiv x).symm.surjective p
    obtain ⟨v, rfl⟩ := (ex2Equiv x).symm.surjective q
    have hinf : (((ex2Equiv x).symm u ⊓ (ex2Equiv x).symm v : ex2Carrier x) : Ex2Elem) =
        ex2OfBoolProd x (u ⊓ v) := by
      change ex2OfBoolProd x (ex2ToBoolProd x (ex2OfBoolProd x u) ⊓
        ex2ToBoolProd x (ex2OfBoolProd x v)) = ex2OfBoolProd x (u ⊓ v)
      rw [ex2ToBoolProd_ofBoolProd, ex2ToBoolProd_ofBoolProd]
    rw [Set.mem_ofPred_eq, hinf, mem_ex2Carrier_iff]
    rw [Set.mem_ofPred_eq, mem_ex2Carrier_iff] at hp hq
    exact ex2_mem_inf x y u v hxy hp hq
  · intro p q hpq hq
    obtain ⟨u, rfl⟩ := (ex2Equiv y).symm.surjective p
    obtain ⟨v, rfl⟩ := (ex2Equiv y).symm.surjective q
    change ex2ToBoolProd y (ex2OfBoolProd y u) ≤ ex2ToBoolProd y (ex2OfBoolProd y v) at hpq
    rw [ex2ToBoolProd_ofBoolProd, ex2ToBoolProd_ofBoolProd] at hpq
    rw [Set.mem_ofPred_eq, mem_ex2Carrier_iff] at hq ⊢
    exact ex2_mem_down x y u v hxy hpq hq
  · intro p q hp hq
    obtain ⟨u, rfl⟩ := (ex2Equiv y).symm.surjective p
    obtain ⟨v, rfl⟩ := (ex2Equiv y).symm.surjective q
    have hsup : (((ex2Equiv y).symm u ⊔ (ex2Equiv y).symm v : ex2Carrier y) : Ex2Elem) =
        ex2OfBoolProd y (u ⊔ v) := by
      change ex2OfBoolProd y (ex2ToBoolProd y (ex2OfBoolProd y u) ⊔
        ex2ToBoolProd y (ex2OfBoolProd y v)) = ex2OfBoolProd y (u ⊔ v)
      rw [ex2ToBoolProd_ofBoolProd, ex2ToBoolProd_ofBoolProd]
    rw [Set.mem_ofPred_eq, hsup, mem_ex2Carrier_iff]
    rw [Set.mem_ofPred_eq, mem_ex2Carrier_iff] at hp hq
    exact ex2_mem_sup x y u v hxy hp hq

private lemma ex2_order_compat (x y : Bool × Bool) (hxy : x ≤ y) (e₁ e₂ : Ex2Elem)
    (hax : e₁ ∈ ex2Carrier x) (hay : e₁ ∈ ex2Carrier y)
    (hbx : e₂ ∈ ex2Carrier x) (hby : e₂ ∈ ex2Carrier y) :
    @LE.le (ex2Carrier x) (ex2Lattice x).toLE ⟨e₁, hax⟩ ⟨e₂, hbx⟩ ↔
    @LE.le (ex2Carrier y) (ex2Lattice y).toLE ⟨e₁, hay⟩ ⟨e₂, hby⟩ := by
  set u := ex2Equiv x ⟨e₁, hax⟩
  set v := ex2Equiv x ⟨e₂, hbx⟩
  have he₁ : ex2OfBoolProd x u = e₁ :=
    congrArg Subtype.val ((ex2Equiv x).symm_apply_apply ⟨e₁, hax⟩)
  have he₂ : ex2OfBoolProd x v = e₂ :=
    congrArg Subtype.val ((ex2Equiv x).symm_apply_apply ⟨e₂, hbx⟩)
  have hu : ex2Mem y (ex2OfBoolProd x u) = true := (mem_ex2Carrier_iff y _).mp (he₁ ▸ hay)
  have hv : ex2Mem y (ex2OfBoolProd x v) = true := (mem_ex2Carrier_iff y _).mp (he₂ ▸ hby)
  change ex2ToBoolProd x e₁ ≤ ex2ToBoolProd x e₂ ↔ ex2ToBoolProd y e₁ ≤ ex2ToBoolProd y e₂
  rw [← he₁, ← he₂, ex2ToBoolProd_ofBoolProd, ex2ToBoolProd_ofBoolProd]
  exact ex2_compat_bool x y u v hxy hu hv

/-- Second Section 1 non-example (`Herr1973a-en.v3.tex`, p. 3, `Herr1973a.2.png`): over
$S = \mathrm{Bool} \times \mathrm{Bool}$ ($0 = (0,0), x = (1,0), y = (0,1), 1 = (1,1)$) and the
8-element carrier `Ex2Elem`, the four Boolean-square fibers $L_0 = \{u_0, u_x, u_y, u_1\}$,
$L_x = \{u_x, a, u_1, v_x\}$, $L_y = \{u_y, a, u_1, v_y\}$, $L_1 = \{u_1, v_x, v_y, v_1\}$ satisfy
conditions (1), (2), and (3) on all pairs yet violate condition (4) at $(x, y)$ because
$a \in L_x \cap L_y \setminus (L_0 \cap L_1)$. -/
theorem not_sGluedSystem_ex2 :
    let c : Bool × Bool → Set Ex2Elem
      | (false, false) => {.u0, .ux, .uy, .u1}
      | (true,  false) => {.ux, .a,  .u1, .vx}
      | (false, true)  => {.uy, .a,  .u1, .vy}
      | (true,  true)  => {.u1, .vx, .vy, .v1}
    ∃ (instL : ∀ s : Bool × Bool, Lattice (c s))
      (_ : ∀ s : Bool × Bool, @BoundedOrder (c s) (instL s).toLE),
      (∃ e₀ : @OrderIso (c (false, false)) (Bool × Bool) (instL (false, false)).toLE inferInstance,
        e₀ ⟨.u0, by simp [c]⟩ = (false, false) ∧ e₀ ⟨.ux, by simp [c]⟩ = (true, false) ∧
        e₀ ⟨.uy, by simp [c]⟩ = (false, true) ∧ e₀ ⟨.u1, by simp [c]⟩ = (true, true)) ∧
      (∃ eₓ : @OrderIso (c (true, false)) (Bool × Bool) (instL (true, false)).toLE inferInstance,
        eₓ ⟨.ux, by simp [c]⟩ = (false, false) ∧ eₓ ⟨.a, by simp [c]⟩ = (true, false) ∧
        eₓ ⟨.u1, by simp [c]⟩ = (false, true) ∧ eₓ ⟨.vx, by simp [c]⟩ = (true, true)) ∧
      (∃ e_y : @OrderIso (c (false, true)) (Bool × Bool) (instL (false, true)).toLE inferInstance,
        e_y ⟨.uy, by simp [c]⟩ = (false, false) ∧ e_y ⟨.a, by simp [c]⟩ = (true, false) ∧
        e_y ⟨.u1, by simp [c]⟩ = (false, true) ∧ e_y ⟨.vy, by simp [c]⟩ = (true, true)) ∧
      (∃ e₁ : @OrderIso (c (true, true)) (Bool × Bool) (instL (true, true)).toLE inferInstance,
        e₁ ⟨.u1, by simp [c]⟩ = (false, false) ∧ e₁ ⟨.vx, by simp [c]⟩ = (true, false) ∧
        e₁ ⟨.vy, by simp [c]⟩ = (false, true) ∧ e₁ ⟨.v1, by simp [c]⟩ = (true, true)) ∧
      (∀ x y : Bool × Bool, x ≤ y → (c x ∩ c y).Nonempty →
        @_root_.Order.IsPFilter (c x) (instL x).toPreorder {p : c x | p.1 ∈ c y} ∧
        @_root_.Order.IsIdeal (c y) (instL y).toLE {q : c y | q.1 ∈ c x}) ∧
      (∀ x y : Bool × Bool, x ≤ y →
        ∀ (e₁ e₂ : Ex2Elem) (hax : e₁ ∈ c x) (hay : e₁ ∈ c y)
          (hbx : e₂ ∈ c x) (hby : e₂ ∈ c y),
          @LE.le (c x) (instL x).toLE ⟨e₁, hax⟩ ⟨e₂, hbx⟩ ↔
          @LE.le (c y) (instL y).toLE ⟨e₁, hay⟩ ⟨e₂, hby⟩) ∧
      (∀ x y : Bool × Bool, x ⋖ y → (c x ∩ c y).Nonempty) ∧
      (Ex2Elem.a ∈ c (true, false) ∩ c (false, true) ∧
        Ex2Elem.a ∉ c ((true, false) ⊓ (false, true)) ∩ c ((true, false) ⊔ (false, true))) := by
  intro c
  refine ⟨ex2Lattice, ex2BoundedOrder,
    ⟨ex2OrderIso (false, false), rfl, rfl, rfl, rfl⟩,
    ⟨ex2OrderIso (true, false), rfl, rfl, rfl, rfl⟩,
    ⟨ex2OrderIso (false, true), rfl, rfl, rfl, rfl⟩,
    ⟨ex2OrderIso (true, true), rfl, rfl, rfl, rfl⟩,
    fun x y hxy _ ↦ ex2_filter_ideal x y hxy,
    ex2_order_compat,
    fun x y _ ↦ ⟨.u1, (mem_ex2Carrier_iff x .u1).mpr (ex2Mem_u1 x),
      (mem_ex2Carrier_iff y .u1).mpr (ex2Mem_u1 y)⟩,
    ⟨by simp [c], by simp [c]⟩⟩

end SGluedSystemDefs

end Papers.arxiv_2409_10738
