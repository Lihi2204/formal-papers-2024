module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.BasicDomainTheory

/-!
# The Way-Below Relation and Compactness (Section 4)

Formalization of the way-below relation, compact elements, Kuratowski finiteness, and behavior
under continuous retracts and embedding-projection pairs from Section 4 (`\label{sec:way-below}`)
of Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent
foundations* (`submission.tex`, lines 1732–2007).

## Main declarations

- **Way-below relation and basic properties**: `WayBelow` (`\label{def:way-below}`),
  `wayBelow_iff`, `WayBelow.elim`, `WayBelowTrunc`, `wayBelowTrunc_isProp`,
  `wayBelow_iff_trunc`, `wayBelow_isProp`, `le_of_wayBelow`, `le_wayBelow_le`,
  `wayBelow_antisymm`, `wayBelow_trans` (`\label{way-below-properties}`).
- **Compactness and concrete characterizations**: `IsCompact`, `isCompact_iff`, `bot_isCompact`
  (`\label{least-element-is-compact}`), `DecidableOmega`, `decidableOmega_isProp`,
  `IsDecidableProp`, `isDecidableProp_iff`, `nonempty_decidableOmega_iff`, `omega_one_isCompact`,
  `isCompact_omega_iff_zero_or_one`, `isCompact_omega_iff_decidable`,
  `isCompact_omega_iff_isDecidableProp` (`\label{compact-elements-in-Omega}`),
  `lifting_eta_isCompact`, `isCompact_lifting_iff_decidable`,
  `isCompact_lifting_iff_bot_or_eta` (`\label{compact-elements-in-lifting}`), `IsBinaryJoin`,
  `isBinaryJoin_iff`, `isBinaryJoin_iff_isSupremum`, `binaryJoin_isCompact`
  (`\label{binary-join-is-compact}`).
- **Kuratowski finiteness and compact powerset elements**: `IsKuratowskiFiniteType`,
  `isKuratowskiFiniteType_iff`, `IsKuratowskiFiniteSubset`, `isKuratowskiFiniteSubset_iff`,
  `kuratowskiFinite_empty`, `kuratowskiFinite_singleton`, `kuratowskiFinite_union`
  (`\label{Kuratowski-finite-closure-properties}`), `kuratowskiFinite_induction`
  (`\label{Kuratowski-finite-subsets-induction}`), `listToPowerset`
  (`\label{def:list-to-powerset}`), `listToPowerset_holds`, `listToPowerset_append`,
  `kuratowskiFinite_iff_mem_range_listToPowerset` (`\label{Kuratowski-finite-iff-list}`),
  `powerset_singleton_isCompact`, `isCompact_powerset_iff_kuratowskiFinite`
  (`\label{compact-elements-in-powerset}`).
- **Retracts and embedding-projection pairs**: `continuousRetract_wayBelow_criterion`
  (`\label{continuous-retraction-way-below-criterion}`),
  `embedding_preserves_and_reflects_wayBelow`, `embedding_preserves_and_reflects_compact`
  (`\label{embedding-preserves-and-reflects-way-below}`).

## Source correspondence

- Section 4 (`\label{sec:way-below}`, ll. 1732–2007):
  - `\label{def:way-below}` -> `WayBelow`, `WayBelowTrunc`
  - `\label{way-below-properties}` -> `wayBelow_isProp`, `le_of_wayBelow`, `le_wayBelow_le`,
    `wayBelow_antisymm`, `wayBelow_trans`
  - Compactness (l. 1782) -> `IsCompact`
  - `\label{least-element-is-compact}` -> `bot_isCompact`
  - `\label{compact-elements-in-Omega}` -> `isCompact_omega_iff_zero_or_one`,
    `isCompact_omega_iff_decidable`, `isCompact_omega_iff_isDecidableProp`
  - `\label{compact-elements-in-lifting}` -> `isCompact_lifting_iff_decidable`,
    `isCompact_lifting_iff_bot_or_eta`
  - `\label{binary-join-is-compact}` -> `binaryJoin_isCompact`
  - Kuratowski finiteness (ll. 1867–1877) -> `IsKuratowskiFiniteType`,
    `IsKuratowskiFiniteSubset`
  - `\label{Kuratowski-finite-closure-properties}` -> `kuratowskiFinite_empty`,
    `kuratowskiFinite_singleton`, `kuratowskiFinite_union`
  - `\label{Kuratowski-finite-subsets-induction}` -> `kuratowskiFinite_induction`
  - `\label{def:list-to-powerset}` -> `listToPowerset`
  - `\label{Kuratowski-finite-iff-list}` -> `kuratowskiFinite_iff_mem_range_listToPowerset`
  - `\label{compact-elements-in-powerset}` -> `isCompact_powerset_iff_kuratowskiFinite`
  - `\label{continuous-retraction-way-below-criterion}` ->
    `continuousRetract_wayBelow_criterion`
  - `\label{embedding-preserves-and-reflects-way-below}` ->
    `embedding_preserves_and_reflects_wayBelow`, `embedding_preserves_and_reflects_compact`

## Formalization notes

None.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### The way-below relation and basic properties (Sec. 4, ll. 1739–1776) -/

/-- Definition `\label{def:way-below}` (Sec. 4, l. 1739): `x` is *way below* `y` in a `v`-dcpo `D`
if for every `Type v`-indexed directed family `α` with `y ≤ D.sup α h`, there exists `i` with
`x ≤ α i`. -/
def WayBelow (D : DCPO.{v, u, t}) (x y : D.carrier) : Prop :=
  ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected D.toPoset α),
    D.Le y (D.sup α h) → ∃ i : I, D.Le x (α i)

theorem wayBelow_iff (D : DCPO.{v, u, t}) (x y : D.carrier) :
    WayBelow D x y ↔
      ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected D.toPoset α),
        D.Le y (D.sup α h) → ∃ i : I, D.Le x (α i) :=
  Iff.rfl

/-- Eliminator for `WayBelow D x y`. -/
theorem WayBelow.elim {D : DCPO.{v, u, t}} {x y : D.carrier}
    (hxy : WayBelow D x y) {I : Type v} (α : I → D.carrier)
    (hdir : IsDirected D.toPoset α) (hle : D.Le y (D.sup α hdir)) :
    ∃ i : I, D.Le x (α i) :=
  hxy α hdir hle

/-- Truncated `Type`-valued way-below relation matching the univalent definition
(`\label{def:way-below}`, l. 1739). -/
def WayBelowTrunc (D : DCPO.{v, u, t}) (x y : D.carrier) : Type (max (v + 1) u t) :=
  ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected D.toPoset α),
    D.LeWitness y (D.sup α h) → ExistsTrunc I (fun i ↦ D.LeWitness x (α i))

/-- `WayBelowTrunc D x y` is proposition-valued constructively. -/
theorem wayBelowTrunc_isProp (D : DCPO.{v, u, t}) (x y : D.carrier) :
    IsProp (WayBelowTrunc D x y) :=
  isProp_pi fun _ ↦ isProp_pi fun _ ↦ isProp_pi fun _ ↦ isProp_pi fun _ ↦
    ExistsTrunc.isProp _ _

theorem wayBelow_iff_trunc (D : DCPO.{v, u, t}) (x y : D.carrier) :
    WayBelow D x y ↔ Nonempty (WayBelowTrunc D x y) := by
  constructor
  · intro h
    refine ⟨fun {I} α hdir hle ↦ ?_⟩
    classical
    have hex := h (I := I) α hdir (Omega.holdsOfWitness hle)
    exact Quot.mk _ ⟨Classical.choose hex, Omega.witnessOfHolds (Classical.choose_spec hex)⟩
  · rintro ⟨f⟩ I α hdir hle
    exact ExistsTrunc.rec (fun i w ↦ ⟨i, Omega.holdsOfWitness w⟩)
      (f α hdir (Omega.witnessOfHolds hle))

/-- Lemma `\label{way-below-properties}` (i) (Sec. 4, l. 1751): `WayBelow` is
proposition-valued. -/
theorem wayBelow_isProp (D : DCPO.{v, u, t}) (x y : D.carrier) : IsProp (WayBelow D x y) :=
  isProp_of_prop _

/-- Lemma `\label{way-below-properties}` (ii) (Sec. 4, l. 1752): `x ≪ y` implies `x ≤ y`. -/
theorem le_of_wayBelow {D : DCPO.{v, u, t}} {x y : D.carrier} (hxy : WayBelow D x y) :
    D.Le x y := by
  let α : OneU.{v} → D.carrier := fun _ ↦ y
  have hdir : IsDirected D.toPoset α :=
    (isDirected_iff D.toPoset).mpr
      ⟨⟨OneU.star⟩, fun _ _ ↦ ⟨OneU.star, D.le_refl y, D.le_refl y⟩⟩
  rcases hxy α hdir (D.le_sup α hdir OneU.star) with ⟨_, h⟩
  exact h

/-- Lemma `\label{way-below-properties}` (iii) (Sec. 4, l. 1753): `x ≤ y`, `y ≪ z`, and `z ≤ w`
imply `x ≪ w`. -/
theorem le_wayBelow_le {D : DCPO.{v, u, t}} {x y z w : D.carrier}
    (hxy : D.Le x y) (hyz : WayBelow D y z) (hzw : D.Le z w) :
    WayBelow D x w := by
  intro I α hdir hw
  rcases hyz α hdir (D.le_trans hzw hw) with ⟨i, hi⟩
  exact ⟨i, D.le_trans hxy hi⟩

/-- Lemma `\label{way-below-properties}` (iv) (Sec. 4, l. 1755): `WayBelow` is antisymmetric. -/
theorem wayBelow_antisymm {D : DCPO.{v, u, t}} {x y : D.carrier}
    (hxy : WayBelow D x y) (hyx : WayBelow D y x) : x = y :=
  D.le_antisymm (le_of_wayBelow hxy) (le_of_wayBelow hyx)

/-- Lemma `\label{way-below-properties}` (v) (Sec. 4, l. 1756): `WayBelow` is transitive. -/
theorem wayBelow_trans {D : DCPO.{v, u, t}} {x y z : D.carrier}
    (hxy : WayBelow D x y) (hyz : WayBelow D y z) : WayBelow D x z :=
  le_wayBelow_le (D.le_refl x) hxy (le_of_wayBelow hyz)

/-! ### Compact elements and concrete characterizations (Sec. 4, ll. 1782–1861) -/

/-- Definition (Sec. 4, l. 1782): an element `x` of a `v`-dcpo `D` is *compact* if `x ≪ x`. -/
def IsCompact (D : DCPO.{v, u, t}) (x : D.carrier) : Prop :=
  WayBelow D x x

theorem isCompact_iff (D : DCPO.{v, u, t}) (x : D.carrier) :
    IsCompact D x ↔ WayBelow D x x :=
  Iff.rfl

/-- Example `\label{least-element-is-compact}` (Sec. 4, l. 1786): the least element of a pointed
`v`-dcpo is compact. -/
theorem bot_isCompact (D : PointedDCPO.{v, u, t}) : IsCompact D.toDCPO D.bot := by
  intro I α hdir _
  rcases (isDirected_iff D.toDCPO.toPoset).mp hdir with ⟨⟨i₀⟩, _⟩
  exact ⟨i₀, D.bot_le (α i₀)⟩

/-- Constructive decidability witness for `P : Omega.{v}` in `Type v`. -/
def DecidableOmega (P : Omega.{v}) : Type v :=
  P.Witness ⊕ (P.Witness → ZeroU.{v})

/-- `DecidableOmega P` is a proposition (subsingleton) in `Type v`. -/
theorem decidableOmega_isProp (P : Omega.{v}) : IsProp (DecidableOmega P) := by
  rintro (w₁ | f₁) (w₂ | f₂)
  · exact congrArg Sum.inl (Omega.Witness.isProp P w₁ w₂)
  · exact ZeroU.elim (f₂ w₁)
  · exact ZeroU.elim (f₁ w₂)
  · exact congrArg Sum.inr (funext fun w ↦ ZeroU.elim (f₁ w))

/-- Constructive decidability predicate `P ∨ ¬ P` in `Prop`. -/
def IsDecidableProp (P : Prop) : Prop :=
  P ∨ ¬ P

theorem isDecidableProp_iff (P : Prop) : IsDecidableProp P ↔ P ∨ ¬ P :=
  Iff.rfl

theorem nonempty_decidableOmega_iff (P : Omega.{v}) :
    Nonempty (DecidableOmega P) ↔ IsDecidableProp P.Holds := by
  constructor
  · rintro ⟨w | f⟩
    · exact Or.inl (Omega.holdsOfWitness w)
    · exact Or.inr (fun h ↦ ZeroU.elim (f (Omega.witnessOfHolds h)))
  · rintro (h | hn)
    · exact ⟨Sum.inl (Omega.witnessOfHolds h)⟩
    · exact ⟨Sum.inr (fun w ↦ False.elim (hn (Omega.holdsOfWitness w)))⟩

/-- `Omega.one` is compact in `omegaDCPO.{v}` (Example `\label{compact-elements-in-Omega}`). -/
theorem omega_one_isCompact : IsCompact omegaDCPO.{v}.toDCPO Omega.one := by
  intro I α hdir hle
  have hsup : omegaDCPO.{v}.toDCPO.sup α hdir = Omega.exists α :=
    isSupremum_unique _ (omegaDCPO.{v}.toDCPO.isSup_sup α hdir) (omegaDCPO_hasAllSups α)
  rw [hsup, omegaDCPO_le_iff] at hle
  have hex : (Omega.exists (fun i ↦ α i)).Holds := hle Omega.holds_one_intro
  rcases (Omega.holds_exists (fun i ↦ α i)).mp hex with ⟨i, hi⟩
  exact ⟨i, (omegaDCPO_le_iff Omega.one (α i)).mpr (fun _ ↦ hi)⟩

/-- Example `\label{compact-elements-in-Omega}` (Sec. 4, l. 1794): the compact elements of
`omegaDCPO.{v}` are exactly `Omega.zero` and `Omega.one`. -/
theorem isCompact_omega_iff_zero_or_one (P : Omega.{v}) :
    IsCompact omegaDCPO.{v}.toDCPO P ↔ P = Omega.zero ∨ P = Omega.one := by
  constructor
  · intro hcomp
    let α : P.Witness ⊕ OneU.{v} → omegaDCPO.{v}.toDCPO.carrier := fun s ↦
      match s with
      | Sum.inl _ => Omega.one
      | Sum.inr _ => Omega.zero
    have hdir : IsDirected omegaDCPO.{v}.toDCPO.toPoset α := by
      refine (isDirected_iff omegaDCPO.{v}.toDCPO.toPoset).mpr ⟨⟨Sum.inr OneU.star⟩, ?_⟩
      rintro (w₁ | _) (w₂ | _)
      · exact ⟨Sum.inl w₁, omegaDCPO.{v}.toDCPO.le_refl _, omegaDCPO.{v}.toDCPO.le_refl _⟩
      · exact ⟨Sum.inl w₁, omegaDCPO.{v}.toDCPO.le_refl _, omegaDCPO.{v}.bot_le _⟩
      · exact ⟨Sum.inl w₂, omegaDCPO.{v}.bot_le _, omegaDCPO.{v}.toDCPO.le_refl _⟩
      · exact ⟨Sum.inr OneU.star, omegaDCPO.{v}.toDCPO.le_refl _,
          omegaDCPO.{v}.toDCPO.le_refl _⟩
    have hsup : omegaDCPO.{v}.toDCPO.sup α hdir = Omega.exists α :=
      isSupremum_unique _ (omegaDCPO.{v}.toDCPO.isSup_sup α hdir) (omegaDCPO_hasAllSups α)
    have hle : omegaDCPO.{v}.toDCPO.Le P (omegaDCPO.{v}.toDCPO.sup α hdir) := by
      rw [hsup, omegaDCPO_le_iff]
      intro hp
      exact (Omega.holds_exists (fun i ↦ α i)).mpr
        ⟨Sum.inl (Omega.witnessOfHolds hp), Omega.holds_one_intro⟩
    rcases hcomp α hdir hle with ⟨w | _, hi⟩
    · refine Or.inr (Omega.ext ⟨fun _ ↦ Omega.holds_one_intro,
        fun _ ↦ Omega.holdsOfWitness w⟩)
    · rw [omegaDCPO_le_iff] at hi
      exact Or.inl (Omega.ext ⟨fun hp ↦ False.elim (Omega.holds_zero (hi hp)),
        fun hz ↦ False.elim (Omega.holds_zero hz)⟩)
  · rintro (rfl | rfl)
    · exact bot_isCompact omegaDCPO.{v}
    · exact omega_one_isCompact

/-- Example `\label{compact-elements-in-Omega}` (Sec. 4, l. 1794): the compact elements of
`omegaDCPO.{v}` are precisely the propositions admitting a constructive decidability witness. -/
theorem isCompact_omega_iff_decidable (P : Omega.{v}) :
    IsCompact omegaDCPO.{v}.toDCPO P ↔ Nonempty (DecidableOmega P) := by
  rw [isCompact_omega_iff_zero_or_one, nonempty_decidableOmega_iff, isDecidableProp_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr Omega.holds_zero
    · exact Or.inl Omega.holds_one_intro
  · rintro (hp | hnp)
    · exact Or.inr (Omega.ext ⟨fun _ ↦ Omega.holds_one_intro, fun _ ↦ hp⟩)
    · exact Or.inl (Omega.ext ⟨fun h ↦ False.elim (hnp h),
        fun hz ↦ False.elim (Omega.holds_zero hz)⟩)

/-- Example `\label{compact-elements-in-Omega}` (Sec. 4, l. 1794): `Prop`-valued decidability
characterization of compactness in `omegaDCPO.{v}`. -/
theorem isCompact_omega_iff_isDecidableProp (P : Omega.{v}) :
    IsCompact omegaDCPO.{v}.toDCPO P ↔ IsDecidableProp P.Holds := by
  rw [isCompact_omega_iff_decidable, nonempty_decidableOmega_iff]

/-- Every total element `Lifting.eta x` is compact in `liftingDCPO.{v₀, u₀} X`
(Example `\label{compact-elements-in-lifting}`). -/
theorem lifting_eta_isCompact.{v₀, u₀} {X : Type u₀} (x : X) :
    IsCompact (liftingDCPO.{v₀, u₀} X).toDCPO (Lifting.eta.{u₀, v₀} x) := by
  intro I α hdir hle
  let s := (liftingDCPO.{v₀, u₀} X).toDCPO.sup α hdir
  have hs_eq : Lifting.eta.{u₀, v₀} x = s := by
    refine liftingPoset_le_iff_eq.mp hle ?_
    rw [liftingDCPO_eta_dom]
    exact Omega.holds_one_intro
  let b : Lifting.{u₀, v₀} X := { dom := Omega.exists (fun i ↦ (α i).dom), val := fun _ ↦ x }
  have hb : IsUpperBound (liftingDCPO.{v₀, u₀} X).toDCPO.toPoset α b := by
    intro i
    refine liftingPoset_le_iff_eq.mpr fun hi ↦ ?_
    have hα_eq : α i = Lifting.eta.{u₀, v₀} x :=
      (liftingPoset_le_iff_eq.mp ((liftingDCPO.{v₀, u₀} X).toDCPO.le_sup α hdir i) hi).trans
        hs_eq.symm
    refine hα_eq.trans (Lifting.ext ?_ fun _ _ ↦ rfl)
    rw [liftingDCPO_eta_dom]
    exact ⟨fun _ ↦ (Omega.holds_exists _).mpr ⟨i, hi⟩, fun _ ↦ Omega.holds_one_intro⟩
  have hsb : (liftingDCPO.{v₀, u₀} X).toDCPO.Le s b :=
    (liftingDCPO.{v₀, u₀} X).toDCPO.sup_le hdir hb
  have hηb : Lifting.eta.{u₀, v₀} x = b := by
    refine liftingPoset_le_iff_eq.mp ((liftingDCPO.{v₀, u₀} X).toDCPO.le_trans hle hsb) ?_
    rw [liftingDCPO_eta_dom]
    exact Omega.holds_one_intro
  have hb_dom : b.dom.Holds := by
    rw [← hηb, liftingDCPO_eta_dom]
    exact Omega.holds_one_intro
  rcases (Omega.holds_exists (fun i ↦ (α i).dom)).mp hb_dom with ⟨i, hi⟩
  have hα_eq : α i = Lifting.eta.{u₀, v₀} x :=
    (liftingPoset_le_iff_eq.mp ((liftingDCPO.{v₀, u₀} X).toDCPO.le_sup α hdir i) hi).trans
      hs_eq.symm
  refine ⟨i, ?_⟩
  rw [hα_eq]
  exact (liftingDCPO.{v₀, u₀} X).toDCPO.le_refl _

/-- Example `\label{compact-elements-in-lifting}` (Sec. 4, l. 1817): an element `a` of
`liftingDCPO.{v, u} X` is compact iff its domain `a.dom` is constructively decidable. -/
theorem isCompact_lifting_iff_decidable {X : Type u} (a : Lifting.{u, v} X) :
    IsCompact (liftingDCPO.{v, u} X).toDCPO a ↔ Nonempty (DecidableOmega a.dom) := by
  constructor
  · intro hcomp
    let α : a.dom.Witness ⊕ OneU.{v} → (liftingDCPO.{v, u} X).toDCPO.carrier := fun s ↦
      match s with
      | Sum.inl p => Lifting.eta (a.val p)
      | Sum.inr _ => Lifting.bot
    have hdir : IsDirected (liftingDCPO.{v, u} X).toDCPO.toPoset α := by
      refine (isDirected_iff (liftingDCPO.{v, u} X).toDCPO.toPoset).mpr ⟨⟨Sum.inr OneU.star⟩, ?_⟩
      rintro (p₁ | _) (p₂ | _)
      · refine ⟨Sum.inl p₁, (liftingDCPO.{v, u} X).toDCPO.le_refl _, ?_⟩
        obtain rfl : p₁ = p₂ := Omega.Witness.isProp a.dom p₁ p₂
        exact (liftingDCPO.{v, u} X).toDCPO.le_refl _
      · exact ⟨Sum.inl p₁, (liftingDCPO.{v, u} X).toDCPO.le_refl _, liftingDCPO_isBot _⟩
      · exact ⟨Sum.inl p₂, liftingDCPO_isBot _, (liftingDCPO.{v, u} X).toDCPO.le_refl _⟩
      · exact ⟨Sum.inr OneU.star, (liftingDCPO.{v, u} X).toDCPO.le_refl _,
          (liftingDCPO.{v, u} X).toDCPO.le_refl _⟩
    have hle : (liftingDCPO.{v, u} X).toDCPO.Le a ((liftingDCPO.{v, u} X).toDCPO.sup α hdir) := by
      refine liftingPoset_le_iff_eq.mpr fun ha ↦ ?_
      let p := Omega.witnessOfHolds ha
      have hη_eq : a = Lifting.eta (a.val p) := by
        refine Lifting.ext ?_ (fun wa _ ↦ congrArg a.val (Omega.Witness.isProp a.dom wa p))
        rw [liftingDCPO_eta_dom]
        exact ⟨fun _ ↦ Omega.holds_one_intro, fun _ ↦ ha⟩
      have hη_le : (liftingDCPO.{v, u} X).toDCPO.Le (Lifting.eta (a.val p))
          ((liftingDCPO.{v, u} X).toDCPO.sup α hdir) :=
        (liftingDCPO.{v, u} X).toDCPO.le_sup α hdir (Sum.inl p)
      have hη_eq_sup : Lifting.eta (a.val p) = (liftingDCPO.{v, u} X).toDCPO.sup α hdir := by
        refine liftingPoset_le_iff_eq.mp hη_le ?_
        rw [liftingDCPO_eta_dom]
        exact Omega.holds_one_intro
      exact hη_eq.trans hη_eq_sup
    rcases hcomp α hdir hle with ⟨p | _, hi⟩
    · exact ⟨Sum.inl p⟩
    · refine ⟨Sum.inr fun w ↦ False.elim ?_⟩
      have heq : a = Lifting.bot := liftingPoset_le_iff_eq.mp hi (Omega.holdsOfWitness w)
      have hbot : (Lifting.bot : Lifting.{u, v} X).dom.Holds := by
        rw [← heq]
        exact Omega.holdsOfWitness w
      exact Omega.holds_zero hbot
  · rintro ⟨w | f⟩
    · have ha : a = Lifting.eta.{u, v} (a.val w) := by
        refine Lifting.ext ?_ (fun wa _ ↦ congrArg a.val (Omega.Witness.isProp a.dom wa w))
        rw [liftingDCPO_eta_dom]
        exact ⟨fun _ ↦ Omega.holds_one_intro, fun _ ↦ Omega.holdsOfWitness w⟩
      rw [ha]
      intro I α hdir hle
      exact lifting_eta_isCompact.{v, u} (a.val w) α hdir hle
    · have ha : a = (liftingDCPO.{v, u} X).bot := by
        refine Lifting.ext ?_ (fun wa _ ↦ ZeroU.elim (f wa))
        rw [liftingDCPO_bot_dom]
        exact ⟨fun h ↦ ZeroU.elim (f (Omega.witnessOfHolds h)),
          fun hz ↦ False.elim (Omega.holds_zero hz)⟩
      rw [ha]
      intro I α hdir hle
      exact bot_isCompact (liftingDCPO.{v, u} X) α hdir hle

/-- Example `\label{compact-elements-in-lifting}` (Sec. 4, l. 1822): the compact elements of
`liftingDCPO.{v, u} X` are exactly `Lifting.bot` and `Lifting.eta x` for `x : X`. -/
theorem isCompact_lifting_iff_bot_or_eta {X : Type u} (a : Lifting.{u, v} X) :
    IsCompact (liftingDCPO.{v, u} X).toDCPO a ↔ a = Lifting.bot ∨ ∃ x : X, a = Lifting.eta x := by
  rw [isCompact_lifting_iff_decidable]
  constructor
  · rintro ⟨w | f⟩
    · refine Or.inr ⟨a.val w, Lifting.ext ?_
        (fun wa _ ↦ congrArg a.val (Omega.Witness.isProp a.dom wa w))⟩
      rw [liftingDCPO_eta_dom]
      exact ⟨fun _ ↦ Omega.holds_one_intro, fun _ ↦ Omega.holdsOfWitness w⟩
    · refine Or.inl (Lifting.ext ?_ (fun wa _ ↦ ZeroU.elim (f wa)))
      have hbot : (Lifting.bot : Lifting.{u, v} X).dom = Omega.zero := rfl
      rw [hbot]
      exact ⟨fun h ↦ ZeroU.elim (f (Omega.witnessOfHolds h)),
        fun hz ↦ False.elim (Omega.holds_zero hz)⟩
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨Sum.inr fun w ↦ False.elim (Omega.holds_zero (Omega.holdsOfWitness w))⟩
    · refine ⟨Sum.inl (Omega.witnessOfHolds ?_)⟩
      rw [liftingDCPO_eta_dom]
      exact Omega.holds_one_intro

/-- `z` is a binary join (least upper bound) of `x` and `y` in poset `P`. -/
def IsBinaryJoin (P : Poset.{u, t}) (x y z : P.carrier) : Prop :=
  P.Le x z ∧ P.Le y z ∧ ∀ w : P.carrier, P.Le x w → P.Le y w → P.Le z w

theorem isBinaryJoin_iff (P : Poset.{u, t}) (x y z : P.carrier) :
    IsBinaryJoin P x y z ↔ P.Le x z ∧ P.Le y z ∧ ∀ w : P.carrier, P.Le x w → P.Le y w → P.Le z w :=
  Iff.rfl

theorem isBinaryJoin_iff_isSupremum (P : Poset.{u, t}) (x y z : P.carrier) :
    IsBinaryJoin P x y z ↔ IsSupremum P (fun b : Bool ↦ if b then x else y) z := by
  constructor
  · rintro ⟨hxz, hyz, hleast⟩
    refine ⟨fun b ↦ ?_, fun w hw ↦ hleast w (hw true) (hw false)⟩
    cases b <;> assumption
  · rintro ⟨hub, hleast⟩
    exact ⟨hub true, hub false, fun w hxw hyw ↦ hleast w (fun b ↦ by cases b <;> assumption)⟩

/-- Lemma `\label{binary-join-is-compact}` (Sec. 4, l. 1848): the compact elements of a `v`-dcpo
are closed under existing binary joins. -/
theorem binaryJoin_isCompact {D : DCPO.{v, u, t}} {x y z : D.carrier}
    (hx : IsCompact D x) (hy : IsCompact D y) (hz : IsBinaryJoin D.toPoset x y z) :
    IsCompact D z := by
  intro I α hdir hle
  obtain ⟨i, hi⟩ := hx α hdir (D.le_trans hz.1 hle)
  obtain ⟨j, hj⟩ := hy α hdir (D.le_trans hz.2.1 hle)
  obtain ⟨k, hik, hjk⟩ := hdir.2 i j
  exact ⟨k, hz.2.2 (α k) (D.le_trans hi hik) (D.le_trans hj hjk)⟩

/-! ### Kuratowski finiteness and compact elements in powersets (Sec. 4, ll. 1867–1963) -/

/-- Definition (Sec. 4, l. 1867): a type `X : Type u` is *Kuratowski finite* if there exist
`n : Nat` and a surjection `e : Fin n → X`. -/
def IsKuratowskiFiniteType (X : Type u) : Prop :=
  ∃ (n : Nat) (e : Fin n → X), Function.Surjective e

theorem isKuratowskiFiniteType_iff (X : Type u) :
    IsKuratowskiFiniteType X ↔ ∃ (n : Nat) (e : Fin n → X), Function.Surjective e :=
  Iff.rfl

/-- Definition (Sec. 4, l. 1873): a subset `A : Powerset.{u₀, v₀} X` is *Kuratowski finite* if
its total space `TotalSpace A` is a Kuratowski finite type. -/
def IsKuratowskiFiniteSubset.{u₀, v₀} {X : Type u₀} (A : Powerset.{u₀, v₀} X) : Prop :=
  IsKuratowskiFiniteType (TotalSpace A)

theorem isKuratowskiFiniteSubset_iff.{u₀, v₀} {X : Type u₀} (A : Powerset.{u₀, v₀} X) :
    IsKuratowskiFiniteSubset A ↔ IsKuratowskiFiniteType (TotalSpace A) :=
  Iff.rfl

private theorem totalSpace_ext.{u₀, v₀} {X : Type u₀} {A : Powerset.{u₀, v₀} X}
    {p q : TotalSpace A} (h : p.1 = q.1) : p = q := by
  rcases p with ⟨x, wx⟩
  rcases q with ⟨y, wy⟩
  dsimp only at h
  subst h
  congr 1
  exact Powerset.mem_isProp x A wx wy

/-- Lemma `\label{Kuratowski-finite-closure-properties}` (Sec. 4, l. 1883): the empty subset is
Kuratowski finite. -/
theorem kuratowskiFinite_empty.{u₀, v₀} {X : Type u₀} :
    IsKuratowskiFiniteSubset (Powerset.empty.{u₀, v₀} (X := X)) := by
  refine ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ ?_⟩
  exact False.elim (Powerset.mem_empty p.1 (Powerset.mem_iff_holds.mp ⟨p.2⟩))

/-- Lemma `\label{Kuratowski-finite-closure-properties}` (Sec. 4, l. 1883): every singleton subset
is Kuratowski finite. -/
theorem kuratowskiFinite_singleton.{u₀, v₀} {X : Type u₀} (x : X) :
    IsKuratowskiFiniteSubset (Powerset.singleton.{u₀, v₀} x) := by
  refine ⟨1, fun _ ↦ ⟨x, Omega.witnessOfHolds ((Powerset.mem_singleton x x).mpr rfl)⟩, ?_⟩
  rintro ⟨y, wy⟩
  have hyx : y = x := (Powerset.mem_singleton x y).mp (Powerset.mem_iff_holds.mp ⟨wy⟩)
  exact ⟨0, totalSpace_ext hyx.symm⟩

private def unionLeftMap.{u₀, v₀} {X : Type u₀} {A B : Powerset.{u₀, v₀} X} {n : Nat}
    (σ : Fin n → TotalSpace A) (i : Fin n) : TotalSpace (Powerset.union A B) :=
  ⟨(σ i).1, Omega.witnessOfHolds
    ((Powerset.mem_union A B (σ i).1).mpr (Or.inl (Powerset.mem_iff_holds.mp ⟨(σ i).2⟩)))⟩

private def unionRightMap.{u₀, v₀} {X : Type u₀} {A B : Powerset.{u₀, v₀} X} {m : Nat}
    (τ : Fin m → TotalSpace B) (j : Fin m) : TotalSpace (Powerset.union A B) :=
  ⟨(τ j).1, Omega.witnessOfHolds
    ((Powerset.mem_union A B (τ j).1).mpr (Or.inr (Powerset.mem_iff_holds.mp ⟨(τ j).2⟩)))⟩

/-- Lemma `\label{Kuratowski-finite-closure-properties}` (Sec. 4, l. 1883): Kuratowski finite
subsets are closed under binary unions. -/
theorem kuratowskiFinite_union.{u₀, v₀} {X : Type u₀} {A B : Powerset.{u₀, v₀} X}
    (hA : IsKuratowskiFiniteSubset A) (hB : IsKuratowskiFiniteSubset B) :
    IsKuratowskiFiniteSubset (Powerset.union A B) := by
  rcases hA with ⟨n, σ, hσ⟩
  rcases hB with ⟨m, τ, hτ⟩
  let e : Fin (n + m) → TotalSpace (Powerset.union A B) :=
    Fin.addCases (unionLeftMap σ) (unionRightMap τ)
  refine ⟨n + m, e, ?_⟩
  rintro ⟨x, wx⟩
  rcases (Powerset.mem_union A B x).mp (Powerset.mem_iff_holds.mp ⟨wx⟩) with hAx | hBx
  · rcases hσ ⟨x, Omega.witnessOfHolds hAx⟩ with ⟨i, hi⟩
    refine ⟨Fin.castAdd m i, ?_⟩
    dsimp only [e]
    rw [Fin.addCases_left]
    exact totalSpace_ext (show (unionLeftMap σ i).1 = x from congrArg Sigma.fst hi)
  · rcases hτ ⟨x, Omega.witnessOfHolds hBx⟩ with ⟨j, hj⟩
    refine ⟨Fin.natAdd n j, ?_⟩
    dsimp only [e]
    rw [Fin.addCases_right]
    exact totalSpace_ext (show (unionRightMap τ j).1 = x from congrArg Sigma.fst hj)

private def finPrefixUnion.{u₀, v₀} {X : Type u₀} :
    (n : Nat) → (Fin n → X) → Powerset.{u₀, v₀} X
  | 0, _ => Powerset.empty
  | k + 1, f =>
    Powerset.union (finPrefixUnion k (fun i ↦ f i.castSucc))
      (Powerset.singleton (f (Fin.last k)))

private theorem finPrefixUnion_holds_of_mem.{u₀, v₀} {X : Type u₀} :
    ∀ (n : Nat) (f : Fin n → X) (i : Fin n),
      ((finPrefixUnion.{u₀, v₀} n f).eval (f i)).Holds
  | 0, _, i => i.elim0
  | k + 1, f, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change ((Powerset.union _ (Powerset.singleton (f (Fin.last k)))).eval
        (f (Fin.last k))).Holds
      exact (Powerset.mem_union _ _ _).mpr (Or.inr ((Powerset.mem_singleton _ _).mpr rfl))
    · change ((Powerset.union (finPrefixUnion k (fun m ↦ f m.castSucc)) _).eval
        (f j.castSucc)).Holds
      exact (Powerset.mem_union _ _ _).mpr
        (Or.inl (finPrefixUnion_holds_of_mem k (fun m ↦ f m.castSucc) j))

private theorem mem_of_finPrefixUnion_holds.{u₀, v₀} {X : Type u₀} :
    ∀ (n : Nat) (f : Fin n → X) {x : X},
      ((finPrefixUnion.{u₀, v₀} n f).eval x).Holds → ∃ i : Fin n, f i = x
  | 0, _, x, hx => False.elim (Powerset.mem_empty x hx)
  | k + 1, f, x, hx => by
    change ((Powerset.union (finPrefixUnion k (fun m ↦ f m.castSucc))
      (Powerset.singleton (f (Fin.last k)))).eval x).Holds at hx
    rcases (Powerset.mem_union _ _ x).mp hx with h1 | h2
    · rcases mem_of_finPrefixUnion_holds k (fun m ↦ f m.castSucc) h1 with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · rw [Powerset.mem_singleton] at h2
      exact ⟨Fin.last k, h2.symm⟩

private theorem finPrefixUnion_satisfies.{u₀, v₀} {X : Type u₀}
    (Q : Powerset.{u₀, v₀} X → Prop)
    (hempty : Q (Powerset.empty.{u₀, v₀}))
    (hsingleton : ∀ x : X, Q (Powerset.singleton.{u₀, v₀} x))
    (hunion : ∀ A B : Powerset.{u₀, v₀} X, Q A → Q B → Q (Powerset.union A B)) :
    ∀ (n : Nat) (f : Fin n → X), Q (finPrefixUnion.{u₀, v₀} n f)
  | 0, _ => hempty
  | k + 1, f =>
    hunion _ _
      (finPrefixUnion_satisfies Q hempty hsingleton hunion k (fun i ↦ f i.castSucc))
      (hsingleton (f (Fin.last k)))

/-- Lemma `\label{Kuratowski-finite-subsets-induction}` (Sec. 4, l. 1899): induction principle
for Kuratowski finite subsets. -/
theorem kuratowskiFinite_induction.{u₀, v₀} {X : Type u₀} (Q : Powerset.{u₀, v₀} X → Prop)
    (hempty : Q (Powerset.empty.{u₀, v₀}))
    (hsingleton : ∀ x : X, Q (Powerset.singleton.{u₀, v₀} x))
    (hunion : ∀ A B : Powerset.{u₀, v₀} X, Q A → Q B → Q (Powerset.union A B))
    {A : Powerset.{u₀, v₀} X} (hA : IsKuratowskiFiniteSubset A) : Q A := by
  rcases hA with ⟨n, σ, hσ⟩
  let f : Fin n → X := fun i ↦ (σ i).1
  have heq : finPrefixUnion.{u₀, v₀} n f = A := by
    refine Powerset.eq_iff.mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases mem_of_finPrefixUnion_holds n f hx with ⟨i, hi⟩
      rw [← hi]
      exact Powerset.mem_iff_holds.mp ⟨(σ i).2⟩
    · rcases hσ ⟨x, Omega.witnessOfHolds hx⟩ with ⟨i, hi⟩
      have hfi : f i = x := congrArg Sigma.fst hi
      rw [← hfi]
      exact finPrefixUnion_holds_of_mem n f i
  rw [← heq]
  exact finPrefixUnion_satisfies Q hempty hsingleton hunion n f

/-- Definition `\label{def:list-to-powerset}` (Sec. 4, l. 1920): canonical map `β` taking a list
of elements of `X` to the corresponding subset in `Powerset.{u₀, v₀} X`. -/
def listToPowerset.{u₀, v₀} {X : Type u₀} : List X → Powerset.{u₀, v₀} X
  | [] => Powerset.empty
  | x :: xs => Powerset.union (Powerset.singleton x) (listToPowerset xs)

/-- Membership characterization for `listToPowerset l`. -/
@[simp] theorem listToPowerset_holds.{u₀, v₀} {X : Type u₀} (l : List X) (x : X) :
    ((listToPowerset.{u₀, v₀} l).eval x).Holds ↔ x ∈ l := by
  induction l with
  | nil =>
    change ((Powerset.empty.{u₀, v₀} (X := X)).eval x).Holds ↔ x ∈ ([] : List X)
    simp only [Powerset.mem_empty, List.not_mem_nil]
  | cons a xs ih =>
    change ((Powerset.union (Powerset.singleton.{u₀, v₀} a) (listToPowerset xs)).eval x).Holds ↔
      x ∈ a :: xs
    simp only [Powerset.mem_union, Powerset.mem_singleton, ih, List.mem_cons]

/-- `listToPowerset` sends list concatenation to binary subset union. -/
theorem listToPowerset_append.{u₀, v₀} {X : Type u₀} (l₁ l₂ : List X) :
    listToPowerset.{u₀, v₀} (l₁ ++ l₂) =
      Powerset.union (listToPowerset.{u₀, v₀} l₁) (listToPowerset.{u₀, v₀} l₂) := by
  refine Powerset.eq_iff.mpr fun x ↦ ?_
  simp only [listToPowerset_holds, Powerset.mem_union, List.mem_append]

/-- Lemma `\label{Kuratowski-finite-iff-list}` (Sec. 4, l. 1928): a subset `A` of `X` is
Kuratowski finite iff it lies in the range of `listToPowerset`. -/
theorem kuratowskiFinite_iff_mem_range_listToPowerset.{u₀, v₀} {X : Type u₀}
    (A : Powerset.{u₀, v₀} X) :
    IsKuratowskiFiniteSubset A ↔ ∃ l : List X, listToPowerset.{u₀, v₀} l = A := by
  constructor
  · refine kuratowskiFinite_induction (fun S ↦ ∃ l : List X, listToPowerset.{u₀, v₀} l = S)
      ⟨[], rfl⟩ (fun x ↦ ⟨[x], Powerset.eq_iff.mpr fun y ↦ by simp⟩) ?_
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, listToPowerset_append l₁ l₂⟩
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact kuratowskiFinite_empty
    | cons x xs ih =>
      exact kuratowskiFinite_union (kuratowskiFinite_singleton x) ih

/-- Every singleton subset is compact in `powersetDCPO.{v, u} X`. -/
theorem powerset_singleton_isCompact {X : Type u} (x : X) :
    IsCompact (powersetDCPO.{v, u} X).toDCPO (Powerset.singleton x) := by
  intro I α hdir hle
  have hsup : (powersetDCPO.{v, u} X).toDCPO.sup α hdir = Powerset.iUnion α :=
    isSupremum_unique _ ((powersetDCPO.{v, u} X).toDCPO.isSup_sup α hdir)
      (powersetDCPO_hasAllSups α)
  rw [hsup, powersetDCPO_le_iff] at hle
  have hx := (Powerset.mem_iUnion α x).mp (hle x ((Powerset.mem_singleton x x).mpr rfl))
  rcases hx with ⟨i, hi⟩
  refine ⟨i, (powersetDCPO_le_iff _ _).mpr fun y hy ↦ ?_⟩
  rw [Powerset.mem_singleton] at hy
  subst hy
  exact hi

/-- Example `\label{compact-elements-in-powerset}` (Sec. 4, l. 1939): the compact elements of
`powersetDCPO.{u, u} X` are exactly the Kuratowski finite subsets of `X`. -/
theorem isCompact_powerset_iff_kuratowskiFinite {X : Type u} (A : Powerset.{u, u} X) :
    IsCompact (powersetDCPO.{u, u} X).toDCPO A ↔ IsKuratowskiFiniteSubset A := by
  constructor
  · intro hcomp
    let I : Type u := Σ l : List X, Powerset.subset (listToPowerset.{u, u} l) A
    let α : I → Powerset.{u, u} X := fun p ↦ listToPowerset.{u, u} p.1
    have hdir : IsDirected (powersetDCPO.{u, u} X).toDCPO.toPoset α := by
      refine (isDirected_iff (powersetDCPO.{u, u} X).toDCPO.toPoset).mpr ?_
      refine ⟨⟨⟨[], fun x hx ↦ False.elim (by
        have hx' := (listToPowerset_holds ([] : List X) x).mp (Powerset.mem_iff_holds.mp ⟨hx⟩)
        exact List.not_mem_nil hx')⟩⟩, ?_⟩
      rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
      have hl : Powerset.subset (listToPowerset.{u, u} (l₁ ++ l₂)) A := by
        intro x hx
        refine Omega.witnessOfHolds ?_
        have hmem := (listToPowerset_holds (l₁ ++ l₂) x).mp (Powerset.mem_iff_holds.mp ⟨hx⟩)
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Powerset.mem_iff_holds.mp
            ⟨hl₁ x (Omega.witnessOfHolds ((listToPowerset_holds l₁ x).mpr h1))⟩
        · exact Powerset.mem_iff_holds.mp
            ⟨hl₂ x (Omega.witnessOfHolds ((listToPowerset_holds l₂ x).mpr h2))⟩
      refine ⟨⟨l₁ ++ l₂, hl⟩, ?_, ?_⟩
      · refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
        rw [listToPowerset_holds] at hx ⊢
        exact List.mem_append_left l₂ hx
      · refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
        rw [listToPowerset_holds] at hx ⊢
        exact List.mem_append_right l₁ hx
    have hsup : (powersetDCPO.{u, u} X).toDCPO.sup α hdir = Powerset.iUnion α :=
      isSupremum_unique _ ((powersetDCPO.{u, u} X).toDCPO.isSup_sup α hdir)
        (powersetDCPO_hasAllSups α)
    have hle : (powersetDCPO.{u, u} X).toDCPO.Le A
        ((powersetDCPO.{u, u} X).toDCPO.sup α hdir) := by
      rw [hsup, powersetDCPO_le_iff]
      intro x hx
      rw [Powerset.mem_iUnion]
      have hsub : Powerset.subset (listToPowerset.{u, u} [x]) A := by
        intro y hy
        have hy' := (listToPowerset_holds [x] y).mp (Powerset.mem_iff_holds.mp ⟨hy⟩)
        rw [List.mem_singleton] at hy'
        subst hy'
        exact Omega.witnessOfHolds hx
      exact ⟨⟨[x], hsub⟩, (listToPowerset_holds [x] x).mpr (List.mem_singleton.mpr rfl)⟩
    rcases hcomp α hdir hle with ⟨⟨l, hl⟩, hAle⟩
    have hl_le : (powersetDCPO.{u, u} X).toDCPO.Le (listToPowerset.{u, u} l) A :=
      (powersetDCPO_le_iff _ _).mpr (Powerset.subset_iff.mp ⟨hl⟩)
    have heq : A = listToPowerset.{u, u} l :=
      (powersetDCPO.{u, u} X).toDCPO.le_antisymm hAle hl_le
    exact (kuratowskiFinite_iff_mem_range_listToPowerset A).mpr ⟨l, heq.symm⟩
  · refine kuratowskiFinite_induction (IsCompact (powersetDCPO.{u, u} X).toDCPO)
      (bot_isCompact (powersetDCPO.{u, u} X))
      (fun x ↦ powerset_singleton_isCompact x) ?_
    intro S T hS hT
    refine binaryJoin_isCompact hS hT ⟨?_, ?_, ?_⟩
    · exact (powersetDCPO_le_iff _ _).mpr fun x hx ↦ (Powerset.mem_union S T x).mpr (Or.inl hx)
    · exact (powersetDCPO_le_iff _ _).mpr fun x hx ↦ (Powerset.mem_union S T x).mpr (Or.inr hx)
    · intro W hSW hTW
      refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
      rcases (Powerset.mem_union S T x).mp hx with hxS | hxT
      · exact (powersetDCPO_le_iff _ _).mp hSW x hxS
      · exact (powersetDCPO_le_iff _ _).mp hTW x hxT

/-! ### Continuous retracts and embedding-projection pairs (Sec. 4, ll. 1965–2005) -/

/-- Lemma `\label{continuous-retraction-way-below-criterion}` (Sec. 4, l. 1968): in a continuous
retract `R : ContinuousRetract D E`, `y ≪ R.sectionHom.toFun x` implies
`R.retractionHom.toFun y ≪ x`. -/
theorem continuousRetract_wayBelow_criterion {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) {x : D.carrier} {y : E.carrier}
    (hy : WayBelow E y (R.sectionHom.toFun x)) :
    WayBelow D (R.retractionHom.toFun y) x := by
  intro I α hdir hle
  have hdirE := ScottContinuous.isDirected_image R.sectionHom.continuous hdir
  have hs_sup : E.Le (R.sectionHom.toFun x) (E.sup (R.sectionHom.toFun ∘ α) hdirE) := by
    rw [← ScottContinuous.map_sup R.sectionHom.continuous α hdir]
    exact R.sectionHom.monotone hle
  obtain ⟨i, hi⟩ := hy (R.sectionHom.toFun ∘ α) hdirE hs_sup
  refine ⟨i, ?_⟩
  have hr := R.retractionHom.monotone hi
  change D.Le (R.retractionHom.toFun y) (R.retractionHom.toFun (R.sectionHom.toFun (α i))) at hr
  rw [R.retract (α i)] at hr
  exact hr

/-- Lemma `\label{embedding-preserves-and-reflects-way-below}` (Sec. 4, l. 1984): the embedding `ε`
of an embedding-projection pair `(ε, π)` preserves and reflects the way-below relation. -/
theorem embedding_preserves_and_reflects_wayBelow
    {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ε : ScottContinuousHom D E) (π : ScottContinuousHom E D)
    (hsec : ∀ x : D.carrier, π.toFun (ε.toFun x) = x)
    (hdef : ∀ y : E.carrier, E.Le (ε.toFun (π.toFun y)) y)
    {x y : D.carrier} :
    WayBelow D x y ↔ WayBelow E (ε.toFun x) (ε.toFun y) := by
  constructor
  · intro hxy I α hdir hle
    have hdirD := ScottContinuous.isDirected_image π.continuous hdir
    have hπ_sup : D.Le y (D.sup (π.toFun ∘ α) hdirD) := by
      rw [← ScottContinuous.map_sup π.continuous α hdir, ← hsec y]
      exact π.monotone hle
    obtain ⟨i, hi⟩ := hxy (π.toFun ∘ α) hdirD hπ_sup
    exact ⟨i, E.le_trans (ε.monotone hi) (hdef (α i))⟩
  · intro hε
    let R : ContinuousRetract D E :=
      { sectionHom := ε
        retractionHom := π
        retractSpec := fun z ↦ PLift.up (hsec z) }
    intro I α hdir hle
    have hret : WayBelow D (R.retractionHom.toFun (ε.toFun x)) y :=
      continuousRetract_wayBelow_criterion R (x := y) (y := ε.toFun x) (fun β hβ hb ↦ hε β hβ hb)
    change WayBelow D (π.toFun (ε.toFun x)) y at hret
    rw [hsec x] at hret
    exact hret α hdir hle

/-- Lemma `\label{embedding-preserves-and-reflects-way-below}` (Sec. 4, l. 1989): the embedding `ε`
of an embedding-projection pair `(ε, π)` preserves and reflects compactness. -/
theorem embedding_preserves_and_reflects_compact
    {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ε : ScottContinuousHom D E) (π : ScottContinuousHom E D)
    (hsec : ∀ x : D.carrier, π.toFun (ε.toFun x) = x)
    (hdef : ∀ y : E.carrier, E.Le (ε.toFun (π.toFun y)) y)
    {x : D.carrier} :
    IsCompact D x ↔ IsCompact E (ε.toFun x) :=
  embedding_preserves_and_reflects_wayBelow ε π hsec hdef

end
end Papers.arxiv_2407_06956
