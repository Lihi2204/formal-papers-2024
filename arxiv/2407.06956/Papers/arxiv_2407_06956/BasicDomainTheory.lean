module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956v5,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.Foundations

/-!
# Basic Domain Theory in Univalent Foundations (Sections 3.1–3.5)

Formalization of basic constructive and predicative domain theory from Sections 3.1–3.5 of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, lines 798–1372).

## Main declarations

- **Preorders, posets, and directed completeness** (Sec. 3.1–3.2): `Preorder`, `Poset`,
  `posets_are_sets` (Lemma 3.2), `IsUpperBound`, `IsSupremum`, `IsSemidirected`,
  `IsDirected` (Definition 3.3), `DCPO` (Definition 3.7),
  `directed_completeness_is_prop` (Remark 3.6), `PointedDCPO`,
  `LocalSmall` (Definition 3.9), `localSmallnessAlt`
  (Lemma 3.10).
- **Fundamental dcpo examples** (Sec. 3.2): `omegaDCPO` (Example 3.11),
  `powersetDCPO` (Example 3.12), `omegaDCPOIsoPowersetOne`,
  `discreteDCPO`.
- **Scott continuous maps, strictness, and retracts** (Sec. 3.3): `ScottContinuous`,
  `ScottContinuousHom`, `IsStrict`, `SemidirectedComplete`,
  `semidirectedComplete_iff_nonempty_pointedDCPO` (Lemma 3.17),
  `pointedDcpoSemidirectedSup`, `pointedDcpoPropSup`, `pointed_dcpos_sups_strict`,
  `DCPOIso`, `ContinuousRetract` (Definition 3.19),
  `locallySmallRetract` (Lemma 3.20), `not_monotone_omega_not`.
- **Lifting, products, and exponentials** (Sec. 3.4–3.5): `Lifting`, `Lifting.eta`, `Lifting.bot`
  (Definition 3.23), `Lifting.leRel`, `Lifting.leAlt`, `liftingOrderEquiv`,
  `liftingPoset` (Proposition 3.24), `liftingPoset_le_iff_eq`, `liftingDCPO`
  (Proposition 3.25), `liftingOneIsoOmega`, `dcpoExp`
  (Section 3.5), `dcpoProd`, `exponential_universal_property`
  (Proposition 3.28).

## Source correspondence

- Section 3.1 (ll. 811–876): `twoPoset`, `two_left_one_right_zero_implies_wlem`,
  `two_left_zero_right_one_has_sup_one`.
- Section 3.2 (ll. 877–1071): `Preorder`, `Poset`, Lemma 3.2 ->
  `posets_are_sets`, Definition 3.3 -> `IsSemidirected`/`IsDirected`,
  Remark 3.6 -> `directed_completeness_is_prop`, Definition 3.7 ->
  `DCPO`, Definition 3.9 -> `LocalSmall`, Lemma 3.10 ->
  `localSmallnessAlt`, Example 3.11 -> `omegaDCPO`,
  Example 3.12 -> `powersetDCPO`.
- Section 3.3 (ll. 1072–1187): `ScottContinuous`,
  `ScottContinuousHom`, `IsStrict`, Lemma 3.17 ->
  `semidirectedComplete_iff_nonempty_pointedDCPO`, `DCPOIso`,
  Definition 3.19 -> `ContinuousRetract`, Lemma 3.20 ->
  `locallySmallRetract`.
- Sections 3.4–3.5 (ll. 1188–1372): `Lifting`,
  `Lifting.eta`, Definition 3.23 -> `Lifting.bot`, Proposition 3.24 ->
  `liftingPoset`, Proposition 3.25 -> `liftingDCPO`, `dcpoExp`, `dcpoProd`,
  Proposition 3.28 -> `exponential_universal_property`.
-/

namespace Papers.arxiv_2407_06956

public section

universe v u t u' t' u'' t'' w

/-! ### Preorders and posets (Sec. 3.1–3.2) -/

/-- A universe-parametric preorder `(P, ≤)` whose order takes truth values in `Omega.{t}`. -/
structure Preorder : Type (max (u + 1) (t + 1)) where
  /-- Underlying carrier type in universe `u`. -/
  carrier : Type u
  /-- `Omega.{t}`-valued binary order relation. -/
  le : carrier → carrier → Omega.{t}
  /-- Reflexivity witness for `le`. -/
  leRefl : ∀ x : carrier, (le x x).Witness
  /-- Transitivity witness for `le`. -/
  leTrans : ∀ x y z : carrier, (le x y).Witness → (le y z).Witness → (le x z).Witness

/-- `Prop`-valued order relation `x ⊑ y` of a `Preorder`. -/
abbrev Preorder.Le (P : Preorder.{u, t}) (x y : P.carrier) : Prop :=
  (P.le x y).Holds

theorem Preorder.le_refl (P : Preorder.{u, t}) (x : P.carrier) : P.Le x x :=
  Omega.holdsOfWitness (P.leRefl x)

theorem Preorder.le_trans (P : Preorder.{u, t}) {x y z : P.carrier}
    (hxy : P.Le x y) (hyz : P.Le y z) : P.Le x z :=
  Omega.holdsOfWitness (P.leTrans x y z (Omega.witnessOfHolds hxy) (Omega.witnessOfHolds hyz))

/-- A universe-parametric poset `(P, ≤)` (`Preorder` plus antisymmetry). -/
structure Poset : Type (max (u + 1) (t + 1)) where
  /-- Underlying preorder structure. -/
  toPreorder : Preorder.{u, t}
  /-- Antisymmetry of `toPreorder.le`. -/
  leAntisymm : ∀ x y : toPreorder.carrier,
    (toPreorder.le x y).Witness → (toPreorder.le y x).Witness → PLift (x = y)

/-- Underlying carrier of a `Poset`. -/
abbrev Poset.carrier (P : Poset.{u, t}) : Type u := P.toPreorder.carrier

/-- `Prop`-valued order relation `x ⊑ y` of a `Poset`. -/
abbrev Poset.Le (P : Poset.{u, t}) (x y : P.carrier) : Prop := P.toPreorder.Le x y

/-- Witness type `(P.toPreorder.le x y).Witness` in universe `t`. -/
abbrev Poset.LeWitness (P : Poset.{u, t}) (x y : P.carrier) : Type t :=
  (P.toPreorder.le x y).Witness

theorem Poset.leWitness_isProp (P : Poset.{u, t}) (x y : P.carrier) :
    IsProp (P.LeWitness x y) :=
  Omega.Witness.isProp (P.toPreorder.le x y)

theorem Poset.le_iff_witness (P : Poset.{u, t}) {x y : P.carrier} :
    P.Le x y ↔ Nonempty (P.LeWitness x y) :=
  ⟨fun h ↦ ⟨Omega.witnessOfHolds h⟩, fun ⟨w⟩ ↦ Omega.holdsOfWitness w⟩

theorem Poset.le_refl (P : Poset.{u, t}) (x : P.carrier) : P.Le x x :=
  P.toPreorder.le_refl x

theorem Poset.le_trans (P : Poset.{u, t}) {x y z : P.carrier}
    (hxy : P.Le x y) (hyz : P.Le y z) : P.Le x z :=
  P.toPreorder.le_trans hxy hyz

theorem Poset.le_antisymm (P : Poset.{u, t}) {x y : P.carrier}
    (hxy : P.Le x y) (hyx : P.Le y x) : x = y :=
  (P.leAntisymm x y (Omega.witnessOfHolds hxy) (Omega.witnessOfHolds hyx)).down

/-- Lemma 3.2 (Sec. 3.2, line 891): every poset carrier is a set
(established both via Lean proof irrelevance and the Kraus–Escardó constant-endomorphism
argument through `P.LeWitness x y × P.LeWitness y x`). -/
theorem posets_are_sets (P : Poset.{u, t}) : IsSet P.carrier := by
  intro x y p q
  let f : x = y → x = y := fun h ↦
    P.le_antisymm (h ▸ P.le_refl x) (h.symm ▸ P.le_refl x)
  have hf : ∀ a b : x = y, f a = f b := fun a b ↦ by
    have : a = b := rfl
    subst this
    rfl
  exact (hf p q).trans rfl

/-! ### Directed families, suprema, and `DCPO` (Sec. 3.2) -/

/-- Upper bound predicate for a family `α : I → P.carrier`. -/
@[expose]
def IsUpperBound (P : Poset.{u, t}) {I : Type*} (α : I → P.carrier) (x : P.carrier) : Prop :=
  ∀ i : I, P.Le (α i) x

/-- Supremum (least upper bound) predicate for a family `α : I → P.carrier`. -/
@[expose]
def IsSupremum (P : Poset.{u, t}) {I : Type*} (α : I → P.carrier) (x : P.carrier) : Prop :=
  IsUpperBound P α x ∧ ∀ y : P.carrier, IsUpperBound P α y → P.Le x y

theorem isSupremum_isProp (P : Poset.{u, t}) {I : Type*} (α : I → P.carrier) (x : P.carrier) :
    IsProp (IsSupremum P α x) :=
  isProp_of_prop (IsSupremum P α x)

theorem isSupremum_unique (P : Poset.{u, t}) {I : Type*} {α : I → P.carrier} {x y : P.carrier}
    (hx : IsSupremum P α x) (hy : IsSupremum P α y) : x = y :=
  P.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Definition 3.3 (Sec. 3.2, line 911): a family `α : I → P.carrier`
is semidirected if any two indices have a common upper bound in the family. -/
@[expose]
def IsSemidirected (P : Poset.{u, t}) {I : Type*} (α : I → P.carrier) : Prop :=
  ∀ i j : I, ∃ k : I, P.Le (α i) (α k) ∧ P.Le (α j) (α k)

/-- A family `α : I → P.carrier` is directed if it is semidirected and its index type is
inhabited (`PropTrunc I`). -/
@[expose]
def IsDirected (P : Poset.{u, t}) {I : Type*} (α : I → P.carrier) : Prop :=
  Nonempty (PropTrunc I) ∧ IsSemidirected P α

theorem isDirected_iff (P : Poset.{u, t}) {I : Type*} {α : I → P.carrier} :
    IsDirected P α ↔ Nonempty I ∧ IsSemidirected P α := by
  constructor
  · rintro ⟨hi, hs⟩; exact ⟨propTrunc_iff_nonempty.mp hi, (hs : IsSemidirected P α)⟩
  · rintro ⟨hi, hs⟩; exact ⟨propTrunc_iff_nonempty.mpr hi, (hs : IsSemidirected P α)⟩

/-- Truncated constructive form matching Sec. 3.2 remarks (ll. 929–933). -/
@[expose]
def IsDirectedTrunc (P : Poset.{u, t}) {I : Type v} (α : I → P.carrier) : Type (max v t) :=
  PropTrunc I ×
    ((i j : I) → ExistsTrunc I (fun k ↦ P.LeWitness (α i) (α k) × P.LeWitness (α j) (α k)))

theorem isDirected_iff_trunc (P : Poset.{u, t}) {I : Type v} {α : I → P.carrier} :
    IsDirected P α ↔ Nonempty (IsDirectedTrunc P α) := by
  constructor
  · rintro ⟨⟨hi⟩, hs⟩
    refine ⟨⟨hi, fun i j ↦ ?_⟩⟩
    classical
    exact Quot.mk _ ⟨Classical.choose (hs i j),
      Omega.witnessOfHolds (Classical.choose_spec (hs i j)).1,
      Omega.witnessOfHolds (Classical.choose_spec (hs i j)).2⟩
  · rintro ⟨⟨hi, hs⟩⟩
    refine ⟨⟨hi⟩, fun i j ↦ ?_⟩
    exact PropTrunc.rec
      (fun ⟨k, w1, w2⟩ ↦ ⟨k, Omega.holdsOfWitness w1, Omega.holdsOfWitness w2⟩) (hs i j)

/-- A `v`-directed complete poset (`DCPO.{v, u, t}`) with carrier in `Type u`, order truth values
in `Omega.{t}`, and directed suprema for `Type v`-indexed families (Definition 3.7, l. 944). -/
structure DCPO : Type (max (v + 1) (u + 1) (t + 1)) where
  /-- Underlying poset structure. -/
  toPoset : Poset.{u, t}
  /-- Directed supremum operator on `Type v`-indexed directed families. -/
  dirSup : (I : Type v) → (α : I → toPoset.carrier) → PLift (IsDirected toPoset α) →
    toPoset.carrier
  /-- Least-upper-bound property of `dirSup`. -/
  isSupDirSup : ∀ (I : Type v) (α : I → toPoset.carrier) (h : PLift (IsDirected toPoset α)),
    PLift (IsSupremum toPoset α (dirSup I α h))

/-- Underlying carrier type of a `DCPO`. -/
abbrev DCPO.carrier (D : DCPO.{v, u, t}) : Type u := D.toPoset.carrier

/-- `Prop`-valued order relation of a `DCPO`. -/
abbrev DCPO.Le (D : DCPO.{v, u, t}) (x y : D.carrier) : Prop := D.toPoset.Le x y

/-- Witness type `(D.toPoset.toPreorder.le x y).Witness` in universe `t`. -/
abbrev DCPO.LeWitness (D : DCPO.{v, u, t}) (x y : D.carrier) : Type t := D.toPoset.LeWitness x y

/-- Directed supremum `⊔ α` in a `DCPO` for a `Type v`-indexed directed family `α`. -/
@[expose]
def DCPO.sup (D : DCPO.{v, u, t}) {I : Type v} (α : I → D.carrier)
    (h : IsDirected D.toPoset α) : D.carrier :=
  D.dirSup I α (PLift.up h)

theorem DCPO.le_refl (D : DCPO.{v, u, t}) (x : D.carrier) : D.Le x x :=
  D.toPoset.le_refl x

theorem DCPO.le_trans (D : DCPO.{v, u, t}) {x y z : D.carrier}
    (hxy : D.Le x y) (hyz : D.Le y z) : D.Le x z :=
  D.toPoset.le_trans hxy hyz

theorem DCPO.le_antisymm (D : DCPO.{v, u, t}) {x y : D.carrier}
    (hxy : D.Le x y) (hyx : D.Le y x) : x = y :=
  D.toPoset.le_antisymm hxy hyx

theorem DCPO.isSup_sup (D : DCPO.{v, u, t}) {I : Type v} (α : I → D.carrier)
    (h : IsDirected D.toPoset α) : IsSupremum D.toPoset α (D.sup α h) :=
  (D.isSupDirSup I α (PLift.up h)).down

theorem DCPO.le_sup (D : DCPO.{v, u, t}) {I : Type v} (α : I → D.carrier)
    (h : IsDirected D.toPoset α) (i : I) : D.Le (α i) (D.sup α h) :=
  (D.isSup_sup α h).1 i

theorem DCPO.sup_le (D : DCPO.{v, u, t}) {I : Type v} {α : I → D.carrier}
    (h : IsDirected D.toPoset α) {y : D.carrier} (hy : IsUpperBound D.toPoset α y) :
    D.Le (D.sup α h) y :=
  (D.isSup_sup α h).2 y hy

/-- Remark 3.6 (Sec. 3.2, line 953): the type asserting that
every `Type v`-directed family in a poset `P` has a supremum `Σ x, PLift (IsSupremum P α x)` is
a proposition (`IsProp`). -/
theorem directed_completeness_is_prop (P : Poset.{u, t}) :
    IsProp ((I : Type v) → (α : I → P.carrier) → IsDirected P α →
      Σ x : P.carrier, PLift (IsSupremum P α x)) := by
  refine isProp_pi fun I ↦ isProp_pi fun α ↦ isProp_pi fun _ ↦ ?_
  rintro ⟨x, ⟨hx⟩⟩ ⟨y, ⟨hy⟩⟩
  have hxy : x = y := isSupremum_unique P hx hy
  subst hxy
  rfl

/-- A pointed `v`-dcpo (`DCPO` equipped with a least element `bot`). -/
structure PointedDCPO : Type (max (v + 1) (u + 1) (t + 1)) where
  /-- Underlying `v`-dcpo. -/
  toDCPO : DCPO.{v, u, t}
  /-- Least element `⊥` of `toDCPO`. -/
  bot : toDCPO.carrier
  /-- Order witness showing `bot ≤ x` for every `x`. -/
  botLe : ∀ x : toDCPO.carrier, (toDCPO.toPoset.toPreorder.le bot x).Witness

theorem PointedDCPO.bot_le (D : PointedDCPO.{v, u, t}) (x : D.toDCPO.carrier) :
    D.toDCPO.Le D.bot x :=
  Omega.holdsOfWitness (D.botLe x)

/-- Definition 3.9 (Sec. 3.2, line 998): a `v`-dcpo `D` is locally small
if `D.LeWitness x y` is `v`-small for every `x, y : D.carrier`. -/
@[expose]
def LocalSmall (D : DCPO.{v, u, t}) : Type (max u (v + 1) t) :=
  (x y : D.carrier) → IsSmall.{t, v} (D.LeWitness x y)

/-- Lemma 3.10 (Sec. 3.2, line 1003): local smallness is equivalent to
having a `Type v`-valued relation equivalent pointwise to `D.LeWitness`. -/
@[expose]
def localSmallnessAlt (D : DCPO.{v, u, t}) :
    LocalSmall.{v, u, t} D ≃
      (Σ R : D.carrier → D.carrier → Type v, ∀ x y, R x y ≃ D.LeWitness x y) where
  toFun h := ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩
  invFun p x y := ⟨p.1 x y, p.2 x y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Overarching motivation: booleans vs WLEM, `Omega`, powersets, discrete dcpos -/

/-- The discrete-vs-two poset `TwoU.{0}` with `false ≤ true` (Section 3,
ll. 834–840). -/
@[expose]
def twoPoset : Poset.{0, 0} where
  toPreorder :=
    { carrier := Bool
      le := fun a b ↦ Omega.ofProp (a = true → b = true)
      leRefl := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr id)
      leTrans := fun _ _ _ hab hbc ↦
        Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun ha ↦
          ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hbc))
            (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hab)) ha)) }
  leAntisymm := fun a b hab hba ↦ PLift.up (by
    cases a <;> cases b
    · rfl
    · exact absurd (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hba)) rfl) (by decide)
    · exact absurd (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hab)) rfl) (by decide)
    · rfl)

@[simp] theorem twoPoset_le_iff (a b : Bool) :
    twoPoset.Le a b ↔ (a = true → b = true) :=
  Omega.holds_ofProp _

/-- If `left ↦ 1, right ↦ 0` on `PLift A ⊕ PUnit` has a supremum in `twoPoset`,
that implies weak excluded middle `¬ A ∨ ¬¬ A` (`submission.tex`, ll. 834–840). -/
theorem two_left_one_right_zero_implies_wlem (A : Prop)
    (sup : Bool)
    (hsup : IsSupremum twoPoset (fun x : PLift A ⊕ PUnit ↦
      match x with
      | Sum.inl _ => true
      | Sum.inr _ => false) sup) :
    ¬ A ∨ ¬¬ A := by
  cases hsup_val : sup
  · left
    intro ha
    have h1 : twoPoset.Le true false := by
      have htmp := hsup.1 (Sum.inl (PLift.up ha))
      rw [hsup_val] at htmp
      exact htmp
    have heq : false = true := (twoPoset_le_iff true false).mp h1 rfl
    exact Bool.false_ne_true heq
  · right
    intro hna
    have hub : IsUpperBound twoPoset (fun x : PLift A ⊕ PUnit ↦
      match x with
      | Sum.inl _ => true
      | Sum.inr _ => false) false := by
      intro x
      rcases x with ⟨⟨ha⟩⟩ | _
      · exact False.elim (hna ha)
      · exact twoPoset.le_refl false
    have hle : twoPoset.Le true false := by
      have htmp := hsup.2 false hub
      rw [hsup_val] at htmp
      exact htmp
    have heq : false = true := (twoPoset_le_iff true false).mp hle rfl
    exact Bool.false_ne_true heq

/-- Note: the literal `left ↦ 0, right ↦ 1` map in `submission.tex` l. 836 always has supremum `1`
constructively (`true`). -/
theorem two_left_zero_right_one_has_sup_one (A : Prop) :
    IsSupremum twoPoset (fun x : PLift A ⊕ PUnit ↦
      match x with
      | Sum.inl _ => false
      | Sum.inr _ => true) true := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases x with ⟨_⟩ | _
    · exact (twoPoset_le_iff false true).mpr (fun h ↦ False.elim (Bool.false_ne_true h))
    · exact twoPoset.le_refl true
  · intro y hy
    exact hy (Sum.inr PUnit.unit)

/-- Counterexample to the literal `left ↦ 0, right ↦ 1` branch assignment in `submission.tex`
(Sec. 3.1, ll. 836–838): at `A = False`, the family has supremum `true` (`1`) even though `¬¬ A`
fails. -/
theorem two_left_zero_right_one_sup_one_not_implies_not_not :
    ¬ (∀ A : Prop,
      IsSupremum twoPoset (fun x : PLift A ⊕ PUnit ↦
        match x with
        | Sum.inl _ => false
        | Sum.inr _ => true) true → ¬¬ A) := by
  intro h
  exact h False (two_left_zero_right_one_has_sup_one False) not_false

/-- The repaired family `left ↦ 1, right ↦ 0` on `PLift A ⊕ PUnit` is directed in `twoPoset` for
every proposition `A : Prop`. -/
theorem two_left_one_right_zero_isDirected (A : Prop) :
    IsDirected twoPoset (fun x : PLift A ⊕ PUnit ↦
      match x with
      | Sum.inl _ => true
      | Sum.inr _ => false) := by
  refine (isDirected_iff twoPoset).mpr ⟨⟨Sum.inr PUnit.unit⟩, ?_⟩
  rintro (a₁ | _) (a₂ | _)
  · exact ⟨Sum.inl a₁, twoPoset.le_refl true, twoPoset.le_refl true⟩
  · exact ⟨Sum.inl a₁, twoPoset.le_refl true,
      (twoPoset_le_iff false true).mpr fun h ↦ False.elim (Bool.false_ne_true h)⟩
  · exact ⟨Sum.inl a₂,
      (twoPoset_le_iff false true).mpr fun h ↦ False.elim (Bool.false_ne_true h),
      twoPoset.le_refl true⟩
  · exact ⟨Sum.inr PUnit.unit, twoPoset.le_refl false, twoPoset.le_refl false⟩

/-- Example 3.11 (Sec. 3.2, line 1024): `Omega.{v}` ordered by
implication is a locally small pointed `v`-dcpo (`DCPO.{v, v + 1, v}`) admitting arbitrary
`Type v`-indexed suprema. -/
@[expose]
noncomputable def omegaDCPO : PointedDCPO.{v, v + 1, v} where
  toDCPO :=
    { toPoset :=
        { toPreorder :=
            { carrier := Omega.{v}
              le := fun p q ↦ Omega.ofProp (p.Holds → q.Holds)
              leRefl := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr id)
              leTrans := fun _ _ _ hpq hqr ↦
                Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun hp ↦
                  ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hqr))
                    (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hpq)) hp)) }
          leAntisymm := fun _ _ hpq hqp ↦ PLift.up (Omega.ext
            ⟨(Omega.holds_ofProp _).mp (Omega.holdsOfWitness hpq),
             (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hqp)⟩) }
      dirSup := fun _ α _ ↦ Omega.exists α
      isSupDirSup := fun I α _ ↦ PLift.up (by
        refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
        · change (Omega.ofProp ((α i).Holds → (Omega.exists α).Holds)).Holds
          rw [Omega.holds_ofProp, Omega.holds_exists]
          exact fun h ↦ ⟨i, h⟩
        · change (Omega.ofProp ((Omega.exists α).Holds → y.Holds)).Holds
          rw [Omega.holds_ofProp, Omega.holds_exists]
          rintro ⟨i, hi⟩
          have hyi := hy i
          change (Omega.ofProp ((α i).Holds → y.Holds)).Holds at hyi
          rw [Omega.holds_ofProp] at hyi
          exact hyi hi) }
  bot := Omega.zero.{v}
  botLe := fun _ ↦
    Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun h ↦ False.elim (Omega.holds_zero h))

@[simp] theorem omegaDCPO_le_iff (p q : Omega.{v}) :
    omegaDCPO.{v}.toDCPO.Le p q ↔ (p.Holds → q.Holds) :=
  Omega.holds_ofProp (p.Holds → q.Holds)

/-- Local smallness witness for `omegaDCPO`. -/
@[expose]
def omegaDCPOLocallySmall : LocalSmall.{v, v + 1, v} omegaDCPO.{v}.toDCPO :=
  fun _ _ ↦ IsSmall.self _

theorem omegaDCPO_hasAllSups {I : Type v} (α : I → Omega.{v}) :
    IsSupremum omegaDCPO.{v}.toDCPO.toPoset α (Omega.exists α) := by
  refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
  · exact (omegaDCPO_le_iff (α i) (Omega.exists α)).mpr fun h ↦ (Omega.holds_exists α).mpr ⟨i, h⟩
  · refine (omegaDCPO_le_iff (Omega.exists α) y).mpr ?_
    intro h
    rcases (Omega.holds_exists α).mp h with ⟨i, hi⟩
    exact (omegaDCPO_le_iff (α i) y).mp (hy i) hi

/-- Example 3.12 (Sec. 3.2, line 1039): `Powerset.{u, v} X`
ordered by subset inclusion is a pointed `v`-dcpo admitting arbitrary `Type v`-indexed unions. -/
@[expose]
noncomputable def powersetDCPO (X : Type u) : PointedDCPO.{v, max u (v + 1), max u v} where
  toDCPO :=
    { toPoset :=
        { toPreorder :=
            { carrier := Powerset.{u, v} X
              le := fun A B ↦ Omega.ofProp (∀ x : X, (A.eval x).Holds → (B.eval x).Holds)
              leRefl := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun _ h ↦ h)
              leTrans := fun _ _ _ hAB hBC ↦
                Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun x hx ↦
                  ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hBC)) x
                    (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hAB)) x hx)) }
          leAntisymm := fun _ _ hAB hBA ↦ PLift.up (Powerset.eq_iff.mpr fun x ↦
            ⟨(Omega.holds_ofProp _).mp (Omega.holdsOfWitness hAB) x,
             (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hBA) x⟩) }
      dirSup := fun _ α _ ↦ Powerset.iUnion α
      isSupDirSup := fun I α _ ↦ PLift.up (by
        refine ⟨fun i ↦ ?_, fun B hB ↦ ?_⟩
        · change (Omega.ofProp
            (∀ x, ((α i).eval x).Holds → ((Powerset.iUnion α).eval x).Holds)).Holds
          rw [Omega.holds_ofProp]
          intro x hx
          rw [Powerset.mem_iUnion]
          exact ⟨i, hx⟩
        · change (Omega.ofProp
            (∀ x, ((Powerset.iUnion α).eval x).Holds → (B.eval x).Holds)).Holds
          rw [Omega.holds_ofProp]
          intro x hx
          rw [Powerset.mem_iUnion] at hx
          rcases hx with ⟨i, hi⟩
          have hBi := hB i
          change (Omega.ofProp (∀ x, ((α i).eval x).Holds → (B.eval x).Holds)).Holds at hBi
          rw [Omega.holds_ofProp] at hBi
          exact hBi x hi) }
  bot := Powerset.empty.{u, v}
  botLe := fun _ ↦
    Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun _ h ↦ False.elim (Powerset.mem_empty _ h))

@[simp] theorem powersetDCPO_le_iff {X : Type u} (A B : Powerset.{u, v} X) :
    (powersetDCPO.{v, u} X).toDCPO.Le A B ↔ ∀ x : X, (A.eval x).Holds → (B.eval x).Holds :=
  Omega.holds_ofProp _

/-- Local smallness witness for `powersetDCPO.{v, v} X`. -/
@[expose]
def powersetDCPOLocallySmall (X : Type v) :
    LocalSmall.{v, v + 1, v} (powersetDCPO.{v, v} X).toDCPO :=
  fun _ _ ↦ IsSmall.self _

theorem powersetDCPO_hasAllSups {X : Type u} {I : Type v}
    (α : I → Powerset.{u, v} X) :
    IsSupremum (powersetDCPO.{v, u} X).toDCPO.toPoset α (Powerset.iUnion α) := by
  refine ⟨fun i ↦ ?_, fun B hB ↦ ?_⟩
  · refine (powersetDCPO_le_iff (α i) (Powerset.iUnion α)).mpr ?_
    intro x hx
    exact (Powerset.mem_iUnion α x).mpr ⟨i, hx⟩
  · refine (powersetDCPO_le_iff (Powerset.iUnion α) B).mpr ?_
    intro x hx
    rcases (Powerset.mem_iUnion α x).mp hx with ⟨i, hi⟩
    exact (powersetDCPO_le_iff (α i) B).mp (hB i) x hi

/-- Any set `X : Type u` is a `v`-dcpo when discretely ordered (`x ≤ y ↔ x = y`) (Sec. 3.4). -/
@[expose]
noncomputable def discreteDCPO (X : Type u) : DCPO.{v, u, u} where
  toPoset :=
    { toPreorder :=
        { carrier := X
          le := fun x y ↦ Omega.ofProp (x = y)
          leRefl := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr rfl)
          leTrans := fun _ _ _ hxy hyz ↦
            Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr
              (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hxy)).trans
                ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hyz)))) }
      leAntisymm := fun _ _ hxy _ ↦
        PLift.up ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hxy)) }
  dirSup := fun _ α h ↦ by
    classical
    exact α (Classical.choice (propTrunc_iff_nonempty.mp h.down.1))
  isSupDirSup := fun _ α h ↦ PLift.up (by
    classical
    let i₀ := Classical.choice (propTrunc_iff_nonempty.mp h.down.1)
    have hconst : ∀ i j, α i = α j := fun i j ↦ by
      rcases h.down.2 i j with ⟨k, hik, hjk⟩
      change (Omega.ofProp (α i = α k)).Holds at hik
      change (Omega.ofProp (α j = α k)).Holds at hjk
      rw [Omega.holds_ofProp] at hik hjk
      exact hik.trans hjk.symm
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · change (Omega.ofProp (α i = α i₀)).Holds
      rw [Omega.holds_ofProp]
      exact hconst i i₀
    · exact hy i₀)

/-! ### Scott continuous maps, strictness, and retracts (Sec. 3.3) -/

/-- A function `f : D → E` between `v`-dcpos is Scott continuous if it preserves directed suprema
(Sec. 3.3, l. 1074). -/
@[expose]
def ScottContinuous (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'})
    (f : D.carrier → E.carrier) : Prop :=
  ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected D.toPoset α),
    IsSupremum E.toPoset (f ∘ α) (f (D.sup α h))

/-- Monotonicity of any Scott continuous map (Sec. 3.3, l. 1088). -/
theorem ScottContinuous.monotone {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : ScottContinuous D E f) {x y : D.carrier}
    (hxy : D.Le x y) : E.Le (f x) (f y) := by
  let α : TwoU.{v} → D.carrier := fun b ↦
    match b with
    | (false, _) => x
    | (true, _) => y
  have hdir : IsDirected D.toPoset α := by
    rw [isDirected_iff]
    refine ⟨⟨TwoU.zero⟩, fun i j ↦ ⟨TwoU.one, ?_, ?_⟩⟩
    · rcases TwoU.eq_zero_or_one i with rfl | rfl
      · exact hxy
      · exact D.le_refl y
    · rcases TwoU.eq_zero_or_one j with rfl | rfl
      · exact hxy
      · exact D.le_refl y
  have hsupy : D.sup α hdir = y := by
    refine isSupremum_unique D.toPoset (D.isSup_sup α hdir) ⟨?_, ?_⟩
    · intro i
      rcases TwoU.eq_zero_or_one i with rfl | rfl
      · exact hxy
      · exact D.le_refl y
    · intro z hz; exact hz TwoU.one
  have hsc := hf α hdir
  rw [hsupy] at hsc
  exact hsc.1 TwoU.zero

theorem ScottContinuous.isDirected_image {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : ScottContinuous D E f)
    {I : Type*} {α : I → D.carrier} (h : IsDirected D.toPoset α) :
    IsDirected E.toPoset (f ∘ α) := by
  rw [isDirected_iff] at h ⊢
  refine ⟨h.1, fun i j ↦ ?_⟩
  rcases h.2 i j with ⟨k, hik, hjk⟩
  exact ⟨k, hf.monotone hik, hf.monotone hjk⟩

theorem ScottContinuous.map_sup {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : ScottContinuous D E f)
    {I : Type v} (α : I → D.carrier) (h : IsDirected D.toPoset α) :
    f (D.sup α h) = E.sup (f ∘ α) (hf.isDirected_image h) :=
  isSupremum_unique E.toPoset (hf α h) (E.isSup_sup (f ∘ α) (hf.isDirected_image h))

/-- Negation `Omega.{v} → Omega.{v}` is not monotone, hence not Scott continuous (Sec. 3.3). -/
theorem not_monotone_omega_not :
    ¬ (∀ p q : Omega.{v},
      omegaDCPO.{v}.toDCPO.Le p q →
      omegaDCPO.{v}.toDCPO.Le (Omega.ofProp (¬ p.Holds)) (Omega.ofProp (¬ q.Holds))) := by
  intro hmono
  have hbot : omegaDCPO.{v}.toDCPO.Le Omega.zero Omega.one :=
    omegaDCPO.{v}.bot_le Omega.one
  have hle := hmono Omega.zero Omega.one hbot
  rw [omegaDCPO_le_iff, Omega.holds_ofProp, Omega.holds_ofProp] at hle
  exact hle Omega.holds_zero Omega.holds_one_intro

/-- Bundled Scott continuous homomorphism between two `v`-dcpos
(living in the predicative exponential universe `max (v + 1) u t u' t'`, Remark 3.27). -/
structure ScottContinuousHom (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- Underlying function between dcpo carriers. -/
  toFun : D.carrier → E.carrier
  /-- Proof that `toFun` preserves `Type v`-indexed directed suprema. -/
  continuous' : ULift.{max (v + 1) u t u' t'} (PLift (ScottContinuous D E toFun))

@[ext]
theorem ScottContinuousHom.ext {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f g : ScottContinuousHom D E} (h : ∀ x : D.carrier, f.toFun x = g.toFun x) :
    f = g := by
  rcases f with ⟨f₁, hf₁⟩
  rcases g with ⟨f₂, hf₂⟩
  dsimp at h
  obtain rfl : f₁ = f₂ := funext h
  have hpf : hf₁ = hf₂ := Subsingleton.elim _ _
  subst hpf
  rfl

theorem ScottContinuousHom.continuous {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f : ScottContinuousHom D E) : ScottContinuous D E f.toFun :=
  f.continuous'.down.down

theorem ScottContinuousHom.monotone {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f : ScottContinuousHom D E) {x y : D.carrier} (hxy : D.Le x y) :
    E.Le (f.toFun x) (f.toFun y) :=
  ScottContinuous.monotone f.continuous hxy

/-- Identity Scott continuous homomorphism. -/
@[expose]
def ScottContinuousHom.id (D : DCPO.{v, u, t}) : ScottContinuousHom D D where
  toFun := fun x ↦ x
  continuous' := ULift.up (PLift.up (fun α h ↦ D.isSup_sup α h))

/-- Composition of Scott continuous homomorphisms. -/
@[expose]
def ScottContinuousHom.comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (g : ScottContinuousHom E F) (f : ScottContinuousHom D E) :
    ScottContinuousHom D F where
  toFun := g.toFun ∘ f.toFun
  continuous' := ULift.up (PLift.up (fun α h ↦ by
    have hdir := ScottContinuous.isDirected_image f.continuous h
    have hg := g.continuous (f.toFun ∘ α) hdir
    change IsSupremum F.toPoset (g.toFun ∘ f.toFun ∘ α) (g.toFun (f.toFun (D.sup α h)))
    rw [ScottContinuous.map_sup f.continuous α h]
    exact hg))

/-- Constant Scott continuous homomorphism. -/
@[expose]
def ScottContinuousHom.const (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}} (e : E.carrier) :
    ScottContinuousHom D E where
  toFun := fun _ ↦ e
  continuous' := ULift.up (PLift.up (fun _ h ↦ by
    rcases (isDirected_iff D.toPoset).mp h with ⟨⟨i₀⟩, _⟩
    exact ⟨fun _ ↦ E.le_refl e, fun _ hy ↦ hy i₀⟩))

@[simp] theorem ScottContinuousHom.id_apply (D : DCPO.{v, u, t}) (x : D.carrier) :
    (ScottContinuousHom.id D).toFun x = x := rfl

@[simp] theorem ScottContinuousHom.comp_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} (g : ScottContinuousHom E F) (f : ScottContinuousHom D E)
    (x : D.carrier) :
    (g.comp f).toFun x = g.toFun (f.toFun x) := rfl

@[simp] theorem ScottContinuousHom.const_apply (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}}
    (e : E.carrier) (x : D.carrier) :
    (ScottContinuousHom.const D e).toFun x = e := rfl

/-- Strictness of a Scott continuous homomorphism between pointed dcpos (Sec. 3.3, l. 1111). -/
@[expose]
def IsStrict {D : PointedDCPO.{v, u, t}} {E : PointedDCPO.{v, u', t'}}
    (f : ScottContinuousHom D.toDCPO E.toDCPO) : Prop :=
  f.toFun D.bot = E.bot

/-- Completeness for all semidirected families indexed by `Type v`. -/
@[expose]
def SemidirectedComplete (P : Poset.{u, t}) : Prop :=
  ∀ {I : Type v} (α : I → P.carrier), IsSemidirected P α → ∃ x : P.carrier, IsSupremum P α x

/-- Lemma 3.17 (Sec. 3.3, line 1116), part 1: a poset admits suprema for
all semidirected `Type v`-families iff it extends to a pointed `v`-dcpo. -/
theorem semidirectedComplete_iff_nonempty_pointedDCPO (P : Poset.{u, t}) :
    SemidirectedComplete.{v, u, t} P ↔
      Nonempty { D : PointedDCPO.{v, u, t} // D.toDCPO.toPoset = P } := by
  constructor
  · intro h
    classical
    have hbot_ex := h (fun z : ZeroU.{v} ↦ PEmpty.elim z) (fun z _ ↦ PEmpty.elim z)
    let bot₀ := Classical.choose hbot_ex
    have hbot_spec : IsSupremum P (fun z : ZeroU.{v} ↦ PEmpty.elim z) bot₀ :=
      Classical.choose_spec hbot_ex
    exact ⟨⟨{ toDCPO :=
                { toPoset := P
                  dirSup := fun _ α hdir ↦ Classical.choose (h α hdir.down.2)
                  isSupDirSup := fun _ α hdir ↦
                    PLift.up (Classical.choose_spec (h α hdir.down.2)) }
              bot := bot₀
              botLe := fun x ↦ Omega.witnessOfHolds (hbot_spec.2 x (fun z ↦ PEmpty.elim z)) },
            rfl⟩⟩
  · rintro ⟨⟨D, rfl⟩⟩ I α hsemi
    let α' : I ⊕ OneU.{v} → D.toDCPO.carrier := fun s ↦
      match s with
      | Sum.inl i => α i
      | Sum.inr _ => D.bot
    have hdir : IsDirected D.toDCPO.toPoset α' := by
      rw [isDirected_iff]
      refine ⟨⟨Sum.inr OneU.star⟩, ?_⟩
      rintro (i₁ | _) (i₂ | _)
      · rcases hsemi i₁ i₂ with ⟨k, h1, h2⟩
        exact ⟨Sum.inl k, h1, h2⟩
      · exact ⟨Sum.inl i₁, D.toDCPO.le_refl _, D.bot_le _⟩
      · exact ⟨Sum.inl i₂, D.bot_le _, D.toDCPO.le_refl _⟩
      · exact ⟨Sum.inr OneU.star, D.toDCPO.le_refl _, D.toDCPO.le_refl _⟩
    refine ⟨D.toDCPO.sup α' hdir, fun i ↦ (D.toDCPO.isSup_sup α' hdir).1 (Sum.inl i), fun y hy ↦ ?_⟩
    refine (D.toDCPO.isSup_sup α' hdir).2 y ?_
    rintro (i | _)
    · exact hy i
    · exact D.bot_le y

/-- Lemma 3.17, part 2: construct the supremum of any semidirected family
in a pointed `v`-dcpo. -/
@[expose]
noncomputable def pointedDcpoSemidirectedSup (D : PointedDCPO.{v, u, t}) {I : Type v}
    (α : I → D.toDCPO.carrier) (hsemi : IsSemidirected D.toDCPO.toPoset α) :
    Σ x : D.toDCPO.carrier, PLift (IsSupremum D.toDCPO.toPoset α x) :=
  let α' : I ⊕ OneU.{v} → D.toDCPO.carrier := fun s ↦
    match s with
    | Sum.inl i => α i
    | Sum.inr _ => D.bot
  let hdir : IsDirected D.toDCPO.toPoset α' := by
    rw [isDirected_iff]
    refine ⟨⟨Sum.inr OneU.star⟩, ?_⟩
    rintro (i₁ | _) (i₂ | _)
    · rcases hsemi i₁ i₂ with ⟨k, h1, h2⟩
      exact ⟨Sum.inl k, h1, h2⟩
    · exact ⟨Sum.inl i₁, D.toDCPO.le_refl _, D.bot_le _⟩
    · exact ⟨Sum.inl i₂, D.bot_le _, D.toDCPO.le_refl _⟩
    · exact ⟨Sum.inr OneU.star, D.toDCPO.le_refl _, D.toDCPO.le_refl _⟩
  ⟨D.toDCPO.sup α' hdir,
   PLift.up ⟨fun i ↦ (D.toDCPO.isSup_sup α' hdir).1 (Sum.inl i),
     fun y hy ↦ (D.toDCPO.isSup_sup α' hdir).2 y (by
       rintro (i | _)
       · exact hy i
       · exact D.bot_le y)⟩⟩

/-- Every pointed `v`-dcpo admits suprema of all `Type v`-proposition-indexed families. -/
@[expose]
noncomputable def pointedDcpoPropSup (D : PointedDCPO.{v, u, t}) {P : Type v} (hP : IsProp P)
    (α : P → D.toDCPO.carrier) :
    Σ x : D.toDCPO.carrier, PLift (IsSupremum D.toDCPO.toPoset α x) :=
  pointedDcpoSemidirectedSup D α fun i j ↦
    ⟨i, hP i j ▸ D.toDCPO.le_refl _, hP i j ▸ D.toDCPO.le_refl _⟩

theorem pointed_dcpos_sups_strict {D : PointedDCPO.{v, u, t}} {E : PointedDCPO.{v, u', t'}}
    (f : ScottContinuousHom D.toDCPO E.toDCPO) (hf : IsStrict f)
    {I : Type v} (α : I → D.toDCPO.carrier) (hsemi : IsSemidirected D.toDCPO.toPoset α)
    {x : D.toDCPO.carrier} (hx : IsSupremum D.toDCPO.toPoset α x) :
    IsSupremum E.toDCPO.toPoset (f.toFun ∘ α) (f.toFun x) := by
  let α' : I ⊕ OneU.{v} → D.toDCPO.carrier := fun s ↦
    match s with
    | Sum.inl i => α i
    | Sum.inr _ => D.bot
  have hdir : IsDirected D.toDCPO.toPoset α' := by
    rw [isDirected_iff]
    refine ⟨⟨Sum.inr OneU.star⟩, ?_⟩
    rintro (i₁ | _) (i₂ | _)
    · rcases hsemi i₁ i₂ with ⟨k, h1, h2⟩
      exact ⟨Sum.inl k, h1, h2⟩
    · exact ⟨Sum.inl i₁, D.toDCPO.le_refl _, D.bot_le _⟩
    · exact ⟨Sum.inl i₂, D.bot_le _, D.toDCPO.le_refl _⟩
    · exact ⟨Sum.inr OneU.star, D.toDCPO.le_refl _, D.toDCPO.le_refl _⟩
  have hx' : IsSupremum D.toDCPO.toPoset α' x := by
    refine ⟨?_, fun y hy ↦ hx.2 y (fun i ↦ hy (Sum.inl i))⟩
    rintro (i | _)
    · exact hx.1 i
    · exact D.bot_le x
  have hxeq : x = D.toDCPO.sup α' hdir :=
    isSupremum_unique D.toDCPO.toPoset hx' (D.toDCPO.isSup_sup α' hdir)
  subst hxeq
  have hsc := f.continuous α' hdir
  refine ⟨fun i ↦ hsc.1 (Sum.inl i), fun y hy ↦ hsc.2 y ?_⟩
  rintro (i | _)
  · exact hy i
  · change E.toDCPO.Le (f.toFun D.bot) y
    rw [hf]
    exact E.bot_le y

/-- Isomorphism of `v`-dcpos (Sec. 3.3, l. 1163). -/
structure DCPOIso (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- Forward Scott continuous homomorphism `D → E`. -/
  toHom : ScottContinuousHom D E
  /-- Inverse Scott continuous homomorphism `E → D`. -/
  invHom : ScottContinuousHom E D
  /-- Left-inverse law `invHom (toHom x) = x`. -/
  leftInv : ∀ x : D.carrier, PLift (invHom.toFun (toHom.toFun x) = x)
  /-- Right-inverse law `toHom (invHom y) = y`. -/
  rightInv : ∀ y : E.carrier, PLift (toHom.toFun (invHom.toFun y) = y)

/-- Definition 3.19 (Sec. 3.3, line 1168): Scott continuous retract
`D ◁ E`. -/
structure ContinuousRetract (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- Section Scott continuous homomorphism `s : D → E`. -/
  sectionHom : ScottContinuousHom D E
  /-- Retraction Scott continuous homomorphism `r : E → D`. -/
  retractionHom : ScottContinuousHom E D
  /-- Retraction identity `r (s x) = x` for every `x : D`. -/
  retractSpec : ∀ x : D.carrier, PLift (retractionHom.toFun (sectionHom.toFun x) = x)

theorem ContinuousRetract.retract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (x : D.carrier) :
    R.retractionHom.toFun (R.sectionHom.toFun x) = x :=
  (R.retractSpec x).down

/-- Lemma 3.20 (Sec. 3.3, line 1174): a retract of a locally small dcpo
is locally small. -/
@[expose]
def locallySmallRetract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (hE : LocalSmall E) : LocalSmall D :=
  fun x y ↦
    let e : D.LeWitness x y ≃ E.LeWitness (R.sectionHom.toFun x) (R.sectionHom.toFun y) :=
      { toFun := fun w ↦ Omega.witnessOfHolds (R.sectionHom.monotone (Omega.holdsOfWitness w))
        invFun := fun w ↦ Omega.witnessOfHolds (by
          have h := R.retractionHom.monotone (Omega.holdsOfWitness w)
          rw [R.retract x, R.retract y] at h
          exact h)
        left_inv := fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _
        right_inv := fun _ ↦ E.toPoset.leWitness_isProp _ _ _ _ }
    IsSmall.ofEquiv e (hE _ _)

/-- Equivalence between `omegaDCPO.{v}` and `powersetDCPO.{v, v} OneU.{v}` (Sec. 3.2, l. 1067). -/
@[expose]
noncomputable def omegaDCPOIsoPowersetOne :
    DCPOIso omegaDCPO.{v}.toDCPO (powersetDCPO.{v, v} OneU.{v}).toDCPO where
  toHom :=
    { toFun := fun p _ ↦ p
      continuous' := ULift.up (PLift.up (fun {I} α h ↦ by
        have hsup := omegaDCPO.{v}.toDCPO.isSup_sup α h
        have heq : omegaDCPO.{v}.toDCPO.sup α h = Omega.exists α :=
          isSupremum_unique omegaDCPO.{v}.toDCPO.toPoset hsup (omegaDCPO_hasAllSups α)
        change IsSupremum (powersetDCPO.{v, v} OneU.{v}).toDCPO.toPoset
          (fun i _ ↦ α i) (fun _ ↦ omegaDCPO.{v}.toDCPO.sup α h)
        rw [heq]
        refine ⟨fun i ↦ ?_, fun B hB ↦ ?_⟩
        · refine (powersetDCPO_le_iff (X := OneU.{v}) (fun _ ↦ α i) (fun _ ↦ Omega.exists α)).mpr ?_
          intro _ hi
          exact (Omega.holds_exists α).mpr ⟨i, hi⟩
        · refine (powersetDCPO_le_iff (X := OneU.{v}) (fun _ ↦ Omega.exists α) B).mpr ?_
          intro x hx
          rcases (Omega.holds_exists α).mp hx with ⟨i, hi⟩
          exact (powersetDCPO_le_iff (X := OneU.{v}) (fun _ ↦ α i) B).mp (hB i) x hi)) }
  invHom :=
    { toFun := fun A ↦ A.eval OneU.star
      continuous' := ULift.up (PLift.up (fun {I} α h ↦ by
        have hsup := (powersetDCPO.{v, v} OneU.{v}).toDCPO.isSup_sup α h
        have heq : (powersetDCPO.{v, v} OneU.{v}).toDCPO.sup α h = Powerset.iUnion α :=
          isSupremum_unique _ hsup (powersetDCPO_hasAllSups α)
        change IsSupremum omegaDCPO.{v}.toDCPO.toPoset
          (fun i ↦ (α i).eval OneU.star)
          (((powersetDCPO.{v, v} OneU.{v}).toDCPO.sup α h).eval OneU.star)
        rw [heq]
        refine ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩
        · refine (omegaDCPO_le_iff ((α i).eval OneU.star)
            ((Powerset.iUnion α).eval OneU.star)).mpr ?_
          intro hi
          exact (Powerset.mem_iUnion α OneU.star).mpr ⟨i, hi⟩
        · refine (omegaDCPO_le_iff ((Powerset.iUnion α).eval OneU.star) q).mpr ?_
          intro hx
          rcases (Powerset.mem_iUnion α OneU.star).mp hx with ⟨i, hi⟩
          exact (omegaDCPO_le_iff ((α i).eval OneU.star) q).mp (hq i) hi)) }
  leftInv _ := PLift.up rfl
  rightInv A := PLift.up (by
    apply Powerset.eq_iff.mpr
    intro ⟨⟩
    exact Iff.rfl)

/-! ### Lifting (`Lifting`, Sec. 3.4, ll. 1218–1279) -/

section LiftingSection

universe lu lv

/-- Type of `v`-partial elements `ℒ_v(X) := Σ P : Ω_v, (P → X)` (Sec. 3.4, l. 1218). -/
structure Lifting (X : Type lu) : Type (max lu (lv + 1)) where
  /-- Definedness proposition `P : Omega.{lv}`. -/
  dom : Omega.{lv}
  /-- Partial value map `P.Witness → X`. -/
  val : dom.Witness → X

theorem Lifting.ext {X : Type lu} {a b : Lifting.{lu, lv} X}
    (hdom : a.dom.Holds ↔ b.dom.Holds)
    (hval : ∀ (wa : a.dom.Witness) (wb : b.dom.Witness), a.val wa = b.val wb) :
    a = b := by
  have hd : a.dom = b.dom := Omega.ext hdom
  rcases a with ⟨da, va⟩
  rcases b with ⟨db, vb⟩
  dsimp at hd hval
  subst hd
  congr 1
  funext w
  exact hval w w

/-- Canonical total-element embedding `η : X → Lifting.{u, v} X` (Sec. 3.4, l. 1231). -/
@[expose]
def Lifting.eta {X : Type lu} (x : X) : Lifting.{lu, lv} X where
  dom := Omega.one
  val _ := x

/-- Least element `⊥ : Lifting.{u, v} X` (Definition 3.23, l. 1243). -/
@[expose]
def Lifting.bot {X : Type lu} : Lifting.{lu, lv} X where
  dom := Omega.zero.{lv}
  val w := False.elim (Omega.holds_zero (Omega.holdsOfWitness w))

/-- Primary order relation on `Lifting.{u, v} X`: `a.dom.Holds → a = b` (Sec. 3.4, l. 1255). -/
@[expose]
def Lifting.leRel {X : Type lu} (a b : Lifting.{lu, lv} X) : Prop :=
  a.dom.Holds → a = b

/-- Small alternative order relation
`Σ f : a.dom.Witness → b.dom.Witness, ∀ u, a.val u = b.val (f u)`
living in `Type (max lu lv)` (Sec. 3.4, l. 1261; Proposition 3.24, l. 1264). -/
@[expose]
def Lifting.leAlt {X : Type lu} (a b : Lifting.{lu, lv} X) : Type (max lu lv) :=
  Σ (f : a.dom.Witness → b.dom.Witness),
    ∀ u : a.dom.Witness, ULift.{lu} (PLift (a.val u = b.val (f u)))

theorem Lifting.leAlt_isProp {X : Type lu} (a b : Lifting.{lu, lv} X) :
    IsProp (Lifting.leAlt.{lu, lv} a b) := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  have hf : f₁ = f₂ := funext fun w ↦ Omega.Witness.isProp _ (f₁ w) (f₂ w)
  subst hf
  have hfun : hf₁ = hf₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hfun
  rfl

/-- Equivalence `(PLift (a.dom.Holds → a = b)) ≃ Lifting.leAlt a b` (Proposition 3.24,
l. 1251). -/
@[expose]
noncomputable def liftingOrderEquiv {X : Type lu} (a b : Lifting.{lu, lv} X) :
    PLift (Lifting.leRel.{lu, lv} a b) ≃ Lifting.leAlt.{lu, lv} a b where
  toFun h :=
    ⟨fun w ↦ Omega.witnessOfHolds (by
       have heq : a = b := h.down (Omega.holdsOfWitness w)
       exact heq ▸ Omega.holdsOfWitness w),
     fun w ↦ ULift.up (PLift.up (by
       have heq : a = b := h.down (Omega.holdsOfWitness w)
       rcases a with ⟨da, va⟩
       rcases b with ⟨db, vb⟩
       dsimp only
       cases heq
       rfl))⟩
  invFun p := PLift.up (fun ha ↦ by
    refine Lifting.ext ?_ ?_
    · exact ⟨fun h ↦ Omega.holdsOfWitness (p.1 (Omega.witnessOfHolds h)), fun _ ↦ ha⟩
    · intro wa wb
      have hwb : p.1 wa = wb := Omega.Witness.isProp _ _ _
      rw [← hwb]
      exact (p.2 wa).down.down)
  left_inv _ := rfl
  right_inv _ := Lifting.leAlt_isProp _ _ _ _

/-- Proposition 3.24 (Sec. 3.4, l. 1251): `Lifting.{u, v} X` is a poset with
`(V^+ ⊔ U)`-valued order. -/
@[expose]
noncomputable def liftingPoset (X : Type lu) : Poset.{max lu (lv + 1), max lu (lv + 1)} where
  toPreorder :=
    { carrier := Lifting.{lu, lv} X
      le := fun a b ↦ Omega.mk (P := ULift.{max lu (lv + 1)} (Lifting.leAlt.{lu, lv} a b))
        (fun ⟨x⟩ ⟨y⟩ ↦ congrArg ULift.up (Lifting.leAlt_isProp.{lu, lv} a b x y))
      leRefl := fun _ ↦ Omega.witnessOfHolds
        ((Omega.holds_mk _).mpr ⟨ULift.up ⟨id, fun _ ↦ ULift.up (PLift.up rfl)⟩⟩)
      leTrans := fun a b c hab hbc ↦ Omega.witnessOfHolds ((Omega.holds_mk _).mpr (by
        have ha : Nonempty (ULift.{max lu (lv + 1)} (Lifting.leAlt a b)) :=
          (Omega.holds_mk _).mp (Omega.holdsOfWitness hab)
        have hb : Nonempty (ULift.{max lu (lv + 1)} (Lifting.leAlt b c)) :=
          (Omega.holds_mk _).mp (Omega.holdsOfWitness hbc)
        rcases ha with ⟨⟨⟨f, hf⟩⟩⟩
        rcases hb with ⟨⟨⟨g, hg⟩⟩⟩
        exact ⟨ULift.up ⟨g ∘ f, fun w ↦
          ULift.up (PLift.up ((hf w).down.down.trans (hg (f w)).down.down))⟩⟩)) }
  leAntisymm := fun a b hab hba ↦ PLift.up (by
    have ha : Nonempty (ULift.{max lu (lv + 1)} (Lifting.leAlt a b)) :=
      (Omega.holds_mk _).mp (Omega.holdsOfWitness hab)
    have hb : Nonempty (ULift.{max lu (lv + 1)} (Lifting.leAlt b a)) :=
      (Omega.holds_mk _).mp (Omega.holdsOfWitness hba)
    rcases ha with ⟨⟨⟨f, hf⟩⟩⟩
    rcases hb with ⟨⟨⟨g, _⟩⟩⟩
    refine Lifting.ext ?_ ?_
    · exact ⟨fun h ↦ Omega.holdsOfWitness (f (Omega.witnessOfHolds h)),
             fun h ↦ Omega.holdsOfWitness (g (Omega.witnessOfHolds h))⟩
    · intro wa wb
      have hwb : f wa = wb := Omega.Witness.isProp _ _ _
      rw [← hwb]
      exact (hf wa).down.down)

end LiftingSection

@[simp] theorem liftingPoset_le_iff {X : Type u} (a b : Lifting.{u, v} X) :
    (liftingPoset.{u, v} X).Le a b ↔ Nonempty (Lifting.leAlt.{u, v} a b) :=
  (Omega.holds_mk _).trans ⟨fun ⟨u⟩ ↦ ⟨u.down⟩, fun ⟨p⟩ ↦ ⟨ULift.up p⟩⟩

theorem liftingPoset_le_iff_eq {X : Type u} {a b : Lifting.{u, v} X} :
    (liftingPoset.{u, v} X).Le a b ↔ Lifting.leRel.{u, v} a b := by
  rw [liftingPoset_le_iff]
  exact ⟨fun ⟨p⟩ ↦ ((liftingOrderEquiv a b).symm p).down,
    fun h ↦ ⟨(liftingOrderEquiv a b) (PLift.up h)⟩⟩

theorem lifting_dirSup_aux {X : Type u} {I : Type v} (α : I → Lifting.{u, v} X)
    (hdir : IsDirected (liftingPoset.{u, v} X) α) :
    IsConstMap (fun (p : Σ i : I, (α i).dom.Witness) ↦ (α p.1).val p.2) := by
  rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩
  rcases hdir.2 i₁ i₂ with ⟨k, h1, h2⟩
  rw [liftingPoset_le_iff_eq] at h1 h2
  have heq1 : α i₁ = α k := h1 (Omega.holdsOfWitness w₁)
  have heq2 : α i₂ = α k := h2 (Omega.holdsOfWitness w₂)
  have hdom1 : (α i₁).dom = (α k).dom := congrArg Lifting.dom heq1
  have hdom2 : (α i₂).dom = (α k).dom := congrArg Lifting.dom heq2
  have hv1 : (α i₁).val w₁ = (α k).val (Omega.witnessOfHolds (heq1 ▸ Omega.holdsOfWitness w₁)) := by
    have hval1 : ∀ (a b : Lifting.{u, v} X) (heq : a = b) (wa : a.dom.Witness)
        (wb : b.dom.Witness), a.val wa = b.val wb := by
      rintro a b rfl wa wb
      congr 1
      exact Omega.Witness.isProp _ _ _
    exact hval1 _ _ heq1 _ _
  have hv2 : (α i₂).val w₂ = (α k).val (Omega.witnessOfHolds (heq2 ▸ Omega.holdsOfWitness w₂)) := by
    have hval2 : ∀ (a b : Lifting.{u, v} X) (heq : a = b) (wa : a.dom.Witness)
        (wb : b.dom.Witness), a.val wa = b.val wb := by
      rintro a b rfl wa wb
      congr 1
      exact Omega.Witness.isProp _ _ _
    exact hval2 _ _ heq2 _ _
  have hw : Omega.witnessOfHolds (heq1 ▸ Omega.holdsOfWitness w₁) =
      Omega.witnessOfHolds (heq2 ▸ Omega.holdsOfWitness w₂) := Omega.Witness.isProp _ _ _
  exact hv1.trans ((congrArg (α k).val hw).trans hv2.symm)

/-- Proposition 3.25 (Sec. 3.4, ll. 1271–1278): `Lifting.{u, v} X` is a
pointed `v`-dcpo in `PointedDCPO.{v, max u (v + 1), max u (v + 1)}`. -/
@[expose]
noncomputable def liftingDCPO (X : Type u) :
    PointedDCPO.{v, max u (v + 1), max u (v + 1)} where
  toDCPO :=
    { toPoset := liftingPoset.{u, v} X
      dirSup := fun I α hdir ↦
        let dom := Omega.exists (fun i ↦ (α i).dom)
        let f : PropTrunc (Σ i : I, (α i).dom.Witness) → X :=
          (constantMapToSetFactorsThroughTruncation
            (fun (p : Σ i : I, (α i).dom.Witness) ↦ (α p.1).val p.2)
            (lifting_dirSup_aux α hdir.down)).1
        { dom := dom
          val := fun w ↦ by
            have hex : ∃ i : I, ((α i).dom).Holds :=
              (Omega.holds_exists _).mp (Omega.holdsOfWitness w)
            have hne : Nonempty (PropTrunc (Σ i : I, (α i).dom.Witness)) :=
              let ⟨i, hi⟩ := hex; ⟨PropTrunc.mk ⟨i, Omega.witnessOfHolds hi⟩⟩
            exact f (Classical.choice hne) }
      isSupDirSup := fun I α hdir ↦ PLift.up (by
        let fn : (Σ i : I, (α i).dom.Witness) → X := fun p ↦ (α p.1).val p.2
        have hconst := lifting_dirSup_aux α hdir.down
        have hf_eq :=
          (constantMapToSetFactorsThroughTruncation fn hconst).2.1
        let supEl : Lifting.{u, v} X :=
          { dom := Omega.exists (fun i ↦ (α i).dom)
            val := fun w ↦ by
              have hex : ∃ i : I, ((α i).dom).Holds :=
                (Omega.holds_exists _).mp (Omega.holdsOfWitness w)
              have hne : Nonempty (PropTrunc (Σ i : I, (α i).dom.Witness)) :=
                let ⟨i, hi⟩ := hex; ⟨PropTrunc.mk ⟨i, Omega.witnessOfHolds hi⟩⟩
              exact (constantMapToSetFactorsThroughTruncation fn hconst).1
                (Classical.choice hne) }
        change IsSupremum (liftingPoset.{u, v} X) α supEl
        refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
        · refine (liftingPoset_le_iff (α i) supEl).mpr ?_
          refine ⟨⟨fun w ↦ Omega.witnessOfHolds ((Omega.holds_exists _).mpr
            ⟨i, Omega.holdsOfWitness w⟩),
            fun w ↦ ULift.up (PLift.up (by
              dsimp only [supEl]
              have hch : Classical.choice (α := PropTrunc (Σ i : I, (α i).dom.Witness))
                  (let ⟨j, hj⟩ := (Omega.holds_exists _).mp (Omega.holdsOfWitness
                    (Omega.witnessOfHolds ((Omega.holds_exists _).mpr
                      ⟨i, Omega.holdsOfWitness w⟩)))
                  ⟨PropTrunc.mk ⟨j, Omega.witnessOfHolds hj⟩⟩) =
                  PropTrunc.mk ⟨i, w⟩ := PropTrunc.isProp _ _ _
              exact ((congrArg _ hch).trans (hf_eq ⟨i, w⟩)).symm))⟩⟩
        · refine (liftingPoset_le_iff_eq (X := X) (a := supEl) (b := y)).mpr ?_
          intro hdom
          rcases (Omega.holds_exists _).mp hdom with ⟨i, hi⟩
          have heqy : α i = y := (liftingPoset_le_iff_eq.mp (hy i)) hi
          refine Lifting.ext ?_ ?_
          · refine ⟨fun _ ↦ heqy ▸ hi, fun _ ↦ (Omega.holds_exists _).mpr ⟨i, hi⟩⟩
          · intro wa wb
            dsimp only [supEl]
            have hch : Classical.choice (α := PropTrunc (Σ j : I, (α j).dom.Witness))
                (let ⟨j, hj⟩ := (Omega.holds_exists _).mp (Omega.holdsOfWitness wa)
                ⟨PropTrunc.mk ⟨j, Omega.witnessOfHolds hj⟩⟩) =
                PropTrunc.mk ⟨i, Omega.witnessOfHolds hi⟩ := PropTrunc.isProp _ _ _
            have hleft : (constantMapToSetFactorsThroughTruncation fn hconst).1
                (Classical.choice (α := PropTrunc (Σ j : I, (α j).dom.Witness))
                  (let ⟨j, hj⟩ := (Omega.holds_exists _).mp (Omega.holdsOfWitness wa)
                  ⟨PropTrunc.mk ⟨j, Omega.witnessOfHolds hj⟩⟩)) =
                (α i).val (Omega.witnessOfHolds hi) :=
              (congrArg _ hch).trans (hf_eq ⟨i, Omega.witnessOfHolds hi⟩)
            refine hleft.trans ?_
            cases heqy
            congr 1) }
  bot := Lifting.bot.{u, v}
  botLe := fun y ↦ Omega.witnessOfHolds ((Omega.holds_mk _).mpr ⟨ULift.up ⟨fun w ↦
    False.elim (Omega.holds_zero (Omega.holdsOfWitness w)),
    fun w ↦ False.elim (Omega.holds_zero (Omega.holdsOfWitness w))⟩⟩)

/-- Local smallness witness for `liftingDCPO.{v, v} X` when `X : Type v`
(Proposition 3.25, l. 1277: "if `X : V`, then `lifting_V(X)` is locally small"). -/
@[expose]
noncomputable def liftingDCPOLocallySmall (X : Type v) :
    LocalSmall.{v, v + 1, v + 1} (liftingDCPO.{v, v} X).toDCPO :=
  fun a b ↦
    ⟨Lifting.leAlt.{v, v} a b,
     { toFun := fun p ↦ Omega.witnessOfHolds ((liftingPoset_le_iff a b).mpr ⟨p⟩)
       invFun := fun w ↦
         liftingOrderEquiv a b (PLift.up (liftingPoset_le_iff_eq.mp (Omega.holdsOfWitness w)))
       left_inv := fun _ ↦ Lifting.leAlt_isProp _ _ _ _
       right_inv := fun _ ↦ (liftingDCPO.{v, v} X).toDCPO.toPoset.leWitness_isProp _ _ _ _ }⟩

@[simp] theorem liftingDCPO_bot_dom {X : Type u} :
    (liftingDCPO.{v, u} X).bot.dom = Omega.zero := rfl

@[simp] theorem liftingDCPO_eta_dom {X : Type u} (x : X) :
    (Lifting.eta.{u, v} x).dom = Omega.one := rfl

theorem liftingDCPO_isBot {X : Type u} (a : Lifting.{u, v} X) :
    (liftingDCPO.{v, u} X).toDCPO.Le Lifting.bot a :=
  (liftingDCPO.{v, u} X).bot_le a

/-- Isomorphism `Lifting.{v, v} OneU.{v} ≃ Omega.{v}` (used for Scott `D_0 ≃ Ω` in Sec. 9). -/
@[expose]
noncomputable def liftingOneIsoOmega :
    DCPOIso (liftingDCPO.{v, v} OneU.{v}).toDCPO omegaDCPO.{v}.toDCPO where
  toHom :=
    { toFun := fun a ↦ a.dom
      continuous' := ULift.up (PLift.up (fun α _ ↦ by
        refine ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩
        · refine (omegaDCPO_le_iff ((α i).dom) _).mpr ?_
          intro hi
          exact (Omega.holds_exists _).mpr ⟨i, hi⟩
        · refine (omegaDCPO_le_iff _ q).mpr ?_
          intro hdom
          rcases (Omega.holds_exists _).mp hdom with ⟨i, hi⟩
          exact (omegaDCPO_le_iff ((α i).dom) q).mp (hq i) hi)) }
  invHom :=
    { toFun := fun p ↦ ⟨p, fun _ ↦ OneU.star⟩
      continuous' := ULift.up (PLift.up (fun α _ ↦ by
        refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
        · refine (liftingPoset_le_iff (⟨α i, fun _ ↦ OneU.star⟩ : Lifting.{v, v} OneU.{v}) _).mpr ?_
          refine ⟨⟨fun w ↦ Omega.witnessOfHolds ((Omega.holds_exists _).mpr
            ⟨i, Omega.holdsOfWitness w⟩),
            fun _ ↦ ULift.up (PLift.up rfl)⟩⟩
        · refine (liftingPoset_le_iff _ y).mpr ?_
          refine ⟨⟨fun w ↦ Omega.witnessOfHolds (by
            rcases (Omega.holds_exists _).mp (Omega.holdsOfWitness w) with ⟨i, hi⟩
            rcases (liftingPoset_le_iff _ y).mp (hy i) with ⟨⟨f, _⟩⟩
            exact Omega.holdsOfWitness (f (Omega.witnessOfHolds hi))),
            fun _ ↦ ULift.up (PLift.up (OneU.eq_star _).symm)⟩⟩)) }
  leftInv a := PLift.up (Lifting.ext Iff.rfl (fun _ _ ↦ (OneU.eq_star _).symm))
  rightInv _ := PLift.up rfl

/-! ### Products and exponentials of dcpos (Sec. 3.5, ll. 1281–1372) -/

/-- Cartesian product `D × E` of two `v`-dcpos ordered pointwise (Sec. 3.5, l. 1346). -/
@[expose]
def dcpoProd (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    DCPO.{v, max u u', max t t'} where
  toPoset :=
    { toPreorder :=
        { carrier := D.carrier × E.carrier
          le := fun p q ↦ Omega.ofProp (D.Le p.1 q.1 ∧ E.Le p.2 q.2)
          leRefl := fun p ↦
            Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr ⟨D.le_refl p.1, E.le_refl p.2⟩)
          leTrans := fun _ _ _ hpq hqr ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr (by
            have h1 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hpq)
            have h2 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hqr)
            exact ⟨D.le_trans h1.1 h2.1, E.le_trans h1.2 h2.2⟩)) }
      leAntisymm := fun _ _ hpq hqp ↦ PLift.up (by
        have h1 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hpq)
        have h2 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hqp)
        ext
        · exact D.le_antisymm h1.1 h2.1
        · exact E.le_antisymm h1.2 h2.2) }
  dirSup := fun _ α hdir ↦
    have hd1 : IsDirected D.toPoset (fun i ↦ (α i).1) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir.down |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir.down |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((Omega.holds_ofProp _).mp hik).1, ((Omega.holds_ofProp _).mp hjk).1⟩
    have hd2 : IsDirected E.toPoset (fun i ↦ (α i).2) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir.down |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir.down |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((Omega.holds_ofProp _).mp hik).2, ((Omega.holds_ofProp _).mp hjk).2⟩
    (D.sup (fun i ↦ (α i).1) hd1, E.sup (fun i ↦ (α i).2) hd2)
  isSupDirSup := fun _ α hdir ↦ PLift.up (by
    have hd1 : IsDirected D.toPoset (fun i ↦ (α i).1) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir.down |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir.down |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((Omega.holds_ofProp _).mp hik).1, ((Omega.holds_ofProp _).mp hjk).1⟩
    have hd2 : IsDirected E.toPoset (fun i ↦ (α i).2) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir.down |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir.down |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((Omega.holds_ofProp _).mp hik).2, ((Omega.holds_ofProp _).mp hjk).2⟩
    refine ⟨fun i ↦ (Omega.holds_ofProp _).mpr ⟨D.le_sup _ hd1 i, E.le_sup _ hd2 i⟩, fun y hy ↦ ?_⟩
    exact (Omega.holds_ofProp _).mpr
      ⟨D.sup_le hd1 (fun i ↦ ((Omega.holds_ofProp _).mp (hy i)).1),
       E.sup_le hd2 (fun i ↦ ((Omega.holds_ofProp _).mp (hy i)).2)⟩)

@[simp] theorem dcpoProd_le_iff {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (p q : D.carrier × E.carrier) :
    (dcpoProd D E).Le p q ↔ D.Le p.1 q.1 ∧ E.Le p.2 q.2 :=
  Omega.holds_ofProp _

/-- Exponential dcpo `E^D` of Scott continuous homomorphisms ordered pointwise
(Section 3.5, ll. 1286–1344; Remark 3.27, ll. 1311–1320). -/
@[expose]
def dcpoExp (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    DCPO.{v, max (v + 1) u t u' t', max u t'} where
  toPoset :=
    { toPreorder :=
        { carrier := ScottContinuousHom D E
          le := fun f g ↦ Omega.ofProp (∀ x : D.carrier, E.Le (f.toFun x) (g.toFun x))
          leRefl := fun f ↦
            Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun x ↦ E.le_refl (f.toFun x))
          leTrans := fun _ _ _ hfg hgh ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun x ↦
            E.le_trans (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hfg)) x)
              (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hgh)) x)) }
      leAntisymm := fun _ _ hfg hgf ↦ PLift.up (by
        have h1 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hfg)
        have h2 := (Omega.holds_ofProp _).mp (Omega.holdsOfWitness hgf)
        exact ScottContinuousHom.ext fun x ↦ E.le_antisymm (h1 x) (h2 x)) }
  dirSup := fun _ α hdir ↦
    have hpt : ∀ x : D.carrier, IsDirected E.toPoset (fun i ↦ (α i).toFun x) := fun x ↦ by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir.down |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir.down |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((Omega.holds_ofProp _).mp hik) x, ((Omega.holds_ofProp _).mp hjk) x⟩
    let supFn : D.carrier → E.carrier := fun x ↦ E.sup (fun i ↦ (α i).toFun x) (hpt x)
    { toFun := supFn
      continuous' := ULift.up (PLift.up (fun {J} β hβ ↦ by
        refine ⟨fun j ↦ E.sup_le (hpt _) fun i ↦ ?_, fun y hy ↦ E.sup_le (hpt _) fun i ↦ ?_⟩
        · exact E.le_trans ((α i).monotone (D.le_sup β hβ j))
            (E.le_sup (fun k ↦ (α k).toFun _) (hpt _) i)
        · have hsc := (α i).continuous β hβ
          refine hsc.2 y fun j ↦
            E.le_trans (E.le_sup (fun k ↦ (α k).toFun (β j)) (hpt (β j)) i) (hy j))) }
  isSupDirSup := fun _ α hdir ↦ PLift.up (by
    refine ⟨fun i ↦ (Omega.holds_ofProp _).mpr fun x ↦ ?_,
      fun g hg ↦ (Omega.holds_ofProp _).mpr fun x ↦ ?_⟩
    · exact E.le_sup (fun k ↦ (α k).toFun x) _ i
    · exact E.sup_le _ fun i ↦ ((Omega.holds_ofProp _).mp (hg i)) x)

@[simp] theorem dcpoExp_le_iff {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f g : ScottContinuousHom D E) :
    (dcpoExp D E).Le f g ↔ ∀ x : D.carrier, E.Le (f.toFun x) (g.toFun x) :=
  Omega.holds_ofProp _

/-- Pointed exponential `E^D` when `E` is pointed (Sec. 3.5, l. 1294). -/
@[expose]
def pointedDcpoExp (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'}) :
    PointedDCPO.{v, max (v + 1) u t u' t', max u t'} where
  toDCPO := dcpoExp D E.toDCPO
  bot := ScottContinuousHom.const D E.bot
  botLe := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun _ ↦ E.bot_le _)

/-- Universal property of exponentials (Proposition 3.28, l. 1355):
evaluation `ev : E^D × D → E` is Scott continuous and every Scott continuous `f : D' × D → E`
factors uniquely through a Scott continuous `curry f : D' → E^D`. -/
@[expose]
def dcpoEval (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    ScottContinuousHom (dcpoProd (dcpoExp D E) D) E where
  toFun p := p.1.toFun p.2
  continuous' := ULift.up (PLift.up (fun {I} α hdir ↦ by
    have hd1 : IsDirected (dcpoExp D E).toPoset (fun i ↦ (α i).1) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((dcpoProd_le_iff (α i) (α k)).mp hik).1, ((dcpoProd_le_iff (α j) (α k)).mp hjk).1⟩
    have hd2 : IsDirected D.toPoset (fun i ↦ (α i).2) := by
      rw [isDirected_iff]
      refine ⟨(isDirected_iff _).mp hdir |>.1, fun i j ↦ ?_⟩
      rcases (isDirected_iff _).mp hdir |>.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, ((dcpoProd_le_iff (α i) (α k)).mp hik).2, ((dcpoProd_le_iff (α j) (α k)).mp hjk).2⟩
    have hsupProd : (dcpoProd (dcpoExp D E) D).sup α hdir =
        ((dcpoExp D E).sup (fun i ↦ (α i).1) hd1, D.sup (fun i ↦ (α i).2) hd2) := rfl
    rw [hsupProd]
    dsimp only
    let fsup := (dcpoExp D E).sup (fun i ↦ (α i).1) hd1
    let xsup := D.sup (fun i ↦ (α i).2) hd2
    have hsc_f : IsSupremum E.toPoset (fun j ↦ fsup.toFun (α j).2) (fsup.toFun xsup) :=
      fsup.continuous (fun j ↦ (α j).2) hd2
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · have hi1 : (dcpoExp D E).Le (α i).1 fsup := (dcpoExp D E).le_sup _ hd1 i
      have hi2 : D.Le (α i).2 xsup := (D.le_sup _ hd2 i)
      exact E.le_trans ((dcpoExp_le_iff _ _).mp hi1 (α i).2) (fsup.monotone hi2)
    · refine hsc_f.2 y fun j ↦ ?_
      have hsc_ev : ∀ i : I, E.Le ((α i).1.toFun (α j).2) y := fun i ↦ by
        rcases (isDirected_iff _).mp hdir |>.2 i j with ⟨k, hik, hjk⟩
        have h1 := (dcpoProd_le_iff (α i) (α k)).mp hik
        have h2 := (dcpoProd_le_iff (α j) (α k)).mp hjk
        exact E.le_trans (E.le_trans ((dcpoExp_le_iff _ _).mp h1.1 (α j).2)
          ((α k).1.monotone h2.2)) (hy k)
      change E.Le (fsup.toFun (α j).2) y
      exact E.sup_le _ hsc_ev))

theorem exponential_universal_property {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {D' : DCPO.{v, u'', t''}} (f : ScottContinuousHom (dcpoProd D' D) E) :
    ∃! g : ScottContinuousHom D' (dcpoExp D E),
      ∀ (x : D'.carrier) (y : D.carrier),
        (dcpoEval D E).toFun (g.toFun x, y) = f.toFun (x, y) := by
  let slice : D'.carrier → ScottContinuousHom D E := fun x ↦
    { toFun := fun y ↦ f.toFun (x, y)
      continuous' := ULift.up (PLift.up (fun {I} β hβ ↦ by
        let α : I → (dcpoProd D' D).carrier := fun i ↦ (x, β i)
        have hdir : IsDirected (dcpoProd D' D).toPoset α := by
          rw [isDirected_iff]
          refine ⟨(isDirected_iff _).mp hβ |>.1, fun i j ↦ ?_⟩
          rcases (isDirected_iff _).mp hβ |>.2 i j with ⟨k, hik, hjk⟩
          exact ⟨k, (dcpoProd_le_iff _ _).mpr ⟨D'.le_refl x, hik⟩,
            (dcpoProd_le_iff _ _).mpr ⟨D'.le_refl x, hjk⟩⟩
        have hsup_eq : (dcpoProd D' D).sup α hdir = (x, D.sup β hβ) := by
          refine isSupremum_unique (dcpoProd D' D).toPoset
            ((dcpoProd D' D).isSup_sup α hdir) ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩
          · exact (dcpoProd_le_iff _ _).mpr ⟨D'.le_refl x, D.le_sup β hβ i⟩
          · refine (dcpoProd_le_iff (x, D.sup β hβ) z).mpr ?_
            rcases (isDirected_iff _).mp hβ |>.1 with ⟨i₀⟩
            exact ⟨((dcpoProd_le_iff _ _).mp (hz i₀)).1,
              D.sup_le hβ (fun i ↦ ((dcpoProd_le_iff _ _).mp (hz i)).2)⟩
        have hsc := f.continuous α hdir
        rw [hsup_eq] at hsc
        exact hsc)) }
  let g : ScottContinuousHom D' (dcpoExp D E) :=
    { toFun := slice
      continuous' := ULift.up (PLift.up (fun {I} α hα ↦ by
        refine ⟨fun i ↦ (dcpoExp_le_iff _ _).mpr fun y ↦ ?_,
          fun h hh ↦ (dcpoExp_le_iff _ _).mpr fun y ↦ ?_⟩
        · exact f.monotone ((dcpoProd_le_iff _ _).mpr ⟨D'.le_sup α hα i, D.le_refl y⟩)
        · let γ : I → (dcpoProd D' D).carrier := fun i ↦ (α i, y)
          have hdir : IsDirected (dcpoProd D' D).toPoset γ := by
            rw [isDirected_iff]
            refine ⟨(isDirected_iff _).mp hα |>.1, fun i j ↦ ?_⟩
            rcases (isDirected_iff _).mp hα |>.2 i j with ⟨k, hik, hjk⟩
            exact ⟨k, (dcpoProd_le_iff _ _).mpr ⟨hik, D.le_refl y⟩,
              (dcpoProd_le_iff _ _).mpr ⟨hjk, D.le_refl y⟩⟩
          have hsup_eq : (dcpoProd D' D).sup γ hdir = (D'.sup α hα, y) := by
            refine isSupremum_unique (dcpoProd D' D).toPoset
              ((dcpoProd D' D).isSup_sup γ hdir) ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩
            · exact (dcpoProd_le_iff _ _).mpr ⟨D'.le_sup α hα i, D.le_refl y⟩
            · refine (dcpoProd_le_iff (D'.sup α hα, y) z).mpr ?_
              rcases (isDirected_iff _).mp hα |>.1 with ⟨i₀⟩
              exact ⟨D'.sup_le hα (fun i ↦ ((dcpoProd_le_iff _ _).mp (hz i)).1),
                ((dcpoProd_le_iff _ _).mp (hz i₀)).2⟩
          have hsc := f.continuous γ hdir
          rw [hsup_eq] at hsc
          exact hsc.2 (h.toFun y) (fun i ↦ (dcpoExp_le_iff _ _).mp (hh i) y))) }
  refine ⟨g, fun _ _ ↦ rfl, fun g' hg' ↦ ?_⟩
  exact ScottContinuousHom.ext fun x ↦ ScottContinuousHom.ext fun y ↦ hg' x y

end
end Papers.arxiv_2407_06956
