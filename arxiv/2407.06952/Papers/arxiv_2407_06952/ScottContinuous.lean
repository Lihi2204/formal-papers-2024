module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06952.Dcpo

/-!
# Scott Continuous Maps, Strictness, Isomorphisms, and Retracts

Formalizes Section 4 (`sec:Scott-continuous-maps`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.IsScottContinuous`, `Papers.arxiv_2407_06952.DCPOHom`:
  Scott continuous functions between $\mathcal{V}$-dcpos, extensionality (`DCPOHom.ext`), and
  proof irrelevance (`isProp_isScottContinuous`).
- `Papers.arxiv_2407_06952.IsScottContinuous.monotone`,
  `Papers.arxiv_2407_06952.IsDirected.image`,
  `Papers.arxiv_2407_06952.isScottContinuous_iff_le_sup`: monotonicity of Scott continuous maps,
  preservation of directedness, and the continuity criterion.
- `Papers.arxiv_2407_06952.IsStrict`,
  `Papers.arxiv_2407_06952.pointedDCPOWitnessEquivSemidirectedComplete`,
  `Papers.arxiv_2407_06952.PointedDCPO.semidirectedSup`,
  `Papers.arxiv_2407_06952.PointedDCPO.propSup`,
  `Papers.arxiv_2407_06952.IsStrict.preserves_semidirectedSup`: strict maps, semidirected and
  propositional suprema in pointed dcpos, and preservation by strict continuous maps.
- `Papers.arxiv_2407_06952.DCPOHom.id`, `Papers.arxiv_2407_06952.DCPOHom.const`,
  `Papers.arxiv_2407_06952.DCPOHom.comp`: closure of Scott continuity and strictness under
  identities, constants, and composition.
- `Papers.arxiv_2407_06952.DCPOIso`, `Papers.arxiv_2407_06952.DCPOIso.isStrict`,
  `Papers.arxiv_2407_06952.ContinuousRetract`,
  `Papers.arxiv_2407_06952.ContinuousRetract.isLocallySmall`: dcpo isomorphisms (which are
  automatically strict) and Scott continuous retracts (which preserve local smallness).

## Source correspondence

- `part-1.tex`, Section 4:
  - Definition 4.1: `IsScottContinuous`, `DCPOHom`
  - Lemma 4.3: `isProp_isScottContinuous`, `DCPOHom.ext`
  - Lemma 4.4: `IsScottContinuous.monotone`
  - Lemma 4.5: `IsDirected.image`
  - Lemma 4.6: `isScottContinuous_iff_le_sup`
  - Definition 4.8: `IsStrict`
  - Lemma 4.9: `pointedDCPOWitnessEquivSemidirectedComplete`,
    `PointedDCPO.semidirectedSup`, `PointedDCPO.propSup`, `IsStrict.preserves_semidirectedSup`
  - Proposition 4.10: `DCPOHom.id`, `DCPOHom.const`,
    `DCPOHom.comp`, `isStrict_id`, `isStrict_comp`
  - Definition 4.11: `DCPOIso`
  - Lemma 4.12: `DCPOIso.isStrict`
  - Definition 4.13: `ContinuousRetract`
  - Lemma 4.14: `ContinuousRetract.isLocallySmall`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe v u₁ u₂ u₃ t₁ t₂ t₃

/-! ### Scott Continuity -/

/-- A function `f : D → E` between `v`-dcpos is Scott continuous if it preserves suprema of all
`Type v`-indexed directed families. -/
def IsScottContinuous (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) (f : D → E) : Prop :=
  ∀ ⦃I : Type v⦄ (α : I → D) (h : IsDirected α), IsSupremum (f ∘ α) (f (D.sup α h))

/-- Being Scott continuous is a proposition. -/
theorem isProp_isScottContinuous (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) (f : D → E) :
    IsProp (IsScottContinuous D E f) :=
  fun _ _ ↦ rfl

/-- Bundled Scott continuous map between two `v`-dcpos. -/
structure DCPOHom (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) : Type (max u₁ u₂) where
  /-- The underlying function of a Scott continuous map. -/
  toFun : D → E
  /-- Proof that `toFun` preserves directed suprema. -/
  continuous : IsScottContinuous D E toFun

instance {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} :
    CoeFun (DCPOHom D E) (fun _ ↦ D → E) :=
  ⟨DCPOHom.toFun⟩

/-- Two Scott continuous maps are equal if and only if they are equal pointwise. -/
@[ext]
theorem DCPOHom.ext {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} {f g : DCPOHom D E}
    (h : ∀ x : D, f x = g x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

/-- Every Scott continuous function is monotone. -/
theorem IsScottContinuous.monotone {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} {f : D → E}
    (hf : IsScottContinuous D E f) : Monotone f := by
  intro x y hxy
  let α : ULift.{v} Bool → D := fun b ↦ if b.down then y else x
  have hdir : IsDirected α := by
    refine ⟨⟨⟨false⟩⟩, fun a b ↦ ⟨⟨true⟩, ?_, ?_⟩⟩
    · cases a with
      | up b₁ => cases b₁ <;> simp [α, hxy]
    · cases b with
      | up b₂ => cases b₂ <;> simp [α, hxy]
  have hsup : IsSupremum α y := by
    refine ⟨fun a ↦ ?_, fun z hz ↦ ?_⟩
    · cases a with
      | up b => cases b <;> simp [α, hxy]
    · exact hz ⟨true⟩
  have hsup_eq : D.sup α hdir = y := D.sup_eq_of_isSupremum α hdir hsup
  have hfsup := hf α hdir
  rw [hsup_eq] at hfsup
  exact hfsup.1 ⟨false⟩

/-- Monotonicity of a bundled `DCPOHom`. -/
theorem DCPOHom.monotone {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : DCPOHom D E) :
    Monotone f :=
  f.continuous.monotone

/-- The image of a directed family under a monotone map is directed. -/
theorem IsDirected.image {I : Type v} {P : Type u₁} {Q : Type u₂} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : Monotone f) {α : I → P} (hα : IsDirected α) :
    IsDirected (f ∘ α) := by
  refine ⟨hα.1, fun i j ↦ ?_⟩
  rcases hα.2 i j with ⟨k, hik, hjk⟩
  exact ⟨k, hf hik, hf hjk⟩

/-- Continuity criterion: a monotone map `f : D → E` is Scott continuous if and only if
`f (D.sup α h) ≤ E.sup (f ∘ α) (h.image hf)` for every directed family `α`. -/
theorem isScottContinuous_iff_le_sup {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {f : D → E} (hf : Monotone f) :
    IsScottContinuous D E f ↔
      ∀ ⦃I : Type v⦄ (α : I → D) (h : IsDirected α),
        f (D.sup α h) ≤ E.sup (f ∘ α) (h.image hf) := by
  constructor
  · intro hcont I α h
    exact (hcont α h).2 (E.sup (f ∘ α) (h.image hf)) (E.le_sup (f ∘ α) (h.image hf))
  · intro hle I α h
    refine ⟨fun i ↦ hf (D.le_sup α h i), fun y hy ↦ le_trans (hle α h) ?_⟩
    exact E.sup_le (f ∘ α) (h.image hf) y hy

/-- Equation `f (D.sup α h) = E.sup (f ∘ α) (h.image hf.monotone)` for a Scott continuous map. -/
theorem IsScottContinuous.map_sup {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {f : D → E} (hf : IsScottContinuous D E f) {I : Type v} (α : I → D) (h : IsDirected α) :
    f (D.sup α h) = E.sup (f ∘ α) (h.image hf.monotone) :=
  (E.sup_eq_of_isSupremum (f ∘ α) (h.image hf.monotone) (hf α h)).symm

/-- Equation `f (D.sup α h)` for a bundled `DCPOHom`. -/
@[simp, grind =]
theorem DCPOHom.map_sup {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : DCPOHom D E)
    {I : Type v} (α : I → D) (h : IsDirected α) :
    f (D.sup α h) = E.sup (f ∘ α) (h.image f.monotone) :=
  f.continuous.map_sup α h

/-- A Scott continuous map preserves $\omega$-chain suprema. -/
theorem DCPOHom.map_chainSup {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : DCPOHom D E)
    (x : ℕ → D) (hx : IsChain x) :
    f (D.chainSup x hx) = E.chainSup (f ∘ x) (fun n ↦ f.monotone (hx n)) :=
  f.map_sup (fun n : ULift.{v} ℕ ↦ x n.down) hx.directed

/-! ### Strictness and Semidirected Suprema -/

/-- A map between pointed dcpos is strict if it preserves the least element. -/
def IsStrict {D : PointedDCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}} (f : D → E) : Prop :=
  f D.bot = E.bot

/-- Type of witnesses that a poset `P` has suprema of all `Type v`-indexed semidirected
families. -/
def SemidirectedCompleteWitness (P : PosetU.{u₁, t₁}) : Type (max (v + 1) u₁) :=
  ∀ {I : Type v} (α : I → P), IsSemidirected α → {x : P // IsSupremum α x}

/-- Type of witnesses that a poset `P` is a pointed `v`-dcpo. -/
def PointedDCPOWitness (P : PosetU.{u₁, t₁}) : Type (max (v + 1) u₁) :=
  {b : P // ∀ x : P, b ≤ x} × DCPO.DirectedCompleteWitness.{v} P

/-- Adjoin a least element `b` to a family `α : I → P`. -/
def adjoinBot {I : Type v} {P : Type u₁} (b : P) (α : I → P) :
    I ⊕ PUnit.{v + 1} → P
  | Sum.inl i => α i
  | Sum.inr PUnit.unit => b

/-- Adjoining a least element to a semidirected family produces a directed family. -/
theorem isDirected_adjoinBot {I : Type v} {P : Type u₁} [Preorder P]
    {b : P} (hb : ∀ x : P, b ≤ x) {α : I → P} (hα : IsSemidirected α) :
    IsDirected (adjoinBot b α) := by
  refine ⟨⟨Sum.inr PUnit.unit⟩, fun x y ↦ ?_⟩
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rcases hα i j with ⟨k, hik, hjk⟩
      exact ⟨Sum.inl k, hik, hjk⟩
    | inr _ =>
      exact ⟨Sum.inl i, le_rfl, hb (α i)⟩
  | inr _ =>
    cases y with
    | inl j =>
      exact ⟨Sum.inl j, hb (α j), le_rfl⟩
    | inr _ =>
      exact ⟨Sum.inr PUnit.unit, le_rfl, le_rfl⟩

/-- Any supremum of `adjoinBot b α` is a supremum of `α`. -/
theorem isSupremum_of_adjoinBot {I : Type v} {P : Type u₁} [Preorder P]
    {b : P} (hb : ∀ z : P, b ≤ z) {α : I → P} {s : P} (hs : IsSupremum (adjoinBot b α) s) :
    IsSupremum α s := by
  refine ⟨fun i ↦ hs.1 (Sum.inl i), fun y hy ↦ hs.2 y fun x ↦ ?_⟩
  cases x with
  | inl i => exact hy i
  | inr _ => exact hb y

/-- A poset `P` is a pointed `v`-dcpo if and only if it has suprema for all `Type v`-indexed
semidirected families. -/
def pointedDCPOWitnessEquivSemidirectedComplete (P : PosetU.{u₁, t₁}) :
    PointedDCPOWitness.{v} P ≃ SemidirectedCompleteWitness.{v} P where
  toFun := fun ⟨⟨b, hb⟩, hdir⟩ {I} α hα ↦
    let res := hdir (adjoinBot b α) (isDirected_adjoinBot hb hα)
    ⟨res.1, isSupremum_of_adjoinBot hb res.2⟩
  invFun hsemi :=
    let botRes := hsemi (PEmpty.elim : PEmpty.{v + 1} → P) (fun e ↦ PEmpty.elim e)
    (⟨botRes.1, fun x ↦ botRes.2.2 x (fun e ↦ PEmpty.elim e)⟩,
      fun {I} α hα ↦ hsemi α hα.semidirected)
  left_inv := fun ⟨⟨b, hb⟩, hdir⟩ ↦ by
    apply Prod.ext
    · apply Subtype.ext
      exact le_antisymm
        ((hdir (adjoinBot b (PEmpty.elim : PEmpty.{v + 1} → P)) _).2.2 b
          (fun x ↦ match x with | Sum.inl e => PEmpty.elim e | Sum.inr _ => le_rfl))
        (hb _)
    · funext I α hα
      exact Subtype.ext (isSupremum_unique
        (isSupremum_of_adjoinBot hb
          (hdir (adjoinBot b α) (isDirected_adjoinBot hb hα.semidirected)).2)
        (hdir α hα).2)
  right_inv hsemi := by
    funext I α hα
    let botRes := hsemi (PEmpty.elim : PEmpty.{v + 1} → P) (fun e ↦ PEmpty.elim e)
    have hb : ∀ x : P, botRes.1 ≤ x := fun x ↦ botRes.2.2 x (fun e ↦ PEmpty.elim e)
    exact Subtype.ext (isSupremum_unique
      (isSupremum_of_adjoinBot hb
        (hsemi (adjoinBot botRes.1 α) (isDirected_adjoinBot hb hα).semidirected).2)
      (hsemi α hα).2)

namespace PointedDCPO

/-- Supremum of a `Type v`-indexed semidirected family in a pointed `v`-dcpo. -/
def semidirectedSup (D : PointedDCPO.{v, u₁, t₁}) {I : Type v} (α : I → D)
    (h : IsSemidirected α) : D :=
  D.sup (adjoinBot D.bot α) (isDirected_adjoinBot D.bot_le h)

/-- `D.semidirectedSup α h` is the least upper bound of `α`. -/
theorem isSupremum_semidirectedSup (D : PointedDCPO.{v, u₁, t₁}) {I : Type v} (α : I → D)
    (h : IsSemidirected α) : IsSupremum α (D.semidirectedSup α h) :=
  isSupremum_of_adjoinBot D.bot_le (D.isSupremum_sup (adjoinBot D.bot α) _)

/-- Every family indexed by a subsingleton is semidirected. -/
theorem isSemidirected_of_subsingleton {I : Type v} {P : Type u₁} [Preorder P] [Subsingleton I]
    (α : I → P) : IsSemidirected α :=
  fun i j ↦ ⟨i, le_rfl, Subsingleton.elim i j ▸ le_rfl⟩

/-- Supremum of a family indexed by a proposition (subsingleton in `Type v`) in a pointed
`v`-dcpo. -/
def propSup (D : PointedDCPO.{v, u₁, t₁}) {P : Type v} [Subsingleton P] (α : P → D) : D :=
  D.semidirectedSup α (isSemidirected_of_subsingleton α)

/-- `D.propSup α` is the least upper bound of `α`. -/
theorem isSupremum_propSup (D : PointedDCPO.{v, u₁, t₁}) {P : Type v} [Subsingleton P]
    (α : P → D) : IsSupremum α (D.propSup α) :=
  D.isSupremum_semidirectedSup α (isSemidirected_of_subsingleton α)

end PointedDCPO

/-- A strict Scott continuous map between pointed `v`-dcpos preserves suprema of semidirected
families. -/
theorem IsStrict.preserves_semidirectedSup
    {D : PointedDCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    {f : D → E} (hf : IsScottContinuous D.toDCPO E.toDCPO f) (hstrict : IsStrict f)
    {I : Type v} (α : I → D) (hα : IsSemidirected α) :
    IsSupremum (f ∘ α) (f (D.semidirectedSup α hα)) := by
  have hcomm : f ∘ adjoinBot D.bot α = adjoinBot E.bot (f ∘ α) := by
    funext x
    cases x with
    | inl i => rfl
    | inr _ => exact hstrict
  have hsup := hf (adjoinBot D.bot α) (isDirected_adjoinBot D.bot_le hα)
  rw [hcomm] at hsup
  exact isSupremum_of_adjoinBot E.bot_le hsup

/-- Equation for `f (D.semidirectedSup α hα)` when `f` is strict and Scott continuous. -/
theorem IsStrict.map_semidirectedSup
    {D : PointedDCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    {f : D → E} (hf : IsScottContinuous D.toDCPO E.toDCPO f) (hstrict : IsStrict f)
    {I : Type v} (α : I → D) (hα : IsSemidirected α)
    (hfα : IsSemidirected (f ∘ α)) :
    f (D.semidirectedSup α hα) = E.semidirectedSup (f ∘ α) hfα :=
  isSupremum_unique (hstrict.preserves_semidirectedSup hf α hα)
    (E.isSupremum_semidirectedSup (f ∘ α) hfα)

/-! ### Closure Properties of Scott Continuity -/

namespace DCPOHom

/-- The identity map on any `v`-dcpo is Scott continuous. -/
def id (D : DCPO.{v, u₁, t₁}) : DCPOHom D D where
  toFun x := x
  continuous _ _ h := D.isSupremum_sup _ h

@[simp]
theorem id_apply (D : DCPO.{v, u₁, t₁}) (x : D) : DCPOHom.id D x = x :=
  rfl

/-- Constant maps between `v`-dcpos are Scott continuous. -/
def const (D : DCPO.{v, u₁, t₁}) {E : DCPO.{v, u₂, t₂}} (y : E) : DCPOHom D E where
  toFun _ := y
  continuous _ _ h := ⟨fun _ ↦ le_rfl, fun _ hz ↦ hz h.nonempty.some⟩

@[simp]
theorem const_apply (D : DCPO.{v, u₁, t₁}) {E : DCPO.{v, u₂, t₂}} (y : E) (x : D) :
    DCPOHom.const D y x = y :=
  rfl

/-- Composition of Scott continuous maps is Scott continuous. -/
def comp {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} {F : DCPO.{v, u₃, t₃}}
    (g : DCPOHom E F) (f : DCPOHom D E) : DCPOHom D F where
  toFun x := g (f x)
  continuous _ α h := by
    have h1 : f (D.sup α h) = E.sup (f ∘ α) (h.image f.monotone) := f.map_sup α h
    change IsSupremum (g ∘ (f ∘ α)) (g (f (D.sup α h)))
    rw [h1]
    exact g.continuous (f ∘ α) (h.image f.monotone)

@[simp]
theorem comp_apply {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} {F : DCPO.{v, u₃, t₃}}
    (g : DCPOHom E F) (f : DCPOHom D E) (x : D) :
    g.comp f x = g (f x) :=
  rfl

@[simp]
theorem id_comp {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : DCPOHom D E) :
    (DCPOHom.id E).comp f = f :=
  DCPOHom.ext fun _ ↦ rfl

@[simp]
theorem comp_id {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : DCPOHom D E) :
    f.comp (DCPOHom.id D) = f :=
  DCPOHom.ext fun _ ↦ rfl

theorem comp_assoc {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} {G : DCPO.{v, u₁, t₁}}
    (h : DCPOHom F G) (g : DCPOHom E F) (f : DCPOHom D E) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  DCPOHom.ext fun _ ↦ rfl

end DCPOHom

/-- The identity on a pointed dcpo is strict. -/
theorem isStrict_id (D : PointedDCPO.{v, u₁, t₁}) :
    IsStrict (DCPOHom.id D.toDCPO) :=
  rfl

/-- Composition of strict maps between pointed dcpos is strict. -/
theorem isStrict_comp {D : PointedDCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    {F : PointedDCPO.{v, u₃, t₃}} {g : DCPOHom E.toDCPO F.toDCPO}
    {f : DCPOHom D.toDCPO E.toDCPO} (hg : IsStrict g) (hf : IsStrict f) :
    IsStrict (g.comp f) := by
  change g (f D.bot) = F.bot
  rw [hf, hg]

/-! ### Isomorphisms and Scott Continuous Retracts -/

/-- An isomorphism between `v`-dcpos is a pair of mutually inverse Scott continuous maps. -/
structure DCPOIso (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) : Type (max u₁ u₂) where
  /-- Forward Scott continuous map. -/
  toFun : DCPOHom D E
  /-- Inverse Scott continuous map. -/
  invFun : DCPOHom E D
  /-- Left inverse law. -/
  left_inv : ∀ x : D, invFun (toFun x) = x
  /-- Right inverse law. -/
  right_inv : ∀ y : E, toFun (invFun y) = y

/-- Every isomorphism between pointed dcpos is strict. -/
theorem DCPOIso.isStrict {D : PointedDCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    (e : DCPOIso D.toDCPO E.toDCPO) : IsStrict e.toFun := by
  apply le_antisymm _ (E.bot_le (e.toFun D.bot))
  calc
    e.toFun D.bot ≤ e.toFun (e.invFun E.bot) :=
      e.toFun.monotone (D.bot_le (e.invFun E.bot))
    _ = E.bot := e.right_inv E.bot

/-- `D` is a Scott continuous retract of `E` if there are Scott continuous maps `s : D → E` and
`r : E → D` with `r (s x) = x` for all `x : D`. -/
structure ContinuousRetract (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) :
    Type (max u₁ u₂) where
  /-- Section map `s : D → E`. -/
  section_ : DCPOHom D E
  /-- Retraction map `r : E → D`. -/
  retraction : DCPOHom E D
  /-- `section_` is a right inverse (section) of `retraction`. -/
  left_inv : ∀ x : D, retraction (section_ x) = x

/-- Every Scott continuous retract of a locally small `v`-dcpo is locally small. -/
def ContinuousRetract.isLocallySmall {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    (ret : ContinuousRetract D E) (hE : E.IsLocallySmall) : D.IsLocallySmall := by
  intro x y
  refine (hE (ret.section_ x) (ret.section_ y)).ofEquiv ?_
  exact
    { toFun := fun h ↦ ULift.up (PLift.up (by
        calc
          x = ret.retraction (ret.section_ x) := (ret.left_inv x).symm
          _ ≤ ret.retraction (ret.section_ y) := ret.retraction.monotone h.down.down
          _ = y := ret.left_inv y))
      invFun := fun h ↦ ULift.up (PLift.up (ret.section_.monotone h.down.down))
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

end Papers.arxiv_2407_06952
