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

public import Papers.arxiv_2407_06956.WayBelow
public import Papers.arxiv_2407_06956.Dyadics

/-!
# The Round Ideal Completion of an Abstract Basis (Sections 8.1–8.2)

Formalization of abstract bases, the round ideal completion `Idl_v(B, ≺)`, principal ideals,
characterization of the way-below relation, reflexive abstract bases, the mediating map out of
`Idl_v(B, ≺)`, and the round ideal completion of the inductive dyadic rationals from
Sections 8.1–8.2 (`\label{sec:round-ideal-completion}`, lines 3343–3779) of Tom de Jong and
Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

All underlying unbundled directedness, supremum, way-below smallness, compactness, and
non-compactness lemmas for `\label{Idl-has-small-basis}`, `\label{Idl-has-small-compact-basis}`,
and the final Proposition of Section 8.2 (ll. 3767–3779) are proved here; the bundled `SmallBasis`,
`SmallCompactBasis`, `IsContinuous`, and `IsAlgebraic` wrappers (and Section 8.3 ideal
presentations) are completed in `IdealPresentations.lean` once the small-basis module is imported.

## Main declarations

- **Abstract bases and ideals** (Sec. 8.1, ll. 3355–3414): `AbstractBasis`, `AbstractBasis.lt`,
  `AbstractBasis.isProp_rel`, `AbstractBasis.lt_trans`, `AbstractBasis.nullary_interp`,
  `AbstractBasis.binary_interp`, `IsLowerSet`, `IsDirectedSubset`, `IsIdeal`, `RoundIdeal`,
  `RoundIdeal.mem`, `RoundIdeal.ofSubset`, `RoundIdeal.ext`, `RoundIdeal.isRound`.
- **Directed union and dcpo structure** (`\label{def:union-of-ideals}`, `\label{round-ideals}`):
  `idlPoset`, `idealUnionSubset`, `idealUnion_isIdeal`, `idealUnion`, `idlDCPO`,
  `idlDCPO_locallySmall`, `idl_le_isSmall`, `idlDCPO_le_iff`, `idlDCPO_sup_mem`.
- **Principal ideals and way-below characterization** (ll. 3420–3535): `principalIdeal`,
  `principalIdeal_mem_iff`, `principalIdeal_monotone` (`\label{principal-ideal-is-monotone}`),
  `directed_sup_of_principalIdeals` (`\label{directed-sup-of-principal-ideals}`),
  `idl_wayBelow_iff_exists_principal`, `idl_wayBelow_iff_exists_interpolant`, `idl_wayBelow_iff`,
  `principalIdeal_wayBelow_of_mem` (`\label{Idl-way-below-characterisation}`),
  `idl_wayBelow_principal_family_directed_sup`, `idl_wayBelow_isSmall`,
  `idl_wayBelowTrunc_isSmall` (supporting `\label{Idl-has-small-basis}`).
- **Reflexive abstract bases and mediating map** (Sec. 8.2.1, ll. 3537–3637):
  `abstractBasis_of_reflexive` (`\label{abstract-basis-if-reflexive}`),
  `principalIdeal_le_iff_mem_of_refl` (`\label{principal-ideal-below-characterisation}`),
  `principalIdeal_isCompact_of_refl` (`\label{principal-ideals-are-compact}`),
  `idl_le_principal_family_directed_sup_of_refl` (supporting `\label{Idl-has-small-compact-basis}`),
  `idlMediatingMap`, `idlMediatingMap_scottContinuous`, `idlMediatingHom`,
  `idlMediatingMap_commutes_of_reflexive`, `idlMediatingMap_eq_of_commutes`,
  `idlMediatingMap_unique_of_reflexive` (`\label{Idl-mediating-map}`).
- **Dyadics ideal completion** (Sec. 8.2, ll. 3745–3779): `dyadicsAbstractBasis`
  (`\label{dyadics-form-abstract-basis}`), `dyadicsIdl_no_compact_elements`,
  `dyadicsIdl_not_exists_compact`, `dyadicsIdl_principal_family_directed_sup`,
  `dyadicsIdl_wayBelow_isSmall`, plus concrete non-vacuity examples on `Dyadic` and `Bool`.

## Source correspondence

- Section 8.1 (`\label{sec:round-ideal-completion}`, ll. 3343–3535):
  - Abstract basis (ll. 3355–3366) -> `AbstractBasis`.
  - Ideal and ideal completion (ll. 3368–3381) -> `IsIdeal`, `RoundIdeal`.
  - `\label{def:union-of-ideals}` (ll. 3389–3397) -> `idealUnionSubset`, `idealUnion`.
  - `\label{round-ideals}` (ll. 3401–3414) -> `idealUnion_isIdeal`, `idlDCPO`,
    `idlDCPO_locallySmall`, `RoundIdeal.isRound`.
  - Principal ideal (ll. 3420–3427) -> `principalIdeal`.
  - `\label{principal-ideal-is-monotone}` (ll. 3429–3435) -> `principalIdeal_monotone`.
  - `\label{directed-sup-of-principal-ideals}` (ll. 3437–3457) ->
    `directed_sup_of_principalIdeals`.
  - `\label{Idl-way-below-characterisation}` (ll. 3459–3499) -> `idl_wayBelow_iff`,
    `principalIdeal_wayBelow_of_mem`.
  - `\label{Idl-has-small-basis}` (ll. 3501–3535) -> `idl_wayBelow_principal_family_directed_sup`,
    `idl_wayBelow_isSmall`, `idl_wayBelowTrunc_isSmall`.
- Section 8.2.1 (`\label{sec:round-ideal-completion-reflexive}`, ll. 3537–3637):
  - `\label{abstract-basis-if-reflexive}` (ll. 3542–3549) -> `abstractBasis_of_reflexive`.
  - `\label{principal-ideal-below-characterisation}` (ll. 3551–3558) ->
    `principalIdeal_le_iff_mem_of_refl`.
  - `\label{principal-ideals-are-compact}` (ll. 3560–3571) -> `principalIdeal_isCompact_of_refl`.
  - `\label{Idl-has-small-compact-basis}` (ll. 3573–3582) -> `principalIdeal_isCompact_of_refl`,
    `idl_le_principal_family_directed_sup_of_refl`.
  - `\label{Idl-mediating-map}` (ll. 3585–3637) -> `idlMediatingMap`,
    `idlMediatingMap_scottContinuous`, `idlMediatingMap_unique_of_reflexive`.
- Section 8.2 (`\label{sec:dyadics}`, ll. 3745–3779):
  - `\label{dyadics-form-abstract-basis}` (ll. 3745–3765) -> `dyadicsAbstractBasis`.
  - Proposition (ll. 3767–3779) -> `dyadicsIdl_no_compact_elements`,
    `dyadicsIdl_not_exists_compact`, `dyadicsIdl_principal_family_directed_sup`,
    `dyadicsIdl_wayBelow_isSmall`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t

/-! ### Abstract bases and round ideals (Sec. 8.1, ll. 3355–3414) -/

/-- Definition (Sec. 8.1, ll. 3355–3366): an *abstract `v`-basis* is a type `B : Type v`
equipped with a proposition-valued transitive relation `rel : B → B → Type v` satisfying
nullary and binary interpolation. -/
structure AbstractBasis : Type (v + 1) where
  /-- Carrier type of the abstract basis. -/
  B : Type v
  /-- `Type v`-valued strict approximation relation `≺`. -/
  rel : B → B → Type v
  /-- Proof that `rel x y` is a proposition for all `x, y : B`. -/
  isPropRel : ∀ x y : B, PLift (IsProp (rel x y))
  /-- Transitivity of `rel`. -/
  trans : ∀ {x y z : B}, rel x y → rel y z → rel x z
  /-- Nullary interpolation: every `a : B` has some `b : B` with `b ≺ a`. -/
  nullaryInterp : ∀ a : B, ExistsTrunc B (fun b ↦ rel b a)
  /-- Binary interpolation: `a₁, a₂ ≺ b` admit `a : B` with `a₁, a₂ ≺ a ≺ b`. -/
  binaryInterp : ∀ {a₁ a₂ b : B}, rel a₁ b → rel a₂ b →
    ExistsTrunc B (fun a ↦ rel a₁ a × rel a₂ a × rel a b)

/-- `Prop`-valued approximation relation `x ≺ y` of an abstract basis `B`. -/
def AbstractBasis.lt (B : AbstractBasis.{v}) (x y : B.B) : Prop :=
  Nonempty (B.rel x y)

theorem AbstractBasis.lt_def (B : AbstractBasis.{v}) (x y : B.B) :
    B.lt x y ↔ Nonempty (B.rel x y) :=
  Iff.rfl

/-- Introduce `B.lt x y` from a witness `h : B.rel x y`. -/
theorem AbstractBasis.lt_of_rel {B : AbstractBasis.{v}} {x y : B.B} (h : B.rel x y) :
    B.lt x y :=
  ⟨h⟩

/-- Extract a `B.rel x y` witness from `B.lt x y` using choice. -/
noncomputable def AbstractBasis.relOfLt {B : AbstractBasis.{v}} {x y : B.B} (h : B.lt x y) :
    B.rel x y :=
  Classical.choice h

/-- `B.rel x y` is a proposition for all `x, y : B.B`. -/
theorem AbstractBasis.isProp_rel (B : AbstractBasis.{v}) (x y : B.B) :
    IsProp (B.rel x y) :=
  (B.isPropRel x y).down

/-- Transitivity of `B.lt`. -/
theorem AbstractBasis.lt_trans {B : AbstractBasis.{v}} {x y z : B.B}
    (hxy : B.lt x y) (hyz : B.lt y z) : B.lt x z :=
  let ⟨r1⟩ := hxy
  let ⟨r2⟩ := hyz
  ⟨B.trans r1 r2⟩

/-- Nullary interpolation for `B.lt`. -/
theorem AbstractBasis.nullary_interp (B : AbstractBasis.{v}) (a : B.B) :
    ∃ b : B.B, B.lt b a :=
  ExistsTrunc.rec (fun b h ↦ ⟨b, ⟨h⟩⟩) (B.nullaryInterp a)

/-- Binary interpolation for `B.lt`. -/
theorem AbstractBasis.binary_interp {B : AbstractBasis.{v}} {a₁ a₂ b : B.B}
    (h₁ : B.lt a₁ b) (h₂ : B.lt a₂ b) :
    ∃ a : B.B, B.lt a₁ a ∧ B.lt a₂ a ∧ B.lt a b := by
  rcases h₁ with ⟨r1⟩
  rcases h₂ with ⟨r2⟩
  exact ExistsTrunc.rec (fun a ⟨ha₁, ha₂, hab⟩ ↦ ⟨a, ⟨ha₁⟩, ⟨ha₂⟩, ⟨hab⟩⟩)
    (B.binaryInterp r1 r2)

/-- A subset `I : Powerset.{v, v} B.B` is a lower set with respect to `B.lt` if
`b ∈ I` and `a ≺ b` imply `a ∈ I` (Sec. 8.1, ll. 3375–3376). -/
def IsLowerSet (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) : Prop :=
  ∀ ⦃a b : B.B⦄, (I.eval b).Holds → B.lt a b → (I.eval a).Holds

theorem isLowerSet_iff (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) :
    IsLowerSet B I ↔ ∀ ⦃a b : B.B⦄, (I.eval b).Holds → B.lt a b → (I.eval a).Holds :=
  Iff.rfl

/-- A subset `I : Powerset.{v, v} B.B` is directed with respect to `B.lt` if it is inhabited
and any two elements in `I` admit a common upper bound in `I` under `B.lt`. -/
def IsDirectedSubset (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) : Prop :=
  (∃ b : B.B, (I.eval b).Holds) ∧
    ∀ ⦃b₁ b₂ : B.B⦄, (I.eval b₁).Holds → (I.eval b₂).Holds →
      ∃ b : B.B, (I.eval b).Holds ∧ B.lt b₁ b ∧ B.lt b₂ b

theorem isDirectedSubset_iff (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) :
    IsDirectedSubset B I ↔
      (∃ b : B.B, (I.eval b).Holds) ∧
        ∀ ⦃b₁ b₂ : B.B⦄, (I.eval b₁).Holds → (I.eval b₂).Holds →
          ∃ b : B.B, (I.eval b).Holds ∧ B.lt b₁ b ∧ B.lt b₂ b :=
  Iff.rfl

/-- Definition (Sec. 8.1, ll. 3371–3376): a subset `I : Powerset.{v, v} B.B` is a `v`-ideal
if it is a directed lower set with respect to `B.lt`. -/
def IsIdeal (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) : Prop :=
  IsDirectedSubset B I ∧ IsLowerSet B I

theorem isIdeal_iff (B : AbstractBasis.{v}) (I : Powerset.{v, v} B.B) :
    IsIdeal B I ↔ IsDirectedSubset B I ∧ IsLowerSet B I :=
  Iff.rfl

/-- Definition (Sec. 8.1, ll. 3377–3380): the type `Idl_v(B, ≺)` of round ideals of an
abstract `v`-basis `B`. -/
structure RoundIdeal (B : AbstractBasis.{v}) : Type (v + 1) where
  /-- Underlying `v`-valued subset of `B.B`. -/
  subset : Powerset.{v, v} B.B
  /-- Proof witness that `subset` is a `v`-ideal. -/
  isIdeal' : PLift (IsIdeal B subset)

/-- Construct a `RoundIdeal B` from a subset `subset` and a proof of `IsIdeal B subset`. -/
def RoundIdeal.ofSubset {B : AbstractBasis.{v}} (subset : Powerset.{v, v} B.B)
    (h : IsIdeal B subset) : RoundIdeal B :=
  ⟨subset, PLift.up h⟩

/-- Membership predicate `b ∈ I` for an element `b : B.B` and a round ideal `I`. -/
def RoundIdeal.mem {B : AbstractBasis.{v}} (I : RoundIdeal B) (b : B.B) : Prop :=
  (I.subset.eval b).Holds

@[simp] theorem RoundIdeal.ofSubset_mem {B : AbstractBasis.{v}} (subset : Powerset.{v, v} B.B)
    (h : IsIdeal B subset) (b : B.B) :
    (RoundIdeal.ofSubset subset h).mem b ↔ (subset.eval b).Holds :=
  Iff.rfl

theorem RoundIdeal.mem_def {B : AbstractBasis.{v}} (I : RoundIdeal B) (b : B.B) :
    I.mem b ↔ (I.subset.eval b).Holds :=
  Iff.rfl

theorem RoundIdeal.mem_iff_powerset_mem {B : AbstractBasis.{v}} (I : RoundIdeal B) (b : B.B) :
    I.mem b ↔ Nonempty (Powerset.mem b I.subset) :=
  Powerset.mem_iff_holds.symm

/-- Extract `IsIdeal B I.subset` from `I : RoundIdeal B`. -/
theorem RoundIdeal.isIdeal {B : AbstractBasis.{v}} (I : RoundIdeal B) : IsIdeal B I.subset :=
  I.isIdeal'.down

/-- Every round ideal is inhabited. -/
theorem RoundIdeal.inhabited {B : AbstractBasis.{v}} (I : RoundIdeal B) :
    ∃ b : B.B, I.mem b :=
  I.isIdeal.1.1

/-- Every round ideal is semidirected with respect to `B.lt`. -/
theorem RoundIdeal.semidirected {B : AbstractBasis.{v}} (I : RoundIdeal B)
    {b₁ b₂ : B.B} (h₁ : I.mem b₁) (h₂ : I.mem b₂) :
    ∃ b : B.B, I.mem b ∧ B.lt b₁ b ∧ B.lt b₂ b :=
  I.isIdeal.1.2 h₁ h₂

/-- Every round ideal is a lower set with respect to `B.lt`. -/
theorem RoundIdeal.lower {B : AbstractBasis.{v}} (I : RoundIdeal B)
    {a b : B.B} (hb : I.mem b) (hab : B.lt a b) : I.mem a :=
  I.isIdeal.2 hb hab

/-- Extensionality for round ideals in terms of element membership. -/
@[ext]
theorem RoundIdeal.ext {B : AbstractBasis.{v}} {I J : RoundIdeal B}
    (h : ∀ b : B.B, I.mem b ↔ J.mem b) : I = J := by
  rcases I with ⟨sI, hI⟩
  rcases J with ⟨sJ, hJ⟩
  have hs : sI = sJ := Powerset.eq_iff.mpr h
  subst hs
  cases hI
  cases hJ
  rfl

/-- Lemma `\label{round-ideals}` (iii) (Sec. 8.1, ll. 3411–3413): every ideal of an abstract
basis is round, i.e., for each `a ∈ I` there exists `b ∈ I` with `a ≺ b`. -/
theorem RoundIdeal.isRound {B : AbstractBasis.{v}} (I : RoundIdeal B)
    {a : B.B} (ha : I.mem a) : ∃ b : B.B, I.mem b ∧ B.lt a b :=
  let ⟨b, hb, hab, _⟩ := I.semidirected ha ha
  ⟨b, hb, hab⟩

/-! ### Union of ideals and dcpo structure (Sec. 8.1, ll. 3389–3414) -/

/-- Poset structure on `RoundIdeal B` ordered by constructive subset inclusion (`Powerset.subset`),
with truth values in `Omega.{v}`. -/
def idlPoset (B : AbstractBasis.{v}) : Poset.{v + 1, v} where
  toPreorder :=
    { carrier := RoundIdeal B
      le := fun I J ↦ Omega.mk (Powerset.subset_isProp I.subset J.subset)
      leRefl := fun I ↦ Omega.witnessOfHolds ((Omega.holds_mk _).mpr ⟨fun _ hx ↦ hx⟩)
      leTrans := fun I J K hIJ hJK ↦ Omega.witnessOfHolds ((Omega.holds_mk _).mpr (by
        rcases (Omega.holds_mk _).mp (Omega.holdsOfWitness hIJ) with ⟨f⟩
        rcases (Omega.holds_mk _).mp (Omega.holdsOfWitness hJK) with ⟨g⟩
        exact ⟨fun x hx ↦ g x (f x hx)⟩)) }
  leAntisymm := fun I J hIJ hJI ↦ PLift.up (by
    rcases (Omega.holds_mk _).mp (Omega.holdsOfWitness hIJ) with ⟨f⟩
    rcases (Omega.holds_mk _).mp (Omega.holdsOfWitness hJI) with ⟨g⟩
    have hs : I.subset = J.subset := Powerset.ext f g
    exact RoundIdeal.ext fun b ↦ by
      rw [RoundIdeal.mem_def, RoundIdeal.mem_def, hs])

@[simp] theorem idlPoset_le_iff {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    (idlPoset B).Le I J ↔ ∀ b : B.B, I.mem b → J.mem b := by
  change (Omega.mk (Powerset.subset_isProp I.subset J.subset)).Holds ↔ _
  rw [Omega.holds_mk, Powerset.subset_iff]
  exact Iff.rfl

/-- Definition `\label{def:union-of-ideals}` (Sec. 8.1, ll. 3389–3397): underlying subset
`⋃ fam = {b ∈ B | ∃ s : S, b ∈ fam s}` for a `Type v`-indexed family of ideals. -/
def idealUnionSubset {B : AbstractBasis.{v}} {S : Type v} (fam : S → RoundIdeal B) :
    Powerset.{v, v} B.B :=
  Powerset.iUnion (fun s ↦ (fam s).subset)

@[simp] theorem idealUnionSubset_holds {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (b : B.B) :
    ((idealUnionSubset fam).eval b).Holds ↔ ∃ s : S, (fam s).mem b :=
  Powerset.mem_iUnion (fun s ↦ (fam s).subset) b

/-- Lemma `\label{round-ideals}` (i) (Sec. 8.1, ll. 3404–3405): the union of a directed family
of ideals is an ideal. -/
theorem idealUnion_isIdeal {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (hdir : IsDirected (idlPoset B) fam) :
    IsIdeal B (idealUnionSubset fam) := by
  rcases (isDirected_iff (idlPoset B)).mp hdir with ⟨⟨s₀⟩, hsemi⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases (fam s₀).inhabited with ⟨b₀, hb₀⟩
    exact ⟨b₀, (idealUnionSubset_holds fam b₀).mpr ⟨s₀, hb₀⟩⟩
  · intro b₁ b₂ hb₁ hb₂
    rcases (idealUnionSubset_holds fam b₁).mp hb₁ with ⟨s₁, hs₁⟩
    rcases (idealUnionSubset_holds fam b₂).mp hb₂ with ⟨s₂, hs₂⟩
    rcases hsemi s₁ s₂ with ⟨s, h1, h2⟩
    have hb₁' : (fam s).mem b₁ := (idlPoset_le_iff _ _).mp h1 b₁ hs₁
    have hb₂' : (fam s).mem b₂ := (idlPoset_le_iff _ _).mp h2 b₂ hs₂
    rcases (fam s).semidirected hb₁' hb₂' with ⟨b, hb, hb1, hb2⟩
    exact ⟨b, (idealUnionSubset_holds fam b).mpr ⟨s, hb⟩, hb1, hb2⟩
  · intro a b hb hab
    rcases (idealUnionSubset_holds fam b).mp hb with ⟨s, hs⟩
    exact (idealUnionSubset_holds fam a).mpr ⟨s, (fam s).lower hs hab⟩

/-- Definition `\label{def:union-of-ideals}` (Sec. 8.1, ll. 3389–3397): the union `⋃ fam` as a
round ideal when `fam` is directed. -/
def idealUnion {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (hdir : IsDirected (idlPoset B) fam) : RoundIdeal B where
  subset := idealUnionSubset fam
  isIdeal' := PLift.up (idealUnion_isIdeal fam hdir)

@[simp] theorem idealUnion_mem {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (hdir : IsDirected (idlPoset B) fam) (b : B.B) :
    (idealUnion fam hdir).mem b ↔ ∃ s : S, (fam s).mem b :=
  idealUnionSubset_holds fam b

theorem idealUnion_isSupremum {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (hdir : IsDirected (idlPoset B) fam) :
    IsSupremum (idlPoset B) fam (idealUnion fam hdir) := by
  refine ⟨fun s ↦ (idlPoset_le_iff _ _).mpr fun b hb ↦ (idealUnion_mem fam hdir b).mpr ⟨s, hb⟩,
    fun J hJ ↦ (idlPoset_le_iff _ _).mpr fun b hb ↦ ?_⟩
  rcases (idealUnion_mem fam hdir b).mp hb with ⟨s, hs⟩
  exact (idlPoset_le_iff _ _).mp (hJ s) b hs

/-- Lemma `\label{round-ideals}` (ii) (Sec. 8.1, ll. 3406–3410): the round ideal completion
`Idl_v(B, ≺)` is a `v`-dcpo in `DCPO.{v, v + 1, v}` when ordered by subset inclusion. -/
def idlDCPO (B : AbstractBasis.{v}) : DCPO.{v, v + 1, v} where
  toPoset := idlPoset B
  dirSup := fun _ fam hdir ↦ idealUnion fam hdir.down
  isSupDirSup := fun _ fam hdir ↦ PLift.up (idealUnion_isSupremum fam hdir.down)

/-- Lemma `\label{round-ideals}` (ii) (Sec. 8.1, ll. 3409–3410): `idlDCPO B` is locally small,
as its order takes values in `Omega.{v}`. -/
def idlDCPO_locallySmall (B : AbstractBasis.{v}) : LocalSmall.{v, v + 1, v} (idlDCPO B) :=
  fun _ _ ↦ IsSmall.self _

/-- Smallness of the `Prop`-valued order relation `(idlDCPO B).Le I J` in `Type v`. -/
def idl_le_isSmall {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    IsSmall.{0, v} (PLift ((idlDCPO B).Le I J)) :=
  ⟨(idlDCPO B).LeWitness I J,
   { toFun := fun w ↦ PLift.up (Omega.holdsOfWitness w)
     invFun := fun h ↦ Omega.witnessOfHolds h.down
     left_inv := fun _ ↦ Omega.Witness.isProp _ _ _
     right_inv := fun ⟨_⟩ ↦ rfl }⟩

@[simp] theorem idlDCPO_le_iff {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    (idlDCPO B).Le I J ↔ ∀ b : B.B, I.mem b → J.mem b :=
  idlPoset_le_iff I J

theorem idlDCPO_le_iff_subset {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    (idlDCPO B).Le I J ↔ Nonempty (Powerset.subset I.subset J.subset) := by
  rw [idlDCPO_le_iff, Powerset.subset_iff]
  exact Iff.rfl

@[simp] theorem idlDCPO_sup_mem {B : AbstractBasis.{v}} {S : Type v}
    (fam : S → RoundIdeal B) (hdir : IsDirected (idlDCPO B).toPoset fam) (b : B.B) :
    ((idlDCPO B).sup fam hdir).mem b ↔ ∃ s : S, (fam s).mem b :=
  idealUnion_mem fam hdir b

/-! ### Principal ideals and way-below characterization (Sec. 8.1, ll. 3420–3535) -/

/-- Underlying subset `{a ∈ B | a ≺ b}` of the principal ideal generated by `b : B.B`. -/
def principalIdealSubset (B : AbstractBasis.{v}) (b : B.B) : Powerset.{v, v} B.B :=
  fun a ↦ Omega.mk (B.isProp_rel a b)

@[simp] theorem principalIdealSubset_holds (B : AbstractBasis.{v}) (a b : B.B) :
    ((principalIdealSubset B b).eval a).Holds ↔ B.lt a b :=
  Omega.holds_mk (B.isProp_rel a b)

/-- Every principal subset `{a ∈ B | a ≺ b}` is an ideal (Sec. 8.1, ll. 3424–3426). -/
theorem principalIdeal_isIdeal (B : AbstractBasis.{v}) (b : B.B) :
    IsIdeal B (principalIdealSubset B b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases B.nullary_interp b with ⟨a, ha⟩
    exact ⟨a, (principalIdealSubset_holds B a b).mpr ha⟩
  · intro a₁ a₂ ha₁ ha₂
    rw [principalIdealSubset_holds] at ha₁ ha₂
    rcases B.binary_interp ha₁ ha₂ with ⟨a, h1, h2, hab⟩
    exact ⟨a, (principalIdealSubset_holds B a b).mpr hab, h1, h2⟩
  · intro a c hc hac
    rw [principalIdealSubset_holds] at hc ⊢
    exact B.lt_trans hac hc

/-- Definition (Sec. 8.1, ll. 3420–3427): the principal ideal `↓b = {a ∈ B | a ≺ b}`
of an element `b : B.B`. -/
def principalIdeal (B : AbstractBasis.{v}) (b : B.B) : RoundIdeal B where
  subset := principalIdealSubset B b
  isIdeal' := PLift.up (principalIdeal_isIdeal B b)

@[simp] theorem principalIdeal_mem_iff (B : AbstractBasis.{v}) (a b : B.B) :
    (principalIdeal B b).mem a ↔ B.lt a b :=
  principalIdealSubset_holds B a b

/-- Lemma `\label{principal-ideal-is-monotone}` (Sec. 8.1, ll. 3429–3435): `b ↦ ↓b` is
monotone with respect to `B.lt`. -/
theorem principalIdeal_monotone {B : AbstractBasis.{v}} {a b : B.B} (hab : B.lt a b) :
    (idlDCPO B).Le (principalIdeal B a) (principalIdeal B b) :=
  (idlDCPO_le_iff _ _).mpr fun c hc ↦
    (principalIdeal_mem_iff B c b).mpr (B.lt_trans ((principalIdeal_mem_iff B c a).mp hc) hab)

/-- Lemma `\label{directed-sup-of-principal-ideals}` (Sec. 8.1, ll. 3437–3457): every ideal `I`
is the directed supremum of the family of principal ideals `↓b` for `b ∈ I`. -/
theorem directed_sup_of_principalIdeals {B : AbstractBasis.{v}} (I : RoundIdeal B) :
    IsDirected (idlDCPO B).toPoset
        (fun p : { b : B.B // I.mem b } ↦ principalIdeal B p.1) ∧
      IsSupremum (idlDCPO B).toPoset
        (fun p : { b : B.B // I.mem b } ↦ principalIdeal B p.1) I := by
  refine ⟨?_, ?_⟩
  · refine (isDirected_iff (idlDCPO B).toPoset).mpr ?_
    rcases I.inhabited with ⟨b₀, hb₀⟩
    refine ⟨⟨⟨b₀, hb₀⟩⟩, ?_⟩
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    rcases I.semidirected hb₁ hb₂ with ⟨b, hb, h1, h2⟩
    exact ⟨⟨b, hb⟩, principalIdeal_monotone h1, principalIdeal_monotone h2⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact (idlDCPO_le_iff _ _).mpr fun a ha ↦
        I.lower hb ((principalIdeal_mem_iff B a b).mp ha)
    · intro J hJ
      refine (idlDCPO_le_iff _ _).mpr fun a ha ↦ ?_
      rcases I.isRound ha with ⟨b, hb, hab⟩
      exact (idlDCPO_le_iff _ _).mp (hJ ⟨b, hb⟩) a ((principalIdeal_mem_iff B a b).mpr hab)

/-- Equivalence `(i) ↔ (ii)` of `\label{Idl-way-below-characterisation}` (Sec. 8.1, ll. 3459–3499):
`I ≪ J` iff there exists `b ∈ J` with `I ⊆ ↓b`. -/
theorem idl_wayBelow_iff_exists_principal {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    WayBelow (idlDCPO B) I J ↔
      ∃ b : B.B, J.mem b ∧ (idlDCPO B).Le I (principalIdeal B b) := by
  constructor
  · intro hIJ
    obtain ⟨hdir, hsup⟩ := directed_sup_of_principalIdeals J
    have heq : J = (idlDCPO B).sup (fun p : { b : B.B // J.mem b } ↦ principalIdeal B p.1) hdir :=
      isSupremum_unique (idlDCPO B).toPoset hsup ((idlDCPO B).isSup_sup _ hdir)
    have hle : (idlDCPO B).Le J
        ((idlDCPO B).sup (fun p : { b : B.B // J.mem b } ↦ principalIdeal B p.1) hdir) :=
      heq ▸ (idlDCPO B).le_refl J
    rcases hIJ _ hdir hle with ⟨⟨b, hb⟩, hIb⟩
    exact ⟨b, hb, hIb⟩
  · rintro ⟨a, ha, hIa⟩ S fam hdir hJsup
    rcases J.isRound ha with ⟨b, hb, hab⟩
    have ha_sup : ((idlDCPO B).sup fam hdir).mem a :=
      (idlDCPO_le_iff _ _).mp hJsup a (J.lower hb hab)
    rcases (idlDCPO_sup_mem fam hdir a).mp ha_sup with ⟨s, hs⟩
    refine ⟨s, (idlDCPO_le_iff _ _).mpr fun a' ha' ↦ ?_⟩
    have ha'a : B.lt a' a :=
      (principalIdeal_mem_iff B a' a).mp ((idlDCPO_le_iff _ _).mp hIa a' ha')
    exact (fam s).lower hs ha'a

/-- Equivalence `(i) ↔ (iii)` of `\label{Idl-way-below-characterisation}` (Sec. 8.1, ll. 3459–3499):
`I ≪ J` iff there exist `a ≺ b` with `I ⊆ ↓a ⊆ ↓b ⊆ J`. -/
theorem idl_wayBelow_iff_exists_interpolant {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    WayBelow (idlDCPO B) I J ↔
      ∃ a b : B.B, B.lt a b ∧
        (idlDCPO B).Le I (principalIdeal B a) ∧
        (idlDCPO B).Le (principalIdeal B a) (principalIdeal B b) ∧
        (idlDCPO B).Le (principalIdeal B b) J := by
  rw [idl_wayBelow_iff_exists_principal]
  constructor
  · rintro ⟨a, ha, hIa⟩
    rcases J.isRound ha with ⟨b, hb, hab⟩
    refine ⟨a, b, hab, hIa, principalIdeal_monotone hab, ?_⟩
    exact (idlDCPO_le_iff _ _).mpr fun c hc ↦ J.lower hb ((principalIdeal_mem_iff B c b).mp hc)
  · rintro ⟨a, b, hab, hIa, _, hbJ⟩
    exact ⟨a, (idlDCPO_le_iff _ _).mp hbJ a ((principalIdeal_mem_iff B a b).mpr hab), hIa⟩

/-- Lemma `\label{Idl-way-below-characterisation}` (Sec. 8.1, ll. 3459–3499): three-way
characterization of `I ≪ J` in `idlDCPO B`. -/
theorem idl_wayBelow_iff {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    (WayBelow (idlDCPO B) I J ↔
        ∃ b : B.B, J.mem b ∧ (idlDCPO B).Le I (principalIdeal B b)) ∧
      ((∃ b : B.B, J.mem b ∧ (idlDCPO B).Le I (principalIdeal B b)) ↔
        ∃ a b : B.B, B.lt a b ∧
          (idlDCPO B).Le I (principalIdeal B a) ∧
          (idlDCPO B).Le (principalIdeal B a) (principalIdeal B b) ∧
          (idlDCPO B).Le (principalIdeal B b) J) :=
  ⟨idl_wayBelow_iff_exists_principal I J,
   (idl_wayBelow_iff_exists_principal I J).symm.trans (idl_wayBelow_iff_exists_interpolant I J)⟩

/-- Lemma `\label{Idl-way-below-characterisation}` (final part, ll. 3468–3469): if `b ∈ I`,
then `↓b ≪ I`. -/
theorem principalIdeal_wayBelow_of_mem {B : AbstractBasis.{v}} {I : RoundIdeal B}
    {b : B.B} (hb : I.mem b) :
    WayBelow (idlDCPO B) (principalIdeal B b) I :=
  (idl_wayBelow_iff_exists_principal _ _).mpr ⟨b, hb, (idlDCPO B).le_refl _⟩

/-- Directedness and supremum claim for `\label{Idl-has-small-basis}` (Sec. 8.1, ll. 3501–3535):
for every ideal `I`, the family `(b : B // ↓b ≪ I) ↦ ↓b` is directed and has supremum `I`. -/
theorem idl_wayBelow_principal_family_directed_sup {B : AbstractBasis.{v}} (I : RoundIdeal B) :
    IsDirected (idlDCPO B).toPoset
        (fun p : { b : B.B // WayBelow (idlDCPO B) (principalIdeal B b) I } ↦
          principalIdeal B p.1) ∧
      IsSupremum (idlDCPO B).toPoset
        (fun p : { b : B.B // WayBelow (idlDCPO B) (principalIdeal B b) I } ↦
          principalIdeal B p.1) I := by
  refine ⟨?_, ?_⟩
  · refine (isDirected_iff (idlDCPO B).toPoset).mpr ?_
    rcases I.inhabited with ⟨b₀, hb₀⟩
    refine ⟨⟨⟨b₀, principalIdeal_wayBelow_of_mem hb₀⟩⟩, ?_⟩
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    rcases (idl_wayBelow_iff_exists_principal _ _).mp hb₁ with ⟨c₁, hc₁, h1⟩
    rcases (idl_wayBelow_iff_exists_principal _ _).mp hb₂ with ⟨c₂, hc₂, h2⟩
    rcases I.semidirected hc₁ hc₂ with ⟨b, hb, hcb1, hcb2⟩
    refine ⟨⟨b, principalIdeal_wayBelow_of_mem hb⟩, ?_, ?_⟩
    · exact (idlDCPO B).le_trans h1 (principalIdeal_monotone hcb1)
    · exact (idlDCPO B).le_trans h2 (principalIdeal_monotone hcb2)
  · refine ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact le_of_wayBelow hb
    · intro J hJ
      refine (idlDCPO_le_iff _ _).mpr fun b hb ↦ ?_
      rcases I.isRound hb with ⟨c, hc, hbc⟩
      exact (idlDCPO_le_iff _ _).mp (hJ ⟨c, principalIdeal_wayBelow_of_mem hc⟩) b
        ((principalIdeal_mem_iff B b c).mpr hbc)

/-- Explicit `Type v` proposition carrying smallness of `WayBelow (idlDCPO B) I J` via
`\label{Idl-way-below-characterisation}`. -/
def IdlWayBelowSmallCarrier {B : AbstractBasis.{v}} (I J : RoundIdeal B) : Type v :=
  PropTrunc
    (Σ b : B.B, Powerset.mem b J.subset × Powerset.subset I.subset (principalIdeal B b).subset)

theorem idlWayBelowSmallCarrier_isProp {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    IsProp (IdlWayBelowSmallCarrier I J) :=
  PropTrunc.isProp _

theorem idlWayBelowSmallCarrier_iff {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    Nonempty (IdlWayBelowSmallCarrier I J) ↔ WayBelow (idlDCPO B) I J := by
  change Nonempty (PropTrunc _) ↔ _
  rw [propTrunc_iff_nonempty, idl_wayBelow_iff_exists_principal]
  constructor
  · rintro ⟨⟨b, wb, hsub⟩⟩
    exact ⟨b, (J.mem_iff_powerset_mem b).mpr ⟨wb⟩,
      (idlDCPO_le_iff_subset I (principalIdeal B b)).mpr ⟨hsub⟩⟩
  · rintro ⟨b, hb, hle⟩
    rcases (J.mem_iff_powerset_mem b).mp hb with ⟨wb⟩
    rcases (idlDCPO_le_iff_subset I (principalIdeal B b)).mp hle with ⟨hsub⟩
    exact ⟨⟨b, wb, hsub⟩⟩

/-- Smallness of the `Prop`-valued way-below relation on `idlDCPO B` (for
`\label{Idl-has-small-basis}`, l. 3507). -/
noncomputable def idl_wayBelow_isSmall {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    IsSmall.{0, v} (PLift (WayBelow (idlDCPO B) I J)) :=
  ⟨IdlWayBelowSmallCarrier I J,
   { toFun := fun w ↦ PLift.up ((idlWayBelowSmallCarrier_iff I J).mp ⟨w⟩)
     invFun := fun h ↦ by
       classical
       exact Classical.choice ((idlWayBelowSmallCarrier_iff I J).mpr h.down)
     left_inv := fun _ ↦ idlWayBelowSmallCarrier_isProp I J _ _
     right_inv := fun ⟨_⟩ ↦ rfl }⟩

/-- Smallness of the truncated `Type`-valued way-below relation `WayBelowTrunc` on `idlDCPO B`
(for `\label{Idl-has-small-basis}`, l. 3507). -/
noncomputable def idl_wayBelowTrunc_isSmall {B : AbstractBasis.{v}} (I J : RoundIdeal B) :
    IsSmall.{v + 1, v} (WayBelowTrunc (idlDCPO B) I J) :=
  ⟨IdlWayBelowSmallCarrier I J,
   { toFun := fun w ↦ by
       have h : Nonempty (WayBelowTrunc (idlDCPO B) I J) :=
         (wayBelow_iff_trunc (idlDCPO B) I J).mp ((idlWayBelowSmallCarrier_iff I J).mp ⟨w⟩)
       exact @Classical.choice (WayBelowTrunc (idlDCPO B) I J) h
     invFun := fun h ↦ by
       have h' : Nonempty (IdlWayBelowSmallCarrier I J) :=
         (idlWayBelowSmallCarrier_iff I J).mpr ((wayBelow_iff_trunc (idlDCPO B) I J).mpr ⟨h⟩)
       exact Classical.choice h'
     left_inv := fun _ ↦ idlWayBelowSmallCarrier_isProp I J _ _
     right_inv := fun _ ↦ wayBelowTrunc_isProp (idlDCPO B) I J _ _ }⟩

/-! ### Reflexive abstract bases and mediating map (Sec. 8.2.1, ll. 3537–3637) -/

/-- Lemma `\label{abstract-basis-if-reflexive}` (Sec. 8.2.1, ll. 3542–3549): any
proposition-valued, transitive, and reflexive relation `rel : B → B → Type v` forms an abstract
`v`-basis. -/
def abstractBasis_of_reflexive {B : Type v} (rel : B → B → Type v)
    (hprop : ∀ x y : B, IsProp (rel x y))
    (htrans : ∀ {x y z : B}, rel x y → rel y z → rel x z)
    (hrefl : ∀ x : B, rel x x) :
    AbstractBasis.{v} where
  B := B
  rel := rel
  isPropRel := fun x y ↦ PLift.up (hprop x y)
  trans := htrans
  nullaryInterp := fun a ↦ ExistsTrunc.mk a (hrefl a)
  binaryInterp := fun {_ _ b} h₁ h₂ ↦ ExistsTrunc.mk b ⟨h₁, h₂, hrefl b⟩

@[simp] theorem abstractBasis_of_reflexive_B {B : Type v} (rel : B → B → Type v)
    (hprop : ∀ x y : B, IsProp (rel x y))
    (htrans : ∀ {x y z : B}, rel x y → rel y z → rel x z)
    (hrefl : ∀ x : B, rel x x) :
    (abstractBasis_of_reflexive rel hprop htrans hrefl).B = B :=
  rfl

@[simp] theorem abstractBasis_of_reflexive_lt {B : Type v} (rel : B → B → Type v)
    (hprop : ∀ x y : B, IsProp (rel x y))
    (htrans : ∀ {x y z : B}, rel x y → rel y z → rel x z)
    (hrefl : ∀ x : B, rel x x) (x y : B) :
    (abstractBasis_of_reflexive rel hprop htrans hrefl).lt x y ↔ Nonempty (rel x y) :=
  Iff.rfl

/-- Lemma `\label{principal-ideal-below-characterisation}` (Sec. 8.2.1, ll. 3551–3558): if `b`
is reflexive (`b ≺ b`), then `b ∈ I ↔ ↓b ⊆ I` for every ideal `I`. -/
theorem principalIdeal_le_iff_mem_of_refl {B : AbstractBasis.{v}} {b : B.B}
    (hb : B.lt b b) (I : RoundIdeal B) :
    I.mem b ↔ (idlDCPO B).Le (principalIdeal B b) I := by
  constructor
  · intro hmem
    exact (idlDCPO_le_iff _ _).mpr fun a ha ↦
      I.lower hmem ((principalIdeal_mem_iff B a b).mp ha)
  · intro hle
    exact (idlDCPO_le_iff _ _).mp hle b ((principalIdeal_mem_iff B b b).mpr hb)

/-- Lemma `\label{principal-ideals-are-compact}` (Sec. 8.2.1, ll. 3560–3571): if `b` is
reflexive, then its principal ideal `↓b` is compact in `idlDCPO B`. -/
theorem principalIdeal_isCompact_of_refl {B : AbstractBasis.{v}} {b : B.B} (hb : B.lt b b) :
    IsCompact (idlDCPO B) (principalIdeal B b) := by
  intro S fam hdir hle
  have hb_sup : ((idlDCPO B).sup fam hdir).mem b :=
    (principalIdeal_le_iff_mem_of_refl hb _).mpr hle
  rcases (idlDCPO_sup_mem fam hdir b).mp hb_sup with ⟨s, hs⟩
  exact ⟨s, (principalIdeal_le_iff_mem_of_refl hb (fam s)).mp hs⟩

/-- Directedness and supremum claim for `\label{Idl-has-small-compact-basis}` (Sec. 8.2.1,
ll. 3573–3582): when `≺` is reflexive, for every ideal `I` the family `(b : B // ↓b ⊆ I) ↦ ↓b`
is directed with supremum `I`. -/
theorem idl_le_principal_family_directed_sup_of_refl {B : AbstractBasis.{v}}
    (hrefl : ∀ b : B.B, B.lt b b) (I : RoundIdeal B) :
    IsDirected (idlDCPO B).toPoset
        (fun p : { b : B.B // (idlDCPO B).Le (principalIdeal B b) I } ↦
          principalIdeal B p.1) ∧
      IsSupremum (idlDCPO B).toPoset
        (fun p : { b : B.B // (idlDCPO B).Le (principalIdeal B b) I } ↦
          principalIdeal B p.1) I := by
  refine ⟨?_, ?_⟩
  · refine (isDirected_iff (idlDCPO B).toPoset).mpr ?_
    rcases I.inhabited with ⟨b₀, hb₀⟩
    refine ⟨⟨⟨b₀, (principalIdeal_le_iff_mem_of_refl (hrefl b₀) I).mp hb₀⟩⟩, ?_⟩
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    have hm₁ := (principalIdeal_le_iff_mem_of_refl (hrefl b₁) I).mpr hb₁
    have hm₂ := (principalIdeal_le_iff_mem_of_refl (hrefl b₂) I).mpr hb₂
    rcases I.semidirected hm₁ hm₂ with ⟨b, hb, h1, h2⟩
    refine ⟨⟨b, (principalIdeal_le_iff_mem_of_refl (hrefl b) I).mp hb⟩,
      principalIdeal_monotone h1, principalIdeal_monotone h2⟩
  · refine ⟨fun p ↦ p.2, fun J hJ ↦ (idlDCPO_le_iff _ _).mpr fun b hb ↦ ?_⟩
    have hle := hJ ⟨b, (principalIdeal_le_iff_mem_of_refl (hrefl b) I).mp hb⟩
    exact (principalIdeal_le_iff_mem_of_refl (hrefl b) J).mpr hle

/-- Directedness of the image family `(b : B // b ∈ I) ↦ f b` for a monotone map `f : B → D`
(Sec. 8.2.1, ll. 3603–3605). -/
theorem idlMediatingMap_directed {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (I : RoundIdeal B) :
    IsDirected D.toPoset (fun p : { b : B.B // I.mem b } ↦ f p.1) := by
  rw [isDirected_iff]
  rcases I.inhabited with ⟨b₀, hb₀⟩
  refine ⟨⟨⟨b₀, hb₀⟩⟩, ?_⟩
  rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  rcases I.semidirected hb₁ hb₂ with ⟨b, hb, h1, h2⟩
  exact ⟨⟨b, hb⟩, hf h1, hf h2⟩

/-- Theorem `\label{Idl-mediating-map}` (Sec. 8.2.1, ll. 3585–3590): the mediating map
`f̄ : Idl_v(B, ≺) → D` induced by a monotone map `f : B → D`, sending `I` to `⊔_{b ∈ I} f b`. -/
def idlMediatingMap {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (I : RoundIdeal B) : D.carrier :=
  D.sup (fun p : { b : B.B // I.mem b } ↦ f p.1) (idlMediatingMap_directed f hf I)

theorem idlMediatingMap_isSupremum {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (I : RoundIdeal B) :
    IsSupremum D.toPoset (fun p : { b : B.B // I.mem b } ↦ f p.1) (idlMediatingMap f hf I) :=
  D.isSup_sup _ (idlMediatingMap_directed f hf I)

theorem le_idlMediatingMap {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    {I : RoundIdeal B} {b : B.B} (hb : I.mem b) :
    D.Le (f b) (idlMediatingMap f hf I) :=
  (idlMediatingMap_isSupremum f hf I).1 ⟨b, hb⟩

theorem idlMediatingMap_le {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    {I : RoundIdeal B} {y : D.carrier} (hy : ∀ b : B.B, I.mem b → D.Le (f b) y) :
    D.Le (idlMediatingMap f hf I) y :=
  (idlMediatingMap_isSupremum f hf I).2 y (fun p ↦ hy p.1 p.2)

/-- Theorem `\label{Idl-mediating-map}` (Sec. 8.2.1, ll. 3585–3621): `idlMediatingMap f hf` is
Scott continuous. -/
theorem idlMediatingMap_scottContinuous {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b)) :
    ScottContinuous (idlDCPO B) D (idlMediatingMap f hf) := by
  intro S fam hdir
  refine ⟨fun s ↦ idlMediatingMap_le f hf fun b hb ↦ ?_, fun y hy ↦ ?_⟩
  · exact le_idlMediatingMap f hf ((idlDCPO_sup_mem fam hdir b).mpr ⟨s, hb⟩)
  · refine idlMediatingMap_le f hf fun b hb ↦ ?_
    rcases (idlDCPO_sup_mem fam hdir b).mp hb with ⟨s, hs⟩
    exact D.le_trans (le_idlMediatingMap f hf hs) (hy s)

/-- Bundled Scott continuous homomorphism `idlMediatingHom f hf : Idl_v(B, ≺) → D`. -/
def idlMediatingHom {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b)) :
    ScottContinuousHom (idlDCPO B) D where
  toFun := idlMediatingMap f hf
  continuous' := PLift.up (idlMediatingMap_scottContinuous f hf)

@[simp] theorem idlMediatingHom_apply {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (I : RoundIdeal B) :
    (idlMediatingHom f hf).toFun I = idlMediatingMap f hf I :=
  rfl

/-- Commutativity of `idlMediatingMap f hf` on principal ideals when `≺` is reflexive
(`\label{Idl-mediating-map}`, ll. 3623–3629). -/
theorem idlMediatingMap_commutes_of_reflexive {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (hrefl : ∀ b : B.B, B.lt b b)
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b)) (b : B.B) :
    idlMediatingMap f hf (principalIdeal B b) = f b := by
  refine D.le_antisymm ?_ ?_
  · exact idlMediatingMap_le f hf fun c hc ↦ hf ((principalIdeal_mem_iff B c b).mp hc)
  · exact le_idlMediatingMap f hf ((principalIdeal_mem_iff B b b).mpr (hrefl b))

/-- Any Scott continuous map `g : Idl_v(B, ≺) → D` agreeing with `f` on principal ideals equals
`idlMediatingHom f hf` (`\label{Idl-mediating-map}`, ll. 3631–3636). -/
theorem idlMediatingMap_eq_of_commutes {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b))
    (g : ScottContinuousHom (idlDCPO B) D)
    (hg : ∀ b : B.B, g.toFun (principalIdeal B b) = f b) :
    g = idlMediatingHom f hf := by
  refine ScottContinuousHom.ext fun (I : RoundIdeal B) ↦ ?_
  obtain ⟨hdir, hsup⟩ := directed_sup_of_principalIdeals I
  have heqI : I = (idlDCPO B).sup (fun p : { b : B.B // I.mem b } ↦ principalIdeal B p.1) hdir :=
    isSupremum_unique (idlDCPO B).toPoset hsup ((idlDCPO B).isSup_sup _ hdir)
  have hsc : IsSupremum D.toPoset (fun p : { b : B.B // I.mem b } ↦ f p.1) (g.toFun I) := by
    have hsup_g := g.continuous (fun p : { b : B.B // I.mem b } ↦ principalIdeal B p.1) hdir
    rw [← heqI] at hsup_g
    refine ⟨fun p ↦ ?_, fun y hy ↦ hsup_g.2 y fun p ↦ ?_⟩
    · have h1 := hsup_g.1 p
      change D.toPoset.Le (g.toFun (principalIdeal B p.1)) (g.toFun I) at h1
      rw [hg p.1] at h1
      exact h1
    · refine hy p |> fun hp ↦ ?_
      change D.toPoset.Le (g.toFun (principalIdeal B p.1)) y
      rw [hg p.1]
      exact hp
  exact isSupremum_unique D.toPoset hsc (idlMediatingMap_isSupremum f hf I)

/-- Theorem `\label{Idl-mediating-map}` (Sec. 8.2.1, ll. 3592–3637): when `≺` is reflexive,
`idlMediatingHom f hf` is the unique Scott continuous map `Idl_v(B, ≺) → D` making
`g (↓b) = f b` hold for all `b : B.B`. -/
theorem idlMediatingMap_unique_of_reflexive {B : AbstractBasis.{v}} {D : DCPO.{v, u, t}}
    (hrefl : ∀ b : B.B, B.lt b b)
    (f : B.B → D.carrier) (hf : ∀ ⦃a b : B.B⦄, B.lt a b → D.Le (f a) (f b)) :
    ∃! g : ScottContinuousHom (idlDCPO B) D,
      ∀ b : B.B, g.toFun (principalIdeal B b) = f b :=
  ⟨idlMediatingHom f hf,
   idlMediatingMap_commutes_of_reflexive hrefl f hf,
   fun g hg ↦ idlMediatingMap_eq_of_commutes f hf g hg⟩

/-! ### The ideal completion of the dyadics (Sec. 8.2, ll. 3745–3779) -/

/-- Proposition `\label{dyadics-form-abstract-basis}` (Sec. 8.2, ll. 3745–3765): the inductive
dyadic rationals `(Dyadic, Dyadic.ltRel)` form an abstract `U_0`-basis. -/
noncomputable def dyadicsAbstractBasis : AbstractBasis.{0} where
  B := Dyadic
  rel := Dyadic.ltRel
  isPropRel := fun x y ↦ PLift.up (Dyadic.ltRel_isProp x y)
  trans := Dyadic.ltRelTrans
  nullaryInterp := fun a ↦
    let hex := dyadics_noEndpoints.exists_below a
    ExistsTrunc.mk (Classical.choose hex) (Dyadic.ltRelOfLt _ _ (Classical.choose_spec hex))
  binaryInterp := fun {a₁ a₂ b} h₁ h₂ ↦
    have hex : ∃ a : Dyadic, Dyadic.lt a₁ a ∧ Dyadic.lt a₂ a ∧ Dyadic.lt a b := by
      rcases dyadics_trichotomy_or a₁ a₂ with h12 | rfl | h21
      · rcases dyadics_dense.exists_between (Dyadic.lt_of_ltRel h₂) with ⟨a, h2a, hab⟩
        exact ⟨a, dyadics_trans h12 h2a, h2a, hab⟩
      · rcases dyadics_dense.exists_between (Dyadic.lt_of_ltRel h₁) with ⟨a, h1a, hab⟩
        exact ⟨a, h1a, h1a, hab⟩
      · rcases dyadics_dense.exists_between (Dyadic.lt_of_ltRel h₁) with ⟨a, h1a, hab⟩
        exact ⟨a, h1a, dyadics_trans h21 h1a, hab⟩
    let a := Classical.choose hex
    have ha := Classical.choose_spec hex
    ExistsTrunc.mk a
      ⟨Dyadic.ltRelOfLt _ _ ha.1, Dyadic.ltRelOfLt _ _ ha.2.1, Dyadic.ltRelOfLt _ _ ha.2.2⟩

@[simp] theorem dyadicsAbstractBasis_B : dyadicsAbstractBasis.B = Dyadic :=
  rfl

@[simp] theorem dyadicsAbstractBasis_lt (x y : Dyadic) :
    dyadicsAbstractBasis.lt x y ↔ Dyadic.lt x y :=
  Iff.rfl

/-- Proposition (Sec. 8.2, ll. 3767–3779): no ideal in `idlDCPO dyadicsAbstractBasis` is
compact. -/
theorem dyadicsIdl_no_compact_elements (I : RoundIdeal dyadicsAbstractBasis) :
    ¬ IsCompact (idlDCPO dyadicsAbstractBasis) I := by
  intro hcomp
  rcases (idl_wayBelow_iff_exists_principal I I).mp hcomp with ⟨x, hx, hIx⟩
  have hxx : (principalIdeal dyadicsAbstractBasis x).mem x :=
    (idlDCPO_le_iff _ _).mp hIx x hx
  rw [principalIdeal_mem_iff] at hxx
  change Dyadic.lt x x at hxx
  exact dyadics_irrefl x hxx

/-- Corollary of `dyadicsIdl_no_compact_elements` (Sec. 8.2, ll. 3770–3771): `Idl_0(𝔻, ≺)` has
no compact elements at all (hence cannot admit algebraicity data). -/
theorem dyadicsIdl_not_exists_compact :
    ¬ ∃ I : RoundIdeal dyadicsAbstractBasis, IsCompact (idlDCPO dyadicsAbstractBasis) I := by
  rintro ⟨I, hI⟩
  exact dyadicsIdl_no_compact_elements I hI

/-- Small-basis approximation property for `Idl_0(𝔻, ≺)` (Sec. 8.2, ll. 3767–3770). -/
theorem dyadicsIdl_principal_family_directed_sup (I : RoundIdeal dyadicsAbstractBasis) :
    IsDirected (idlDCPO dyadicsAbstractBasis).toPoset
        (fun p : { x : Dyadic //
            WayBelow (idlDCPO dyadicsAbstractBasis) (principalIdeal dyadicsAbstractBasis x) I } ↦
          principalIdeal dyadicsAbstractBasis p.1) ∧
      IsSupremum (idlDCPO dyadicsAbstractBasis).toPoset
        (fun p : { x : Dyadic //
            WayBelow (idlDCPO dyadicsAbstractBasis) (principalIdeal dyadicsAbstractBasis x) I } ↦
          principalIdeal dyadicsAbstractBasis p.1) I :=
  idl_wayBelow_principal_family_directed_sup I

/-- Smallness of the way-below relation on `Idl_0(𝔻, ≺)` (Sec. 8.2, ll. 3767–3770). -/
noncomputable def dyadicsIdl_wayBelow_isSmall (I J : RoundIdeal dyadicsAbstractBasis) :
    IsSmall.{0, 0} (PLift (WayBelow (idlDCPO dyadicsAbstractBasis) I J)) :=
  idl_wayBelow_isSmall I J

/-! ### Intended-domain non-vacuity and sharpness benchmarks -/

/-- Non-vacuity on `dyadicsAbstractBasis`: for every dyadic `b`, there exist `a ≺ b` and
`c ≺ a` such that `a ∈ ↓b`, `b ∉ ↓b`, `↓a ≠ ↓b`, `↓a ≤ ↓b`, and `↓c ≪ ↓b` (inhabited via
`dyadics_benchmark_examples`). -/
theorem dyadicsIdl_benchmark_examples :
    ∃ a b c : Dyadic,
      (principalIdeal dyadicsAbstractBasis b).mem a ∧
      ¬ (principalIdeal dyadicsAbstractBasis b).mem b ∧
      principalIdeal dyadicsAbstractBasis a ≠ principalIdeal dyadicsAbstractBasis b ∧
      (idlDCPO dyadicsAbstractBasis).Le
        (principalIdeal dyadicsAbstractBasis a)
        (principalIdeal dyadicsAbstractBasis b) ∧
      WayBelow (idlDCPO dyadicsAbstractBasis)
        (principalIdeal dyadicsAbstractBasis c)
        (principalIdeal dyadicsAbstractBasis b) := by
  have hb_ex : ∃ b : Dyadic, True :=
    (fun (x y : Dyadic) (_ : x ≠ y) ↦ ⟨x, trivial⟩) _ _ dyadics_benchmark_examples.2.2.2
  rcases hb_ex with ⟨b, _⟩
  rcases dyadics_noEndpoints.exists_below b with ⟨a, hab⟩
  rcases dyadics_noEndpoints.exists_below a with ⟨c, hca⟩
  have hmem : (principalIdeal dyadicsAbstractBasis b).mem a :=
    (principalIdeal_mem_iff dyadicsAbstractBasis a b).mpr hab
  have hnmem : ¬ (principalIdeal dyadicsAbstractBasis b).mem b :=
    fun hbb ↦ dyadics_irrefl b ((principalIdeal_mem_iff dyadicsAbstractBasis b b).mp hbb)
  have hne : principalIdeal dyadicsAbstractBasis a ≠ principalIdeal dyadicsAbstractBasis b := by
    intro heq
    have ha_in : (principalIdeal dyadicsAbstractBasis a).mem a := by
      rw [heq]
      exact hmem
    exact dyadics_irrefl a ((principalIdeal_mem_iff dyadicsAbstractBasis a a).mp ha_in)
  have hle : (idlDCPO dyadicsAbstractBasis).Le
      (principalIdeal dyadicsAbstractBasis a)
      (principalIdeal dyadicsAbstractBasis b) :=
    principalIdeal_monotone hab
  have hwb : WayBelow (idlDCPO dyadicsAbstractBasis)
      (principalIdeal dyadicsAbstractBasis c)
      (principalIdeal dyadicsAbstractBasis b) :=
    principalIdeal_wayBelow_of_mem
      ((principalIdeal_mem_iff dyadicsAbstractBasis c b).mpr (dyadics_trans hca hab))
  exact ⟨a, b, c, hmem, hnmem, hne, hle, hwb⟩

/-- Sharpness check for `principalIdeal_le_iff_mem_of_refl`: the reflexivity hypothesis `b ≺ b`
is necessary, since `↓b ⊆ ↓b` holds while `b ∉ ↓b` for every `b : Dyadic` in `Idl_0(𝔻, ≺)`. -/
theorem dyadicsIdl_refl_sharpness (b : Dyadic) :
    (idlDCPO dyadicsAbstractBasis).Le
      (principalIdeal dyadicsAbstractBasis b)
      (principalIdeal dyadicsAbstractBasis b) ∧
    ¬ (principalIdeal dyadicsAbstractBasis b).mem b :=
  ⟨(idlDCPO dyadicsAbstractBasis).le_refl _,
   fun h ↦ dyadics_irrefl b ((principalIdeal_mem_iff _ _ _).mp h)⟩

/-- Concrete reflexive abstract basis on `Bool` (`false ≤ true`) via
`abstractBasis_of_reflexive`, showing compactness of principal ideals and the mediating map to
`omegaDCPO.{0}`. -/
def boolReflAbstractBasis : AbstractBasis.{0} :=
  abstractBasis_of_reflexive
    (fun a b : Bool ↦ ULift (PLift (a = true → b = true)))
    (fun _ _ ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl)
    (fun ⟨⟨hab⟩⟩ ⟨⟨hbc⟩⟩ ↦ ⟨⟨fun h ↦ hbc (hab h)⟩⟩)
    (fun _ ↦ ⟨⟨id⟩⟩)

/-- Non-vacuity of reflexive ideal completion and mediating map on `boolReflAbstractBasis`. -/
theorem boolReflIdl_benchmark_examples :
    IsCompact (idlDCPO boolReflAbstractBasis) (principalIdeal boolReflAbstractBasis false) ∧
    IsCompact (idlDCPO boolReflAbstractBasis) (principalIdeal boolReflAbstractBasis true) ∧
    principalIdeal boolReflAbstractBasis false ≠ principalIdeal boolReflAbstractBasis true ∧
    (∃! g : ScottContinuousHom (idlDCPO boolReflAbstractBasis) omegaDCPO.{0}.toDCPO,
      ∀ b : Bool, g.toFun (principalIdeal boolReflAbstractBasis b) =
        if b then Omega.one else Omega.zero) := by
  have hrefl : ∀ b : Bool, boolReflAbstractBasis.lt b b :=
    fun b ↦ ⟨⟨⟨id⟩⟩⟩
  have hne : principalIdeal boolReflAbstractBasis false ≠
      principalIdeal boolReflAbstractBasis true := by
    intro heq
    have ht : (principalIdeal boolReflAbstractBasis true).mem true :=
      (principalIdeal_mem_iff boolReflAbstractBasis true true).mpr (hrefl true)
    rw [← heq] at ht
    have ht' : boolReflAbstractBasis.lt true false :=
      (principalIdeal_mem_iff boolReflAbstractBasis true false).mp ht
    rcases ht' with ⟨⟨⟨hft⟩⟩⟩
    exact Bool.false_ne_true (hft rfl)
  let f : Bool → omegaDCPO.{0}.toDCPO.carrier := fun b ↦ if b then Omega.one else Omega.zero
  have hf : ∀ ⦃a b : boolReflAbstractBasis.B⦄,
      boolReflAbstractBasis.lt a b → omegaDCPO.{0}.toDCPO.Le (f a) (f b) := by
    rintro (a : Bool) (b : Bool) ⟨⟨⟨hab⟩⟩⟩
    refine (omegaDCPO_le_iff (f a) (f b)).mpr ?_
    cases a <;> cases b
    · exact fun h ↦ h
    · exact fun h ↦ False.elim (Omega.holds_zero h)
    · exact absurd (hab rfl) Bool.false_ne_true
    · exact fun _ ↦ Omega.holds_one_intro
  rcases idlMediatingMap_unique_of_reflexive (B := boolReflAbstractBasis) hrefl f hf with
    ⟨g, hg, huniq⟩
  exact ⟨principalIdeal_isCompact_of_refl (hrefl false),
    principalIdeal_isCompact_of_refl (hrefl true),
    hne, ⟨g, hg, huniq⟩⟩

end
end Papers.arxiv_2407_06956
