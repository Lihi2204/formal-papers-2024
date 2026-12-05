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

public import Papers.arxiv_2407_06956.SmallBases
public import Papers.arxiv_2407_06956.Bilimits

/-!
# Single Step Functions and Exponentials with Small Compact Bases (Sections 9.2.1–9.2.2)

Formalization of single step functions via subsingleton suprema, sup-complete posets and dcpos,
directification of families via finite list joins, and the construction of small compact bases for
exponential dcpos `E^D` from Sections 9.2.1–9.2.2 (`\label{sec:exponentials-with-small-bases}`,
lines 4228–4419) of Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Single step functions** (Sec. 9.2.1, ll. 4258–4337): `singleStepFun`, `singleStepFun_isSup`,
  `singleStepFun_irrel`, `singleStepFun_le_iff`, `singleStepFun_of_le`, `singleStepFun_self`,
  `singleStepFun_of_not_le`, `singleStepFun_scottContinuous`, `singleStepHom`
  (`\label{single-step-function-continuous-if-compact}`), `singleStepHom_le_iff`
  (`\label{above-single-step-function}`), `singleStepHom_isCompact`
  (`\label{single-step-function-is-compact}`).
- **Sup-completeness and finite joins** (Sec. 9.2.2, ll. 4341–4400): `SupComplete`,
  `SupComplete.isProp`, `IsSupComplete`, `isSupComplete_iff_nonempty`,
  `SupComplete.toPointedDCPO`, `FiniteJoins`, `SupComplete.toFiniteJoins`,
  `dcpoExp_supComplete`, `omegaDCPO_supComplete`, `powersetDCPO_supComplete`,
  `SupComplete.ofIso`, `liftingNat_not_isSupComplete` (Sec. 10, l. 4597).
- **Supremum of single step functions and directification** (Sec. 9.2.2, ll. 4347–4394):
  `expStepMap`, `isSup_singleStepHoms_below` (`\label{sup-of-single-step-functions}`),
  `directification` (`\label{directification}`), `directification_singleton`,
  `directification_append`, `directification_isDirected`, `directification_isSupremum_iff`,
  `directification_isCompact` (`\label{directification-is-compact}`).
- **Small compact bases on exponentials** (Sec. 9.2.2, ll. 4396–4418):
  `expDirectifiedBasisMap`, `dcpoExp_smallCompactBasis`, `dcpoExp_hasSmallCompactBasis`
  (`\label{exponential-has-small-compact-basis}`), and non-vacuity benchmark
  `powersetNatExpLiftingNat_benchmark`.

## Source correspondence

- Section 9.2.1 (`Single step functions`, ll. 4241–4338):
  - Single step function `\ssf{d}{e}` (ll. 4258–4274) -> `singleStepFun`.
  - `\label{single-step-function-continuous-if-compact}` (ll. 4277–4303) ->
    `singleStepFun_scottContinuous`, `singleStepHom`.
  - `\label{above-single-step-function}` (ll. 4305–4317) -> `singleStepHom_le_iff`.
  - `\label{single-step-function-is-compact}` (ll. 4319–4337) -> `singleStepHom_isCompact`.
- Section 9.2.2 (`Exponentials with small compact bases`, ll. 4339–4419):
  - `\label{sup-of-single-step-functions}` (ll. 4347–4374) -> `expStepMap`,
    `isSup_singleStepHoms_below`.
  - `\label{directification}` (ll. 4376–4384) -> `FiniteJoins`, `directification`,
    `directification_isDirected`, `directification_isSupremum_iff`.
  - `\label{directification-is-compact}` (ll. 4386–4394) -> `directification_isCompact`.
  - `\label{exponential-has-small-compact-basis}` (ll. 4402–4418) -> `expDirectifiedBasisMap`,
    `dcpoExp_smallCompactBasis`, `dcpoExp_hasSmallCompactBasis`.
- Section 10 (`Concluding remarks`, l. 4597): `\lifting_{U_0}(\Nat)` is not a `U_0`-sup-lattice ->
  `liftingNat_not_isSupComplete`.

## Formalization notes

None. (At l. 4342 the introductory sentence writes `\beta_E : B_E \to D` as a typographical slip
for `\beta_E : B_E \to E`, which is used immediately in `\label{sup-of-single-step-functions}` at
ll. 4350 and 4362–4363.)
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### Section 9.2.1: Single step functions (ll. 4258–4337) -/

/-- Definition (Sec. 9.2.1, ll. 4258–4274): the *single step function* `(d ⇒ e) : D → E` for a
locally small `v`-dcpo `D` and pointed `v`-dcpo `E` maps `x : D` to the supremum in `E` of the
constant-`e` family indexed by the `v`-small subsingleton `(hlD d x).1 ≃ D.LeWitness d x`. -/
noncomputable def singleStepFun {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier)
    (x : D.carrier) : E.toDCPO.carrier :=
  (pointed_dcpo_prop_sup E
    (isProp_equiv_left (hlD d x).2 (D.toPoset.leWitness_isProp d x)) (fun _ ↦ e)).1

/-- Supremum specification of `singleStepFun` over the `Type v` subsingleton `(hlD d x).1`. -/
theorem singleStepFun_isSup_small {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier) (x : D.carrier) :
    IsSupremum E.toDCPO.toPoset (fun _ : (hlD d x).1 ↦ e) (singleStepFun hlD E d e x) :=
  (pointed_dcpo_prop_sup E
    (isProp_equiv_left (hlD d x).2 (D.toPoset.leWitness_isProp d x)) (fun _ ↦ e)).2.down

/-- Supremum specification of `singleStepFun` directly over `D.LeWitness d x`. -/
theorem singleStepFun_isSup {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier) (x : D.carrier) :
    IsSupremum E.toDCPO.toPoset (fun _ : D.LeWitness d x ↦ e) (singleStepFun hlD E d e x) :=
  isSupremum_of_equiv (hlD d x).2 (fun _ ↦ rfl) (singleStepFun_isSup_small hlD E d e x)

/-- `singleStepFun` is independent of the chosen `LocalSmall` witness on `D`. -/
theorem singleStepFun_irrel {D : DCPO.{v, u, t}} (hl₁ hl₂ : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier) (x : D.carrier) :
    singleStepFun hl₁ E d e x = singleStepFun hl₂ E d e x :=
  isSupremum_unique E.toDCPO.toPoset
    (singleStepFun_isSup hl₁ E d e x) (singleStepFun_isSup hl₂ E d e x)

/-- Universal upper-bound characterization of `singleStepFun hlD E d e x`:
`(d ⇒ e)(x) ≤ y` iff `d ≤ x → e ≤ y`. -/
theorem singleStepFun_le_iff {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier)
    (x : D.carrier) (y : E.toDCPO.carrier) :
    E.toDCPO.Le (singleStepFun hlD E d e x) y ↔ (D.Le d x → E.toDCPO.Le e y) :=
  ⟨fun hle hdx ↦
    E.toDCPO.le_trans ((singleStepFun_isSup hlD E d e x).1 (Omega.witnessOfHolds hdx)) hle,
   fun h ↦ (singleStepFun_isSup hlD E d e x).2 y fun w ↦ h (Omega.holdsOfWitness w)⟩

/-- If `d ≤ x`, then `e ≤ (d ⇒ e)(x)`. -/
theorem le_singleStepFun_of_le {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d x : D.carrier} (e : E.toDCPO.carrier)
    (hdx : D.Le d x) : E.toDCPO.Le e (singleStepFun hlD E d e x) :=
  (singleStepFun_isSup hlD E d e x).1 (Omega.witnessOfHolds hdx)

/-- If `d ≤ x`, then `(d ⇒ e)(x) = e`. -/
theorem singleStepFun_of_le {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d x : D.carrier} (e : E.toDCPO.carrier)
    (hdx : D.Le d x) : singleStepFun hlD E d e x = e :=
  E.toDCPO.le_antisymm
    ((singleStepFun_le_iff hlD E d e x e).mpr fun _ ↦ E.toDCPO.le_refl e)
    (le_singleStepFun_of_le hlD E e hdx)

@[simp] theorem singleStepFun_self {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (e : E.toDCPO.carrier) :
    singleStepFun hlD E d e d = e :=
  singleStepFun_of_le hlD E e (D.le_refl d)

/-- If `¬ (d ≤ x)`, then `(d ⇒ e)(x) = ⊥`. -/
theorem singleStepFun_of_not_le {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d x : D.carrier} (e : E.toDCPO.carrier)
    (hndx : ¬ D.Le d x) : singleStepFun hlD E d e x = E.bot :=
  E.toDCPO.le_antisymm
    ((singleStepFun_le_iff hlD E d e x E.bot).mpr fun hdx ↦ False.elim (hndx hdx))
    (E.bot_le _)

/-- Lemma `\label{single-step-function-continuous-if-compact}` (Sec. 9.2.1, ll. 4277–4303):
if `d : D` is compact, then `singleStepFun hlD E d e` is Scott continuous for every `e : E`. -/
theorem singleStepFun_scottContinuous {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d : D.carrier} (hd : IsCompact D d)
    (e : E.toDCPO.carrier) : ScottContinuous D E.toDCPO (singleStepFun hlD E d e) := by
  intro I α hdir
  refine ⟨fun i ↦ (singleStepFun_le_iff hlD E d e (α i) _).mpr fun hdi ↦
      le_singleStepFun_of_le hlD E e (D.le_trans hdi (D.le_sup α hdir i)),
    fun y hy ↦ (singleStepFun_le_iff hlD E d e (D.sup α hdir) y).mpr fun hdsup ↦ ?_⟩
  rcases hd α hdir hdsup with ⟨i, hdi⟩
  exact (singleStepFun_le_iff hlD E d e (α i) y).mp (hy i) hdi

/-- Bundled Scott continuous single step function `(d ⇒ e) : E^D` for compact `d : D`
(`\label{single-step-function-continuous-if-compact}`). -/
noncomputable def singleStepHom {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (hd : IsCompact D d)
    (e : E.toDCPO.carrier) : ScottContinuousHom D E.toDCPO where
  toFun := singleStepFun hlD E d e
  continuous' := PLift.up (singleStepFun_scottContinuous hlD E hd e)

@[simp] theorem singleStepHom_apply {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) (d : D.carrier) (hd : IsCompact D d)
    (e : E.toDCPO.carrier) (x : D.carrier) :
    (singleStepHom hlD E d hd e).toFun x = singleStepFun hlD E d e x := rfl

/-- Lemma `\label{above-single-step-function}` (Sec. 9.2.1, ll. 4305–4317):
a Scott continuous function `f : D → E` is above `(d ⇒ e)` (for compact `d`) iff `e ≤ f(d)`. -/
theorem singleStepHom_le_iff {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d : D.carrier} (hd : IsCompact D d)
    (e : E.toDCPO.carrier) (f : ScottContinuousHom D E.toDCPO) :
    (dcpoExp D E.toDCPO).Le (singleStepHom hlD E d hd e) f ↔ E.toDCPO.Le e (f.toFun d) := by
  constructor
  · intro hle
    have hd_le := (dcpoExp_le_iff _ _).mp hle d
    simpa only [singleStepHom_apply, singleStepFun_self] using hd_le
  · intro hef
    refine (dcpoExp_le_iff _ _).mpr fun x ↦ ?_
    rw [singleStepHom_apply, singleStepFun_le_iff]
    exact fun hdx ↦ E.toDCPO.le_trans hef (f.monotone hdx)

/-- Lemma `\label{single-step-function-is-compact}` (Sec. 9.2.1, ll. 4319–4337):
if `d : D` and `e : E` are compact, then `(d ⇒ e)` is compact in `dcpoExp D E.toDCPO`. -/
theorem singleStepHom_isCompact {D : DCPO.{v, u, t}} (hlD : LocalSmall.{v, u, t} D)
    (E : PointedDCPO.{v, u', t'}) {d : D.carrier} (hd : IsCompact D d)
    {e : E.toDCPO.carrier} (he : IsCompact E.toDCPO e) :
    IsCompact (dcpoExp D E.toDCPO) (singleStepHom hlD E d hd e) := by
  intro I α hdir hle
  have he_sup : E.toDCPO.Le e (((dcpoExp D E.toDCPO).sup α hdir).toFun d) :=
    (singleStepHom_le_iff hlD E hd e _).mp hle
  rw [dcpoExp_sup_apply α hdir d] at he_sup
  rcases he (fun i ↦ (α i).toFun d) (dcpoExp_coord_isDirected α hdir d) he_sup with ⟨i, hi⟩
  exact ⟨i, (singleStepHom_le_iff hlD E hd e (α i)).mpr hi⟩

/-! ### Sup-completeness and finite joins (Sec. 9.2.2, ll. 4341–4400) -/

/-- `v`-sup-completeness of a poset `P` (Sec. 9.2, ll. 4235–4236, 4342–4344): existence of suprema
for all (not necessarily directed) families indexed by types in `Type v`. By antisymmetry of `P`,
this structure is a proposition (`SupComplete.isProp`). -/
structure SupComplete (P : Poset.{u, t}) : Type (max (v + 1) u) where
  /-- Supremum operator on arbitrary `Type v`-indexed families. -/
  allSup : (I : Type v) → (α : I → P.carrier) → P.carrier
  /-- Least-upper-bound witness for `allSup`. -/
  isSupAllSup : ∀ (I : Type v) (α : I → P.carrier), PLift (IsSupremum P α (allSup I α))

/-- Supremum `⊔ α` of an arbitrary `Type v`-family in a `v`-sup-complete poset. -/
def SupComplete.sup {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) {I : Type v}
    (α : I → P.carrier) : P.carrier :=
  S.allSup I α

theorem SupComplete.isSup_sup {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) {I : Type v}
    (α : I → P.carrier) : IsSupremum P α (S.sup α) :=
  (S.isSupAllSup I α).down

theorem SupComplete.le_sup {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) {I : Type v}
    (α : I → P.carrier) (i : I) : P.Le (α i) (S.sup α) :=
  (S.isSup_sup α).1 i

theorem SupComplete.sup_le {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) {I : Type v}
    {α : I → P.carrier} {y : P.carrier} (hy : IsUpperBound P α y) : P.Le (S.sup α) y :=
  (S.isSup_sup α).2 y hy

@[ext]
theorem SupComplete.ext {P : Poset.{u, t}} {S₁ S₂ : SupComplete.{v, u, t} P} : S₁ = S₂ := by
  have hfn : S₁.allSup = S₂.allSup := funext fun I ↦ funext fun α ↦
    isSupremum_unique P (S₁.isSup_sup α) (S₂.isSup_sup α)
  rcases S₁ with ⟨a₁, p₁⟩
  rcases S₂ with ⟨a₂, p₂⟩
  dsimp at hfn
  subst hfn
  have hp : p₁ = p₂ := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hp
  rfl

/-- `SupComplete.{v, u, t} P` is a proposition (`IsProp`). -/
theorem SupComplete.isProp (P : Poset.{u, t}) : IsProp (SupComplete.{v, u, t} P) :=
  fun _ _ ↦ SupComplete.ext

/-- `Prop`-valued predicate asserting that `P` admits suprema for all `Type v`-indexed families. -/
def IsSupComplete (P : Poset.{u, t}) : Prop :=
  ∀ {I : Type v} (α : I → P.carrier), ∃ x : P.carrier, IsSupremum P α x

theorem isSupComplete_iff_nonempty (P : Poset.{u, t}) :
    IsSupComplete.{v, u, t} P ↔ Nonempty (SupComplete.{v, u, t} P) := by
  constructor
  · intro h
    classical
    exact ⟨{ allSup := fun _ α ↦ Classical.choose (h α)
             isSupAllSup := fun _ α ↦ PLift.up (Classical.choose_spec (h α)) }⟩
  · rintro ⟨S⟩ _ α
    exact ⟨S.sup α, S.isSup_sup α⟩

/-- Extract `SupComplete` from `IsSupComplete`. -/
noncomputable def SupComplete.ofIsSupComplete {P : Poset.{u, t}}
    (h : IsSupComplete.{v, u, t} P) : SupComplete.{v, u, t} P :=
  Classical.choice ((isSupComplete_iff_nonempty P).mp h)

/-- Every `SupComplete` witness yields `IsSupComplete`. -/
theorem SupComplete.isSupComplete {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) :
    IsSupComplete.{v, u, t} P :=
  fun α ↦ ⟨S.sup α, S.isSup_sup α⟩

/-- Least element `⊥ := ⊔ (ZeroU.{v} → P)` of a `v`-sup-complete poset. -/
def SupComplete.bot {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) : P.carrier :=
  S.sup (fun z : ZeroU.{v} ↦ PEmpty.elim z)

theorem SupComplete.bot_le {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) (x : P.carrier) :
    P.Le S.bot x :=
  S.sup_le fun z ↦ PEmpty.elim z

/-- Equip a `v`-dcpo `E` whose underlying poset is `v`-sup-complete with its canonical
`PointedDCPO` structure, preserving `toDCPO = E` definitionally. -/
def SupComplete.toPointedDCPO {E : DCPO.{v, u, t}} (S : SupComplete.{v, u, t} E.toPoset) :
    PointedDCPO.{v, u, t} where
  toDCPO := E
  bot := S.bot
  botLe := fun x ↦ Omega.witnessOfHolds (S.bot_le x)

@[simp] theorem SupComplete.toPointedDCPO_toDCPO {E : DCPO.{v, u, t}}
    (S : SupComplete.{v, u, t} E.toPoset) : S.toPointedDCPO.toDCPO = E := rfl

@[simp] theorem SupComplete.toPointedDCPO_bot {E : DCPO.{v, u, t}}
    (S : SupComplete.{v, u, t} E.toPoset) : S.toPointedDCPO.bot = S.bot := rfl

/-- Finite join structure (least element `bot` and binary join `join`) on a poset `P`
(Sec. 9.2.2, l. 4377). -/
structure FiniteJoins (P : Poset.{u, t}) : Type (max 1 u) where
  /-- Least element (nullary join) `⊥` of `P`. -/
  bot : P.carrier
  /-- Witness that `bot ≤ x` for all `x`. -/
  botLe' : ∀ x : P.carrier, PLift (P.Le bot x)
  /-- Binary join `x ∨ y` on `P`. -/
  join : P.carrier → P.carrier → P.carrier
  /-- Least-upper-bound specification of `join x y`. -/
  isBinaryJoin' : ∀ x y : P.carrier, PLift (IsBinaryJoin P x y (join x y))

theorem FiniteJoins.bot_le {P : Poset.{u, t}} (J : FiniteJoins P) (x : P.carrier) :
    P.Le J.bot x := (J.botLe' x).down

theorem FiniteJoins.isBinaryJoin {P : Poset.{u, t}} (J : FiniteJoins P) (x y : P.carrier) :
    IsBinaryJoin P x y (J.join x y) := (J.isBinaryJoin' x y).down

theorem FiniteJoins.le_join_left {P : Poset.{u, t}} (J : FiniteJoins P) (x y : P.carrier) :
    P.Le x (J.join x y) := (J.isBinaryJoin x y).1

theorem FiniteJoins.le_join_right {P : Poset.{u, t}} (J : FiniteJoins P) (x y : P.carrier) :
    P.Le y (J.join x y) := (J.isBinaryJoin x y).2.1

theorem FiniteJoins.join_le {P : Poset.{u, t}} (J : FiniteJoins P) {x y z : P.carrier}
    (hx : P.Le x z) (hy : P.Le y z) : P.Le (J.join x y) z :=
  (J.isBinaryJoin x y).2.2 z hx hy

theorem FiniteJoins.join_le_iff {P : Poset.{u, t}} (J : FiniteJoins P)
    (x y z : P.carrier) :
    P.Le (J.join x y) z ↔ P.Le x z ∧ P.Le y z :=
  ⟨fun h ↦ ⟨P.le_trans (J.le_join_left x y) h, P.le_trans (J.le_join_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ J.join_le hx hy⟩

@[simp] theorem FiniteJoins.join_bot {P : Poset.{u, t}} (J : FiniteJoins P) (x : P.carrier) :
    J.join x J.bot = x :=
  P.le_antisymm (J.join_le (P.le_refl x) (J.bot_le x)) (J.le_join_left x J.bot)

@[simp] theorem FiniteJoins.bot_join {P : Poset.{u, t}} (J : FiniteJoins P) (x : P.carrier) :
    J.join J.bot x = x :=
  P.le_antisymm (J.join_le (J.bot_le x) (P.le_refl x)) (J.le_join_right J.bot x)

/-- Every `v`-sup-complete poset admits finite joins via `ZeroU.{v}` and `TwoU.{v}`. -/
def SupComplete.toFiniteJoins {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) : FiniteJoins P where
  bot := S.bot
  botLe' x := PLift.up (S.bot_le x)
  join x y := S.sup (fun b : TwoU.{v} ↦ if b.1 then y else x)
  isBinaryJoin' x y := PLift.up (by
    let pair : TwoU.{v} → P.carrier := fun b ↦ if b.1 then y else x
    exact ⟨S.le_sup pair TwoU.zero, S.le_sup pair TwoU.one, fun w hxw hyw ↦ S.sup_le fun b ↦ by
      rcases TwoU.eq_zero_or_one b with rfl | rfl
      · exact hxw
      · exact hyw⟩)

@[simp] theorem SupComplete.toFiniteJoins_bot {P : Poset.{u, t}} (S : SupComplete.{v, u, t} P) :
    S.toFiniteJoins.bot = S.bot := rfl

/-- Pointwise `v`-sup-completeness of `dcpoExp D E` when `E` is `v`-sup-complete
(Sec. 9.2.2, ll. 4399–4400). -/
def dcpoExp_supComplete (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}}
    (hE : SupComplete.{v, u', t'} E.toPoset) :
    SupComplete.{v, max 1 u u', max u t'} (dcpoExp D E).toPoset where
  allSup _ α :=
    { toFun := fun x ↦ hE.sup (fun i ↦ (α i).toFun x)
      continuous' := PLift.up (fun β hβ ↦
        ⟨fun j ↦ hE.sup_le fun i ↦
            E.le_trans ((α i).monotone (D.le_sup β hβ j))
              (hE.le_sup (fun k ↦ (α k).toFun (D.sup β hβ)) i),
         fun y hy ↦ hE.sup_le fun i ↦
            ((α i).continuous β hβ).2 y fun j ↦
              E.le_trans (hE.le_sup (fun k ↦ (α k).toFun (β j)) i) (hy j)⟩) }
  isSupAllSup _ α := PLift.up
    (dcpoExp_isSup_of_coord α _ fun x ↦ hE.isSup_sup (fun i ↦ (α i).toFun x))

@[simp] theorem dcpoExp_supComplete_apply (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}}
    (hE : SupComplete.{v, u', t'} E.toPoset) {I : Type v}
    (α : I → ScottContinuousHom D E) (x : D.carrier) :
    ((dcpoExp_supComplete D hE).sup α).toFun x = hE.sup (fun i ↦ (α i).toFun x) := rfl

/-- `omegaDCPO.{v}` is `v`-sup-complete (`\label{Omega-as-pointed-dcpo}`). -/
noncomputable def omegaDCPO_supComplete :
    SupComplete.{v, v + 1, v} omegaDCPO.{v}.toDCPO.toPoset where
  allSup _ α := Omega.exists α
  isSupAllSup _ α := PLift.up (omegaDCPO_hasAllSups α)

/-- `powersetDCPO.{v, u} X` is `v`-sup-complete (`\label{powersets-as-pointed-dcpos}`). -/
noncomputable def powersetDCPO_supComplete (X : Type u) :
    SupComplete.{v, max u (v + 1), max u v} (powersetDCPO.{v, u} X).toDCPO.toPoset where
  allSup _ α := Powerset.iUnion α
  isSupAllSup _ α := PLift.up (powersetDCPO_hasAllSups α)

/-- Transfer `SupComplete` across a `DCPOIso`. -/
def SupComplete.ofIso {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (φ : DCPOIso D E) (hE : SupComplete.{v, u', t'} E.toPoset) :
    SupComplete.{v, u, t} D.toPoset where
  allSup _ α := φ.invHom.toFun (hE.sup (fun i ↦ φ.toHom.toFun (α i)))
  isSupAllSup _ α := PLift.up
    ⟨fun i ↦ by
      have h := φ.invHom.monotone (hE.le_sup (fun j ↦ φ.toHom.toFun (α j)) i)
      rwa [(φ.leftInv (α i)).down] at h,
     fun y hy ↦ by
      have h := φ.invHom.monotone
        (hE.sup_le (y := φ.toHom.toFun y) fun i ↦ φ.toHom.monotone (hy i))
      rwa [(φ.leftInv y).down] at h⟩

/-- Concluding Remarks (Sec. 10, l. 4597): `liftingDCPO.{0, 0} Nat` is *not* `U_0`-sup-complete
(no upper bound exists for `η(0)` and `η(1)`). -/
theorem liftingNat_not_isSupComplete :
    ¬ IsSupComplete.{0, 1, 0} (liftingDCPO.{0, 0} Nat).toDCPO.toPoset := by
  classical
  intro hSup
  let fam : Bool → Lifting.{0, 0} Nat := fun b ↦
    if b then Lifting.eta (0 : Nat) else Lifting.eta (1 : Nat)
  rcases hSup fam with ⟨u, hu, _⟩
  have hdom0 : (Lifting.eta.{0, 0} (0 : Nat)).dom.Holds := by
    rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro
  have hdom1 : (Lifting.eta.{0, 0} (1 : Nat)).dom.Holds := by
    rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro
  have h0 : Lifting.eta.{0, 0} (0 : Nat) = u := liftingPoset_le_iff_eq.mp (hu true) hdom0
  have h1 : Lifting.eta.{0, 0} (1 : Nat) = u := liftingPoset_le_iff_eq.mp (hu false) hdom1
  have heq : Lifting.eta.{0, 0} (0 : Nat) = Lifting.eta.{0, 0} (1 : Nat) := h0.trans h1.symm
  let proj : Lifting.{0, 0} Nat → Nat := fun a ↦
    if h : a.dom.Holds then a.val (Omega.witnessOfHolds h) else 0
  have hp0 : proj (Lifting.eta.{0, 0} (0 : Nat)) = 0 := dite_eq_left hdom0
  have hp1 : proj (Lifting.eta.{0, 0} (1 : Nat)) = 1 := dite_eq_left hdom1
  exact Nat.zero_ne_one (hp0.symm.trans ((congrArg proj heq).trans hp1))

/-! ### Section 9.2.2: Directification and small compact bases on exponentials (ll. 4347–4418) -/

/-- The single-step-function map `σ : κ_D.idx × κ_E.idx → E^D` sending `(b, c)` to
`(κ_D b ⇒ κ_E c)` (Sec. 9.2.2, ll. 4396–4397). -/
noncomputable def expStepMap {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset)
    (bc : κ_D.idx × κ_E.idx) : (dcpoExp D E).carrier :=
  singleStepHom κ_D.toLocalSmall hE.toPointedDCPO (κ_D.toFun bc.1) (κ_D.isCompact bc.1)
    (κ_E.toFun bc.2)

theorem expStepMap_le_iff {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset)
    (bc : κ_D.idx × κ_E.idx) (f : ScottContinuousHom D E) :
    (dcpoExp D E).Le (expStepMap κ_D κ_E hE bc) f ↔
      E.Le (κ_E.toFun bc.2) (f.toFun (κ_D.toFun bc.1)) :=
  singleStepHom_le_iff κ_D.toLocalSmall hE.toPointedDCPO (κ_D.isCompact bc.1) (κ_E.toFun bc.2) f

/-- Every `expStepMap κ_D κ_E hE bc` is compact in `dcpoExp D E`. -/
theorem expStepMap_isCompact {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) (bc : κ_D.idx × κ_E.idx) :
    IsCompact (dcpoExp D E) (expStepMap κ_D κ_E hE bc) :=
  singleStepHom_isCompact κ_D.toLocalSmall hE.toPointedDCPO
    (κ_D.isCompact bc.1) (κ_E.isCompact bc.2)

/-- Lemma `\label{sup-of-single-step-functions}` (Sec. 9.2.2, ll. 4347–4374):
if `E` is `v`-sup-complete and `κ_D, κ_E` are small compact bases for `D, E`, then every Scott
continuous map `f : D → E` is the supremum of the single step functions `(κ_D b ⇒ κ_E c)` below
`f`. -/
theorem isSup_singleStepHoms_below {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) (f : ScottContinuousHom D E) :
    IsSupremum (dcpoExp D E).toPoset
      (fun p : (Σ bc : κ_D.idx × κ_E.idx, PLift ((dcpoExp D E).Le (expStepMap κ_D κ_E hE bc) f)) ↦
        expStepMap κ_D κ_E hE p.1) f := by
  refine ⟨fun p ↦ p.2.down, fun g hg ↦ ?_⟩
  refine (κ_D.toSmallBasis.dcpoExp_le_iff_basis f g).mpr fun b ↦ ?_
  refine (κ_E.isSup (f.toFun (κ_D.toFun b))).2 (g.toFun (κ_D.toFun b)) ?_
  rintro ⟨c, ⟨hc⟩⟩
  have hstep_f : (dcpoExp D E).Le (expStepMap κ_D κ_E hE (b, c)) f :=
    (expStepMap_le_iff κ_D κ_E hE (b, c) f).mpr hc
  exact (expStepMap_le_iff κ_D κ_E hE (b, c) g).mp (hg ⟨(b, c), PLift.up hstep_f⟩)

/-- Definition `\label{directification}` (Sec. 9.2.2, ll. 4376–4384):
in a poset `P` with finite joins `J`, the *directification* `ᾱ : List I → P` of a family
`α : I → P` maps each finite list to the join of its elements. -/
def directification {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) : List I → P.carrier
  | [] => J.bot
  | i :: l => J.join (α i) (directification J α l)

@[simp] theorem directification_nil {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) : directification J α [] = J.bot := rfl

@[simp] theorem directification_cons {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (i : I) (l : List I) :
    directification J α (i :: l) = J.join (α i) (directification J α l) := rfl

theorem directification_singleton {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (i : I) :
    directification J α [i] = α i := by
  simp only [directification_cons, directification_nil, FiniteJoins.join_bot]

/-- Upper-bound characterization of `directification J α l`:
`directification J α l ≤ y` iff `α i ≤ y` for every `i ∈ l`. -/
theorem directification_le_iff {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (l : List I) (y : P.carrier) :
    P.Le (directification J α l) y ↔ ∀ i ∈ l, P.Le (α i) y := by
  induction l with
  | nil =>
    simp only [directification_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    exact J.bot_le y
  | cons a l ih =>
    simp only [directification_cons, J.join_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- `directification J α (l₁ ++ l₂)` is the binary join of `directification J α l₁` and
`directification J α l₂`. -/
theorem directification_append_isBinaryJoin {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (l₁ l₂ : List I) :
    IsBinaryJoin P (directification J α l₁) (directification J α l₂)
      (directification J α (l₁ ++ l₂)) := by
  refine ⟨?_, ?_, fun w hw₁ hw₂ ↦ ?_⟩
  · rw [directification_le_iff]
    intro i hi
    have hall := (directification_le_iff J α (l₁ ++ l₂) _).mp (P.le_refl _)
    exact hall i (List.mem_append_left l₂ hi)
  · rw [directification_le_iff]
    intro i hi
    have hall := (directification_le_iff J α (l₁ ++ l₂) _).mp (P.le_refl _)
    exact hall i (List.mem_append_right l₁ hi)
  · rw [directification_le_iff]
    intro i hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · exact (directification_le_iff J α l₁ w).mp hw₁ i h₁
    · exact (directification_le_iff J α l₂ w).mp hw₂ i h₂

/-- `directification` distributes over list append via `J.join`. -/
theorem directification_append {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (l₁ l₂ : List I) :
    directification J α (l₁ ++ l₂) = J.join (directification J α l₁) (directification J α l₂) := by
  have hb₁ := directification_append_isBinaryJoin J α l₁ l₂
  have hb₂ := J.isBinaryJoin (directification J α l₁) (directification J α l₂)
  exact P.le_antisymm (hb₁.2.2 _ hb₂.1 hb₂.2.1) (hb₂.2.2 _ hb₁.1 hb₁.2.1)

/-- `directification J α` is always a directed family (`\label{directification}`, ll. 4381–4383). -/
theorem directification_isDirected {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) : IsDirected P (directification J α) := by
  refine (isDirected_iff P).mpr ⟨⟨[]⟩, fun l₁ l₂ ↦ ⟨l₁ ++ l₂, ?_, ?_⟩⟩
  · exact (directification_append_isBinaryJoin J α l₁ l₂).1
  · exact (directification_append_isBinaryJoin J α l₁ l₂).2.1

/-- `directification J α` has the exact same suprema as `α` (`\label{directification}`, l. 4381). -/
theorem directification_isSupremum_iff {P : Poset.{u, t}} (J : FiniteJoins P) {I : Type*}
    (α : I → P.carrier) (x : P.carrier) :
    IsSupremum P (directification J α) x ↔ IsSupremum P α x := by
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨fun i ↦ ?_, fun y hy ↦ hleast y fun l ↦ (directification_le_iff J α l y).mpr
      fun i _ ↦ hy i⟩
    simpa only [directification_singleton] using hub [i]
  · rintro ⟨hub, hleast⟩
    refine ⟨fun l ↦ (directification_le_iff J α l x).mpr fun i _ ↦ hub i,
      fun y hy ↦ hleast y fun i ↦ ?_⟩
    simpa only [directification_singleton] using hy [i]

/-- Compactness of `directification` in any pointed `v`-dcpo equipped with compatible `FiniteJoins`.
-/
theorem directification_isCompact_of_pointed {D : PointedDCPO.{v, u, t}}
    (J : FiniteJoins D.toDCPO.toPoset) (hbot : J.bot = D.bot) {I : Type*}
    (α : I → D.toDCPO.carrier) (hc : ∀ i : I, IsCompact D.toDCPO (α i)) (l : List I) :
    IsCompact D.toDCPO (directification J α l) := by
  induction l with
  | nil =>
    rw [directification_nil, hbot]
    exact bot_isCompact D
  | cons i l ih =>
    exact binaryJoin_isCompact (hc i) ih (J.isBinaryJoin (α i) (directification J α l))

/-- Lemma `\label{directification-is-compact}` (Sec. 9.2.2, ll. 4386–4394):
if each element of `α : I → D` into a `v`-sup-complete dcpo `D` is compact, then every element
of its directification is compact. -/
theorem directification_isCompact {D : DCPO.{v, u, t}} (hD : SupComplete.{v, u, t} D.toPoset)
    {I : Type*} (α : I → D.carrier) (hc : ∀ i : I, IsCompact D (α i)) (l : List I) :
    IsCompact D (directification hD.toFiniteJoins α l) :=
  directification_isCompact_of_pointed (D := hD.toPointedDCPO) hD.toFiniteJoins rfl α hc l

/-- Directified basis map `β : List (κ_D.idx × κ_E.idx) → E^D` for the exponential `dcpoExp D E`
(Sec. 9.2.2, l. 4398). -/
noncomputable def expDirectifiedBasisMap {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) :
    List (κ_D.idx × κ_E.idx) → (dcpoExp D E).carrier :=
  directification (dcpoExp_supComplete D hE).toFiniteJoins (expStepMap κ_D κ_E hE)

/-- Theorem `\label{exponential-has-small-compact-basis}` (Sec. 9.2.2, ll. 4402–4418):
if `D` and `E` have specified small compact bases `κ_D` and `κ_E` and `E` is `v`-sup-complete,
then `expDirectifiedBasisMap κ_D κ_E hE` forms a `SmallCompactBasis` for `dcpoExp D E`. -/
noncomputable def dcpoExp_smallCompactBasis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) :
    SmallCompactBasis (dcpoExp D E) :=
  let J := (dcpoExp_supComplete D hE).toFiniteJoins
  let σ := expStepMap κ_D κ_E hE
  let β := expDirectifiedBasisMap κ_D κ_E hE
  let hlExp : LocalSmall (dcpoExp D E) := κ_D.toSmallBasis.dcpoExp_locallySmall κ_E.toLocalSmall
  { idx := List (κ_D.idx × κ_E.idx)
    toFun := β
    compact' := fun l ↦ PLift.up
      (directification_isCompact (dcpoExp_supComplete D hE) σ
        (expStepMap_isCompact κ_D κ_E hE) l)
    directed' := fun f ↦ PLift.up (by
      refine (isDirected_iff (dcpoExp D E).toPoset).mpr
        ⟨⟨⟨[], PLift.up (J.bot_le f)⟩⟩, ?_⟩
      rintro ⟨l₁, ⟨hl₁⟩⟩ ⟨l₂, ⟨hl₂⟩⟩
      have hb := directification_append_isBinaryJoin J σ l₁ l₂
      exact ⟨⟨l₁ ++ l₂, PLift.up (hb.2.2 f hl₁ hl₂)⟩, hb.1, hb.2.1⟩)
    isSup' := fun f ↦ PLift.up ⟨fun p ↦ p.2.down, fun g hg ↦
      (isSup_singleStepHoms_below κ_D κ_E hE f).2 g fun ⟨bc, ⟨hbc⟩⟩ ↦ by
        have hsing_eq : β [bc] = σ bc := directification_singleton J σ bc
        have hsing : (dcpoExp D E).Le (β [bc]) f := hsing_eq.symm ▸ hbc
        have hg_sing : (dcpoExp D E).toPoset.Le (β [bc]) g := hg ⟨[bc], PLift.up hsing⟩
        rwa [hsing_eq] at hg_sing⟩
    leSmall := fun f l ↦ hlExp (β l) f }

@[simp] theorem dcpoExp_smallCompactBasis_idx {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) :
    (dcpoExp_smallCompactBasis κ_D κ_E hE).idx = List (κ_D.idx × κ_E.idx) := rfl

@[simp] theorem dcpoExp_smallCompactBasis_toFun {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (κ_D : SmallCompactBasis D) (κ_E : SmallCompactBasis E)
    (hE : SupComplete.{v, u', t'} E.toPoset) :
    (dcpoExp_smallCompactBasis κ_D κ_E hE).toFun = expDirectifiedBasisMap κ_D κ_E hE := rfl

/-- Unspecified (`Prop`-valued) form of Theorem `\label{exponential-has-small-compact-basis}`:
if `D` and `E` have unspecified small compact bases and `E` is `v`-sup-complete, then `dcpoExp D E`
has an unspecified small compact basis (and in particular is algebraic). -/
theorem dcpoExp_hasSmallCompactBasis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : HasSmallCompactBasis D) (hE : HasSmallCompactBasis E)
    (hSup : IsSupComplete.{v, u', t'} E.toPoset) :
    HasSmallCompactBasis (dcpoExp D E) := by
  rcases (hasSmallCompactBasis_iff_nonempty D).mp hD with ⟨κ_D⟩
  rcases (hasSmallCompactBasis_iff_nonempty E).mp hE with ⟨κ_E⟩
  exact (dcpoExp_smallCompactBasis κ_D κ_E (SupComplete.ofIsSupComplete hSup)).hasSmallCompactBasis

/-! ### Concrete intended-domain non-vacuity benchmark -/

/-- Non-vacuity benchmark on the exponential from `liftingDCPO.{0, 0} Nat` to
`powersetDCPO.{0, 0} Nat` (domain `ℒ_{U_0}(ℕ)` is *not* `U_0`-sup-complete by
`liftingNat_not_isSupComplete`, while codomain `𝒫_{U_0}(ℕ)` is `U_0`-sup-complete):
`dcpoExp_smallCompactBasis` equips the exponential with a small compact basis containing distinct
non-trivial compact single-step functions. -/
theorem powersetNatExpLiftingNat_benchmark :
    let D := (liftingDCPO.{0, 0} Nat).toDCPO
    let E := (powersetDCPO.{0, 0} Nat).toDCPO
    let κ := dcpoExp_smallCompactBasis
      (liftingDCPO_smallCompactBasis.{0} Nat)
      (powersetDCPO_smallCompactBasis.{0} Nat)
      (powersetDCPO_supComplete.{0, 0} Nat)
    ¬ IsSupComplete.{0, 1, 0} D.toPoset ∧
    IsAlgebraic (dcpoExp D E) ∧
    ∃ (l₁ l₂ : κ.idx),
      κ.toFun l₁ ≠ κ.toFun l₂ ∧
      IsCompact (dcpoExp D E) (κ.toFun l₁) ∧
      IsCompact (dcpoExp D E) (κ.toFun l₂) := by
  let D := (liftingDCPO.{0, 0} Nat).toDCPO
  let E := (powersetDCPO.{0, 0} Nat).toDCPO
  let κD := liftingDCPO_smallCompactBasis.{0} Nat
  let κE := powersetDCPO_smallCompactBasis.{0} Nat
  let hE := powersetDCPO_supComplete.{0, 0} Nat
  let κ := dcpoExp_smallCompactBasis κD κE hE
  let bc₁ : κD.idx × κE.idx := (Sum.inr (0 : Nat), [(0 : Nat)])
  let bc₂ : κD.idx × κE.idx := (Sum.inr (0 : Nat), [(1 : Nat)])
  let l₁ : κ.idx := [bc₁]
  let l₂ : κ.idx := [bc₂]
  refine ⟨liftingNat_not_isSupComplete, κ.hasSmallCompactBasis.isAlgebraic, l₁, l₂, ?_,
    κ.isCompact l₁, κ.isCompact l₂⟩
  intro heq
  have happ : (κ.toFun l₁).toFun (Lifting.eta (0 : Nat)) =
      (κ.toFun l₂).toFun (Lifting.eta (0 : Nat)) :=
    congrArg (fun f ↦ f.toFun (Lifting.eta (0 : Nat))) heq
  have h1 : (κ.toFun l₁).toFun (Lifting.eta (0 : Nat)) = listToPowerset.{0, 0} [(0 : Nat)] := by
    have hsing : κ.toFun l₁ = expStepMap κD κE hE bc₁ :=
      directification_singleton (dcpoExp_supComplete D hE).toFiniteJoins (expStepMap κD κE hE) bc₁
    rw [hsing]
    exact singleStepFun_self κD.toLocalSmall hE.toPointedDCPO (Lifting.eta (0 : Nat))
      (listToPowerset.{0, 0} [(0 : Nat)])
  have h2 : (κ.toFun l₂).toFun (Lifting.eta (0 : Nat)) = listToPowerset.{0, 0} [(1 : Nat)] := by
    have hsing : κ.toFun l₂ = expStepMap κD κE hE bc₂ :=
      directification_singleton (dcpoExp_supComplete D hE).toFiniteJoins (expStepMap κD κE hE) bc₂
    rw [hsing]
    exact singleStepFun_self κD.toLocalSmall hE.toPointedDCPO (Lifting.eta (0 : Nat))
      (listToPowerset.{0, 0} [(1 : Nat)])
  have h01 : listToPowerset.{0, 0} [(0 : Nat)] = listToPowerset.{0, 0} [(1 : Nat)] :=
    h1.symm.trans (happ.trans h2)
  have hmem0 : ((listToPowerset.{0, 0} [(0 : Nat)]).eval 0).Holds :=
    (listToPowerset_holds [0] 0).mpr (List.mem_singleton.mpr rfl)
  rw [h01, listToPowerset_holds, List.mem_singleton] at hmem0
  exact Nat.zero_ne_one hmem0

end
end Papers.arxiv_2407_06956
