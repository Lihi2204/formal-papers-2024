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

public import Papers.arxiv_2407_06956.Continuity
public import Mathlib.SetTheory.Ordinal.Family

/-!
# Small Bases and Small Compact Bases (Section 7)

Formalization of Section 7 (`\label{sec:small-bases}`, lines 2703–3342) of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

## Main declarations

- **Small bases and continuity** (Sec. 7.1, ll. 2739–2919): `SmallBasis`, `SmallBasis.ddset`,
  `SmallBasis.ddsetFam`, `SmallBasis.ddsetSmall` (`\label{tacitly-use-small-basis}`),
  `HasSmallBasisTrunc`, `HasSmallBasis`, `SmallBasis.toContinuityData`,
  `HasSmallBasis.isContinuous` (`\label{structural-continuity-if-small-basis}`),
  `SmallBasis.le_iff_wayBelow` (`\label{below-in-terms-of-way-below-basis}`),
  `SmallBasis.toLocalSmall`, `SmallBasis.toWayBelowSmall`, `HasSmallBasis.locallySmall`,
  `HasSmallBasis.wayBelowSmall` (`\label{locally-small-if-small-basis}`),
  `SmallBasis.nullary_interpolation`, `SmallBasis.unary_interpolation`,
  `SmallBasis.binary_interpolation`, `SmallBasis.interpolation_basis`
  (`\label{interpolation-basis}`), `subbasis_lemma` (`\label{subbasis-lemma}`),
  `SmallBasis.ofRetract`, `HasSmallBasis.ofRetract`
  (`\label{small-basis-closed-under-continuous-retracts}`), `SmallBasis.dcpoExp_locallySmall`,
  `dcpoExp_locallySmall` (`\label{exponential-is-locally-small}`).
- **Small compact bases** (Sec. 7.2, ll. 2921–2992): `SmallCompactBasis`,
  `SmallCompactBasis.dset`, `SmallCompactBasis.dsetFam`, `HasSmallCompactBasisTrunc`,
  `HasSmallCompactBasis`, `SmallCompactBasis.toAlgebraicityData`,
  `HasSmallCompactBasis.isAlgebraic` (`\label{structural-algebraicity-if-small-compact-basis}`),
  `SmallCompactBasis.toSmallBasis`, `SmallBasis.toSmallCompactBasis`,
  `smallCompactBasis_iff_smallBasis_and_compact` (`\label{small-and-compact-basis}`),
  `SmallCompactBasis.exists_eq_of_isCompact`
  (`\label{small-compact-basis-contains-all-compact-elements}`), `SmallCompactBasis.ofIso`.
- **Concrete examples** (Sec. 7.3, ll. 2994–3186): `omegaDCPO_smallCompactBasis`,
  `omegaBasis_dense` (`\label{Omega-small-compact-basis}`), `liftingDCPO_smallCompactBasis`,
  `liftingBasis_dense` (`\label{lifting-has-small-compact-basis}`),
  `powersetDCPO_smallCompactBasis` (`\label{powerset-small-compact-basis}`),
  `hasSmallCompactBasis_lifting_iff_isSmall`, `hasSmallBasis_lifting_iff_isSmall`,
  `all_lifting_hasSmallBasis_iff_propositionalResizing`
  (`\label{lifting-structurally-algebraic-but-no-small-basis}`), `ordinalPoset`, `ordinalDCPO`,
  `ordinal_succ_isCompact`, `ordinal_isSup_succ_lt`, `ordinalDCPO_algebraicityData`,
  `ordinalDCPO_isAlgebraic`, `ordinalDCPO_no_smallBasis`, `ordinalDCPO_not_hasSmallBasis`,
  `ordinalDCPO_not_hasSmallCompactBasis`
  (`\label{ordinals-structurally-continuous-but-no-small-basis}`).
- **Canonical basis of compact elements** (Sec. 7.3, ll. 3188–3341): `CompactElements`,
  `CompactBelow`, `algebraic_dirSup_of_compactBelow`
  (`\label{dir-sup-of-compact-elts-below}`), `SmallCompactBasis.compactElementsSmall`,
  `HasSmallCompactBasis.compactElementsSmall`,
  `compactElementsSmall_of_hasSmallCompactBasisTrunc` (`\label{K-is-small'}`),
  `canonicalSmallCompactBasis`, `smallCompactBasis_of_hasSmallCompactBasisTrunc`,
  `smallCompactBasis_idx_equiv_compactElements`, `smallCompactBasis_biimpl_trunc`,
  `hasSmallCompactBasis_iff_algebraic_and_compactElementsSmall`,
  `smallCompactBasis_not_isProp_example`, `listToPowerset_not_injective_example`.

## Source correspondence

- Section 7.1 (ll. 2739–2919): `SmallBasis`, `\label{tacitly-use-small-basis}`,
  `\label{structural-continuity-if-small-basis}`, `\label{below-in-terms-of-way-below-basis}`,
  `\label{locally-small-if-small-basis}`, `\label{interpolation-basis}`, `\label{subbasis-lemma}`,
  `\label{small-basis-closed-under-continuous-retracts}`, `\label{exponential-is-locally-small}`.
- Section 7.2 (`\label{sec:small-compact-bases}`, ll. 2921–2992): `SmallCompactBasis`,
  `\label{structural-algebraicity-if-small-compact-basis}`, `\label{small-and-compact-basis}`,
  `\label{small-compact-basis-contains-all-compact-elements}`.
- Section 7.3 (`\label{sec:algebraic-examples}`, ll. 2994–3186):
  `\label{Omega-small-compact-basis}`, `\label{lifting-has-small-compact-basis}`,
  `\label{powerset-small-compact-basis}`,
  `\label{lifting-structurally-algebraic-but-no-small-basis}`,
  `\label{ordinals-structurally-continuous-but-no-small-basis}`.
- Section 7.4 (`\label{sec:basis-of-compact-elements}`, ll. 3188–3341):
  `\label{dir-sup-of-compact-elts-below}`, `\label{K-is-small'}`, canonical basis proposition
  (ll. 3298–3312), and non-proposition/non-embedding remarks (ll. 3314–3337).
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t' u''

/-! ### General index-transfer and compactness helpers -/

/-- Reindexing a directed family along an equivalence preserves directedness. -/
theorem isDirected_of_equiv {P : Poset.{u, t}} {I J : Type*} (e : I ≃ J)
    {α : I → P.carrier} {β : J → P.carrier} (hcomp : ∀ i, β (e i) = α i)
    (hdir : IsDirected P α) : IsDirected P β := by
  refine (isDirected_iff P).mpr ?_
  rcases (isDirected_iff P).mp hdir with ⟨⟨i₀⟩, hsemi⟩
  refine ⟨⟨e i₀⟩, fun j₁ j₂ ↦ ?_⟩
  rcases hsemi (e.symm j₁) (e.symm j₂) with ⟨k, hk₁, hk₂⟩
  have h1 : β j₁ = α (e.symm j₁) := by simpa only [Equiv.apply_symm_apply] using hcomp (e.symm j₁)
  have h2 : β j₂ = α (e.symm j₂) := by simpa only [Equiv.apply_symm_apply] using hcomp (e.symm j₂)
  exact ⟨e k, h1 ▸ (hcomp k) ▸ hk₁, h2 ▸ (hcomp k) ▸ hk₂⟩

/-- Reindexing a family along an equivalence preserves suprema. -/
theorem isSupremum_of_equiv {P : Poset.{u, t}} {I J : Type*} (e : I ≃ J)
    {α : I → P.carrier} {β : J → P.carrier} (hcomp : ∀ i, β (e i) = α i)
    {x : P.carrier} (hsup : IsSupremum P α x) : IsSupremum P β x := by
  refine ⟨fun j ↦ ?_, fun y hy ↦ hsup.2 y fun i ↦ (hcomp i) ▸ hy (e i)⟩
  have hj : β j = α (e.symm j) := by simpa only [Equiv.apply_symm_apply] using hcomp (e.symm j)
  exact hj ▸ hsup.1 (e.symm j)

/-- A compact element `c` satisfies `c ≪ x ↔ c ≤ x` for every `x`. -/
theorem isCompact_wayBelow_iff_le {D : DCPO.{v, u, t}} {c x : D.carrier}
    (hc : IsCompact D c) : WayBelow D c x ↔ D.Le c x :=
  ⟨le_of_wayBelow, fun hcx ↦ le_wayBelow_le (D.le_refl c) ((isCompact_iff D c).mp hc) hcx⟩

/-! ### Section 7.1: Small bases (ll. 2739–2919) -/

/-- Definition (Sec. 7, ll. 2739–2752): a *small basis* for a `v`-dcpo `D` consists of an index
type `idx : Type v` and map `toFun : idx → D.carrier` such that for each `x`, the family
`{b : idx // WayBelow D (toFun b) x} → D` is directed with supremum `x` and `WayBelow D (toFun b) x`
is `v`-small. -/
structure SmallBasis (D : DCPO.{v, u, t}) : Type (max (v + 1) u) where
  /-- Indexing type `B : Type v`. -/
  idx : Type v
  /-- Map `β : B → D.carrier` into the dcpo. -/
  toFun : idx → D.carrier
  /-- Condition (i): `ddset x → D` is directed for every `x`. -/
  directed' : ∀ x : D.carrier,
    PLift (IsDirected D.toPoset (fun p : (Σ b : idx, PLift (WayBelow D (toFun b) x)) ↦ toFun p.1))
  /-- Condition (i): `x` is the supremum of `ddset x → D` for every `x`. -/
  isSup' : ∀ x : D.carrier,
    PLift (IsSupremum D.toPoset
      (fun p : (Σ b : idx, PLift (WayBelow D (toFun b) x)) ↦ toFun p.1) x)
  /-- Condition (ii): `WayBelow D (toFun b) x` is `v`-small for every `x` and `b`. -/
  wayBelowSmall : ∀ (x : D.carrier) (b : idx), IsSmall.{0, v} (PLift (WayBelow D (toFun b) x))

/-- The index type `↓ₓ_β x := Σ b : β.idx, PLift (WayBelow D (β.toFun b) x)` in `Type v`. -/
def SmallBasis.ddset {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) : Type v :=
  Σ b : β.idx, PLift (WayBelow D (β.toFun b) x)

/-- Canonical family `β.ddset x → D.carrier` induced by `β`. -/
def SmallBasis.ddsetFam {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    β.ddset x → D.carrier :=
  fun p ↦ β.toFun p.1

@[simp] theorem SmallBasis.ddsetFam_apply {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier)
    (p : β.ddset x) : β.ddsetFam x p = β.toFun p.1 := rfl

/-- Directedness of `β.ddsetFam x`. -/
theorem SmallBasis.isDirected {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsDirected D.toPoset (β.ddsetFam x) :=
  (β.directed' x).down

/-- `x` is the supremum of `β.ddsetFam x`. -/
theorem SmallBasis.isSup {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsSupremum D.toPoset (β.ddsetFam x) x :=
  (β.isSup' x).down

/-- The directed supremum `D.sup (β.ddsetFam x) _` equals `x`. -/
theorem SmallBasis.sup_eq {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    D.sup (β.ddsetFam x) (β.isDirected x) = x :=
  isSupremum_unique D.toPoset (D.isSup_sup _ _) (β.isSup x)

/-- Remark `\label{tacitly-use-small-basis}` (ll. 2758–2767): `β.ddset x` is explicitly `v`-small
via `β.wayBelowSmall`. -/
def SmallBasis.ddsetSmall {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsSmall.{v, v} (β.ddset x) :=
  IsSmall.sigma (IsSmall.self β.idx) (fun b ↦ β.wayBelowSmall x b)

/-- The `v`-small copy `(β.ddsetSmall x).1` reindexes `β.ddsetFam x` to a directed family. -/
theorem SmallBasis.ddsetSmall_isDirected {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsDirected D.toPoset (fun i : (β.ddsetSmall x).1 ↦ β.ddsetFam x ((β.ddsetSmall x).2 i)) :=
  isDirected_of_equiv (β.ddsetSmall x).2.symm (β := fun i ↦ β.ddsetFam x ((β.ddsetSmall x).2 i))
    (fun p ↦ by simp only [Equiv.apply_symm_apply]) (β.isDirected x)

/-- The `v`-small copy `(β.ddsetSmall x).1` reindexes `β.ddsetFam x` with supremum `x`. -/
theorem SmallBasis.ddsetSmall_isSup {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IsSupremum D.toPoset (fun i : (β.ddsetSmall x).1 ↦ β.ddsetFam x ((β.ddsetSmall x).2 i)) x :=
  isSupremum_of_equiv (β.ddsetSmall x).2.symm (β := fun i ↦ β.ddsetFam x ((β.ddsetSmall x).2 i))
    (fun p ↦ by simp only [Equiv.apply_symm_apply]) (β.isSup x)

/-- Truncated `Type`-valued witness `‖SmallBasis D‖`. -/
def HasSmallBasisTrunc (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  PropTrunc (SmallBasis D)

theorem hasSmallBasisTrunc_isProp (D : DCPO.{v, u, t}) : IsProp (HasSmallBasisTrunc D) :=
  PropTrunc.isProp _

/-- Predicate asserting that `D` has an unspecified small basis
(`Nonempty (PropTrunc (SmallBasis D))`). -/
def HasSmallBasis (D : DCPO.{v, u, t}) : Prop :=
  Nonempty (HasSmallBasisTrunc D)

theorem hasSmallBasis_iff_trunc (D : DCPO.{v, u, t}) :
    HasSmallBasis D ↔ Nonempty (HasSmallBasisTrunc D) := Iff.rfl

theorem hasSmallBasis_iff_nonempty (D : DCPO.{v, u, t}) :
    HasSmallBasis D ↔ Nonempty (SmallBasis D) := propTrunc_iff_nonempty

theorem hasSmallBasis_isProp (D : DCPO.{v, u, t}) : IsProp (HasSmallBasis D) :=
  isProp_of_prop _

/-- Explicit small basis yields `HasSmallBasis`. -/
theorem SmallBasis.hasSmallBasis {D : DCPO.{v, u, t}} (β : SmallBasis D) : HasSmallBasis D :=
  (hasSmallBasis_iff_nonempty D).mpr ⟨β⟩

/-- Approximating directed family `β.approxFam x` in `IndFam.{v} D.toPoset.toPreorder`. -/
def SmallBasis.approxFam {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    IndFam.{v} D.toPoset.toPreorder :=
  IndFam.ofDirected (β.ddsetFam x) (β.isDirected x)

@[simp] theorem SmallBasis.approxFam_idx {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    (β.approxFam x).idx = β.ddset x := rfl

@[simp] theorem SmallBasis.approxFam_family {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) (p : β.ddset x) : (β.approxFam x).family p = β.toFun p.1 := rfl

/-- `β.approxFam x` approximates `x`. -/
theorem SmallBasis.approximates {D : DCPO.{v, u, t}} (β : SmallBasis D) (x : D.carrier) :
    Approximates D x (β.approxFam x) :=
  ⟨(indSupMap_eq_sup D (β.approxFam x)).trans (β.sup_eq x), fun p ↦ p.2.down⟩

/-- Lemma `\label{structural-continuity-if-small-basis}` (Sec. 7.1, ll. 2769–2778):
a small basis equips `D` with continuity data. -/
def SmallBasis.toContinuityData {D : DCPO.{v, u, t}} (β : SmallBasis D) : ContinuityData D :=
  fun x ↦ ⟨β.approxFam x, PLift.up (β.approximates x)⟩

/-- Lemma `\label{structural-continuity-if-small-basis}`: a dcpo with an unspecified small basis
is continuous. -/
theorem HasSmallBasis.isContinuous {D : DCPO.{v, u, t}} (h : HasSmallBasis D) : IsContinuous D := by
  rcases (hasSmallBasis_iff_nonempty D).mp h with ⟨β⟩
  exact β.toContinuityData.isContinuous

/-- Lemma `\label{below-in-terms-of-way-below-basis}` (Sec. 7.1, ll. 2780–2793):
`x ≤ y` iff every basis element way below `x` is way below `y`. -/
theorem SmallBasis.le_iff_wayBelow {D : DCPO.{v, u, t}} (β : SmallBasis D) (x y : D.carrier) :
    D.Le x y ↔ ∀ b : β.idx, WayBelow D (β.toFun b) x → WayBelow D (β.toFun b) y := by
  refine ⟨fun hxy b hbx ↦ le_wayBelow_le (D.le_refl _) hbx hxy, fun h ↦ ?_⟩
  rw [← β.sup_eq x]
  exact D.sup_le (β.isDirected x) fun p ↦ le_of_wayBelow (h p.1 p.2.down)

/-- Characterization of `WayBelow D x y` via a small basis `β`. -/
theorem SmallBasis.wayBelow_iff {D : DCPO.{v, u, t}} (β : SmallBasis D) (x y : D.carrier) :
    WayBelow D x y ↔ ∃ b : β.idx, WayBelow D (β.toFun b) y ∧ D.Le x (β.toFun b) := by
  rw [continuityData_wayBelow_iff β.toContinuityData x y]
  exact ⟨fun ⟨⟨b, hby⟩, hle⟩ ↦ ⟨b, hby.down, hle⟩, fun ⟨b, hby, hle⟩ ↦ ⟨⟨b, PLift.up hby⟩, hle⟩⟩

/-- Proposition `\label{locally-small-if-small-basis}` (Sec. 7.1, ll. 2795–2802), part 1:
a dcpo with a small basis is locally small. -/
def SmallBasis.toLocalSmall {D : DCPO.{v, u, t}} (β : SmallBasis D) : LocalSmall D := fun x y ↦
  let T : Type v := (b : β.idx) → (β.wayBelowSmall x b).1 → (β.wayBelowSmall y b).1
  have hT_prop : IsProp T := isProp_pi fun _ ↦ isProp_pi fun _ ↦
    isProp_equiv_left (β.wayBelowSmall y _).2 (fun ⟨_⟩ ⟨_⟩ ↦ rfl)
  ⟨T,
   ⟨fun f ↦ Omega.witnessOfHolds ((β.le_iff_wayBelow x y).mpr fun b hbx ↦
      ((β.wayBelowSmall y b).2 (f b ((β.wayBelowSmall x b).2.symm (PLift.up hbx)))).down),
    fun w b wx ↦ (β.wayBelowSmall y b).2.symm (PLift.up
      ((β.le_iff_wayBelow x y).mp (Omega.holdsOfWitness w) b ((β.wayBelowSmall x b).2 wx).down)),
    fun _ ↦ hT_prop _ _, fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _⟩⟩

/-- Proposition `\label{locally-small-if-small-basis}` (part 2): `WayBelow` is `v`-small. -/
noncomputable def SmallBasis.toWayBelowSmall {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    WayBelowSmall D :=
  localSmall_to_wayBelowSmall_of_continuityData β.toContinuityData β.toLocalSmall

/-- Unspecified small basis yields inhabited local smallness. -/
theorem HasSmallBasis.locallySmall {D : DCPO.{v, u, t}} (h : HasSmallBasis D) :
    Nonempty (LocalSmall D) :=
  let ⟨β⟩ := (hasSmallBasis_iff_nonempty D).mp h; ⟨β.toLocalSmall⟩

/-- Unspecified small basis yields inhabited smallness of `WayBelow`. -/
theorem HasSmallBasis.wayBelowSmall {D : DCPO.{v, u, t}} (h : HasSmallBasis D) :
    Nonempty (WayBelowSmall D) :=
  let ⟨β⟩ := (hasSmallBasis_iff_nonempty D).mp h; ⟨β.toWayBelowSmall⟩

/-- Lemma `\label{interpolation-basis}` (i) (l. 2815): nullary interpolation in `β`. -/
theorem SmallBasis.nullary_interpolation {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (x : D.carrier) : ∃ b : β.idx, WayBelow D (β.toFun b) x := by
  rcases (isDirected_iff D.toPoset).mp (β.isDirected x) with ⟨⟨p⟩, _⟩
  exact ⟨p.1, p.2.down⟩

/-- Lemma `\label{interpolation-basis}` (ii) (ll. 2816–2817): unary interpolation in `β`. -/
theorem SmallBasis.unary_interpolation {D : DCPO.{v, u, t}} (β : SmallBasis D)
    {x y : D.carrier} (hxy : WayBelow D x y) :
    ∃ b : β.idx, WayBelow D x (β.toFun b) ∧ WayBelow D (β.toFun b) y := by
  rcases β.toContinuityData.unary_interpolation hxy with ⟨d, hxd, hdy⟩
  rcases (β.wayBelow_iff d y).mp hdy with ⟨b, hby, hdb⟩
  exact ⟨b, le_wayBelow_le (D.le_refl x) hxd hdb, hby⟩

/-- Lemma `\label{interpolation-basis}` (iii) (ll. 2818–2819): binary interpolation in `β`. -/
theorem SmallBasis.binary_interpolation {D : DCPO.{v, u, t}} (β : SmallBasis D)
    {x y z : D.carrier} (hxz : WayBelow D x z) (hyz : WayBelow D y z) :
    ∃ b : β.idx, WayBelow D x (β.toFun b) ∧ WayBelow D y (β.toFun b) ∧
      WayBelow D (β.toFun b) z := by
  rcases β.toContinuityData.binary_interpolation hxz hyz with ⟨d, hxd, hyd, hdz⟩
  rcases (β.wayBelow_iff d z).mp hdz with ⟨b, hbz, hdb⟩
  exact ⟨b, le_wayBelow_le (D.le_refl x) hxd hdb, le_wayBelow_le (D.le_refl y) hyd hdb, hbz⟩

/-- Lemma `\label{interpolation-basis}` (Sec. 7.1, ll. 2812–2821): nullary, unary, and binary
interpolation in a small basis `β`. -/
theorem SmallBasis.interpolation_basis {D : DCPO.{v, u, t}} (β : SmallBasis D) :
    (∀ x : D.carrier, ∃ b : β.idx, WayBelow D (β.toFun b) x) ∧
    (∀ {x y : D.carrier}, WayBelow D x y →
      ∃ b : β.idx, WayBelow D x (β.toFun b) ∧ WayBelow D (β.toFun b) y) ∧
    (∀ {x y z : D.carrier}, WayBelow D x z → WayBelow D y z →
      ∃ b : β.idx, WayBelow D x (β.toFun b) ∧ WayBelow D y (β.toFun b) ∧
        WayBelow D (β.toFun b) z) :=
  ⟨β.nullary_interpolation, fun h ↦ β.unary_interpolation h,
   fun h₁ h₂ ↦ β.binary_interpolation h₁ h₂⟩

/-- Lemma `\label{subbasis-lemma}` (Sec. 7.1, ll. 2832–2860):
if `σ : I → Σ b : B, PLift (WayBelow D (β b) x)` (`I : Type v`) induces a directed family with
supremum `x`, then the full family `Σ b : B, PLift (WayBelow D (β b) x)` is directed with
supremum `x`. -/
theorem subbasis_lemma {D : DCPO.{v, u, t}} {B : Type u'} {I : Type v} (x : D.carrier)
    (β : B → D.carrier) (σ : I → Σ b : B, PLift (WayBelow D (β b) x))
    (hdir : IsDirected D.toPoset (fun i ↦ β (σ i).1))
    (hsup : IsSupremum D.toPoset (fun i ↦ β (σ i).1) x) :
    IsDirected D.toPoset (fun p : (Σ b : B, PLift (WayBelow D (β b) x)) ↦ β p.1) ∧
      IsSupremum D.toPoset (fun p : (Σ b : B, PLift (WayBelow D (β b) x)) ↦ β p.1) x := by
  have hle_sup : D.Le x (D.sup (fun i ↦ β (σ i).1) hdir) := by
    rw [← isSupremum_unique D.toPoset hsup (D.isSup_sup _ hdir)]
    exact D.le_refl x
  have hdir_full :
      IsDirected D.toPoset (fun p : (Σ b : B, PLift (WayBelow D (β b) x)) ↦ β p.1) := by
    refine (isDirected_iff D.toPoset).mpr ?_
    rcases (isDirected_iff D.toPoset).mp hdir with ⟨⟨i₀⟩, hsemi⟩
    refine ⟨⟨σ i₀⟩, ?_⟩
    rintro ⟨b₁, ⟨hw₁⟩⟩ ⟨b₂, ⟨hw₂⟩⟩
    rcases hw₁.elim (fun i ↦ β (σ i).1) hdir hle_sup with ⟨i₁, hi₁⟩
    rcases hw₂.elim (fun i ↦ β (σ i).1) hdir hle_sup with ⟨i₂, hi₂⟩
    rcases hsemi i₁ i₂ with ⟨i, h₁, h₂⟩
    exact ⟨σ i, D.le_trans hi₁ h₁, D.le_trans hi₂ h₂⟩
  exact ⟨hdir_full, fun p ↦ le_of_wayBelow p.2.down, fun y hy ↦ hsup.2 y fun i ↦ hy (σ i)⟩

/-- Theorem `\label{small-basis-closed-under-continuous-retracts}` (Sec. 7.1, ll. 2865–2894):
if `D` is a continuous retract of `E` and `β` is a small basis for `E`, then `r ∘ β` is a small
basis for `D`. -/
noncomputable def SmallBasis.ofRetract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (β : SmallBasis E) : SmallBasis D :=
  have hwbD : WayBelowSmall D := localSmall_to_wayBelowSmall_of_continuityData
    (continuityData_of_retract R β.toContinuityData) (locally_small_retract R β.toLocalSmall)
  have hsub : ∀ x : D.carrier,
      IsDirected D.toPoset
        (fun p : (Σ b : β.idx, PLift (WayBelow D (R.retractionHom.toFun (β.toFun b)) x)) ↦
          R.retractionHom.toFun (β.toFun p.1)) ∧
      IsSupremum D.toPoset
        (fun p : (Σ b : β.idx, PLift (WayBelow D (R.retractionHom.toFun (β.toFun b)) x)) ↦
          R.retractionHom.toFun (β.toFun p.1)) x := by
    intro x
    let σ : β.ddset (R.sectionHom.toFun x) →
        Σ b : β.idx, PLift (WayBelow D (R.retractionHom.toFun (β.toFun b)) x) :=
      fun ⟨b, hw⟩ ↦ ⟨b, PLift.up (continuousRetract_wayBelow_criterion R hw.down)⟩
    have hdir_img := ScottContinuous.isDirected_image R.retractionHom.continuous
      (β.isDirected (R.sectionHom.toFun x))
    have hsup_img := R.retractionHom.continuous (β.ddsetFam (R.sectionHom.toFun x))
      (β.isDirected (R.sectionHom.toFun x))
    rw [β.sup_eq (R.sectionHom.toFun x), R.retract x] at hsup_img
    exact subbasis_lemma x (R.retractionHom.toFun ∘ β.toFun) σ hdir_img hsup_img
  { idx := β.idx
    toFun := R.retractionHom.toFun ∘ β.toFun
    directed' := fun x ↦ PLift.up (hsub x).1
    isSup' := fun x ↦ PLift.up (hsub x).2
    wayBelowSmall := fun x b ↦ hwbD (R.retractionHom.toFun (β.toFun b)) x }

/-- Theorem `\label{small-basis-closed-under-continuous-retracts}` (`HasSmallBasis` version). -/
theorem HasSmallBasis.ofRetract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (hE : HasSmallBasis E) : HasSmallBasis D :=
  let ⟨β⟩ := (hasSmallBasis_iff_nonempty E).mp hE; (SmallBasis.ofRetract R β).hasSmallBasis

/-- Characterization of the pointwise order on `dcpoExp D E` on a small basis `β` of `D`. -/
theorem SmallBasis.dcpoExp_le_iff_basis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (β : SmallBasis D) (f g : ScottContinuousHom D E) :
    (dcpoExp D E).Le f g ↔ ∀ b : β.idx, E.Le (f.toFun (β.toFun b)) (g.toFun (β.toFun b)) := by
  refine ⟨fun hle b ↦ (dcpoExp_le_iff f g).mp hle (β.toFun b), fun hle ↦ ?_⟩
  refine (dcpoExp_le_iff f g).mpr fun x ↦ ?_
  have hsc := f.continuous (β.ddsetFam x) (β.isDirected x)
  rw [β.sup_eq x] at hsc
  exact hsc.2 (g.toFun x) fun p ↦ E.le_trans (hle p.1) (g.monotone (le_of_wayBelow p.2.down))

/-- Local smallness witness for `dcpoExp D E` from a small basis on `D` and `LocalSmall E`. -/
def SmallBasis.dcpoExp_locallySmall {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (β : SmallBasis D) (hE : LocalSmall E) : LocalSmall (dcpoExp D E) := fun f g ↦
  let T : Type v := (b : β.idx) → (hE (f.toFun (β.toFun b)) (g.toFun (β.toFun b))).1
  have hT_prop : IsProp T := isProp_pi fun b ↦
    isProp_equiv_left (hE (f.toFun (β.toFun b)) (g.toFun (β.toFun b))).2
      (E.toPoset.leWitness_isProp _ _)
  ⟨T,
   ⟨fun h ↦ Omega.witnessOfHolds ((β.dcpoExp_le_iff_basis f g).mpr fun b ↦
      (E.toPoset.le_iff_witness).mpr
        ⟨(hE (f.toFun (β.toFun b)) (g.toFun (β.toFun b))).2 (h b)⟩),
    fun w b ↦ (hE (f.toFun (β.toFun b)) (g.toFun (β.toFun b))).2.symm
      (Omega.witnessOfHolds ((β.dcpoExp_le_iff_basis f g).mp (Omega.holdsOfWitness w) b)),
    fun _ ↦ hT_prop _ _, fun _ ↦ (dcpoExp D E).toPoset.leWitness_isProp _ _ _ _⟩⟩

/-- Proposition `\label{exponential-is-locally-small}` (Sec. 7.1, ll. 2900–2919):
if `D` has an unspecified small basis and `E` is locally small, then `dcpoExp D E` is locally
small. -/
theorem dcpoExp_locallySmall {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : HasSmallBasis D) (hE : Nonempty (LocalSmall E)) :
    Nonempty (LocalSmall (dcpoExp D E)) :=
  let ⟨β⟩ := (hasSmallBasis_iff_nonempty D).mp hD
  let ⟨hl⟩ := hE
  ⟨β.dcpoExp_locallySmall hl⟩

/-! ### Section 7.2: Small compact bases (ll. 2921–2992) -/

/-- Definition (Sec. 7.2, ll. 2927–2941): a *small compact basis* for a `v`-dcpo `D` consists of
compact elements indexed by `idx : Type v` such that `dset x → D` is directed with supremum `x`,
and `D.LeWitness (toFun b) x` is `v`-small. -/
structure SmallCompactBasis (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- Indexing type `B : Type v`. -/
  idx : Type v
  /-- Map `β : B → D.carrier` into `D`. -/
  toFun : idx → D.carrier
  /-- Condition (i): every basis element is compact. -/
  compact' : ∀ b : idx, PLift (IsCompact D (toFun b))
  /-- Condition (ii): `dset x → D` is directed for every `x`. -/
  directed' : ∀ x : D.carrier,
    PLift (IsDirected D.toPoset (fun p : (Σ b : idx, PLift (D.Le (toFun b) x)) ↦ toFun p.1))
  /-- Condition (ii): `x` is the supremum of `dset x → D` for every `x`. -/
  isSup' : ∀ x : D.carrier,
    PLift (IsSupremum D.toPoset (fun p : (Σ b : idx, PLift (D.Le (toFun b) x)) ↦ toFun p.1) x)
  /-- Condition (iii): `D.LeWitness (toFun b) x` is `v`-small for every `x` and `b`. -/
  leSmall : ∀ (x : D.carrier) (b : idx), IsSmall.{t, v} (D.LeWitness (toFun b) x)

/-- Compactness of every element indexed by `κ : SmallCompactBasis D`. -/
theorem SmallCompactBasis.isCompact {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (b : κ.idx) :
    IsCompact D (κ.toFun b) := (κ.compact' b).down

/-- The index type `↓_κ x := Σ b : κ.idx, PLift (D.Le (κ.toFun b) x)` in `Type v`. -/
def SmallCompactBasis.dset {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    Type v :=
  Σ b : κ.idx, PLift (D.Le (κ.toFun b) x)

/-- Canonical family `κ.dset x → D.carrier` induced by `κ`. -/
def SmallCompactBasis.dsetFam {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    κ.dset x → D.carrier :=
  fun p ↦ κ.toFun p.1

@[simp] theorem SmallCompactBasis.dsetFam_apply {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D)
    (x : D.carrier) (p : κ.dset x) : κ.dsetFam x p = κ.toFun p.1 := rfl

/-- Directedness of `κ.dsetFam x`. -/
theorem SmallCompactBasis.isDirected {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D)
    (x : D.carrier) : IsDirected D.toPoset (κ.dsetFam x) :=
  (κ.directed' x).down

/-- `x` is the supremum of `κ.dsetFam x`. -/
theorem SmallCompactBasis.isSup {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    IsSupremum D.toPoset (κ.dsetFam x) x :=
  (κ.isSup' x).down

/-- The directed supremum `D.sup (κ.dsetFam x) _` equals `x`. -/
theorem SmallCompactBasis.sup_eq {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    D.sup (κ.dsetFam x) (κ.isDirected x) = x :=
  isSupremum_unique D.toPoset (D.isSup_sup _ _) (κ.isSup x)

/-- Remark (ll. 2943–2948): `κ.dset x` is explicitly `v`-small via `κ.leSmall`. -/
def SmallCompactBasis.dsetSmall {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    IsSmall.{v, v} (κ.dset x) :=
  IsSmall.sigma (IsSmall.self κ.idx) fun b ↦ IsSmall.of_equiv
    { toFun := fun ⟨hle⟩ ↦ Omega.witnessOfHolds hle
      invFun := fun w ↦ PLift.up (Omega.holdsOfWitness w)
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _ }
    (κ.leSmall x b)

/-- Truncated `Type`-valued witness `‖SmallCompactBasis D‖`. -/
def HasSmallCompactBasisTrunc (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) :=
  PropTrunc (SmallCompactBasis D)

theorem hasSmallCompactBasisTrunc_isProp (D : DCPO.{v, u, t}) :
    IsProp (HasSmallCompactBasisTrunc D) := PropTrunc.isProp _

/-- Predicate asserting that `D` has an unspecified small compact basis. -/
def HasSmallCompactBasis (D : DCPO.{v, u, t}) : Prop :=
  Nonempty (HasSmallCompactBasisTrunc D)

theorem hasSmallCompactBasis_iff_trunc (D : DCPO.{v, u, t}) :
    HasSmallCompactBasis D ↔ Nonempty (HasSmallCompactBasisTrunc D) := Iff.rfl

theorem hasSmallCompactBasis_iff_nonempty (D : DCPO.{v, u, t}) :
    HasSmallCompactBasis D ↔ Nonempty (SmallCompactBasis D) := propTrunc_iff_nonempty

theorem hasSmallCompactBasis_isProp (D : DCPO.{v, u, t}) : IsProp (HasSmallCompactBasis D) :=
  isProp_of_prop _

/-- Explicit small compact basis yields `HasSmallCompactBasis`. -/
theorem SmallCompactBasis.hasSmallCompactBasis {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    HasSmallCompactBasis D := (hasSmallCompactBasis_iff_nonempty D).mpr ⟨κ⟩

/-- Approximating compact directed family `κ.approxFam x` in `IndFam.{v} D.toPoset.toPreorder`. -/
def SmallCompactBasis.approxFam {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) (x : D.carrier) :
    IndFam.{v} D.toPoset.toPreorder :=
  IndFam.ofDirected (κ.dsetFam x) (κ.isDirected x)

@[simp] theorem SmallCompactBasis.approxFam_idx {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D)
    (x : D.carrier) : (κ.approxFam x).idx = κ.dset x := rfl

@[simp] theorem SmallCompactBasis.approxFam_family {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D)
    (x : D.carrier) (p : κ.dset x) : (κ.approxFam x).family p = κ.toFun p.1 := rfl

/-- Lemma `\label{structural-algebraicity-if-small-compact-basis}` (Sec. 7.2, ll. 2950–2960):
a small compact basis equips `D` with algebraicity data. -/
def SmallCompactBasis.toAlgebraicityData {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    AlgebraicityData D := fun x ↦
  ⟨κ.approxFam x, PLift.up ⟨(indSupMap_eq_sup D (κ.approxFam x)).trans (κ.sup_eq x),
    fun p ↦ κ.isCompact p.1⟩⟩

/-- Lemma `\label{structural-algebraicity-if-small-compact-basis}`: a dcpo with an unspecified
small compact basis is algebraic. -/
theorem HasSmallCompactBasis.isAlgebraic {D : DCPO.{v, u, t}} (h : HasSmallCompactBasis D) :
    IsAlgebraic D :=
  let ⟨κ⟩ := (hasSmallCompactBasis_iff_nonempty D).mp h; κ.toAlgebraicityData.isAlgebraic

/-- Equivalence between `Σ b, PLift (D.Le (β b) x)` and `Σ b, PLift (WayBelow D (β b) x)` when
every `β b` is compact. -/
def compactDsetEquivDdset {D : DCPO.{v, u, t}} (B : Type v) (β : B → D.carrier)
    (hcomp : ∀ b : B, IsCompact D (β b)) (x : D.carrier) :
    (Σ b : B, PLift (D.Le (β b) x)) ≃ (Σ b : B, PLift (WayBelow D (β b) x)) where
  toFun p := ⟨p.1, PLift.up ((isCompact_wayBelow_iff_le (hcomp p.1)).mpr p.2.down)⟩
  invFun p := ⟨p.1, PLift.up ((isCompact_wayBelow_iff_le (hcomp p.1)).mp p.2.down)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PLift (WayBelow D c x)` and `D.LeWitness c x` for compact `c`. -/
def leWitnessEquivWayBelow {D : DCPO.{v, u, t}} {c x : D.carrier} (hc : IsCompact D c) :
    PLift (WayBelow D c x) ≃ D.LeWitness c x where
  toFun := fun ⟨hwb⟩ ↦ Omega.witnessOfHolds ((isCompact_wayBelow_iff_le hc).mp hwb)
  invFun w := PLift.up ((isCompact_wayBelow_iff_le hc).mpr (Omega.holdsOfWitness w))
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := D.toPoset.leWitness_isProp _ _ _ _

/-- Lemma `\label{small-and-compact-basis}` (Sec. 7.2, ll. 2969–2981), forward direction:
every small compact basis is a small basis. -/
def SmallCompactBasis.toSmallBasis {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    SmallBasis D where
  idx := κ.idx
  toFun := κ.toFun
  directed' x := PLift.up (isDirected_of_equiv (compactDsetEquivDdset κ.idx κ.toFun κ.isCompact x)
    (fun _ ↦ rfl) (κ.isDirected x))
  isSup' x := PLift.up (isSupremum_of_equiv (compactDsetEquivDdset κ.idx κ.toFun κ.isCompact x)
    (fun _ ↦ rfl) (κ.isSup x))
  wayBelowSmall x b := IsSmall.of_equiv (leWitnessEquivWayBelow (κ.isCompact b)) (κ.leSmall x b)

@[simp] theorem SmallCompactBasis.toSmallBasis_idx {D : DCPO.{v, u, t}}
    (κ : SmallCompactBasis D) : κ.toSmallBasis.idx = κ.idx := rfl

@[simp] theorem SmallCompactBasis.toSmallBasis_toFun {D : DCPO.{v, u, t}}
    (κ : SmallCompactBasis D) : κ.toSmallBasis.toFun = κ.toFun := rfl

/-- Lemma `\label{small-and-compact-basis}` (converse direction): a small basis whose elements
are all compact is a small compact basis. -/
def SmallBasis.toSmallCompactBasis {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (hcomp : ∀ b : β.idx, IsCompact D (β.toFun b)) : SmallCompactBasis D where
  idx := β.idx
  toFun := β.toFun
  compact' b := PLift.up (hcomp b)
  directed' x := PLift.up (isDirected_of_equiv (compactDsetEquivDdset β.idx β.toFun hcomp x).symm
    (fun _ ↦ rfl) (β.isDirected x))
  isSup' x := PLift.up (isSupremum_of_equiv (compactDsetEquivDdset β.idx β.toFun hcomp x).symm
    (fun _ ↦ rfl) (β.isSup x))
  leSmall x b := IsSmall.of_equiv (leWitnessEquivWayBelow (hcomp b)).symm (β.wayBelowSmall x b)

@[simp] theorem SmallBasis.toSmallCompactBasis_idx {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (hcomp : ∀ b : β.idx, IsCompact D (β.toFun b)) :
    (β.toSmallCompactBasis hcomp).idx = β.idx := rfl

@[simp] theorem SmallBasis.toSmallCompactBasis_toFun {D : DCPO.{v, u, t}} (β : SmallBasis D)
    (hcomp : ∀ b : β.idx, IsCompact D (β.toFun b)) :
    (β.toSmallCompactBasis hcomp).toFun = β.toFun := rfl

/-- Map-level logical equivalence for Lemma `\label{small-and-compact-basis}`. -/
theorem smallCompactBasis_iff_smallBasis_and_compact {D : DCPO.{v, u, t}} {B : Type v}
    (β : B → D.carrier) :
    ((∀ b : B, IsCompact D (β b)) ∧
      (∀ x : D.carrier,
        IsDirected D.toPoset (fun p : (Σ b : B, PLift (D.Le (β b) x)) ↦ β p.1) ∧
        IsSupremum D.toPoset (fun p : (Σ b : B, PLift (D.Le (β b) x)) ↦ β p.1) x ∧
        ∀ b : B, Nonempty (IsSmall.{t, v} (D.LeWitness (β b) x)))) ↔
    ((∀ b : B, IsCompact D (β b)) ∧
      (∀ x : D.carrier,
        IsDirected D.toPoset (fun p : (Σ b : B, PLift (WayBelow D (β b) x)) ↦ β p.1) ∧
        IsSupremum D.toPoset (fun p : (Σ b : B, PLift (WayBelow D (β b) x)) ↦ β p.1) x ∧
        ∀ b : B, Nonempty (IsSmall.{0, v} (PLift (WayBelow D (β b) x))))) := by
  constructor
  · rintro ⟨hcomp, hrest⟩
    refine ⟨hcomp, fun x ↦ ?_⟩
    rcases hrest x with ⟨hdir, hsup, hsm⟩
    exact ⟨isDirected_of_equiv (compactDsetEquivDdset B β hcomp x) (fun _ ↦ rfl) hdir,
      isSupremum_of_equiv (compactDsetEquivDdset B β hcomp x) (fun _ ↦ rfl) hsup,
      fun b ↦ let ⟨s⟩ := hsm b; ⟨IsSmall.of_equiv (leWitnessEquivWayBelow (hcomp b)) s⟩⟩
  · rintro ⟨hcomp, hrest⟩
    refine ⟨hcomp, fun x ↦ ?_⟩
    rcases hrest x with ⟨hdir, hsup, hsm⟩
    exact ⟨isDirected_of_equiv (compactDsetEquivDdset B β hcomp x).symm (fun _ ↦ rfl) hdir,
      isSupremum_of_equiv (compactDsetEquivDdset B β hcomp x).symm (fun _ ↦ rfl) hsup,
      fun b ↦ let ⟨s⟩ := hsm b; ⟨IsSmall.of_equiv (leWitnessEquivWayBelow (hcomp b)).symm s⟩⟩

/-- Local smallness witness from a small compact basis. -/
def SmallCompactBasis.toLocalSmall {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    LocalSmall D := κ.toSmallBasis.toLocalSmall

/-- Way-below smallness witness from a small compact basis. -/
noncomputable def SmallCompactBasis.toWayBelowSmall {D : DCPO.{v, u, t}}
    (κ : SmallCompactBasis D) : WayBelowSmall D := κ.toSmallBasis.toWayBelowSmall

/-- Proposition `\label{small-compact-basis-contains-all-compact-elements}` (Sec. 7.2,
ll. 2983–2992): every compact element of `D` appears in the image of any small compact basis. -/
theorem SmallCompactBasis.exists_eq_of_isCompact {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D)
    {x : D.carrier} (hx : IsCompact D x) : ∃ b : κ.idx, κ.toFun b = x := by
  have hle : D.Le x (D.sup (κ.dsetFam x) (κ.isDirected x)) := by
    rw [κ.sup_eq x]; exact D.le_refl x
  rcases hx (κ.dsetFam x) (κ.isDirected x) hle with ⟨p, hp⟩
  exact ⟨p.1, D.le_antisymm p.2.down hp⟩

/-- Transfer a `SmallCompactBasis` across a `DCPOIso`. -/
def SmallCompactBasis.ofIso {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (φ : DCPOIso D E) (κ : SmallCompactBasis E) : SmallCompactBasis D :=
  let e : ∀ x : D.carrier,
      (Σ b : κ.idx, PLift (D.Le (φ.invHom.toFun (κ.toFun b)) x)) ≃ κ.dset (φ.toHom.toFun x) :=
    fun x ↦
      { toFun := fun ⟨b, ⟨hle⟩⟩ ↦ ⟨b, PLift.up (by
          have h := φ.toHom.monotone hle
          change E.Le (φ.toHom.toFun (φ.invHom.toFun (κ.toFun b))) (φ.toHom.toFun x) at h
          rwa [(φ.rightInv (κ.toFun b)).down] at h)⟩
        invFun := fun ⟨b, ⟨hle⟩⟩ ↦ ⟨b, PLift.up (by
          have h := φ.invHom.monotone hle
          change D.Le (φ.invHom.toFun (κ.toFun b)) (φ.invHom.toFun (φ.toHom.toFun x)) at h
          rwa [(φ.leftInv x).down] at h)⟩
        left_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl }
  { idx := κ.idx
    toFun := fun b ↦ φ.invHom.toFun (κ.toFun b)
    compact' := fun b ↦ PLift.up ((embedding_preserves_and_reflects_compact φ.invHom φ.toHom
      (fun y ↦ (φ.rightInv y).down)
      (fun x ↦ by rw [(φ.leftInv x).down]; exact D.le_refl x)).mp (κ.isCompact b))
    directed' := fun x ↦ PLift.up (isDirected_of_equiv (e x).symm (fun _ ↦ rfl)
      (ScottContinuous.isDirected_image φ.invHom.continuous (κ.isDirected (φ.toHom.toFun x))))
    isSup' := fun x ↦ PLift.up (isSupremum_of_equiv (e x).symm (fun _ ↦ rfl) (by
      have hsc := φ.invHom.continuous (κ.dsetFam (φ.toHom.toFun x))
        (κ.isDirected (φ.toHom.toFun x))
      rw [κ.sup_eq (φ.toHom.toFun x), (φ.leftInv x).down] at hsc
      exact hsc))
    leSmall := fun x b ↦
      IsSmall.of_equiv
        { toFun := fun w ↦ Omega.witnessOfHolds (by
            have h := φ.toHom.monotone (Omega.holdsOfWitness w)
            change E.Le (φ.toHom.toFun (φ.invHom.toFun (κ.toFun b))) (φ.toHom.toFun x) at h
            rwa [(φ.rightInv (κ.toFun b)).down] at h)
          invFun := fun w ↦ Omega.witnessOfHolds (by
            have h := φ.invHom.monotone (Omega.holdsOfWitness w)
            change D.Le (φ.invHom.toFun (κ.toFun b)) (φ.invHom.toFun (φ.toHom.toFun x)) at h
            rwa [(φ.leftInv x).down] at h)
          left_inv := fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _
          right_inv := fun _ ↦ E.toPoset.leWitness_isProp _ _ _ _ }
        (κ.leSmall (φ.toHom.toFun x) b) }

/-! ### Section 7.3: Examples of dcpos with small compact bases (ll. 2994–3186) -/

/-- Canonical basis map `TwoU.{v} → Omega.{v}` (`0 ↦ 0_v`, `1 ↦ 1_v`). -/
def omegaBasisMap : TwoU.{v} → Omega.{v}
  | (false, _) => Omega.zero.{v}
  | (true, _) => Omega.one.{v}

@[simp] theorem omegaBasisMap_zero : omegaBasisMap.{v} TwoU.zero = Omega.zero.{v} := rfl
@[simp] theorem omegaBasisMap_one : omegaBasisMap.{v} TwoU.one = Omega.one.{v} := rfl

/-- Example `\label{Omega-small-compact-basis}` (Sec. 7.3, ll. 3002–3031):
`omegaBasisMap` is a small compact basis for `omegaDCPO.{v}`. -/
def omegaDCPO_smallCompactBasis : SmallCompactBasis omegaDCPO.{v}.toDCPO where
  idx := TwoU.{v}
  toFun := omegaBasisMap.{v}
  compact' b := PLift.up (by
    rcases TwoU.eq_zero_or_one b with rfl | rfl
    · exact bot_isCompact omegaDCPO.{v}
    · exact omega_one_isCompact)
  directed' P := PLift.up (by
    refine (isDirected_iff _).mpr ⟨⟨⟨TwoU.zero, PLift.up (omegaDCPO.{v}.bot_le P)⟩⟩, ?_⟩
    rintro ⟨b₁, ⟨h₁⟩⟩ ⟨b₂, ⟨h₂⟩⟩
    rcases TwoU.eq_zero_or_one b₁ with rfl | rfl <;>
      rcases TwoU.eq_zero_or_one b₂ with rfl | rfl
    · exact ⟨⟨TwoU.zero, PLift.up h₁⟩, omegaDCPO.{v}.toDCPO.le_refl _,
        omegaDCPO.{v}.toDCPO.le_refl _⟩
    · exact ⟨⟨TwoU.one, PLift.up h₂⟩, omegaDCPO.{v}.bot_le _, omegaDCPO.{v}.toDCPO.le_refl _⟩
    · exact ⟨⟨TwoU.one, PLift.up h₁⟩, omegaDCPO.{v}.toDCPO.le_refl _, omegaDCPO.{v}.bot_le _⟩
    · exact ⟨⟨TwoU.one, PLift.up h₁⟩, omegaDCPO.{v}.toDCPO.le_refl _,
        omegaDCPO.{v}.toDCPO.le_refl _⟩)
  isSup' P := PLift.up ⟨fun p ↦ p.2.down, fun Q hQ ↦ by
    refine (omegaDCPO_le_iff P Q).mpr fun hp ↦ ?_
    have h1P : omegaDCPO.{v}.toDCPO.Le Omega.one P := (omegaDCPO_le_iff Omega.one P).mpr fun _ ↦ hp
    exact (omegaDCPO_le_iff Omega.one Q).mp (hQ ⟨TwoU.one, PLift.up h1P⟩) Omega.holds_one_intro⟩
  leSmall _ _ := IsSmall.self _

/-- `omegaDCPO.{v}` has an unspecified small compact basis. -/
theorem omegaDCPO_hasSmallCompactBasis : HasSmallCompactBasis omegaDCPO.{v}.toDCPO :=
  omegaDCPO_smallCompactBasis.hasSmallCompactBasis

/-- Density of `omegaBasisMap` in `Omega.{v}` (Sec. 7.3, ll. 3008–3012). -/
theorem omegaBasis_dense :
    ¬ ∃ P : Omega.{v}, ¬ ∃ b : TwoU.{v}, omegaBasisMap.{v} b = P := by
  rintro ⟨P, hnot⟩
  have hzero : P = Omega.zero.{v} := Omega.ext
    ⟨fun hp ↦ False.elim (hnot ⟨TwoU.one, Omega.ext ⟨fun _ ↦ hp, fun _ ↦ Omega.holds_one_intro⟩⟩),
     fun hz ↦ False.elim (Omega.holds_zero hz)⟩
  exact hnot ⟨TwoU.zero, hzero.symm⟩

/-- Canonical basis map `OneU.{v} ⊕ X → Lifting.{v, v} X` (`inl ★ ↦ ⊥`, `inr x ↦ η x`). -/
def liftingBasisMap {X : Type v} : OneU.{v} ⊕ X → Lifting.{v, v} X
  | Sum.inl _ => Lifting.bot
  | Sum.inr x => Lifting.eta x

@[simp] theorem liftingBasisMap_inl {X : Type v} (u : OneU.{v}) :
    liftingBasisMap (Sum.inl u : OneU.{v} ⊕ X) = Lifting.bot := rfl

@[simp] theorem liftingBasisMap_inr {X : Type v} (x : X) :
    liftingBasisMap (Sum.inr x : OneU.{v} ⊕ X) = Lifting.eta x := rfl

/-- Example `\label{lifting-has-small-compact-basis}` (Sec. 7.3, ll. 3033–3063):
`liftingBasisMap` is a small compact basis for `(liftingDCPO.{v, v} X).toDCPO`. -/
noncomputable def liftingDCPO_smallCompactBasis (X : Type v) :
    SmallCompactBasis (liftingDCPO.{v, v} X).toDCPO where
  idx := OneU.{v} ⊕ X
  toFun := liftingBasisMap
  compact' s := PLift.up (by
    rcases s with _ | x
    · exact bot_isCompact (liftingDCPO.{v, v} X)
    · exact lifting_eta_isCompact x)
  directed' l := PLift.up (by
    refine (isDirected_iff _).mpr ⟨⟨⟨Sum.inl OneU.star, PLift.up (liftingDCPO_isBot l)⟩⟩, ?_⟩
    rintro ⟨s₁, ⟨h₁⟩⟩ ⟨s₂, ⟨h₂⟩⟩
    rcases s₁ with _ | x₁ <;> rcases s₂ with _ | x₂
    · exact ⟨⟨Sum.inl OneU.star, PLift.up h₁⟩, (liftingDCPO.{v, v} X).toDCPO.le_refl _,
        (liftingDCPO.{v, v} X).toDCPO.le_refl _⟩
    · exact ⟨⟨Sum.inr x₂, PLift.up h₂⟩, liftingDCPO_isBot _,
        (liftingDCPO.{v, v} X).toDCPO.le_refl _⟩
    · exact ⟨⟨Sum.inr x₁, PLift.up h₁⟩, (liftingDCPO.{v, v} X).toDCPO.le_refl _,
        liftingDCPO_isBot _⟩
    · have heq1 : Lifting.eta x₁ = l :=
        liftingPoset_le_iff_eq.mp h₁ (by rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro)
      have heq2 : Lifting.eta x₂ = l :=
        liftingPoset_le_iff_eq.mp h₂ (by rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro)
      refine ⟨⟨Sum.inr x₁, PLift.up h₁⟩, (liftingDCPO.{v, v} X).toDCPO.le_refl _, ?_⟩
      change (liftingDCPO.{v, v} X).toDCPO.Le (Lifting.eta x₂) (Lifting.eta x₁)
      rw [heq2, ← heq1]
      exact (liftingDCPO.{v, v} X).toDCPO.le_refl _)
  isSup' l := PLift.up ⟨fun p ↦ p.2.down, fun m hm ↦ by
    refine liftingPoset_le_iff_eq.mpr fun hl ↦ ?_
    let w := Omega.witnessOfHolds hl
    have hη : Lifting.eta (l.val w) = l := Lifting.ext
      (by rw [liftingDCPO_eta_dom]; exact ⟨fun _ ↦ hl, fun _ ↦ Omega.holds_one_intro⟩)
      (fun _ wb ↦ congrArg l.val (Omega.Witness.isProp l.dom w wb))
    have hle : (liftingDCPO.{v, v} X).toDCPO.Le (Lifting.eta (l.val w)) l := by
      rw [hη]; exact (liftingDCPO.{v, v} X).toDCPO.le_refl l
    have hηm := hm ⟨Sum.inr (l.val w), PLift.up hle⟩
    change (liftingDCPO.{v, v} X).toDCPO.Le (Lifting.eta (l.val w)) m at hηm
    rw [hη] at hηm
    exact liftingPoset_le_iff_eq.mp hηm hl⟩
  leSmall _ _ := IsSmall.self _

/-- `(liftingDCPO.{v, v} X).toDCPO` has an unspecified small compact basis. -/
theorem liftingDCPO_hasSmallCompactBasis (X : Type v) :
    HasSmallCompactBasis (liftingDCPO.{v, v} X).toDCPO :=
  (liftingDCPO_smallCompactBasis X).hasSmallCompactBasis

/-- Density of `liftingBasisMap` in `Lifting.{v, v} X` (Sec. 7.3, ll. 3040–3041). -/
theorem liftingBasis_dense (X : Type v) :
    ¬ ∃ l : Lifting.{v, v} X, ¬ ∃ s : OneU.{v} ⊕ X, liftingBasisMap s = l := by
  rintro ⟨l, hnot⟩
  have hno_dom : ¬ l.dom.Holds := fun hl ↦
    hnot ⟨Sum.inr (l.val (Omega.witnessOfHolds hl)), Lifting.ext
      (by rw [liftingBasisMap_inr, liftingDCPO_eta_dom]
          exact ⟨fun _ ↦ hl, fun _ ↦ Omega.holds_one_intro⟩)
      (fun _ wb ↦ congrArg l.val (Omega.Witness.isProp l.dom _ wb))⟩
  have hbot : l = Lifting.bot := Lifting.ext
    (by change l.dom.Holds ↔ (liftingDCPO.{v, v} X).bot.dom.Holds
        rw [liftingDCPO_bot_dom]
        exact ⟨fun h ↦ False.elim (hno_dom h), fun hz ↦ False.elim (Omega.holds_zero hz)⟩)
    (fun w _ ↦ False.elim (hno_dom (Omega.holdsOfWitness w)))
  exact hnot ⟨Sum.inl OneU.star, hbot.symm⟩

/-- Example `\label{powerset-small-compact-basis}` (Sec. 7.3, ll. 3065–3082):
`listToPowerset.{v, v}` is a small compact basis for `(powersetDCPO.{v, v} X).toDCPO`. -/
noncomputable def powersetDCPO_smallCompactBasis (X : Type v) :
    SmallCompactBasis (powersetDCPO.{v, v} X).toDCPO where
  idx := List X
  toFun := listToPowerset.{v, v}
  compact' l := PLift.up ((isCompact_powerset_iff_kuratowskiFinite (listToPowerset l)).mpr
    ((kuratowskiFinite_iff_mem_range_listToPowerset _).mpr ⟨l, rfl⟩))
  directed' A := PLift.up (by
    refine (isDirected_iff _).mpr ⟨⟨⟨[], PLift.up ((powersetDCPO.{v, v} X).bot_le A)⟩⟩, ?_⟩
    rintro ⟨l₁, ⟨h₁⟩⟩ ⟨l₂, ⟨h₂⟩⟩
    have h12 : (powersetDCPO.{v, v} X).toDCPO.Le (listToPowerset.{v, v} (l₁ ++ l₂)) A := by
      refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
      rw [listToPowerset_holds] at hx
      rcases List.mem_append.mp hx with h | h
      · exact (powersetDCPO_le_iff _ _).mp h₁ x ((listToPowerset_holds l₁ x).mpr h)
      · exact (powersetDCPO_le_iff _ _).mp h₂ x ((listToPowerset_holds l₂ x).mpr h)
    refine ⟨⟨l₁ ++ l₂, PLift.up h12⟩, ?_, ?_⟩
    · refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
      rw [listToPowerset_holds] at hx ⊢; exact List.mem_append_left l₂ hx
    · refine (powersetDCPO_le_iff _ _).mpr fun x hx ↦ ?_
      rw [listToPowerset_holds] at hx ⊢; exact List.mem_append_right l₁ hx)
  isSup' A := PLift.up ⟨fun p ↦ p.2.down, fun B hB ↦ by
    refine (powersetDCPO_le_iff A B).mpr fun x hx ↦ ?_
    have hsub : (powersetDCPO.{v, v} X).toDCPO.Le (listToPowerset.{v, v} [x]) A := by
      refine (powersetDCPO_le_iff _ _).mpr fun y hy ↦ ?_
      rw [listToPowerset_holds, List.mem_singleton] at hy; subst hy; exact hx
    exact (powersetDCPO_le_iff _ _).mp (hB ⟨[x], PLift.up hsub⟩) x
      ((listToPowerset_holds [x] x).mpr (List.mem_singleton.mpr rfl))⟩
  leSmall _ _ := IsSmall.self _

/-- `(powersetDCPO.{v, v} X).toDCPO` has an unspecified small compact basis. -/
theorem powersetDCPO_hasSmallCompactBasis (X : Type v) :
    HasSmallCompactBasis (powersetDCPO.{v, v} X).toDCPO :=
  (powersetDCPO_smallCompactBasis X).hasSmallCompactBasis

/-- `(powersetDCPO.{v, v} X).toDCPO` is algebraic. -/
theorem powersetDCPO_isAlgebraic (X : Type v) :
    IsAlgebraic (powersetDCPO.{v, v} X).toDCPO :=
  (powersetDCPO_hasSmallCompactBasis X).isAlgebraic

/-- Functorial action `Lifting.{u, v} X → Lifting.{u', v} Y` via `Lifting.eta` and `Lifting.bot`.
-/
noncomputable def liftingMap {X : Type u} {Y : Type u'} (f : X → Y)
    (a : Lifting.{u, v} X) : Lifting.{u', v} Y := by
  classical
  exact if h : a.dom.Holds then Lifting.eta (f (a.val (Omega.witnessOfHolds h))) else Lifting.bot

/-- `liftingMap` evaluates to `Lifting.eta` when `a.dom.Holds`. -/
theorem liftingMap_of_holds {X : Type u} {Y : Type u'} (f : X → Y)
    {a : Lifting.{u, v} X} (h : a.dom.Holds) :
    liftingMap.{v, u, u'} f a = Lifting.eta (f (a.val (Omega.witnessOfHolds h))) := by
  classical
  change (if h' : a.dom.Holds then _ else _) = _
  rw [dite_eq_left h]

/-- `liftingMap` evaluates to `Lifting.bot` when `¬ a.dom.Holds`. -/
theorem liftingMap_of_not_holds {X : Type u} {Y : Type u'} (f : X → Y)
    {a : Lifting.{u, v} X} (h : ¬ a.dom.Holds) :
    liftingMap.{v, u, u'} f a = Lifting.bot := by
  classical
  change (if h' : a.dom.Holds then _ else _) = _
  rw [dite_eq_right h]

/-- Functorial identity law for `liftingMap`. -/
theorem liftingMap_id {X : Type u} (a : Lifting.{u, v} X) :
    liftingMap.{v, u, u} id a = a := by
  classical
  by_cases h : a.dom.Holds
  · rw [liftingMap_of_holds id h]
    refine Lifting.ext ?_ fun _ wb ↦ congrArg a.val (Omega.Witness.isProp a.dom _ wb)
    rw [liftingDCPO_eta_dom]
    exact ⟨fun _ ↦ h, fun _ ↦ Omega.holds_one_intro⟩
  · rw [liftingMap_of_not_holds id h]
    exact Lifting.ext (by
      change (liftingDCPO.{v, u} X).bot.dom.Holds ↔ a.dom.Holds
      rw [liftingDCPO_bot_dom]
      exact ⟨fun hz ↦ False.elim (Omega.holds_zero hz), fun ha ↦ False.elim (h ha)⟩)
      fun wa _ ↦ False.elim (Omega.holds_zero (by
        have h' : (liftingDCPO.{v, u} X).bot.dom.Holds := Omega.holdsOfWitness wa
        rwa [liftingDCPO_bot_dom] at h'))

/-- Functorial composition law for `liftingMap`. -/
theorem liftingMap_comp {X : Type u} {Y : Type u'} {Z : Type u''}
    (g : Y → Z) (f : X → Y) (a : Lifting.{u, v} X) :
    liftingMap.{v, u', u''} g (liftingMap.{v, u, u'} f a) =
      liftingMap.{v, u, u''} (g ∘ f) a := by
  classical
  by_cases h : a.dom.Holds
  · rw [liftingMap_of_holds f h, liftingMap_of_holds (g ∘ f) h]
    have h1 : (Lifting.eta.{u', v} (f (a.val (Omega.witnessOfHolds h)))).dom.Holds := by
      rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro
    rw [liftingMap_of_holds g h1]; rfl
  · rw [liftingMap_of_not_holds f h, liftingMap_of_not_holds (g ∘ f) h]
    have h0 : ¬ (Lifting.bot : Lifting.{u', v} Y).dom.Holds := by
      change ¬ (liftingDCPO.{v, u'} Y).bot.dom.Holds
      rw [liftingDCPO_bot_dom]; exact Omega.holds_zero
    rw [liftingMap_of_not_holds g h0]

/-- Monotonicity of `liftingMap`. -/
theorem liftingMap_monotone {X : Type u} {Y : Type u'} (f : X → Y)
    {a b : Lifting.{u, v} X} (hle : (liftingDCPO.{v, u} X).toDCPO.Le a b) :
    (liftingDCPO.{v, u'} Y).toDCPO.Le
      (liftingMap.{v, u, u'} f a) (liftingMap.{v, u, u'} f b) := by
  classical
  by_cases ha : a.dom.Holds
  · have heq : a = b := liftingPoset_le_iff_eq.mp hle ha
    subst heq; exact (liftingDCPO.{v, u'} Y).toDCPO.le_refl _
  · rw [liftingMap_of_not_holds f ha]
    exact liftingDCPO_isBot _

/-- Canonical `DCPOIso` between lifting dcpos induced by an equivalence `X ≃ Y`. -/
noncomputable def lifting_iso_of_equiv {X : Type u} {Y : Type u'} (e : X ≃ Y) :
    DCPOIso (liftingDCPO.{v, u} X).toDCPO (liftingDCPO.{v, u'} Y).toDCPO :=
  have hleft : ∀ a : Lifting.{u, v} X,
      liftingMap.{v, u', u} e.symm (liftingMap.{v, u, u'} e a) = a := fun a ↦ by
    refine (liftingMap_comp e.symm e a).trans ?_
    have hid : (e.symm ∘ e : X → X) = id := funext e.symm_apply_apply
    exact hid ▸ liftingMap_id a
  have hright : ∀ b : Lifting.{u', v} Y,
      liftingMap.{v, u, u'} e (liftingMap.{v, u', u} e.symm b) = b := fun b ↦ by
    refine (liftingMap_comp e e.symm b).trans ?_
    have hid : (e ∘ e.symm : Y → Y) = id := funext e.apply_symm_apply
    exact hid ▸ liftingMap_id b
  (dcpoIso_equiv_orderEquiv (liftingDCPO.{v, u} X).toDCPO
    (liftingDCPO.{v, u'} Y).toDCPO).symm
    { toEquiv :=
        { toFun := liftingMap.{v, u, u'} e
          invFun := liftingMap.{v, u', u} e.symm
          left_inv := hleft
          right_inv := hright }
      map_le_iff' := PLift.up fun a b ↦
        ⟨fun h ↦ liftingMap_monotone e h, fun h ↦ by
          have h' := liftingMap_monotone e.symm h
          change (liftingDCPO.{v, u} X).toDCPO.Le
            (liftingMap.{v, u', u} e.symm (liftingMap.{v, u, u'} e a))
            (liftingMap.{v, u', u} e.symm (liftingMap.{v, u, u'} e b)) at h'
          rw [hleft a, hleft b] at h'
          exact h'⟩ }

/-- From a small basis for `(liftingDCPO.{v, u} P).toDCPO` (`hP : IsProp P`), construct
`IsSmall.{u, v} P` (`PropTrunc (Σ b, (β b).dom.Witness) ≃ P`)
(Example `\label{lifting-structurally-algebraic-but-no-small-basis}`, ll. 3110–3113). -/
noncomputable def smallBasis_lifting_isSmall {P : Type u} (hP : IsProp P)
    (β : SmallBasis (liftingDCPO.{v, u} P).toDCPO) : IsSmall.{u, v} P :=
  let T : Type v := PropTrunc (Σ b : β.idx, (β.toFun b).dom.Witness)
  have hT_to : T → P := PropTrunc.elim hP fun ⟨b, w⟩ ↦ (β.toFun b).val w
  have hP_to : P → T := fun p ↦ by
    classical
    refine Classical.choice ?_
    have hsup : (liftingDCPO.{v, u} P).toDCPO.Le (Lifting.eta.{u, v} p)
        ((liftingDCPO.{v, u} P).toDCPO.sup (β.ddsetFam (Lifting.eta p))
          (β.isDirected (Lifting.eta p))) := by
      rw [β.sup_eq (Lifting.eta p)]
      exact (liftingDCPO.{v, u} P).toDCPO.le_refl _
    rcases (lifting_eta_isCompact.{v, u} p) (β.ddsetFam (Lifting.eta p))
        (β.isDirected (Lifting.eta p)) hsup with ⟨q, hq⟩
    have heq : Lifting.eta.{u, v} p = β.toFun q.1 :=
      liftingPoset_le_iff_eq.mp hq (by rw [liftingDCPO_eta_dom]; exact Omega.holds_one_intro)
    have hdom : (β.toFun q.1).dom.Holds := by
      rw [← heq, liftingDCPO_eta_dom]; exact Omega.holds_one_intro
    exact ⟨PropTrunc.mk ⟨q.1, Omega.witnessOfHolds hdom⟩⟩
  ⟨T, ⟨hT_to, hP_to, fun _ ↦ PropTrunc.isProp _ _ _, fun _ ↦ hP _ _⟩⟩

/-- From `IsSmall.{u, v} P`, construct a `SmallCompactBasis` for `(liftingDCPO.{v, u} P).toDCPO`. -/
noncomputable def smallCompactBasis_lifting_of_isSmall {P : Type u} (sP : IsSmall.{u, v} P) :
    SmallCompactBasis (liftingDCPO.{v, u} P).toDCPO :=
  (liftingDCPO_smallCompactBasis sP.1).ofIso (lifting_iso_of_equiv.{v, u, v} sP.2.symm)

/-- Example `\label{lifting-structurally-algebraic-but-no-small-basis}` (Sec. 7.3, ll. 3089–3118):
`(liftingDCPO.{v, u} P).toDCPO` is algebraic (via `liftingDCPO_algebraicityData P`), and for a
proposition `P : Type u`, it has a small compact basis iff `P` is `v`-small. -/
theorem hasSmallCompactBasis_lifting_iff_isSmall {P : Type u} (hP : IsProp P) :
    HasSmallCompactBasis (liftingDCPO.{v, u} P).toDCPO ↔ Nonempty (IsSmall.{u, v} P) :=
  ⟨fun h ↦ let ⟨κ⟩ := (hasSmallCompactBasis_iff_nonempty _).mp h
     ⟨smallBasis_lifting_isSmall hP κ.toSmallBasis⟩,
   fun ⟨sP⟩ ↦ (smallCompactBasis_lifting_of_isSmall sP).hasSmallCompactBasis⟩

/-- Variant of `\label{lifting-structurally-algebraic-but-no-small-basis}` for `HasSmallBasis`. -/
theorem hasSmallBasis_lifting_iff_isSmall {P : Type u} (hP : IsProp P) :
    HasSmallBasis (liftingDCPO.{v, u} P).toDCPO ↔ Nonempty (IsSmall.{u, v} P) :=
  ⟨fun h ↦ let ⟨β⟩ := (hasSmallBasis_iff_nonempty _).mp h
     ⟨smallBasis_lifting_isSmall hP β⟩,
   fun ⟨sP⟩ ↦ (smallCompactBasis_lifting_of_isSmall sP).toSmallBasis.hasSmallBasis⟩

/-- Requiring `(liftingDCPO.{v, u} P).toDCPO` to have a small basis for every proposition
`P : Type u` is equivalent to `PropositionalResizing.{u, v}`
(note: in Lean 4 CIC `propositionalResizing_in_lean` holds unconditionally). -/
theorem all_lifting_hasSmallBasis_iff_propositionalResizing :
    (∀ (P : Type u), IsProp P → HasSmallBasis (liftingDCPO.{v, u} P).toDCPO) ↔
      PropositionalResizing.{u, v} :=
  ⟨fun h P hP ↦ (hasSmallBasis_lifting_iff_isSmall hP).mp (h P hP),
   fun hr P hP ↦ (hasSmallBasis_lifting_iff_isSmall hP).mpr (hr P hP)⟩

/-- Requiring `(liftingDCPO.{v, u} P).toDCPO` to have a small compact basis for every
proposition `P : Type u` is equivalent to `PropositionalResizing.{u, v}`. -/
theorem all_lifting_hasSmallCompactBasis_iff_propositionalResizing :
    (∀ (P : Type u), IsProp P → HasSmallCompactBasis (liftingDCPO.{v, u} P).toDCPO) ↔
      PropositionalResizing.{u, v} :=
  ⟨fun h P hP ↦ (hasSmallCompactBasis_lifting_iff_isSmall hP).mp (h P hP),
   fun hr P hP ↦ (hasSmallCompactBasis_lifting_iff_isSmall hP).mpr (hr P hP)⟩

/-- Poset of ordinals in universe `v` (`Ordinal.{v}`) ordered by `≤`
(Example `\label{ordinals-structurally-continuous-but-no-small-basis}`, ll. 3120–3186). -/
noncomputable def ordinalPoset : Poset.{v + 1, v} where
  toPreorder :=
    { carrier := Ordinal.{v}
      le := fun a b ↦ Omega.ofProp.{v} (a ≤ b)
      leRefl := fun _ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr le_rfl)
      leTrans := fun _ _ _ hab hbc ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr
        (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hab)).trans
          ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hbc)))) }
  leAntisymm := fun _ _ hab hba ↦ PLift.up
    (le_antisymm ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hab))
      ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hba)))

@[simp] theorem ordinalPoset_le_iff (a b : Ordinal.{v}) :
    ordinalPoset.{v}.Le a b ↔ a ≤ b := Omega.holds_ofProp _

/-- The large algebraic `v`-dcpo of ordinals `Ordinal.{v}` with suprema given by `Ordinal.iSup`. -/
noncomputable def ordinalDCPO : DCPO.{v, v + 1, v} where
  toPoset := ordinalPoset.{v}
  dirSup := fun I α _ ↦
    let f : I → Ordinal.{v} := α
    (⨆ i, f i : Ordinal.{v})
  isSupDirSup := fun I α _ ↦ PLift.up (by
    let f : I → Ordinal.{v} := α
    exact ⟨fun i ↦ (ordinalPoset_le_iff (f i) (⨆ j, f j : Ordinal.{v})).mpr (Ordinal.le_iSup f i),
      fun y hy ↦ (ordinalPoset_le_iff (⨆ j, f j : Ordinal.{v}) y).mpr (Ordinal.iSup_le fun i ↦
        (ordinalPoset_le_iff (f i) y).mp (hy i))⟩)

@[simp] theorem ordinalDCPO_le_iff (a b : Ordinal.{v}) :
    ordinalDCPO.{v}.Le a b ↔ a ≤ b := Omega.holds_ofProp _

/-- Directed suprema in `ordinalDCPO.{v}` coincide with `Ordinal.iSup`. -/
theorem ordinalDCPO_sup_eq {I : Type v} (α : I → Ordinal.{v})
    (h : IsDirected ordinalDCPO.{v}.toPoset α) :
    ordinalDCPO.{v}.sup α h = (⨆ i, α i : Ordinal.{v}) :=
  isSupremum_unique ordinalDCPO.{v}.toPoset (ordinalDCPO.{v}.isSup_sup α h)
    ⟨fun i ↦ (ordinalDCPO_le_iff _ _).mpr (Ordinal.le_iSup α i),
     fun _ hy ↦ (ordinalDCPO_le_iff _ _).mpr (Ordinal.iSup_le fun i ↦
       (ordinalDCPO_le_iff _ _).mp (hy i))⟩

/-- Local smallness witness for `ordinalDCPO.{v}`. -/
def ordinalDCPO_locallySmall : LocalSmall.{v, v + 1, v} ordinalDCPO.{v} :=
  fun _ _ ↦ IsSmall.self _

/-- `0` is compact in `ordinalDCPO.{v}`. -/
theorem ordinal_zero_isCompact : IsCompact ordinalDCPO.{v} (0 : Ordinal.{v}) := by
  intro I α hdir _
  let f : I → Ordinal.{v} := α
  rcases (isDirected_iff _).mp hdir with ⟨⟨i₀⟩, _⟩
  exact ⟨i₀, (ordinalDCPO_le_iff (0 : Ordinal.{v}) (f i₀)).mpr zero_le⟩

/-- Fact (i) of `\label{ordinals-structurally-continuous-but-no-small-basis}` (ll. 3143–3144,
3163–3174): every successor ordinal `a + 1` is compact in `ordinalDCPO.{v}`. -/
theorem ordinal_succ_isCompact (a : Ordinal.{v}) : IsCompact ordinalDCPO.{v} (a + 1) := by
  intro I α hdir hle
  let f : I → Ordinal.{v} := α
  have hle' : ordinalDCPO.{v}.Le (a + 1) (⨆ i, f i : Ordinal.{v}) := by
    have hsup := ordinalDCPO_sup_eq f hdir
    exact hsup ▸ hle
  have hlt : a < (⨆ i, f i : Ordinal.{v}) :=
    Order.add_one_le_iff.mp ((ordinalDCPO_le_iff (a + 1) (⨆ i, f i : Ordinal.{v})).mp hle')
  rcases Ordinal.lt_iSup_iff.mp hlt with ⟨i, hi⟩
  exact ⟨i, (ordinalDCPO_le_iff (a + 1) (f i)).mpr (Order.add_one_le_iff.mpr hi)⟩

/-- Fact (ii) of `\label{ordinals-structurally-continuous-but-no-small-basis}` (ll. 3145–3148,
3176–3185): every ordinal `a : Ordinal.{v}` is the supremum of `(i : a.ToType) ↦ typein i + 1`. -/
theorem ordinal_isSup_succ_lt (a : Ordinal.{v}) :
    IsSupremum ordinalDCPO.{v}.toPoset
      (fun i : a.ToType ↦ Ordinal.typein (α := a.ToType) (· < ·) i + 1) a := by
  refine ⟨fun i ↦ (ordinalDCPO_le_iff _ a).mpr
      (Order.add_one_le_iff.mpr (Ordinal.typein_lt_self i)),
    fun y hy ↦ (ordinalDCPO_le_iff a y).mpr ?_⟩
  let y' : Ordinal.{v} := y
  change a ≤ y'
  by_contra hnot
  have hya : y' < a := lt_of_not_ge hnot
  have hy_type : y' < Ordinal.type (α := a.ToType) (· < ·) := by
    simpa only [Ordinal.type_toType] using hya
  let i : a.ToType := Ordinal.enum (α := a.ToType) (· < ·) ⟨y', hy_type⟩
  have hle : Ordinal.typein (α := a.ToType) (· < ·) i + 1 ≤ y' :=
    (ordinalDCPO_le_iff _ y').mp (hy i)
  have hti : Ordinal.typein (α := a.ToType) (· < ·) i = y' :=
    Ordinal.typein_enum (α := a.ToType) (· < ·) hy_type
  rw [hti] at hle
  exact (Order.lt_succ y').not_ge (by simpa only [Order.succ_eq_add_one] using hle)

/-- Finite join of a family of ordinals indexed by a list. -/
noncomputable def ordinalListJoin {α : Type v} (f : α → Ordinal.{v}) : List α → Ordinal.{v}
  | [] => 0
  | x :: xs => max (f x) (ordinalListJoin f xs)

/-- `ordinalListJoin` distributes as `max` over list concatenation. -/
theorem ordinalListJoin_append {α : Type v} (f : α → Ordinal.{v}) (l₁ l₂ : List α) :
    ordinalListJoin f (l₁ ++ l₂) = max (ordinalListJoin f l₁) (ordinalListJoin f l₂) := by
  induction l₁ with
  | nil => simp [ordinalListJoin]
  | cons x xs ih => simp [ordinalListJoin, ih, max_assoc]

/-- Finite joins of compact ordinals are compact in `ordinalDCPO.{v}`. -/
theorem ordinalListJoin_isCompact {α : Type v} (f : α → Ordinal.{v})
    (hc : ∀ x : α, IsCompact ordinalDCPO.{v} (f x)) (l : List α) :
    IsCompact ordinalDCPO.{v} (ordinalListJoin f l) := by
  induction l with
  | nil => exact ordinal_zero_isCompact
  | cons x xs ih =>
    refine binaryJoin_isCompact (hc x) ih ⟨?_, ?_, ?_⟩
    · exact (ordinalDCPO_le_iff (f x) _).mpr (le_max_left _ _)
    · exact (ordinalDCPO_le_iff (ordinalListJoin f xs) _).mpr (le_max_right _ _)
    · intro w hx hw
      let w' : Ordinal.{v} := w
      exact (ordinalDCPO_le_iff _ w').mpr
        (max_le ((ordinalDCPO_le_iff (f x) w').mp hx)
          ((ordinalDCPO_le_iff (ordinalListJoin f xs) w').mp hw))

/-- Directification of `i ↦ typein i + 1` gives explicit `AlgebraicityData` for `ordinalDCPO.{v}`
(Example `\label{ordinals-structurally-continuous-but-no-small-basis}`, ll. 3150–3154). -/
noncomputable def ordinalDCPO_algebraicityData : AlgebraicityData ordinalDCPO.{v} := fun a ↦
  let a' : Ordinal.{v} := a
  let f : a'.ToType → Ordinal.{v} := fun i ↦ Ordinal.typein (α := a'.ToType) (· < ·) i + 1
  let fam : List a'.ToType → Ordinal.{v} := ordinalListJoin f
  have hdir : IsDirected ordinalDCPO.{v}.toPoset fam := by
    refine (isDirected_iff _).mpr ⟨⟨[]⟩, fun l₁ l₂ ↦ ⟨l₁ ++ l₂, ?_, ?_⟩⟩
    · refine (ordinalDCPO_le_iff (fam l₁) (fam (l₁ ++ l₂))).mpr ?_
      change ordinalListJoin f l₁ ≤ ordinalListJoin f (l₁ ++ l₂)
      rw [ordinalListJoin_append]; exact le_max_left _ _
    · refine (ordinalDCPO_le_iff (fam l₂) (fam (l₁ ++ l₂))).mpr ?_
      change ordinalListJoin f l₂ ≤ ordinalListJoin f (l₁ ++ l₂)
      rw [ordinalListJoin_append]; exact le_max_right _ _
  let α : IndFam.{v} ordinalDCPO.{v}.toPoset.toPreorder := IndFam.ofDirected fam hdir
  have hsup : indSupMap ordinalDCPO.{v} α = a' := by
    refine isSupremum_unique ordinalDCPO.{v}.toPoset (indSupMap_isSupremum ordinalDCPO.{v} α)
      ⟨fun l ↦ ?_, fun y hy ↦ ?_⟩
    · induction l with
      | nil => exact (ordinalDCPO_le_iff (0 : Ordinal.{v}) a').mpr zero_le
      | cons x xs ih =>
        exact (ordinalDCPO_le_iff _ a').mpr (max_le
          ((ordinalDCPO_le_iff (f x) a').mp ((ordinal_isSup_succ_lt a').1 x))
          ((ordinalDCPO_le_iff (fam xs) a').mp ih))
    · let y' : Ordinal.{v} := y
      refine (ordinal_isSup_succ_lt a').2 y' fun i ↦ ?_
      have h1 := (ordinalDCPO_le_iff (fam [i]) y').mp (hy [i])
      exact (ordinalDCPO_le_iff (f i) y').mpr ((le_max_left (f i) 0).trans h1)
  ⟨α, PLift.up ⟨hsup, fun l ↦ ordinalListJoin_isCompact f
    (fun _ ↦ ordinal_succ_isCompact _) l⟩⟩

/-- `ordinalDCPO.{v}` is algebraic. -/
theorem ordinalDCPO_isAlgebraic : IsAlgebraic ordinalDCPO.{v} :=
  ordinalDCPO_algebraicityData.isAlgebraic

/-- `ordinalDCPO.{v}` is continuous. -/
theorem ordinalDCPO_isContinuous : IsContinuous ordinalDCPO.{v} :=
  ordinalDCPO_isAlgebraic.isContinuous

/-- Example `\label{ordinals-structurally-continuous-but-no-small-basis}` (ll. 3135–3137):
`ordinalDCPO.{v}` admits no small basis. -/
theorem ordinalDCPO_no_smallBasis (β : SmallBasis ordinalDCPO.{v}) : False := by
  let y : Ordinal.{v} := ⨆ b : β.idx, β.toFun b
  let u : Ordinal.{v} := y + 1
  have hub : IsUpperBound ordinalDCPO.{v}.toPoset (β.ddsetFam u) y := fun p ↦
    (ordinalDCPO_le_iff (β.toFun p.1) y).mpr (Ordinal.le_iSup β.toFun p.1)
  have hle : u ≤ y := (ordinalDCPO_le_iff u y).mp ((β.isSup u).2 y hub)
  exact (Order.lt_succ y).not_ge (by simpa only [Order.succ_eq_add_one] using hle)

/-- `ordinalDCPO.{v}` does not have an unspecified small basis. -/
theorem ordinalDCPO_not_hasSmallBasis : ¬ HasSmallBasis ordinalDCPO.{v} := fun h ↦
  let ⟨β⟩ := (hasSmallBasis_iff_nonempty _).mp h; ordinalDCPO_no_smallBasis β

/-- `ordinalDCPO.{v}` does not have an unspecified small compact basis. -/
theorem ordinalDCPO_not_hasSmallCompactBasis : ¬ HasSmallCompactBasis ordinalDCPO.{v} := fun h ↦
  let ⟨κ⟩ := (hasSmallCompactBasis_iff_nonempty _).mp h; ordinalDCPO_no_smallBasis κ.toSmallBasis

/-! ### Section 7.4: The canonical basis of compact elements (ll. 3188–3341) -/

/-- Type `K := Σ c : D.carrier, PLift (IsCompact D c)` of compact elements of `D`. -/
def CompactElements (D : DCPO.{v, u, t}) : Type u :=
  Σ c : D.carrier, PLift (IsCompact D c)

/-- Type `Σ c : D.carrier, PLift (IsCompact D c ∧ D.Le c x)` of compact elements below `x`. -/
def CompactBelow (D : DCPO.{v, u, t}) (x : D.carrier) : Type u :=
  Σ c : D.carrier, PLift (IsCompact D c ∧ D.Le c x)

/-- `CompactElements D` is a set. -/
theorem compactElements_isSet (D : DCPO.{v, u, t}) : IsSet (CompactElements D) :=
  isSet_all _

/-- Lemma `\label{dir-sup-of-compact-elts-below}` (Sec. 7.4, ll. 3229–3268): every element `x`
of an algebraic dcpo is the directed supremum of all compact elements below `x`. -/
theorem algebraic_dirSup_of_compactBelow {D : DCPO.{v, u, t}} (hD : IsAlgebraic D)
    (x : D.carrier) :
    IsDirected D.toPoset (fun p : CompactBelow D x ↦ p.1) ∧
      IsSupremum D.toPoset (fun p : CompactBelow D x ↦ p.1) x := by
  rcases (isAlgebraic_iff_nonempty D).mp hD with ⟨A⟩
  let κ := A.approxFam x
  have hκ_le : ∀ i : κ.idx, D.Le (κ.family i) x := fun i ↦ by
    have h := le_indSupMap D κ i; rwa [A.sup_eq x] at h
  have hdir : IsDirected D.toPoset (fun p : CompactBelow D x ↦ p.1) := by
    refine (isDirected_iff D.toPoset).mpr ?_
    rcases (isDirected_iff D.toPoset).mp κ.isDirected with ⟨⟨i₀⟩, hsemi⟩
    refine ⟨⟨⟨κ.family i₀, PLift.up ⟨A.isCompact x i₀, hκ_le i₀⟩⟩⟩, ?_⟩
    rintro ⟨c₁, ⟨hc₁, hle₁⟩⟩ ⟨c₂, ⟨hc₂, hle₂⟩⟩
    have hsup_eq : x = D.sup κ.family κ.isDirected :=
      (A.sup_eq x).symm.trans (indSupMap_eq_sup D κ)
    rcases hc₁ κ.family κ.isDirected (hsup_eq ▸ hle₁) with ⟨i₁, hi₁⟩
    rcases hc₂ κ.family κ.isDirected (hsup_eq ▸ hle₂) with ⟨i₂, hi₂⟩
    rcases hsemi i₁ i₂ with ⟨i, hk₁, hk₂⟩
    exact ⟨⟨κ.family i, PLift.up ⟨A.isCompact x i, hκ_le i⟩⟩,
      D.le_trans hi₁ hk₁, D.le_trans hi₂ hk₂⟩
  refine ⟨hdir, fun p ↦ p.2.down.2, fun y hy ↦ ?_⟩
  rw [← A.sup_eq x]
  exact indSupMap_le D fun i ↦ hy ⟨κ.family i, PLift.up ⟨A.isCompact x i, hκ_le i⟩⟩

/-- Equivalence `CompactElements D ≃ TypeImage (fun b ↦ ⟨κ.toFun b, κ.compact' b⟩)`
witnessing the surjection argument of Lemma `\label{K-is-small'}`. -/
noncomputable def compactElements_equiv_typeImage {D : DCPO.{v, u, t}} (κ : SmallCompactBasis D) :
    CompactElements D ≃
      TypeImage (fun b : κ.idx ↦ (⟨κ.toFun b, κ.compact' b⟩ : CompactElements D)) where
  toFun k := ⟨k, by
    classical
    refine Classical.choice ?_
    rcases κ.exists_eq_of_isCompact k.2.down with ⟨b, hb⟩
    refine ⟨Quot.mk _ ⟨b, ?_⟩⟩
    rcases k with ⟨c, ⟨hc⟩⟩
    dsimp only at hb; subst hb; rfl⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨k, q⟩
    have hquot : ∀ q₁ q₂ : Quot (fun _ _ : {b : κ.idx //
        (⟨κ.toFun b, κ.compact' b⟩ : CompactElements D) = k} ↦ True), q₁ = q₂ :=
      fun q₁ q₂ ↦ Quot.inductionOn q₁ fun _ ↦ Quot.inductionOn q₂ fun _ ↦ Quot.sound trivial
    exact Sigma.ext rfl (heq_of_eq (hquot _ _))

/-- Lemma `\label{K-is-small'}` (Sec. 7.4, ll. 3270–3292):
using `Foundations.set_replacement`, a small compact basis renders `CompactElements D` `v`-small. -/
noncomputable def SmallCompactBasis.compactElementsSmall {D : DCPO.{v, u, t}}
    (κ : SmallCompactBasis D) : IsSmall.{u, v} (CompactElements D) :=
  IsSmall.of_equiv (compactElements_equiv_typeImage κ)
    (set_replacement (IsSmall.self κ.idx)
      (fun b : κ.idx ↦ (⟨κ.toFun b, κ.compact' b⟩ : CompactElements D)))

/-- Corollary of `\label{K-is-small'}`: `HasSmallCompactBasis D` implies
`Nonempty (IsSmall.{u, v} (CompactElements D))`. -/
theorem HasSmallCompactBasis.compactElementsSmall {D : DCPO.{v, u, t}}
    (h : HasSmallCompactBasis D) : Nonempty (IsSmall.{u, v} (CompactElements D)) :=
  let ⟨κ⟩ := (hasSmallCompactBasis_iff_nonempty D).mp h; ⟨κ.compactElementsSmall⟩

/-- Lemma `\label{K-is-small'}` (Sec. 7.3, ll. 3274–3275, 3293–3295): under standard Lean axioms,
an unspecified small compact basis (`HasSmallCompactBasisTrunc D`) renders `CompactElements D`
`v`-small. -/
noncomputable def compactElementsSmall_of_hasSmallCompactBasisTrunc {D : DCPO.{v, u, t}}
    (h : HasSmallCompactBasisTrunc D) : IsSmall.{u, v} (CompactElements D) :=
  Classical.choice (PropTrunc.rec (fun κ ↦ ⟨κ.compactElementsSmall⟩) h)

/-- Construct the canonical `SmallCompactBasis` (`K_s ≃ K ↪ D`) on an algebraic locally small dcpo
whose compact elements form a `v`-small type (Sec. 7.3, ll. 3298–3312). -/
def canonicalSmallCompactBasis {D : DCPO.{v, u, t}} (hD : IsAlgebraic D)
    (hK : IsSmall.{u, v} (CompactElements D)) (hloc : LocalSmall D) : SmallCompactBasis D :=
  let e : ∀ x : D.carrier,
      (Σ b : hK.1, PLift (D.Le (hK.2 b).1 x)) ≃ CompactBelow D x := fun x ↦
    let mkEq : ∀ {b₁ b₂ : hK.1} (hb : b₁ = b₂)
        {w₁ : PLift (D.Le (hK.2 b₁).1 x)} {w₂ : PLift (D.Le (hK.2 b₂).1 x)},
        (⟨b₁, w₁⟩ : Σ b : hK.1, PLift (D.Le (hK.2 b).1 x)) = ⟨b₂, w₂⟩ := by
      rintro b _ rfl ⟨_⟩ ⟨_⟩; rfl
    { toFun := fun ⟨b, ⟨hle⟩⟩ ↦ ⟨(hK.2 b).1, PLift.up ⟨(hK.2 b).2.down, hle⟩⟩
      invFun := fun ⟨c, ⟨hc, hle⟩⟩ ↦ ⟨hK.2.symm ⟨c, PLift.up hc⟩, PLift.up (by
        have heq : (hK.2 (hK.2.symm ⟨c, PLift.up hc⟩)).1 = c :=
          congrArg Sigma.fst (hK.2.apply_symm_apply ⟨c, PLift.up hc⟩)
        rwa [heq])⟩
      left_inv := fun ⟨b, ⟨_⟩⟩ ↦
        mkEq (show hK.2.symm ⟨(hK.2 b).1, PLift.up (hK.2 b).2.down⟩ = b from
          hK.2.symm_apply_apply b)
      right_inv := fun ⟨c, ⟨hc, _⟩⟩ ↦ by
        have heq : (hK.2 (hK.2.symm ⟨c, PLift.up hc⟩)).1 = c :=
          congrArg Sigma.fst (hK.2.apply_symm_apply ⟨c, PLift.up hc⟩)
        exact Sigma.ext heq (Subsingleton.helim (by rw [heq]) _ _) }
  { idx := hK.1
    toFun := fun b ↦ (hK.2 b).1
    compact' := fun b ↦ (hK.2 b).2
    directed' := fun x ↦ PLift.up (isDirected_of_equiv (e x).symm (fun p ↦ by
      exact (congrArg Sigma.fst ((e x).apply_symm_apply p) : ((e x) ((e x).symm p)).1 = p.1))
      (algebraic_dirSup_of_compactBelow hD x).1)
    isSup' := fun x ↦ PLift.up (isSupremum_of_equiv (e x).symm (fun p ↦ by
      exact (congrArg Sigma.fst ((e x).apply_symm_apply p) : ((e x) ((e x).symm p)).1 = p.1))
      (algebraic_dirSup_of_compactBelow hD x).2)
    leSmall := fun x b ↦ hloc (hK.2 b).1 x }

/-- Split-support map (Sec. 7.3, ll. 3216–3223 & Proposition ll. 3298–3312): from an unspecified
small compact basis `HasSmallCompactBasisTrunc D`, construct the canonical specified
`SmallCompactBasis D` (`K_s ≃ K ↪ D`) via `algebraic_dirSup_of_compactBelow` and
`compactElementsSmall_of_hasSmallCompactBasisTrunc`. -/
noncomputable def smallCompactBasis_of_hasSmallCompactBasisTrunc {D : DCPO.{v, u, t}}
    (h : HasSmallCompactBasisTrunc D) : SmallCompactBasis D :=
  let hD : IsAlgebraic D :=
    (PropTrunc.rec (fun (κ : SmallCompactBasis D) ↦ κ.hasSmallCompactBasis) h).isAlgebraic
  let hK : IsSmall.{u, v} (CompactElements D) :=
    compactElementsSmall_of_hasSmallCompactBasisTrunc h
  let hloc : LocalSmall D :=
    Classical.choice (PropTrunc.rec (fun (κ : SmallCompactBasis D) ↦ ⟨κ.toLocalSmall⟩) h)
  canonicalSmallCompactBasis hD hK hloc

/-- The index type of `smallCompactBasis_of_hasSmallCompactBasisTrunc h` is equivalent to the
subtype `CompactElements D` (`K_s ≃ K`, Sec. 7.3, l. 3308). -/
noncomputable def smallCompactBasis_idx_equiv_compactElements {D : DCPO.{v, u, t}}
    (h : HasSmallCompactBasisTrunc D) :
    (smallCompactBasis_of_hasSmallCompactBasisTrunc h).idx ≃ CompactElements D :=
  (compactElementsSmall_of_hasSmallCompactBasisTrunc h).2

@[simp] theorem smallCompactBasis_of_hasSmallCompactBasisTrunc_toFun {D : DCPO.{v, u, t}}
    (h : HasSmallCompactBasisTrunc D)
    (b : (smallCompactBasis_of_hasSmallCompactBasisTrunc h).idx) :
    (smallCompactBasis_of_hasSmallCompactBasisTrunc h).toFun b =
      (smallCompactBasis_idx_equiv_compactElements h b).1 :=
  rfl

/-- Proposition (Sec. 7.3, ll. 3298–3312): logical equivalence (bi-implication of types) between
having an unspecified small compact basis (`HasSmallCompactBasisTrunc D`) and having a specified
small compact basis (`SmallCompactBasis D`), constructed via the canonical compact-elements basis
`K_s ≃ K ↪ D`. -/
noncomputable def smallCompactBasis_biimpl_trunc (D : DCPO.{v, u, t}) :
    (HasSmallCompactBasisTrunc D → SmallCompactBasis D) ×
      (SmallCompactBasis D → HasSmallCompactBasisTrunc D) :=
  (smallCompactBasis_of_hasSmallCompactBasisTrunc, PropTrunc.mk)

/-- Canonical-basis characterization of `HasSmallCompactBasis D` combining Lemmas
`\label{dir-sup-of-compact-elts-below}` and `\label{K-is-small'}` with Proposition (ll. 3298–3312):
`D` has a small compact basis iff `D` is algebraic, locally small, and `CompactElements D` is
`v`-small. -/
theorem hasSmallCompactBasis_iff_algebraic_and_compactElementsSmall (D : DCPO.{v, u, t}) :
    HasSmallCompactBasis D ↔
      IsAlgebraic D ∧ Nonempty (IsSmall.{u, v} (CompactElements D)) ∧ Nonempty (LocalSmall D) :=
  ⟨fun h ↦
     let ⟨κ⟩ := (hasSmallCompactBasis_iff_nonempty D).mp h
     ⟨h.isAlgebraic, ⟨κ.compactElementsSmall⟩, ⟨κ.toLocalSmall⟩⟩,
   fun ⟨hD, ⟨hK⟩, ⟨hloc⟩⟩ ↦ (canonicalSmallCompactBasis hD hK hloc).hasSmallCompactBasis⟩

/-- Negative benchmark (ll. 3314–3315): `SmallCompactBasis omegaDCPO.{v}.toDCPO` is not a
proposition. -/
theorem smallCompactBasis_not_isProp_example :
    ¬ IsProp (SmallCompactBasis omegaDCPO.{v}.toDCPO) := by
  intro hprop
  let κ₁ := omegaDCPO_smallCompactBasis.{v}
  let f₂ : TwoU.{v} ⊕ OneU.{v} → Omega.{v} := Sum.elim omegaBasisMap.{v} (fun _ ↦ Omega.zero.{v})
  let κ₂ : SmallCompactBasis omegaDCPO.{v}.toDCPO :=
    { idx := TwoU.{v} ⊕ OneU.{v}
      toFun := f₂
      compact' := fun s ↦ PLift.up (by
        rcases s with b | _
        · exact κ₁.isCompact b
        · exact bot_isCompact omegaDCPO.{v})
      directed' := fun P ↦ PLift.up (by
        refine (isDirected_iff _).mpr ⟨⟨⟨Sum.inl TwoU.zero, PLift.up (omegaDCPO.{v}.bot_le P)⟩⟩,
          ?_⟩
        rintro ⟨s₁, ⟨h₁⟩⟩ ⟨s₂, ⟨h₂⟩⟩
        rcases s₁ with b₁ | _ <;> rcases s₂ with b₂ | _
        · rcases (isDirected_iff _).mp (κ₁.isDirected P) with ⟨_, hsemi⟩
          rcases hsemi ⟨b₁, PLift.up h₁⟩ ⟨b₂, PLift.up h₂⟩ with ⟨⟨k, ⟨hk⟩⟩, hk₁, hk₂⟩
          exact ⟨⟨Sum.inl k, PLift.up hk⟩, hk₁, hk₂⟩
        · exact ⟨⟨Sum.inl b₁, PLift.up h₁⟩, omegaDCPO.{v}.toDCPO.le_refl _, omegaDCPO.{v}.bot_le _⟩
        · exact ⟨⟨Sum.inl b₂, PLift.up h₂⟩, omegaDCPO.{v}.bot_le _, omegaDCPO.{v}.toDCPO.le_refl _⟩
        · exact ⟨⟨Sum.inr OneU.star, PLift.up h₁⟩, omegaDCPO.{v}.toDCPO.le_refl _,
            omegaDCPO.{v}.toDCPO.le_refl _⟩)
      isSup' := fun P ↦ PLift.up ⟨fun p ↦ p.2.down, fun Q hQ ↦
        (κ₁.isSup P).2 Q fun p ↦ hQ ⟨Sum.inl p.1, p.2⟩⟩
      leSmall := fun _ _ ↦ IsSmall.self _ }
  have hidx : TwoU.{v} = (TwoU.{v} ⊕ OneU.{v}) := congrArg SmallCompactBasis.idx (hprop κ₁ κ₂)
  let e : TwoU.{v} ≃ TwoU.{v} ⊕ OneU.{v} := Equiv.cast hidx
  have hcases : ∀ a b c : TwoU.{v}, a = b ∨ a = c ∨ b = c := fun a b c ↦ by
    rcases TwoU.eq_zero_or_one a with rfl | rfl <;>
      rcases TwoU.eq_zero_or_one b with rfl | rfl <;>
      rcases TwoU.eq_zero_or_one c with rfl | rfl <;>
      simp
  rcases hcases (e.symm (Sum.inl TwoU.zero)) (e.symm (Sum.inl TwoU.one))
      (e.symm (Sum.inr OneU.star)) with h | h | h
  · exact TwoU.zero_ne_one (Sum.inl.inj (e.symm.injective h))
  · exact absurd (e.symm.injective h) (by intro h'; cases h')
  · exact absurd (e.symm.injective h) (by intro h'; cases h')

/-- Remark (Sec. 7.4, ll. 3325–3332): `listToPowerset` is not injective. -/
theorem listToPowerset_not_injective_example :
    ∃ (l₁ l₂ : List Bool), l₁ ≠ l₂ ∧ listToPowerset.{0, 0} l₁ = listToPowerset.{0, 0} l₂ := by
  refine ⟨[false, true], [true, false], by decide, Powerset.eq_iff.mpr fun x ↦ ?_⟩
  simp only [listToPowerset_holds, List.mem_cons, List.not_mem_nil, or_false]
  exact or_comm

end
end Papers.arxiv_2407_06956
