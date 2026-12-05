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
public import Papers.arxiv_2407_06956.IndCompletion

/-!
# Continuous and Algebraic Dcpos (Section 5 end, Sections 6.1 and 6.3)

Formalization of approximating families and their coincidence with left adjoints to `⊔`
(Section 5, lines 2092–2163), continuous dcpos and interpolation (Section 6.1, lines 2176–2464),
and algebraic dcpos (Section 6.3, lines 2671–2702) from Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, `arXiv:2407.06956`).

Pseudocontinuity and the poset reflection of the ind-completion (Section 6.2, lines 2465–2668)
appear in `Papers.«arxiv-2407.06956».Pseudocontinuity`.

## Main declarations

- **Approximating families and left-adjoint coincidence** (Sec. 5, ll. 2092–2163):
  `Approximates`, `approximates_iff`, `approximates_isProp`, `approximates_mutually_exceeds`,
  `approximates_iff_isLeftAdjunct` (`\label{approximate-adjunct-coincidence}`),
  `isLeftAdjointToSup_iff_approximates` (`\label{left-adjoint-characterisation}`),
  `leftAdjoint_unique_up_to_exceeds`.
- **Continuous dcpos and continuity data** (Sec. 6.1, ll. 2176–2282): `ContinuityData`,
  `continuityData_equiv_leftAdjoint` (`\label{structural-continuity-in-terms-of-ladj}`),
  `IndFam.sumSelf`, `Approximates.sumSelf`, `IsContinuous`, `IsContinuousTrunc`,
  `isContinuousTrunc_isProp`, `isContinuous_iff_trunc`, `isContinuous_iff_nonempty`,
  `isContinuous_isProp`, `isContinuous_iff_trunc_leftAdjoint`,
  `isContinuous_iff_exists_leftAdjoint` (Prop. l. 2274), `OrderEquiv`, `dcpoIso_equiv_orderEquiv`,
  `ContinuousDCPO`, `continuousDCPO_eq_iff`, `dcpo_eq_iff_toPoset_eq`
  (`\label{equality-of-continuous-dcpos}`).
- **Way-below characterizations and interpolation** (Sec. 6.1, ll. 2283–2393):
  `continuityData_below_iff` (`\label{structurally-continuous-below-characterisation}`),
  `continuityData_wayBelow_iff` (`\label{structurally-continuous-way-below-characterisation}`),
  `nullary_interpolation` (`\label{nullary-interpolation}`), `unary_interpolation`
  (`\label{unary-interpolation}`), `binary_interpolation` (`\label{binary-interpolation}`).
- **Retracts and local smallness** (Sec. 6.1, ll. 2395–2464): `continuityData_of_retract`,
  `continuous_closed_under_retract` (`\label{continuity-closed-under-continuous-retracts}`),
  `WayBelowSmall`, `WayBelowTruncSmall`, `continuous_localSmall_iff_wayBelowSmall`,
  `continuous_localSmall_iff_wayBelowTruncSmall` (`\label{cont-loc-small-iff-way-below-small}`).
- **Algebraic dcpos** (Sec. 6.3, ll. 2671–2702): `AlgebraicityData`, `IsAlgebraic`,
  `IsAlgebraicTrunc`, `isAlgebraic_iff_nonempty`, `isAlgebraic_isProp`,
  `algebraicData_to_continuityData`, `IsAlgebraic.isContinuous`.
- **Concrete domain benchmarks**: `omegaDCPO_algebraicityData`, `omegaDCPO_isAlgebraic`,
  `omegaDCPO_continuityData`, `omegaDCPO_isContinuous`, `liftingDCPO_algebraicityData`,
  `liftingDCPO_isAlgebraic`, `discreteDCPO_algebraicityData`, `discreteDCPO_isAlgebraic`,
  `continuityData_not_isProp_example` (`\label{continuity-prop-vs-data}`),
  `dcpoIso_not_isProp_continuous_example`.

## Source correspondence

- Section 5 (ll. 2092–2163):
  - Approximation definition (i) (ll. 2096–2097) -> `Approximates`.
  - `\label{approximate-adjunct-coincidence}` (ll. 2126–2152) ->
    `approximates_iff_isLeftAdjunct`.
  - `\label{left-adjoint-characterisation}` (ll. 2154–2162) ->
    `isLeftAdjointToSup_iff_approximates`.
- Section 6.1 (`\label{sec:continuous-dcpos}`, ll. 2176–2464):
  - Continuity data (ll. 2183–2188) -> `ContinuityData`.
  - `\label{structural-continuity-in-terms-of-ladj}` (ll. 2192–2209) ->
    `continuityData_equiv_leftAdjoint`.
  - `\label{continuity-prop-vs-data}` (ll. 2211–2247) -> `IndFam.sumSelf`,
    `Approximates.sumSelf`, `approximates_mutually_exceeds`, `continuityData_not_isProp_example`.
  - Continuity definition (ll. 2249–2254) -> `IsContinuous`, `IsContinuousTrunc`.
  - `\label{equality-of-continuous-dcpos}` (ll. 2256–2266) -> `OrderEquiv`,
    `dcpoIso_equiv_orderEquiv`, `continuousDCPO_eq_iff`, `dcpo_eq_iff_toPoset_eq`,
    `dcpoIso_not_isProp_continuous_example` (noting Lean's `Prop`-valued `Eq` satisfies UIP, so
    univalence on `Eq` is incompatible with nontrivial automorphisms; the order-equivalence and
    continuity-erasure parts capture the constructive content).
  - Unspecified left adjoint prop. (ll. 2274–2281) -> `isContinuous_iff_trunc_leftAdjoint`,
    `isContinuous_iff_exists_leftAdjoint`.
  - `\label{structurally-continuous-below-characterisation}` (ll. 2283–2300) ->
    `continuityData_below_iff`.
  - `\label{structurally-continuous-way-below-characterisation}` (ll. 2302–2311) ->
    `continuityData_wayBelow_iff`.
  - `\label{nullary-interpolation}` (ll. 2317–2327) -> `nullary_interpolation`.
  - `\label{unary-interpolation}` (ll. 2333–2383) -> `unary_interpolation`.
  - `\label{binary-interpolation}` (ll. 2387–2392) -> `binary_interpolation`.
  - `\label{continuity-closed-under-continuous-retracts}` (ll. 2400–2434) ->
    `continuityData_of_retract`, `continuous_closed_under_retract`.
  - `\label{cont-loc-small-iff-way-below-small}` (ll. 2441–2459) -> `WayBelowSmall`,
    `WayBelowTruncSmall`, `continuous_localSmall_iff_wayBelowSmall`,
    `continuous_localSmall_iff_wayBelowTruncSmall`.
- Section 6.3 (`\label{sec:algebraic-dcpos}`, ll. 2671–2702):
  - Algebraicity data (ll. 2677–2682) -> `AlgebraicityData`.
  - Algebraicity (ll. 2684–2687) -> `IsAlgebraic`, `IsAlgebraicTrunc`.
  - Algebraic implies continuous lemma (ll. 2689–2701) -> `algebraicData_to_continuityData`,
    `IsAlgebraic.isContinuous`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### Approximating families and left-adjoint coincidence (Sec. 5, ll. 2092–2163) -/

/-- Relating `indSupMap D α` to `D.sup α.family α.isDirected` via supremum uniqueness. -/
theorem indSupMap_eq_sup (D : DCPO.{v, u, t}) (α : IndFam.{v} D.toPoset.toPreorder) :
    indSupMap D α = D.sup α.family α.isDirected :=
  isSupremum_unique D.toPoset (indSupMap_isSupremum D α) (D.isSup_sup α.family α.isDirected)

/-- Definition (Sec. 5, ll. 2096–2097): a `Type v`-indexed directed family `α` in a `v`-dcpo
`D` *approximates* `x : D.carrier` if `indSupMap D α = x` and `WayBelow D (α.family i) x` for
every index `i : α.idx`. -/
def Approximates (D : DCPO.{v, u, t}) (x : D.carrier)
    (α : IndFam.{v} D.toPoset.toPreorder) : Prop :=
  indSupMap D α = x ∧ ∀ i : α.idx, WayBelow D (α.family i) x

theorem approximates_iff (D : DCPO.{v, u, t}) (x : D.carrier)
    (α : IndFam.{v} D.toPoset.toPreorder) :
    Approximates D x α ↔ indSupMap D α = x ∧ ∀ i : α.idx, WayBelow D (α.family i) x :=
  Iff.rfl

theorem approximates_isProp (D : DCPO.{v, u, t}) (x : D.carrier)
    (α : IndFam.{v} D.toPoset.toPreorder) :
    IsProp (Approximates D x α) :=
  isProp_of_prop _

theorem Approximates.sup_eq {D : DCPO.{v, u, t}} {x : D.carrier}
    {α : IndFam.{v} D.toPoset.toPreorder} (h : Approximates D x α) :
    indSupMap D α = x :=
  h.1

theorem Approximates.wayBelow {D : DCPO.{v, u, t}} {x : D.carrier}
    {α : IndFam.{v} D.toPoset.toPreorder} (h : Approximates D x α) (i : α.idx) :
    WayBelow D (α.family i) x :=
  h.2 i

/-- Any two directed families approximating the same element `x` mutually exceed each other. -/
theorem approximates_mutually_exceeds {D : DCPO.{v, u, t}} {x : D.carrier}
    {α β : IndFam.{v} D.toPoset.toPreorder}
    (hα : Approximates D x α) (hβ : Approximates D x β) :
    Exceeds α β ∧ Exceeds β α := by
  have one_dir : ∀ {γ δ : IndFam.{v} D.toPoset.toPreorder},
      Approximates D x γ → Approximates D x δ → Exceeds γ δ := by
    intro γ δ hγ hδ i
    have hle : D.Le x (D.sup δ.family δ.isDirected) := by
      rw [← indSupMap_eq_sup D δ, hδ.sup_eq]
      exact D.le_refl x
    exact (WayBelow.elim (hγ.wayBelow i) δ.family δ.isDirected hle)
  exact ⟨one_dir hα hβ, one_dir hβ hα⟩

/-- Lemma `\label{approximate-adjunct-coincidence}` (Sec. 5, ll. 2126–2152):
a directed family `α` approximates `x` iff it is left adjunct to `x`. -/
theorem approximates_iff_isLeftAdjunct (D : DCPO.{v, u, t}) (x : D.carrier)
    (α : IndFam.{v} D.toPoset.toPreorder) :
    Approximates D x α ↔ IsLeftAdjunct D x α := by
  constructor
  · intro h β
    constructor
    · intro hex
      have hle := indSupMap_monotone D α β ((indPreorder_le_iff α β).mpr hex)
      rw [h.sup_eq] at hle
      exact hle
    · intro hle i
      rw [indSupMap_eq_sup D β] at hle
      exact WayBelow.elim (h.wayBelow i) β.family β.isDirected hle
  · intro hadj
    refine ⟨hadj.sup_eq, fun i ↦ (wayBelow_iff D (α.family i) x).mpr fun {I} β hdir hle ↦ ?_⟩
    let βInd := IndFam.ofDirected β hdir
    have hsup : D.sup β hdir = indSupMap D βInd := by
      refine isSupremum_unique D.toPoset (D.isSup_sup β hdir) ?_
      exact indSupMap_isSupremum D βInd
    rw [hsup] at hle
    exact (exceeds_iff.mp ((hadj βInd).mpr hle)) i

/-- Proposition `\label{left-adjoint-characterisation}` (Sec. 5, ll. 2154–2162):
a map `L : D.carrier → IndFam.{v} D.toPoset.toPreorder` is a left adjoint to `indSupMap D`
iff `L x` approximates `x` for every `x : D.carrier`. -/
theorem isLeftAdjointToSup_iff_approximates (D : DCPO.{v, u, t})
    (L : D.carrier → IndFam.{v} D.toPoset.toPreorder) :
    IsLeftAdjointToSup D L ↔ ∀ x : D.carrier, Approximates D x (L x) :=
  (isLeftAdjointToSup_iff_isLeftAdjunct L).trans
    (forall_congr' fun x ↦ (approximates_iff_isLeftAdjunct D x (L x)).symm)

/-- Any two left adjoints to `indSupMap D` are pointwise mutually exceeding (preorder
isomorphic in `indPreorder.{v} D.toPoset.toPreorder`). -/
theorem leftAdjoint_unique_up_to_exceeds {D : DCPO.{v, u, t}}
    {L₁ L₂ : D.carrier → IndFam.{v} D.toPoset.toPreorder}
    (h₁ : IsLeftAdjointToSup D L₁) (h₂ : IsLeftAdjointToSup D L₂) (x : D.carrier) :
    Exceeds (L₁ x) (L₂ x) ∧ Exceeds (L₂ x) (L₁ x) :=
  approximates_mutually_exceeds
    ((isLeftAdjointToSup_iff_approximates D L₁).mp h₁ x)
    ((isLeftAdjointToSup_iff_approximates D L₂).mp h₂ x)

/-! ### Continuous dcpos and continuity data (Sec. 6.1, ll. 2176–2282) -/

/-- Definition (Sec. 6.1, ll. 2183–2188): *continuity data* for a `v`-dcpo `D` assigns to each
`x : D.carrier` a `Type v`-indexed directed family approximating `x`. -/
def ContinuityData (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  (x : D.carrier) → Σ α : IndFam.{v} D.toPoset.toPreorder, PLift (Approximates D x α)

/-- Extract the approximating directed family at `x` from `C : ContinuityData D`. -/
def ContinuityData.approxFam {D : DCPO.{v, u, t}} (C : ContinuityData D) (x : D.carrier) :
    IndFam.{v} D.toPoset.toPreorder :=
  (C x).1

/-- Proof that `C.approxFam x` approximates `x`. -/
theorem ContinuityData.approximates {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x : D.carrier) : Approximates D x (C.approxFam x) :=
  (C x).2.down

theorem ContinuityData.sup_eq {D : DCPO.{v, u, t}} (C : ContinuityData D) (x : D.carrier) :
    indSupMap D (C.approxFam x) = x :=
  (C.approximates x).sup_eq

theorem ContinuityData.wayBelow {D : DCPO.{v, u, t}} (C : ContinuityData D) (x : D.carrier)
    (i : (C.approxFam x).idx) : WayBelow D ((C.approxFam x).family i) x :=
  (C.approximates x).wayBelow i

/-- Proposition `\label{structural-continuity-in-terms-of-ladj}` (Sec. 6.1, ll. 2192–2209):
the type of continuity data for `D` is equivalent to the type of left adjoints to
`indSupMap D`. -/
def continuityData_equiv_leftAdjoint (D : DCPO.{v, u, t}) :
    ContinuityData D ≃
      Σ L : D.carrier → IndFam.{v} D.toPoset.toPreorder, PLift (IsLeftAdjointToSup D L) where
  toFun C :=
    ⟨fun x ↦ C.approxFam x,
     PLift.up ((isLeftAdjointToSup_iff_approximates D _).mpr fun x ↦ C.approximates x)⟩
  invFun p x :=
    ⟨p.1 x, PLift.up ((isLeftAdjointToSup_iff_approximates D p.1).mp p.2.down x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem continuityData_equiv_leftAdjoint_apply (D : DCPO.{v, u, t})
    (C : ContinuityData D) :
    (continuityData_equiv_leftAdjoint D C).1 = fun x ↦ C.approxFam x :=
  rfl

@[simp] theorem continuityData_equiv_leftAdjoint_symm_apply (D : DCPO.{v, u, t})
    (p : Σ L : D.carrier → IndFam.{v} D.toPoset.toPreorder, PLift (IsLeftAdjointToSup D L))
    (x : D.carrier) :
    ((continuityData_equiv_leftAdjoint D).symm p).approxFam x = p.1 x :=
  rfl

/-- Duplicate an `IndFam` on `α.idx ⊕ α.idx` via `[α, α]` (Remark `\label{continuity-prop-vs-data}`,
ll. 2215–2216). -/
def IndFam.sumSelf {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X) : IndFam.{v, u, t} X where
  idx := α.idx ⊕ α.idx
  family := Sum.elim α.family α.family
  directed := PLift.up (by
    rcases (isDirectedPreorder_iff X).mp α.isDirectedPreorder with ⟨⟨i₀⟩, hsemi⟩
    refine (isDirectedPreorder_iff X).mpr ⟨⟨Sum.inl i₀⟩, ?_⟩
    rintro (i₁ | i₁) (i₂ | i₂) <;>
      rcases hsemi i₁ i₂ with ⟨k, hk₁, hk₂⟩ <;>
      exact ⟨Sum.inl k, hk₁, hk₂⟩)

@[simp] theorem IndFam.sumSelf_idx {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X) :
    (IndFam.sumSelf α).idx = (α.idx ⊕ α.idx) :=
  rfl

@[simp] theorem IndFam.sumSelf_family_inl {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X)
    (i : α.idx) : (IndFam.sumSelf α).family (Sum.inl i) = α.family i :=
  rfl

@[simp] theorem IndFam.sumSelf_family_inr {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X)
    (i : α.idx) : (IndFam.sumSelf α).family (Sum.inr i) = α.family i :=
  rfl

/-- If `α` approximates `x`, then `IndFam.sumSelf α` also approximates `x`. -/
theorem Approximates.sumSelf {D : DCPO.{v, u, t}} {x : D.carrier}
    {α : IndFam.{v} D.toPoset.toPreorder} (h : Approximates D x α) :
    Approximates D x (IndFam.sumSelf α) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · have hsup : IsSupremum D.toPoset (IndFam.sumSelf α).family (indSupMap D α) := by
      refine ⟨?_, ?_⟩
      · rintro (i | i) <;> exact le_indSupMap D α i
      · intro y hy
        exact indSupMap_le D fun i ↦ hy (Sum.inl i)
    exact (isSupremum_unique D.toPoset (indSupMap_isSupremum D _) hsup).trans h.sup_eq
  · rcases s with i | i <;> exact h.wayBelow i

/-- Truncated `Type`-valued continuity witness `‖ContinuityData D‖`. -/
def IsContinuousTrunc (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  PropTrunc (ContinuityData D)

theorem isContinuousTrunc_isProp (D : DCPO.{v, u, t}) : IsProp (IsContinuousTrunc D) :=
  PropTrunc.isProp _

/-- Definition (Sec. 6.1, ll. 2249–2254): a `v`-dcpo `D` is *continuous* if it admits
unspecified continuity data (`Nonempty (PropTrunc (ContinuityData D))`). -/
def IsContinuous (D : DCPO.{v, u, t}) : Prop :=
  Nonempty (IsContinuousTrunc D)

theorem isContinuous_iff_trunc (D : DCPO.{v, u, t}) :
    IsContinuous D ↔ Nonempty (IsContinuousTrunc D) :=
  Iff.rfl

theorem isContinuous_iff_nonempty (D : DCPO.{v, u, t}) :
    IsContinuous D ↔ Nonempty (ContinuityData D) :=
  propTrunc_iff_nonempty

theorem isContinuous_isProp (D : DCPO.{v, u, t}) : IsProp (IsContinuous D) :=
  isProp_of_prop _

theorem ContinuityData.isContinuous {D : DCPO.{v, u, t}} (C : ContinuityData D) :
    IsContinuous D :=
  (isContinuous_iff_nonempty D).mpr ⟨C⟩

/-- Proposition (Sec. 6.1, ll. 2274–2281): `D` is continuous iff the type of left adjoints to
`indSupMap D` is truncated-inhabited. -/
theorem isContinuous_iff_trunc_leftAdjoint (D : DCPO.{v, u, t}) :
    IsContinuous D ↔
      Nonempty (PropTrunc
        (Σ L : D.carrier → IndFam.{v} D.toPoset.toPreorder, PLift (IsLeftAdjointToSup D L))) := by
  rw [isContinuous_iff_nonempty, propTrunc_iff_nonempty]
  exact ⟨fun ⟨C⟩ ↦ ⟨continuityData_equiv_leftAdjoint D C⟩,
    fun ⟨p⟩ ↦ ⟨(continuityData_equiv_leftAdjoint D).symm p⟩⟩

/-- Existential formulation of Prop. l. 2274: `D` is continuous iff `indSupMap D` has a left
adjoint. -/
theorem isContinuous_iff_exists_leftAdjoint (D : DCPO.{v, u, t}) :
    IsContinuous D ↔
      ∃ L : D.carrier → IndFam.{v} D.toPoset.toPreorder, IsLeftAdjointToSup D L := by
  rw [isContinuous_iff_trunc_leftAdjoint, propTrunc_iff_nonempty]
  exact ⟨fun ⟨L, h⟩ ↦ ⟨L, h.down⟩, fun ⟨L, h⟩ ↦ ⟨L, PLift.up h⟩⟩

/-! ### Isomorphisms, order-equivalences, and SIP note (`\label{equality-of-continuous-dcpos}`) -/

/-- Order-preserving and order-reflecting equivalence between two posets. -/
structure OrderEquiv (P : Poset.{u, t}) (Q : Poset.{u', t'}) : Type (max 1 u u') where
  /-- Underlying equivalence of carrier types. -/
  toEquiv : P.carrier ≃ Q.carrier
  /-- Proof that `toEquiv` preserves and reflects the partial order. -/
  map_le_iff' : PLift (∀ x y : P.carrier, P.Le x y ↔ Q.Le (toEquiv x) (toEquiv y))

@[ext]
theorem OrderEquiv.ext {P : Poset.{u, t}} {Q : Poset.{u', t'}} {e₁ e₂ : OrderEquiv P Q}
    (h : ∀ x : P.carrier, e₁.toEquiv x = e₂.toEquiv x) : e₁ = e₂ := by
  rcases e₁ with ⟨f₁, hf₁⟩
  rcases e₂ with ⟨f₂, hf₂⟩
  have heq : f₁ = f₂ := Equiv.ext h
  subst heq
  have hp : hf₁ = hf₂ := Subsingleton.elim _ _
  subst hp
  rfl

theorem OrderEquiv.map_le_iff {P : Poset.{u, t}} {Q : Poset.{u', t'}} (e : OrderEquiv P Q)
    (x y : P.carrier) : P.Le x y ↔ Q.Le (e.toEquiv x) (e.toEquiv y) :=
  e.map_le_iff'.down x y

theorem OrderEquiv.monotone {P : Poset.{u, t}} {Q : Poset.{u', t'}} (e : OrderEquiv P Q)
    {x y : P.carrier} (h : P.Le x y) : Q.Le (e.toEquiv x) (e.toEquiv y) :=
  (e.map_le_iff x y).mp h

theorem OrderEquiv.orderReflecting {P : Poset.{u, t}} {Q : Poset.{u', t'}} (e : OrderEquiv P Q)
    {x y : P.carrier} (h : Q.Le (e.toEquiv x) (e.toEquiv y)) : P.Le x y :=
  (e.map_le_iff x y).mpr h

/-- Identity `DCPOIso`. -/
def DCPOIso.refl (D : DCPO.{v, u, t}) : DCPOIso D D where
  toHom := ScottContinuousHom.id D
  invHom := ScottContinuousHom.id D
  leftInv _ := PLift.up rfl
  rightInv _ := PLift.up rfl

/-- Extensionality for `DCPOIso D E`: determined by the underlying forward map `toHom.toFun`. -/
theorem dcpoIso_ext {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {φ ψ : DCPOIso D E}
    (h : ∀ x : D.carrier, φ.toHom.toFun x = ψ.toHom.toFun x) : φ = ψ := by
  rcases φ with ⟨f₁, g₁, l₁, r₁⟩
  rcases ψ with ⟨f₂, g₂, l₂, r₂⟩
  have hf : f₁ = f₂ := ScottContinuousHom.ext h
  subst hf
  have hg : g₁ = g₂ := ScottContinuousHom.ext fun y ↦ by
    have hr := (r₁ y).down
    have hl := (l₂ (g₁.toFun y)).down
    rw [hr] at hl
    exact hl.symm
  subst hg
  have hl_eq : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  have hr_eq : r₁ = r₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl_eq hr_eq
  rfl

/-- Constructive core of Proposition `\label{equality-of-continuous-dcpos}` (Sec. 6.1,
ll. 2256–2266): dcpo isomorphisms between `D` and `E` are equivalent to order-preserving and
order-reflecting equivalences between their underlying posets. -/
def dcpoIso_equiv_orderEquiv (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    DCPOIso D E ≃ OrderEquiv D.toPoset E.toPoset where
  toFun φ :=
    { toEquiv :=
        { toFun := φ.toHom.toFun
          invFun := φ.invHom.toFun
          left_inv := fun x ↦ (φ.leftInv x).down
          right_inv := fun y ↦ (φ.rightInv y).down }
      map_le_iff' := PLift.up fun x y ↦
        ⟨fun h ↦ φ.toHom.monotone h, fun h ↦ by
          have hinv := φ.invHom.monotone h
          change D.Le (φ.invHom.toFun (φ.toHom.toFun x))
            (φ.invHom.toFun (φ.toHom.toFun y)) at hinv
          rw [(φ.leftInv x).down, (φ.leftInv y).down] at hinv
          exact hinv⟩ }
  invFun e :=
    { toHom :=
        { toFun := e.toEquiv
          continuous' := PLift.up fun α hdir ↦ by
            refine ⟨fun i ↦ e.monotone (D.le_sup α hdir i), fun y hy ↦ ?_⟩
            have hy' : IsUpperBound D.toPoset α (e.toEquiv.symm y) := fun i ↦ by
              refine e.orderReflecting ?_
              rw [Equiv.apply_symm_apply]
              exact hy i
            have hle := e.monotone (D.sup_le hdir hy')
            rwa [Equiv.apply_symm_apply] at hle }
      invHom :=
        { toFun := e.toEquiv.symm
          continuous' := PLift.up fun β hdir ↦ by
            refine ⟨fun i ↦ e.orderReflecting ?_, fun x hx ↦ ?_⟩
            · simp only [Function.comp_apply, Equiv.apply_symm_apply]
              exact E.le_sup β hdir i
            · have hx' : IsUpperBound E.toPoset β (e.toEquiv x) := fun i ↦ by
                have hi := e.monotone (hx i)
                simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
                exact hi
              refine e.orderReflecting ?_
              rw [Equiv.apply_symm_apply]
              exact E.sup_le hdir hx' }
      leftInv := fun x ↦ PLift.up (e.toEquiv.symm_apply_apply x)
      rightInv := fun y ↦ PLift.up (e.toEquiv.apply_symm_apply y) }
  left_inv _ := dcpoIso_ext fun _ ↦ rfl
  right_inv _ := OrderEquiv.ext fun _ ↦ rfl

/-- Equality of continuous `v`-dcpos ignores the `IsContinuous` proof (`isContinuous_isProp`). -/
theorem continuousDCPO_eq_iff (D E : Σ C : DCPO.{v, u, t}, PLift (IsContinuous C)) :
    D = E ↔ D.1 = E.1 := by
  constructor
  · intro h; exact congrArg Sigma.fst h
  · rcases D with ⟨D, ⟨hD⟩⟩
    rcases E with ⟨E, ⟨hE⟩⟩
    intro h
    dsimp only at h
    subst h
    rfl

/-- Equality of `v`-dcpos reduces to equality of their underlying posets
(`directed_completeness_is_prop`). -/
theorem dcpo_eq_iff_toPoset_eq (D E : DCPO.{v, u, t}) : D = E ↔ D.toPoset = E.toPoset := by
  constructor
  · intro h; exact congrArg DCPO.toPoset h
  · rcases D with ⟨P, s₁, hs₁⟩
    rcases E with ⟨Q, s₂, hs₂⟩
    intro h
    dsimp only at h
    subst h
    have hprop := directed_completeness_is_prop.{v} P
    let f₁ : (I : Type v) → (α : I → P.carrier) → IsDirected P α →
        Σ x : P.carrier, PLift (IsSupremum P α x) :=
      fun I α hdir ↦ ⟨s₁ I α (PLift.up hdir), hs₁ I α (PLift.up hdir)⟩
    let f₂ : (I : Type v) → (α : I → P.carrier) → IsDirected P α →
        Σ x : P.carrier, PLift (IsSupremum P α x) :=
      fun I α hdir ↦ ⟨s₂ I α (PLift.up hdir), hs₂ I α (PLift.up hdir)⟩
    have hfeq : f₁ = f₂ := hprop f₁ f₂
    have hs_eq : s₁ = s₂ := by
      funext I α hdir
      exact congrArg Sigma.fst (congrFun (congrFun (congrFun hfeq I) α) hdir.down)
    subst hs_eq
    have hhs : hs₁ = hs₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    subst hhs
    rfl

/-! ### Way-below characterizations and interpolation (Sec. 6.1, ll. 2283–2393) -/

theorem continuityData_le_iff_approx_le {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x y : D.carrier) :
    D.Le x y ↔ ∀ i : (C.approxFam x).idx, D.Le ((C.approxFam x).family i) y := by
  constructor
  · intro hxy i
    exact D.le_trans (le_of_wayBelow (C.wayBelow x i)) hxy
  · intro hy
    rw [← C.sup_eq x]
    exact indSupMap_le D hy

theorem continuityData_approx_le_iff_wayBelow {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x y : D.carrier) :
    (∀ i : (C.approxFam x).idx, D.Le ((C.approxFam x).family i) y) ↔
      ∀ i : (C.approxFam x).idx, WayBelow D ((C.approxFam x).family i) y := by
  constructor
  · intro hy i
    have hle : D.Le x y := (continuityData_le_iff_approx_le C x y).mpr hy
    have hwb : WayBelow D ((C.approxFam x).family i) x := C.wayBelow x i
    exact @le_wayBelow_le D ((C.approxFam x).family i) ((C.approxFam x).family i) x y
      (D.le_refl _) hwb hle
  · intro hwb i
    exact le_of_wayBelow (hwb i)

theorem continuityData_le_iff_approx_wayBelow {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x y : D.carrier) :
    D.Le x y ↔ ∀ i : (C.approxFam x).idx, WayBelow D ((C.approxFam x).family i) y :=
  (continuityData_le_iff_approx_le C x y).trans (continuityData_approx_le_iff_wayBelow C x y)

/-- Lemma `\label{structurally-continuous-below-characterisation}` (Sec. 6.1, ll. 2283–2300):
three-way equivalence between `x ≤ y`, `∀ i, α_x(i) ≤ y`, and `∀ i, α_x(i) ≪ y`. -/
theorem continuityData_below_iff {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x y : D.carrier) :
    (D.Le x y ↔ ∀ i : (C.approxFam x).idx, D.Le ((C.approxFam x).family i) y) ∧
    ((∀ i : (C.approxFam x).idx, D.Le ((C.approxFam x).family i) y) ↔
      ∀ i : (C.approxFam x).idx, WayBelow D ((C.approxFam x).family i) y) ∧
    (D.Le x y ↔ ∀ i : (C.approxFam x).idx, WayBelow D ((C.approxFam x).family i) y) :=
  ⟨continuityData_le_iff_approx_le C x y,
   continuityData_approx_le_iff_wayBelow C x y,
   continuityData_le_iff_approx_wayBelow C x y⟩

/-- Lemma `\label{structurally-continuous-way-below-characterisation}` (Sec. 6.1, ll. 2302–2311):
in a dcpo with continuity data, `x ≪ y` iff `x ≤ α_y(i)` for some `i`. -/
theorem continuityData_wayBelow_iff {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x y : D.carrier) :
    WayBelow D x y ↔ ∃ i : (C.approxFam y).idx, D.Le x ((C.approxFam y).family i) := by
  constructor
  · intro hxy
    have hle : D.Le y (D.sup (C.approxFam y).family (C.approxFam y).isDirected) := by
      rw [← indSupMap_eq_sup D (C.approxFam y), C.sup_eq y]
      exact D.le_refl y
    exact hxy.elim (C.approxFam y).family (C.approxFam y).isDirected hle
  · rintro ⟨i, hi⟩
    exact le_wayBelow_le hi (C.wayBelow y i) (D.le_refl y)

/-- Nullary interpolation from continuity data. -/
theorem ContinuityData.nullary_interpolation {D : DCPO.{v, u, t}} (C : ContinuityData D)
    (x : D.carrier) : ∃ y : D.carrier, WayBelow D y x := by
  rcases (isDirected_iff D.toPoset).mp (C.approxFam x).isDirected with ⟨⟨i⟩, _⟩
  exact ⟨(C.approxFam x).family i, C.wayBelow x i⟩

/-- Lemma `\label{nullary-interpolation}` (Sec. 6.1, ll. 2317–2327):
for every element `x` of a continuous dcpo, there exists `y` with `y ≪ x`. -/
theorem nullary_interpolation {D : DCPO.{v, u, t}} (hD : IsContinuous D) (x : D.carrier) :
    ∃ y : D.carrier, WayBelow D y x := by
  rcases (isContinuous_iff_nonempty D).mp hD with ⟨C⟩
  exact C.nullary_interpolation x

/-- Unary interpolation from continuity data (Johnstone–Joyal predicative proof). -/
theorem ContinuityData.unary_interpolation {D : DCPO.{v, u, t}} (C : ContinuityData D)
    {x y : D.carrier} (hxy : WayBelow D x y) :
    ∃ d : D.carrier, WayBelow D x d ∧ WayBelow D d y := by
  let αy := C.approxFam y
  let βhat : αy.idx → IndFam.{v} D.toPoset.toPreorder := fun i ↦ C.approxFam (αy.family i)
  have hdir_βhat : IsDirectedPreorder (indPreorder.{v} D.toPoset.toPreorder) βhat := by
    rcases (isDirected_iff D.toPoset).mp αy.isDirected with ⟨⟨i₀⟩, hsemi⟩
    refine (isDirectedPreorder_iff (indPreorder.{v} D.toPoset.toPreorder)).mpr ⟨⟨i₀⟩, ?_⟩
    intro i₁ i₂
    rcases hsemi i₁ i₂ with ⟨i, hi₁, hi₂⟩
    have exceed_step : ∀ {i' : αy.idx}, D.Le (αy.family i') (αy.family i) →
        Exceeds (βhat i') (βhat i) := by
      intro i' hi' j
      have hwb_j : WayBelow D ((βhat i').family j) (D.sup (βhat i).family (βhat i).isDirected) := by
        have hwb0 : WayBelow D ((βhat i').family j) (αy.family i') :=
          C.wayBelow (αy.family i') j
        have hle0 : D.Le (αy.family i') (D.sup (βhat i).family (βhat i).isDirected) := by
          rw [← indSupMap_eq_sup D (βhat i), C.sup_eq (αy.family i)]
          exact hi'
        exact @le_wayBelow_le D ((βhat i').family j) ((βhat i').family j) (αy.family i')
          (D.sup (βhat i).family (βhat i).isDirected) (D.le_refl _) hwb0 hle0
      exact WayBelow.elim hwb_j (βhat i).family (βhat i).isDirected (D.le_refl _)
    refine ⟨i, (indPreorder_le_iff _ _).mpr (exceed_step hi₁),
      (indPreorder_le_iff _ _).mpr (exceed_step hi₂)⟩
  let γ : IndFam.{v} D.toPoset.toPreorder := indSup βhat hdir_βhat
  have hy_le : D.Le y (D.sup γ.family γ.isDirected) := by
    rw [← indSupMap_eq_sup D γ]
    refine (continuityData_le_iff_approx_le C y (indSupMap D γ)).mpr fun i ↦ ?_
    rw [← C.sup_eq (αy.family i)]
    refine indSupMap_le D fun j ↦ ?_
    exact le_indSupMap D γ ⟨i, j⟩
  rcases WayBelow.elim hxy γ.family γ.isDirected hy_le with ⟨⟨i, j⟩, hle⟩
  refine ⟨αy.family i, ?_, C.wayBelow y i⟩
  have hwb_ij : WayBelow D ((βhat i).family j) (αy.family i) := C.wayBelow (αy.family i) j
  exact @le_wayBelow_le D x ((βhat i).family j) (αy.family i) (αy.family i)
    hle hwb_ij (D.le_refl _)

/-- Lemma `\label{unary-interpolation}` (Sec. 6.1, ll. 2333–2383):
if `x ≪ y` in a continuous dcpo `D`, there exists `d` with `x ≪ d` and `d ≪ y`. -/
theorem unary_interpolation {D : DCPO.{v, u, t}} (hD : IsContinuous D)
    {x y : D.carrier} (hxy : WayBelow D x y) :
    ∃ d : D.carrier, WayBelow D x d ∧ WayBelow D d y := by
  rcases (isContinuous_iff_nonempty D).mp hD with ⟨C⟩
  exact C.unary_interpolation hxy

/-- Binary interpolation from continuity data. -/
theorem ContinuityData.binary_interpolation {D : DCPO.{v, u, t}} (C : ContinuityData D)
    {x y z : D.carrier} (hxz : WayBelow D x z) (hyz : WayBelow D y z) :
    ∃ d : D.carrier, WayBelow D x d ∧ WayBelow D y d ∧ WayBelow D d z := by
  rcases (continuityData_wayBelow_iff C x z).mp hxz with ⟨i₁, hi₁⟩
  rcases (continuityData_wayBelow_iff C y z).mp hyz with ⟨i₂, hi₂⟩
  rcases (isDirected_iff D.toPoset).mp (C.approxFam z).isDirected with ⟨_, hsemi⟩
  rcases hsemi i₁ i₂ with ⟨k, hk₁, hk₂⟩
  rcases C.unary_interpolation (C.wayBelow z k) with ⟨d, hkd, hdz⟩
  exact ⟨d,
    le_wayBelow_le (D.le_trans hi₁ hk₁) hkd (D.le_refl d),
    le_wayBelow_le (D.le_trans hi₂ hk₂) hkd (D.le_refl d),
    hdz⟩

/-- Lemma `\label{binary-interpolation}` (Sec. 6.1, ll. 2387–2392):
if `x ≪ z` and `y ≪ z` in a continuous dcpo `D`, there exists `d` with `x ≪ d`, `y ≪ d`,
and `d ≪ z`. -/
theorem binary_interpolation {D : DCPO.{v, u, t}} (hD : IsContinuous D)
    {x y z : D.carrier} (hxz : WayBelow D x z) (hyz : WayBelow D y z) :
    ∃ d : D.carrier, WayBelow D x d ∧ WayBelow D y d ∧ WayBelow D d z := by
  rcases (isContinuous_iff_nonempty D).mp hD with ⟨C⟩
  exact C.binary_interpolation hxz hyz

/-! ### Continuous retracts and local smallness (Sec. 6.1, ll. 2395–2464) -/

/-- Continuity data transfers along a continuous retract
(`\label{continuity-closed-under-continuous-retracts}`, ll. 2404–2434). -/
def continuityData_of_retract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (CE : ContinuityData E) : ContinuityData D := by
  intro x
  let α := CE.approxFam (R.sectionHom.toFun x)
  let β : IndFam.{v} D.toPoset.toPreorder :=
    IndFam.ofDirected (R.retractionHom.toFun ∘ α.family)
      (ScottContinuous.isDirected_image R.retractionHom.continuous α.isDirected)
  refine ⟨β, PLift.up ⟨?_, ?_⟩⟩
  · rw [indSupMap_eq_sup D β]
    change D.sup (R.retractionHom.toFun ∘ α.family)
      (ScottContinuous.isDirected_image R.retractionHom.continuous α.isDirected) = x
    rw [← ScottContinuous.map_sup R.retractionHom.continuous α.family α.isDirected]
    rw [← indSupMap_eq_sup E α, CE.sup_eq (R.sectionHom.toFun x), R.retract x]
  · intro i
    exact continuousRetract_wayBelow_criterion R (CE.wayBelow (R.sectionHom.toFun x) i)

/-- Theorem `\label{continuity-closed-under-continuous-retracts}` (Sec. 6.1, ll. 2400–2434):
if `D` is a continuous retract of a continuous `v`-dcpo `E`, then `D` is continuous. -/
theorem continuous_closed_under_retract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (R : ContinuousRetract D E) (hE : IsContinuous E) : IsContinuous D := by
  rcases (isContinuous_iff_trunc E).mp hE with ⟨t⟩
  exact (isContinuous_iff_trunc D).mpr ⟨PropTrunc.map (continuityData_of_retract R) t⟩

/-- `v`-smallness of the `WayBelow` relation on a `v`-dcpo `D`. -/
def WayBelowSmall (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  (x y : D.carrier) → IsSmall.{0, v} (PLift (WayBelow D x y))

/-- `v`-smallness of the `Type`-valued truncated way-below relation `WayBelowTrunc D`. -/
def WayBelowTruncSmall (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) :=
  (x y : D.carrier) → IsSmall.{max (v + 1) u t, v} (WayBelowTrunc D x y)

/-- From `ContinuityData D` and `LocalSmall D`, construct `WayBelowSmall D` predicatively via
`∃ i : I_y, x ≤ α_y(i)` (`\label{cont-loc-small-iff-way-below-small}`, ll. 2441–2459). -/
noncomputable def localSmall_to_wayBelowSmall_of_continuityData {D : DCPO.{v, u, t}}
    (C : ContinuityData D) (hloc : LocalSmall D) : WayBelowSmall D := by
  intro x y
  let T : Type v := PropTrunc (Σ i : (C.approxFam y).idx, (hloc x ((C.approxFam y).family i)).1)
  have hT_to : T → PLift (WayBelow D x y) :=
    PropTrunc.elim (fun ⟨_⟩ ⟨_⟩ ↦ rfl) fun ⟨i, w⟩ ↦
      PLift.up ((continuityData_wayBelow_iff C x y).mpr
        ⟨i, (D.toPoset.le_iff_witness).mpr ⟨(hloc x ((C.approxFam y).family i)).2 w⟩⟩)
  have hT_from : PLift (WayBelow D x y) → T := fun h ↦ by
    classical
    refine Classical.choice ?_
    rcases (continuityData_wayBelow_iff C x y).mp h.down with ⟨i, hi⟩
    exact ⟨PropTrunc.mk ⟨i, (hloc x ((C.approxFam y).family i)).2.symm
      (Omega.witnessOfHolds hi)⟩⟩
  exact ⟨T, ⟨hT_to, hT_from, fun _ ↦ PropTrunc.isProp _ _ _, fun ⟨_⟩ ↦ rfl⟩⟩

/-- From `ContinuityData D` and `WayBelowSmall D`, construct `LocalSmall D` predicatively via
`∀ i : I_x, α_x(i) ≪ y` (`\label{cont-loc-small-iff-way-below-small}`, ll. 2441–2459). -/
def wayBelowSmall_to_localSmall_of_continuityData {D : DCPO.{v, u, t}}
    (C : ContinuityData D) (hwb : WayBelowSmall D) : LocalSmall D := by
  intro x y
  let T : Type v := (i : (C.approxFam x).idx) → (hwb ((C.approxFam x).family i) y).1
  have hT_prop : IsProp T :=
    isProp_pi fun i ↦ isProp_equiv_left (hwb ((C.approxFam x).family i) y).2 (fun ⟨_⟩ ⟨_⟩ ↦ rfl)
  have hT_to : T → D.LeWitness x y := fun f ↦
    Omega.witnessOfHolds ((continuityData_le_iff_approx_wayBelow C x y).mpr fun i ↦
      ((hwb ((C.approxFam x).family i) y).2 (f i)).down)
  have hT_from : D.LeWitness x y → T := fun w i ↦
    (hwb ((C.approxFam x).family i) y).2.symm (PLift.up
      ((continuityData_le_iff_approx_wayBelow C x y).mp (Omega.holdsOfWitness w) i))
  exact ⟨T, ⟨hT_to, hT_from, fun _ ↦ hT_prop _ _, fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _⟩⟩

/-- Constructive-except-`Classical.choice` extraction of `WayBelowTrunc D x y` from
`WayBelow D x y`. -/
noncomputable def wayBelowTrunc_of_wayBelow {D : DCPO.{v, u, t}} {x y : D.carrier}
    (h : WayBelow D x y) : WayBelowTrunc D x y :=
  fun α hdir hle ↦ by
    classical
    have hex := WayBelow.elim h α hdir (Omega.holdsOfWitness hle)
    exact Quot.mk _ ⟨Classical.choose hex, Omega.witnessOfHolds (Classical.choose_spec hex)⟩

/-- From `ContinuityData D` and `LocalSmall D`, construct `WayBelowTruncSmall D`. -/
noncomputable def localSmall_to_wayBelowTruncSmall_of_continuityData {D : DCPO.{v, u, t}}
    (C : ContinuityData D) (hloc : LocalSmall D) : WayBelowTruncSmall D := by
  intro x y
  let T : Type v := PropTrunc (Σ i : (C.approxFam y).idx, (hloc x ((C.approxFam y).family i)).1)
  have hT_to : T → WayBelowTrunc D x y :=
    PropTrunc.elim (P := WayBelowTrunc D x y) (wayBelowTrunc_isProp D x y) fun ⟨i, w⟩ ↦
      wayBelowTrunc_of_wayBelow ((continuityData_wayBelow_iff C x y).mpr
        ⟨i, (D.toPoset.le_iff_witness).mpr ⟨(hloc x ((C.approxFam y).family i)).2 w⟩⟩)
  have hT_from : WayBelowTrunc D x y → T := fun wt ↦ by
    classical
    refine Classical.choice ?_
    have hwb : WayBelow D x y := (wayBelow_iff_trunc D x y).mpr ⟨wt⟩
    rcases (continuityData_wayBelow_iff C x y).mp hwb with ⟨i, hi⟩
    exact ⟨PropTrunc.mk ⟨i, (hloc x ((C.approxFam y).family i)).2.symm
      (Omega.witnessOfHolds hi)⟩⟩
  exact ⟨T, ⟨hT_to, hT_from, fun _ ↦ PropTrunc.isProp _ _ _,
    fun _ ↦ wayBelowTrunc_isProp D x y _ _⟩⟩

/-- From `ContinuityData D` and `WayBelowTruncSmall D`, construct `LocalSmall D`. -/
noncomputable def wayBelowTruncSmall_to_localSmall_of_continuityData {D : DCPO.{v, u, t}}
    (C : ContinuityData D) (hwb : WayBelowTruncSmall D) : LocalSmall D := by
  intro x y
  let T : Type v := (i : (C.approxFam x).idx) → (hwb ((C.approxFam x).family i) y).1
  have hT_prop : IsProp T :=
    isProp_pi fun i ↦ isProp_equiv_left (hwb ((C.approxFam x).family i) y).2
      (wayBelowTrunc_isProp D _ _)
  have hT_to : T → D.LeWitness x y := fun f ↦
    Omega.witnessOfHolds ((continuityData_le_iff_approx_wayBelow C x y).mpr fun i ↦
      (wayBelow_iff_trunc D _ _).mpr ⟨(hwb ((C.approxFam x).family i) y).2 (f i)⟩)
  have hT_from : D.LeWitness x y → T := fun w i ↦
    have hwb_i : WayBelow D ((C.approxFam x).family i) y :=
      (continuityData_le_iff_approx_wayBelow C x y).mp (Omega.holdsOfWitness w) i
    (hwb ((C.approxFam x).family i) y).2.symm (wayBelowTrunc_of_wayBelow hwb_i)
  exact ⟨T, ⟨hT_to, hT_from, fun _ ↦ hT_prop _ _, fun _ ↦ D.toPoset.leWitness_isProp _ _ _ _⟩⟩

/-- Proposition `\label{cont-loc-small-iff-way-below-small}` (Sec. 6.1, ll. 2441–2459):
a continuous dcpo is locally small iff its way-below relation has small truth values. -/
theorem continuous_localSmall_iff_wayBelowSmall {D : DCPO.{v, u, t}} (hD : IsContinuous D) :
    Nonempty (LocalSmall D) ↔ Nonempty (WayBelowSmall D) := by
  rcases (isContinuous_iff_nonempty D).mp hD with ⟨C⟩
  exact ⟨fun ⟨hloc⟩ ↦ ⟨localSmall_to_wayBelowSmall_of_continuityData C hloc⟩,
    fun ⟨hwb⟩ ↦ ⟨wayBelowSmall_to_localSmall_of_continuityData C hwb⟩⟩

/-- Truncated variant of `\label{cont-loc-small-iff-way-below-small}` for `WayBelowTruncSmall`. -/
theorem continuous_localSmall_iff_wayBelowTruncSmall {D : DCPO.{v, u, t}}
    (hD : IsContinuous D) :
    Nonempty (LocalSmall D) ↔ Nonempty (WayBelowTruncSmall D) := by
  rcases (isContinuous_iff_nonempty D).mp hD with ⟨C⟩
  exact ⟨fun ⟨hloc⟩ ↦ ⟨localSmall_to_wayBelowTruncSmall_of_continuityData C hloc⟩,
    fun ⟨hwb⟩ ↦ ⟨wayBelowTruncSmall_to_localSmall_of_continuityData C hwb⟩⟩

/-! ### Algebraic dcpos (Sec. 6.3, ll. 2671–2702) -/

/-- Definition (Sec. 6.3, ll. 2677–2682): *algebraicity data* for a `v`-dcpo `D` assigns to each
`x : D.carrier` a `Type v`-indexed directed family of compact elements with supremum `x`. -/
def AlgebraicityData (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  (x : D.carrier) → Σ α : IndFam.{v} D.toPoset.toPreorder,
    PLift (indSupMap D α = x ∧ ∀ i : α.idx, IsCompact D (α.family i))

/-- Extract the compact approximating directed family at `x` from `A : AlgebraicityData D`. -/
def AlgebraicityData.approxFam {D : DCPO.{v, u, t}} (A : AlgebraicityData D) (x : D.carrier) :
    IndFam.{v} D.toPoset.toPreorder :=
  (A x).1

/-- Proof that `A.approxFam x` has supremum `x`. -/
theorem AlgebraicityData.sup_eq {D : DCPO.{v, u, t}} (A : AlgebraicityData D) (x : D.carrier) :
    indSupMap D (A.approxFam x) = x :=
  (A x).2.down.1

/-- Proof that every element of `A.approxFam x` is compact in `D`. -/
theorem AlgebraicityData.isCompact {D : DCPO.{v, u, t}} (A : AlgebraicityData D) (x : D.carrier)
    (i : (A.approxFam x).idx) : IsCompact D ((A.approxFam x).family i) :=
  (A x).2.down.2 i

/-- Truncated `Type`-valued algebraicity witness `‖AlgebraicityData D‖`. -/
def IsAlgebraicTrunc (D : DCPO.{v, u, t}) : Type (max (v + 1) u) :=
  PropTrunc (AlgebraicityData D)

theorem isAlgebraicTrunc_isProp (D : DCPO.{v, u, t}) : IsProp (IsAlgebraicTrunc D) :=
  PropTrunc.isProp _

/-- Definition (Sec. 6.3, ll. 2684–2687): a `v`-dcpo `D` is *algebraic* if it admits unspecified
algebraicity data (`Nonempty (PropTrunc (AlgebraicityData D))`). -/
def IsAlgebraic (D : DCPO.{v, u, t}) : Prop :=
  Nonempty (IsAlgebraicTrunc D)

theorem isAlgebraic_iff_trunc (D : DCPO.{v, u, t}) :
    IsAlgebraic D ↔ Nonempty (IsAlgebraicTrunc D) :=
  Iff.rfl

theorem isAlgebraic_iff_nonempty (D : DCPO.{v, u, t}) :
    IsAlgebraic D ↔ Nonempty (AlgebraicityData D) :=
  propTrunc_iff_nonempty

theorem isAlgebraic_isProp (D : DCPO.{v, u, t}) : IsProp (IsAlgebraic D) :=
  isProp_of_prop _

theorem AlgebraicityData.isAlgebraic {D : DCPO.{v, u, t}} (A : AlgebraicityData D) :
    IsAlgebraic D :=
  (isAlgebraic_iff_nonempty D).mpr ⟨A⟩

/-- Algebraicity data yields continuity data (Lemma, Sec. 6.3, ll. 2689–2701). -/
def algebraicData_to_continuityData {D : DCPO.{v, u, t}} (A : AlgebraicityData D) :
    ContinuityData D := fun x ↦
  ⟨A.approxFam x, PLift.up ⟨A.sup_eq x, fun i ↦ by
    have hcomp : WayBelow D ((A.approxFam x).family i) ((A.approxFam x).family i) :=
      (isCompact_iff D _).mp (A.isCompact x i)
    have hle : D.Le ((A.approxFam x).family i) x := by
      have h := le_indSupMap D (A.approxFam x) i
      rwa [A.sup_eq x] at h
    exact @le_wayBelow_le D ((A.approxFam x).family i) ((A.approxFam x).family i)
      ((A.approxFam x).family i) x (D.le_refl _) hcomp hle⟩⟩

/-- Lemma (Sec. 6.3, ll. 2689–2701): every algebraic dcpo is continuous. -/
theorem IsAlgebraic.isContinuous {D : DCPO.{v, u, t}} (hD : IsAlgebraic D) :
    IsContinuous D := by
  rcases (isAlgebraic_iff_trunc D).mp hD with ⟨t⟩
  exact (isContinuous_iff_trunc D).mpr ⟨PropTrunc.map algebraicData_to_continuityData t⟩

/-! ### Concrete non-vacuity and counterexample benchmarks -/

/-- Explicit algebraicity data for `omegaDCPO.{v}` via `omegaDCPO_leftAdjoint`. -/
noncomputable def omegaDCPO_algebraicityData : AlgebraicityData omegaDCPO.{v}.toDCPO := fun P ↦
  ⟨omegaDCPO_leftAdjoint.{v} P, PLift.up
    ⟨omegaDCPO_leftAdjoint_isLeftAdjointToSup.sup_eq P, fun s ↦ by
      rcases s with _ | _
      · exact omega_one_isCompact
      · exact bot_isCompact omegaDCPO.{v}⟩⟩

/-- `omegaDCPO.{v}` is algebraic. -/
theorem omegaDCPO_isAlgebraic : IsAlgebraic omegaDCPO.{v}.toDCPO :=
  omegaDCPO_algebraicityData.isAlgebraic

/-- Explicit continuity data for `omegaDCPO.{v}`, induced by `omegaDCPO_algebraicityData`. -/
noncomputable def omegaDCPO_continuityData : ContinuityData omegaDCPO.{v}.toDCPO :=
  algebraicData_to_continuityData omegaDCPO_algebraicityData.{v}

/-- `omegaDCPO.{v}` is continuous. -/
theorem omegaDCPO_isContinuous : IsContinuous omegaDCPO.{v}.toDCPO :=
  omegaDCPO_isAlgebraic.isContinuous

/-- Explicit algebraicity data for `liftingDCPO.{v, u} X`. -/
noncomputable def liftingDCPO_algebraicityData (X : Type u) :
    AlgebraicityData (liftingDCPO.{v, u} X).toDCPO := fun (a : Lifting.{u, v} X) ↦
  let fam : a.dom.Witness ⊕ OneU.{v} → (liftingDCPO.{v, u} X).toDCPO.carrier := fun s ↦
    match s with
    | Sum.inl p => Lifting.eta (a.val p)
    | Sum.inr _ => Lifting.bot
  have hdir : IsDirected (liftingDCPO.{v, u} X).toDCPO.toPoset fam := by
    refine (isDirected_iff _).mpr ⟨⟨Sum.inr OneU.star⟩, ?_⟩
    rintro (p₁ | _) (p₂ | _)
    · refine ⟨Sum.inl p₁, (liftingDCPO.{v, u} X).toDCPO.le_refl _, ?_⟩
      obtain rfl : p₁ = p₂ := Omega.Witness.isProp a.dom p₁ p₂
      exact (liftingDCPO.{v, u} X).toDCPO.le_refl _
    · exact ⟨Sum.inl p₁, (liftingDCPO.{v, u} X).toDCPO.le_refl _, liftingDCPO_isBot _⟩
    · exact ⟨Sum.inl p₂, liftingDCPO_isBot _, (liftingDCPO.{v, u} X).toDCPO.le_refl _⟩
    · exact ⟨Sum.inr OneU.star, (liftingDCPO.{v, u} X).toDCPO.le_refl _,
        (liftingDCPO.{v, u} X).toDCPO.le_refl _⟩
  let α := IndFam.ofDirected fam hdir
  have hsup : indSupMap (liftingDCPO.{v, u} X).toDCPO α = a := by
    refine (liftingDCPO.{v, u} X).toDCPO.le_antisymm ?_ ?_
    · refine indSupMap_le (liftingDCPO.{v, u} X).toDCPO ?_
      rintro (p | _)
      · refine liftingPoset_le_iff_eq.mpr fun _ ↦ Lifting.ext ?_ fun _ wb ↦ ?_
        · have hα_inl : α.family (Sum.inl p) = Lifting.eta (a.val p) := rfl
          rw [hα_inl, liftingDCPO_eta_dom]
          exact ⟨fun _ ↦ Omega.holdsOfWitness p, fun _ ↦ Omega.holds_one_intro⟩
        · exact congrArg a.val (Omega.Witness.isProp a.dom p wb)
      · exact liftingDCPO_isBot a
    · refine liftingPoset_le_iff_eq.mpr fun ha ↦ ?_
      let p := Omega.witnessOfHolds ha
      have hη : a = Lifting.eta (a.val p) := Lifting.ext
        (by rw [liftingDCPO_eta_dom]; exact ⟨fun _ ↦ Omega.holds_one_intro, fun _ ↦ ha⟩)
        (fun wa _ ↦ congrArg a.val (Omega.Witness.isProp a.dom wa p))
      have hle := le_indSupMap (liftingDCPO.{v, u} X).toDCPO α (Sum.inl p)
      exact hη.trans (liftingPoset_le_iff_eq.mp hle (by
        rw [liftingDCPO_eta_dom]
        exact Omega.holds_one_intro))
  ⟨α, PLift.up ⟨hsup, fun s ↦ by
    rcases s with p | _
    · exact lifting_eta_isCompact (a.val p)
    · exact bot_isCompact (liftingDCPO.{v, u} X)⟩⟩

/-- `liftingDCPO.{v, u} X` is algebraic and hence continuous. -/
theorem liftingDCPO_isAlgebraic (X : Type u) :
    IsAlgebraic (liftingDCPO.{v, u} X).toDCPO :=
  (isAlgebraic_iff_nonempty _).mpr ⟨liftingDCPO_algebraicityData X⟩

/-- Every element of `discreteDCPO.{v} X` is compact. -/
theorem discreteDCPO_isCompact (X : Type u) (x : X) :
    IsCompact (discreteDCPO.{v} X) x := by
  intro I α hdir hle
  rcases (isDirected_iff _).mp hdir with ⟨⟨i₀⟩, _⟩
  have h1 : (discreteDCPO.{v} X).Le (α i₀) ((discreteDCPO.{v} X).sup α hdir) :=
    (discreteDCPO.{v} X).le_sup α hdir i₀
  have h2 : (discreteDCPO.{v} X).Le x (α i₀) := by
    change (Omega.ofProp (x = α i₀)).Holds
    change (Omega.ofProp (x = (discreteDCPO.{v} X).sup α hdir)).Holds at hle
    change (Omega.ofProp (α i₀ = (discreteDCPO.{v} X).sup α hdir)).Holds at h1
    rw [Omega.holds_ofProp] at hle h1 ⊢
    exact hle.trans h1.symm
  exact ⟨i₀, h2⟩

/-- Explicit algebraicity data for `discreteDCPO.{v} X`. -/
noncomputable def discreteDCPO_algebraicityData (X : Type u) :
    AlgebraicityData (discreteDCPO.{v} X) := fun x ↦
  ⟨IndFam.singleton.{v} (discreteDCPO.{v} X).toPoset.toPreorder x,
   PLift.up ⟨indSupMap_singleton _ x, fun _ ↦ discreteDCPO_isCompact X x⟩⟩

/-- `discreteDCPO.{v} X` is algebraic and continuous. -/
theorem discreteDCPO_isAlgebraic (X : Type u) :
    IsAlgebraic (discreteDCPO.{v} X) :=
  (isAlgebraic_iff_nonempty _).mpr ⟨discreteDCPO_algebraicityData X⟩

/-- Remark `\label{continuity-prop-vs-data}` (Sec. 6.1, ll. 2211–2216):
having continuity data is not a proposition (`¬ IsProp (ContinuityData omegaDCPO.{v}.toDCPO)`). -/
theorem continuityData_not_isProp_example :
    ¬ IsProp (ContinuityData omegaDCPO.{v}.toDCPO) := by
  intro hprop
  let C₁ : ContinuityData omegaDCPO.{v}.toDCPO := omegaDCPO_continuityData.{v}
  let C₂ : ContinuityData omegaDCPO.{v}.toDCPO := fun P ↦
    ⟨IndFam.sumSelf (C₁.approxFam P), PLift.up (C₁.approximates P).sumSelf⟩
  have heq : C₁ = C₂ := hprop C₁ C₂
  have hidx : (C₁.approxFam Omega.zero.{v}).idx = (C₂.approxFam Omega.zero.{v}).idx :=
    congrArg (fun C ↦ (C.approxFam Omega.zero.{v}).idx) heq
  have hidx_eq : (C₁.approxFam Omega.zero.{v}).idx = (Omega.zero.{v}.Witness ⊕ OneU.{v}) := rfl
  have hprop_w : IsProp (Omega.zero.{v}.Witness ⊕ OneU.{v}) := by
    rintro (w₁ | _) (w₂ | _)
    · exact False.elim (Omega.holds_zero (Omega.holdsOfWitness w₁))
    · exact False.elim (Omega.holds_zero (Omega.holdsOfWitness w₁))
    · exact False.elim (Omega.holds_zero (Omega.holdsOfWitness w₂))
    · rfl
  have hprop_idx : IsProp (C₁.approxFam Omega.zero.{v}).idx := hidx_eq ▸ hprop_w
  have hprop_sum : IsProp (C₂.approxFam Omega.zero.{v}).idx := hidx ▸ hprop_idx
  have hne := hprop_sum (Sum.inl (Sum.inr OneU.star)) (Sum.inr (Sum.inr OneU.star))
  cases hne

/-- Counterexample illustrating why `(D = E) ≃ DCPOIso D E` fails for Lean's `Prop`-valued
equality (`UIP`): `discreteDCPO.{v} TwoU.{v}` is continuous (even algebraic) and admits two
distinct automorphisms (`id` and bit-flip). -/
theorem dcpoIso_not_isProp_continuous_example :
    ∃ D : DCPO.{v, v, v}, IsContinuous D ∧ ¬ IsProp (DCPOIso D D) := by
  let D := discreteDCPO.{v} TwoU.{v}
  refine ⟨D, (discreteDCPO_isAlgebraic.{v} TwoU.{v}).isContinuous, fun hprop ↦ ?_⟩
  let swap : TwoU.{v} → TwoU.{v} := fun b ↦
    match b with
    | (false, u) => (true, u)
    | (true, u) => (false, u)
  have hswap_inv : ∀ b : TwoU.{v}, swap (swap b) = b := by
    rintro ⟨⟨⟩, ⟨⟩⟩ <;> rfl
  let e : OrderEquiv D.toPoset D.toPoset :=
    { toEquiv := ⟨swap, swap, hswap_inv, hswap_inv⟩
      map_le_iff' := PLift.up fun a b ↦ by
        change (Omega.ofProp (a = b)).Holds ↔ (Omega.ofProp (swap a = swap b)).Holds
        rw [Omega.holds_ofProp, Omega.holds_ofProp]
        exact ⟨fun h ↦ congrArg swap h,
          fun h ↦ (hswap_inv a).symm.trans ((congrArg swap h).trans (hswap_inv b))⟩ }
  let φ : DCPOIso D D := (dcpoIso_equiv_orderEquiv D D).symm e
  have heq : DCPOIso.refl D = φ := hprop (DCPOIso.refl D) φ
  have hzero : (DCPOIso.refl D).toHom.toFun TwoU.zero = φ.toHom.toFun TwoU.zero :=
    congrArg (fun ψ ↦ ψ.toHom.toFun TwoU.zero) heq
  exact TwoU.zero_ne_one hzero

end
end Papers.arxiv_2407_06956
