module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.BallFiniteness

/-!
# Quotient Space `RootedDigraphSpace`, Ball Projections, and Lifted Invariants

This module constructs the canonical `Type 0` quotient space `RootedDigraphSpace`
(`\mathscr{G}_\star`) of ball-finite, forward-backward connected rooted digraphs modulo pointed
isomorphism (`sec-LC-RG` of `arXiv:2403.02137v1`), together with all lifted local and global
invariants:

1. **Quotient space and projections**:
   `RootedCountableDigraph`, `rootedCountableSetoid`, `RootedDigraphSpace`, canonical embeddings
   `toRootedCountableDigraph`, `toRootedDigraphSpace`, `finToRootedDigraphSpace`, and `r`-ball
   projections `ballClass` with `eq_iff_forall_ballClass_eq` (König uniqueness).
2. **Lifted invariants and ball-locality**:
   `inCompENatCardSpace`, `outCompENatCardSpace`, `sccENatCardSpace`, `inDegreeSpace`,
   `outDegreeSpace`, `inOutInterCardSpace`, `inBoundaryCardSpace`, `outBoundaryCardSpace`, and
   `IsAcyclicSpace`, along with invariance under `ballClass` equality.
3. **Countability of finite classes**:
   `IsFiniteSpace`, `isFiniteSpace_ballClass`, and `countable_finite_rootedDigraphSpace` for
   separability in `LocalMetric.lean`.

## Main declarations

- `Papers.«arxiv-2403.02137».RootedCountableDigraph`,
  `Papers.«arxiv-2403.02137».RootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».toRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».finToRootedDigraphSpace`,
  `Papers.«arxiv-2403.02137».ballClass`
- `Papers.«arxiv-2403.02137».inCompENatCardSpace`,
  `Papers.«arxiv-2403.02137».outCompENatCardSpace`,
  `Papers.«arxiv-2403.02137».sccENatCardSpace`,
  `Papers.«arxiv-2403.02137».inDegreeSpace`,
  `Papers.«arxiv-2403.02137».outDegreeSpace`,
  `Papers.«arxiv-2403.02137».IsAcyclicSpace`
- `Papers.«arxiv-2403.02137».countable_finite_rootedDigraphSpace`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `def: Metric Space on Marked rooted graphs`, Remark 2.1 (lines 489-504): `RootedDigraphSpace`,
    `ballClass`, `eq_iff_forall_ballClass_eq`, `RootedDigraph.toRootedDigraphSpace`.
  - Definition 1.7 & Lemma 5.2 (lines 426-428, 1120-1147): `IsAcyclicSpace`,
    `inOutInterCardSpace`, `inBoundaryCardSpace`, `outBoundaryCardSpace`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section RootedDigraphSpaceSection

/-- Canonical `Type 0` representation of a ball-finite, forward-backward connected rooted
digraph on a subset of `ℕ` rooted at `0`. -/
structure RootedCountableDigraph where
  /-- Subset of `ℕ` forming the vertex set. -/
  V : Set ℕ
  /-- The root `0` belongs to `V`. -/
  root_mem : 0 ∈ V
  /-- The digraph structure on `V`. -/
  digraph : Digraph V
  /-- Finiteness of all forward-backward balls around `0`. -/
  ballFinite : IsBallFinite digraph ⟨0, root_mem⟩
  /-- Forward-backward connectedness from `0`. -/
  fbConnected : IsFBConnected digraph ⟨0, root_mem⟩

/-- Distinguished root vertex `⟨0, g.root_mem⟩` of a `RootedCountableDigraph`. -/
@[expose]
def RootedCountableDigraph.root (g : RootedCountableDigraph) : g.V := ⟨0, g.root_mem⟩

@[simp]
theorem RootedCountableDigraph.root_coe (g : RootedCountableDigraph) : (g.root : ℕ) = 0 := by rfl

theorem RootedCountableDigraph.root_ballFinite (g : RootedCountableDigraph) :
    IsBallFinite g.digraph g.root := g.ballFinite

theorem RootedCountableDigraph.root_fbConnected (g : RootedCountableDigraph) :
    IsFBConnected g.digraph g.root := g.fbConnected

/-- Pointed-isomorphism equivalence relation on `RootedCountableDigraph`. -/
@[expose]
def rootedCountableSetoid : Setoid RootedCountableDigraph where
  r g₁ g₂ := IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root
  iseqv :=
    ⟨fun g ↦ IsPointedDigraphIso.refl g.digraph g.root,
      fun h ↦ h.symm,
      fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence classes of ball-finite, forward-backward connected rooted digraphs up to pointed
digraph isomorphism (`\mathscr{G}_\star`, `Type 0`). -/
@[expose]
def RootedDigraphSpace : Type := Quotient rootedCountableSetoid

/-- Canonical quotient projection `RootedCountableDigraph → RootedDigraphSpace`. -/
def mkRootedDigraphSpace (g : RootedCountableDigraph) : RootedDigraphSpace :=
  Quotient.mk rootedCountableSetoid g

private lemma mkRootedDigraphSpace_def (g : RootedCountableDigraph) :
    mkRootedDigraphSpace g = Quotient.mk rootedCountableSetoid g := by rfl

private lemma mk_eq_mk_iff (g₁ g₂ : RootedCountableDigraph) :
    mkRootedDigraphSpace g₁ = mkRootedDigraphSpace g₂ ↔
      IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root := by
  exact Quotient.eq

theorem exists_rep_mkRootedDigraphSpace (x : RootedDigraphSpace) :
    ∃ g : RootedCountableDigraph, mkRootedDigraphSpace g = x :=
  Quotient.exists_rep x

private noncomputable def toRootedCountableAux {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) (hconn : IsFBConnected D v) :
    { g : RootedCountableDigraph // IsPointedDigraphIso D v g.digraph g.root } :=
  let hU : (⋃ r : ℕ, fbBallSet D v r).Countable :=
    Set.countable_iUnion fun r ↦ (hfin.finite r).countable
  let eU : V ≃ ↥(⋃ r : ℕ, fbBallSet D v r) :=
    { toFun := fun u ↦ ⟨u, Set.mem_iUnion.mpr (hconn.exists_ball u)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let _ : Countable V := @Countable.of_equiv _ _ hU.to_subtype eU.symm
  let g0 : V → ℕ := Classical.choose (Countable.exists_injective_nat V)
  let hg0 : Function.Injective g0 := Classical.choose_spec (Countable.exists_injective_nat V)
  let f : V → ℕ := (Equiv.swap 0 (g0 v)) ∘ g0
  let hf : Function.Injective f := (Equiv.swap 0 (g0 v)).injective.comp hg0
  let S : Set ℕ := Set.range f
  let h0 : 0 ∈ S := ⟨v, Equiv.swap_apply_right _ _⟩
  let e : V ≃ S := Equiv.ofInjective f hf
  let E : Digraph S := ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩
  let iso : PointedDigraphIso D v E ⟨0, h0⟩ :=
    { toIso :=
        { toEquiv := e
          map_rel_iff' := fun {_ _} ↦ by simp [E] }
      map_root' := Subtype.ext (Equiv.swap_apply_right _ _) }
  let hiso : IsPointedDigraphIso D v E ⟨0, h0⟩ := isPointedDigraphIso_iff.mpr ⟨iso⟩
  ⟨{ V := S
     root_mem := h0
     digraph := E
     ballFinite := hiso.isBallFinite_iff.mp hfin
     fbConnected := hiso.isFBConnected_iff.mp hconn }, hiso⟩

/-- Canonical `RootedCountableDigraph` representative of any universe-polymorphic ball-finite,
forward-backward connected rooted digraph `(D, v)`. -/
noncomputable def toRootedCountableDigraph {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) (hconn : IsFBConnected D v) : RootedCountableDigraph :=
  (toRootedCountableAux D v hfin hconn).1

theorem iso_toRootedCountableDigraph {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) (hconn : IsFBConnected D v) :
    IsPointedDigraphIso D v (toRootedCountableDigraph D v hfin hconn).digraph
      (toRootedCountableDigraph D v hfin hconn).root :=
  (toRootedCountableAux D v hfin hconn).2

/-- Map any ball-finite rooted digraph `(D, v)` (not necessarily forward-backward connected) to its
reachable equivalence class in `RootedDigraphSpace`. -/
noncomputable def toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) : RootedDigraphSpace :=
  mkRootedDigraphSpace
    (toRootedCountableDigraph (fbReachDigraph D v) (fbReachRoot D v) hfin.fbReach
      (isFBConnected_fbReachDigraph D v))

private lemma toRootedDigraphSpace_def {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    toRootedDigraphSpace D v hfin = mkRootedDigraphSpace
      (toRootedCountableDigraph (fbReachDigraph D v) (fbReachRoot D v) hfin.fbReach
        (isFBConnected_fbReachDigraph D v)) := by rfl

/-- Convenience projection from a finite digraph `(D, v)` to `RootedDigraphSpace`. -/
noncomputable def finToRootedDigraphSpace {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    RootedDigraphSpace :=
  toRootedDigraphSpace D v (isBallFinite_of_finite D v)

theorem finToRootedDigraphSpace_def {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    finToRootedDigraphSpace D v = toRootedDigraphSpace D v (isBallFinite_of_finite D v) := by rfl

theorem toRootedDigraphSpace_eq_iff {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂) :
    toRootedDigraphSpace D₁ v₁ hfin₁ = toRootedDigraphSpace D₂ v₂ hfin₂ ↔
      IsPointedDigraphIso (fbReachDigraph D₁ v₁) (fbReachRoot D₁ v₁)
        (fbReachDigraph D₂ v₂) (fbReachRoot D₂ v₂) := by
  rw [toRootedDigraphSpace_def, toRootedDigraphSpace_def, mk_eq_mk_iff]
  have i₁ := iso_toRootedCountableDigraph (fbReachDigraph D₁ v₁) (fbReachRoot D₁ v₁)
    hfin₁.fbReach (isFBConnected_fbReachDigraph D₁ v₁)
  have i₂ := iso_toRootedCountableDigraph (fbReachDigraph D₂ v₂) (fbReachRoot D₂ v₂)
    hfin₂.fbReach (isFBConnected_fbReachDigraph D₂ v₂)
  exact ⟨fun h ↦ i₁.trans (h.trans i₂.symm), fun h ↦ i₁.symm.trans (h.trans i₂)⟩

theorem toRootedDigraphSpace_eq_iff_iso {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁) (hconn₁ : IsFBConnected D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂) (hconn₂ : IsFBConnected D₂ v₂) :
    toRootedDigraphSpace D₁ v₁ hfin₁ = toRootedDigraphSpace D₂ v₂ hfin₂ ↔
      IsPointedDigraphIso D₁ v₁ D₂ v₂ := by
  rw [toRootedDigraphSpace_eq_iff]
  have i₁ := isFBConnected_toPointedIso_fbReachDigraph hconn₁
  have i₂ := isFBConnected_toPointedIso_fbReachDigraph hconn₂
  exact ⟨fun h ↦ i₁.symm.trans (h.trans i₂), fun h ↦ i₁.trans (h.trans i₂.symm)⟩

theorem toRootedDigraphSpace_eq_iff_forall_fbBall_iso {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂) :
    toRootedDigraphSpace D₁ v₁ hfin₁ = toRootedDigraphSpace D₂ v₂ hfin₂ ↔
      ∀ r : ℕ, (hr : 1 ≤ r) →
        IsPointedDigraphIso (fbBallDigraph D₁ v₁ r) (fbBallRoot D₁ v₁ hr)
          (fbBallDigraph D₂ v₂ r) (fbBallRoot D₂ v₂ hr) := by
  rw [toRootedDigraphSpace_eq_iff]
  constructor
  · intro h r hr
    obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
    have eR := e.restrictFBBall hr
    have b₁ := fbBallDigraphFBReachIso D₁ v₁ hr
    have b₂ := fbBallDigraphFBReachIso D₂ v₂ hr
    exact isPointedDigraphIso_iff.mpr ⟨b₁.symm.trans (eR.trans b₂)⟩
  · intro h
    refine exists_pointedDigraphIso_of_forall_fbBall_iso hfin₁.fbReach
      (isFBConnected_fbReachDigraph D₁ v₁) hfin₂.fbReach
      (isFBConnected_fbReachDigraph D₂ v₂) fun r hr ↦ ?_
    have b₁ := isPointedDigraphIso_iff.mpr ⟨fbBallDigraphFBReachIso D₁ v₁ hr⟩
    have b₂ := isPointedDigraphIso_iff.mpr ⟨fbBallDigraphFBReachIso D₂ v₂ hr⟩
    exact b₁.trans ((h r hr).trans b₂.symm)

theorem toRootedDigraphSpace_eq_of_pointedIso {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂)
    (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    toRootedDigraphSpace D₁ v₁ hfin₁ = toRootedDigraphSpace D₂ v₂ hfin₂ := by
  rw [toRootedDigraphSpace_eq_iff_forall_fbBall_iso]
  intro r hr
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  exact isPointedDigraphIso_iff.mpr ⟨e.restrictFBBall hr⟩

theorem toRootedDigraphSpace_mk (g : RootedCountableDigraph) :
    toRootedDigraphSpace g.digraph g.root g.root_ballFinite = mkRootedDigraphSpace g := by
  rw [toRootedDigraphSpace_def, mk_eq_mk_iff]
  have i₁ := iso_toRootedCountableDigraph (fbReachDigraph g.digraph g.root)
    (fbReachRoot g.digraph g.root) g.root_ballFinite.fbReach
    (isFBConnected_fbReachDigraph g.digraph g.root)
  exact i₁.symm.trans (isFBConnected_toPointedIso_fbReachDigraph g.root_fbConnected)

theorem exists_toRootedDigraphSpace (x : RootedDigraphSpace) :
    ∃ g : RootedCountableDigraph, toRootedDigraphSpace g.digraph g.root g.root_ballFinite = x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  exact ⟨g, toRootedDigraphSpace_mk g⟩

/-- Projection sending a rooted digraph class to its `r`-ball class (`1 ≤ r`). -/
noncomputable def ballClass (r : ℕ) (hr : 1 ≤ r) (x : RootedDigraphSpace) : RootedDigraphSpace :=
  Quotient.liftOn x
    (fun g ↦ toRootedDigraphSpace (fbBallDigraph g.digraph g.root r)
      (fbBallRoot g.digraph g.root hr) (isBallFinite_fbBallDigraph g.root_ballFinite hr))
    fun g₁ g₂ h ↦ by
      rw [toRootedDigraphSpace_eq_iff_iso
        (isBallFinite_fbBallDigraph g₁.root_ballFinite hr) (isFBConnected_fbBallDigraph _ _ hr)
        (isBallFinite_fbBallDigraph g₂.root_ballFinite hr) (isFBConnected_fbBallDigraph _ _ hr)]
      obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
      exact isPointedDigraphIso_iff.mpr ⟨e.restrictFBBall hr⟩

private lemma ballClass_mk (r : ℕ) (hr : 1 ≤ r) (g : RootedCountableDigraph) :
    ballClass r hr (mkRootedDigraphSpace g) =
      toRootedDigraphSpace (fbBallDigraph g.digraph g.root r) (fbBallRoot g.digraph g.root hr)
        (isBallFinite_fbBallDigraph g.root_ballFinite hr) := by rfl

@[simp]
theorem ballClass_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) {r : ℕ} (hr : 1 ≤ r) :
    ballClass r hr (toRootedDigraphSpace D v hfin) =
      toRootedDigraphSpace (fbBallDigraph D v r) (fbBallRoot D v hr)
        (isBallFinite_fbBallDigraph hfin hr) := by
  let g := toRootedCountableDigraph (fbReachDigraph D v) (fbReachRoot D v) hfin.fbReach
    (isFBConnected_fbReachDigraph D v)
  change ballClass r hr (mkRootedDigraphSpace g) = _
  rw [ballClass_mk,
    toRootedDigraphSpace_eq_iff_iso
      (isBallFinite_fbBallDigraph g.root_ballFinite hr) (isFBConnected_fbBallDigraph _ _ hr)
      (isBallFinite_fbBallDigraph hfin hr) (isFBConnected_fbBallDigraph D v hr)]
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp (iso_toRootedCountableDigraph (fbReachDigraph D v)
    (fbReachRoot D v) hfin.fbReach (isFBConnected_fbReachDigraph D v))
  have h1 := isPointedDigraphIso_iff.mpr ⟨e.symm.restrictFBBall hr⟩
  have h2 := isPointedDigraphIso_iff.mpr ⟨fbBallDigraphFBReachIso D v hr⟩
  exact h1.trans h2

theorem ballClass_eq_iff_fbBall_iso {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {v₁ : V₁} (hfin₁ : IsBallFinite D₁ v₁)
    {D₂ : Digraph V₂} {v₂ : V₂} (hfin₂ : IsBallFinite D₂ v₂) {r : ℕ} (hr : 1 ≤ r) :
    ballClass r hr (toRootedDigraphSpace D₁ v₁ hfin₁) =
        ballClass r hr (toRootedDigraphSpace D₂ v₂ hfin₂) ↔
      IsPointedDigraphIso (fbBallDigraph D₁ v₁ r) (fbBallRoot D₁ v₁ hr)
        (fbBallDigraph D₂ v₂ r) (fbBallRoot D₂ v₂ hr) := by
  rw [ballClass_toRootedDigraphSpace, ballClass_toRootedDigraphSpace,
    toRootedDigraphSpace_eq_iff_iso
      (isBallFinite_fbBallDigraph hfin₁ hr) (isFBConnected_fbBallDigraph D₁ v₁ hr)
      (isBallFinite_fbBallDigraph hfin₂ hr) (isFBConnected_fbBallDigraph D₂ v₂ hr)]

theorem ballClass_of_le {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {x y : RootedDigraphSpace}
    (h : ballClass r (hk.trans hkr) x = ballClass r (hk.trans hkr) y) :
    ballClass k hk x = ballClass k hk y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h ⊢
  exact h.fbBall_of_le hk hkr

theorem eq_iff_forall_ballClass_eq {x y : RootedDigraphSpace} :
    x = y ↔ ∀ r : ℕ, ∀ hr : 1 ≤ r, ballClass r hr x = ballClass r hr y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [toRootedDigraphSpace_eq_iff_forall_fbBall_iso]
  refine forall_congr' fun r ↦ forall_congr' fun hr ↦ ?_
  rw [ballClass_eq_iff_fbBall_iso]

@[simp]
theorem ballClass_ballClass (r : ℕ) (hr : 1 ≤ r) (x : RootedDigraphSpace) :
    ballClass r hr (ballClass r hr x) = ballClass r hr x := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  rw [ballClass_toRootedDigraphSpace, ballClass_toRootedDigraphSpace,
    toRootedDigraphSpace_eq_iff_iso
      (isBallFinite_fbBallDigraph (isBallFinite_fbBallDigraph g.root_ballFinite hr) hr)
      (isFBConnected_fbBallDigraph _ _ hr)
      (isBallFinite_fbBallDigraph g.root_ballFinite hr)
      (isFBConnected_fbBallDigraph _ _ hr)]
  exact isPointedDigraphIso_iff.mpr ⟨nestedFBBallIso g.digraph g.root hr le_rfl⟩

end RootedDigraphSpaceSection

section LiftedInvariantsAndCountable

private lemma pointedIso_inCompENatCard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    inCompENatCard D₁ v₁ = inCompENatCard D₂ v₂ := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' inCompSet D₁ v₁ = inCompSet D₂ v₂ := by
    ext y
    simp only [Set.mem_image, mem_inCompSet_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [e.edist_root_right]
    · intro hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩; rwa [e.symm.edist_root_right]
  rw [inCompENatCard_def, inCompENatCard_def, ← him, e.injective.encard_image]

private lemma pointedIso_outCompENatCard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    outCompENatCard D₁ v₁ = outCompENatCard D₂ v₂ := by
  simpa [inCompENatCard_def, outCompENatCard_def] using pointedIso_inCompENatCard_eq h.reverse

private lemma pointedIso_sccENatCard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    sccENatCard D₁ v₁ = sccENatCard D₂ v₂ := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' sccVertexSet D₁ v₁ = sccVertexSet D₂ v₂ := by
    ext y
    simp only [Set.mem_image, mem_sccVertexSet_iff]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [e.edist_root_right, e.edist_root_left]; exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [e.symm.edist_root_right, e.symm.edist_root_left]; exact ⟨h1, h2⟩
  rw [sccENatCard_def, sccENatCard_def, ← him, e.injective.encard_image]

private lemma pointedIso_inNeighborSet_ncard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    (D₁.inNeighborSet v₁).ncard = (D₂.inNeighborSet v₂).ncard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e.toIso '' D₁.inNeighborSet v₁ = D₂.inNeighborSet v₂ := by
    rw [← e.toIso.inNeighborSet_apply v₁, e.map_root']
  rw [← him, Set.ncard_image_of_injective _ e.toIso.injective]

private lemma pointedIso_outNeighborSet_ncard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    (D₁.outNeighborSet v₁).ncard = (D₂.outNeighborSet v₂).ncard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e.toIso '' D₁.outNeighborSet v₁ = D₂.outNeighborSet v₂ := by
    rw [← e.toIso.outNeighborSet_apply v₁, e.map_root']
  rw [← him, Set.ncard_image_of_injective _ e.toIso.injective]

private lemma pointedIso_inOutInter_ncard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (k : ℕ) (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    (inBallSet D₁ v₁ k ∩ outBallSet D₁ v₁ k).ncard =
      (inBallSet D₂ v₂ k ∩ outBallSet D₂ v₂ k).ncard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' (inBallSet D₁ v₁ k ∩ outBallSet D₁ v₁ k) =
      inBallSet D₂ v₂ k ∩ outBallSet D₂ v₂ k := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inBallSet_iff, mem_outBallSet_iff]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [e.edist_root_right, e.edist_root_left]; exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [e.symm.edist_root_right, e.symm.edist_root_left]; exact ⟨h1, h2⟩
  rw [← him, Set.ncard_image_of_injective _ e.injective]

private lemma pointedIso_inBallBoundary_ncard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (k : ℕ) (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    (inBallBoundary D₁ v₁ k).ncard = (inBallBoundary D₂ v₂ k).ncard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' inBallBoundary D₁ v₁ k = inBallBoundary D₂ v₂ k := by
    ext y
    simp only [Set.mem_image, mem_inBallBoundary_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [e.edist_root_right]
    · intro hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩; rwa [e.symm.edist_root_right]
  rw [← him, Set.ncard_image_of_injective _ e.injective]

private lemma pointedIso_outBallBoundary_ncard_eq {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (k : ℕ) (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    (outBallBoundary D₁ v₁ k).ncard = (outBallBoundary D₂ v₂ k).ncard := by
  simpa [inBallBoundary_reverse] using pointedIso_inBallBoundary_ncard_eq k h.reverse

/-- In-component extended cardinality `|\mathscr{C}^-_o|` lifted to `RootedDigraphSpace`. -/
noncomputable def inCompENatCardSpace : RootedDigraphSpace → ℕ∞ :=
  Quotient.lift (fun g ↦ inCompENatCard g.digraph g.root) fun _ _ h ↦
    pointedIso_inCompENatCard_eq h

/-- Out-component extended cardinality `|\mathscr{C}^+_o|` lifted to `RootedDigraphSpace`. -/
noncomputable def outCompENatCardSpace : RootedDigraphSpace → ℕ∞ :=
  Quotient.lift (fun g ↦ outCompENatCard g.digraph g.root) fun _ _ h ↦
    pointedIso_outCompENatCard_eq h

/-- Strongly connected component extended cardinality `|\mathscr{C}_o|` lifted to
`RootedDigraphSpace`. -/
noncomputable def sccENatCardSpace : RootedDigraphSpace → ℕ∞ :=
  Quotient.lift (fun g ↦ sccENatCard g.digraph g.root) fun _ _ h ↦
    pointedIso_sccENatCard_eq h

/-- Root in-degree `d_o^-` lifted to `RootedDigraphSpace` (always finite by ball-finiteness). -/
noncomputable def inDegreeSpace : RootedDigraphSpace → ℕ :=
  Quotient.lift (fun g ↦ (g.digraph.inNeighborSet g.root).ncard) fun _ _ h ↦
    pointedIso_inNeighborSet_ncard_eq h

/-- Root out-degree `d_o^+` lifted to `RootedDigraphSpace` (always finite by ball-finiteness). -/
noncomputable def outDegreeSpace : RootedDigraphSpace → ℕ :=
  Quotient.lift (fun g ↦ (g.digraph.outNeighborSet g.root).ncard) fun _ _ h ↦
    pointedIso_outNeighborSet_ncard_eq h

/-- Finite cardinality `|B_k^-(o) ∩ B_k^+(o)|` lifted to `RootedDigraphSpace`. -/
noncomputable def inOutInterCardSpace (k : ℕ) : RootedDigraphSpace → ℕ :=
  Quotient.lift (fun g ↦ (inBallSet g.digraph g.root k ∩ outBallSet g.digraph g.root k).ncard)
    fun _ _ h ↦ pointedIso_inOutInter_ncard_eq k h

/-- Finite cardinality `|∂B_k^-(o)|` lifted to `RootedDigraphSpace`. -/
noncomputable def inBoundaryCardSpace (k : ℕ) : RootedDigraphSpace → ℕ :=
  Quotient.lift (fun g ↦ (inBallBoundary g.digraph g.root k).ncard) fun _ _ h ↦
    pointedIso_inBallBoundary_ncard_eq k h

/-- Finite cardinality `|∂B_k^+(o)|` lifted to `RootedDigraphSpace`. -/
noncomputable def outBoundaryCardSpace (k : ℕ) : RootedDigraphSpace → ℕ :=
  Quotient.lift (fun g ↦ (outBallBoundary g.digraph g.root k).ncard) fun _ _ h ↦
    pointedIso_outBallBoundary_ncard_eq k h

/-- Acyclicity (no directed cycles, matching Definition 1.7 directed-tree condition) on
`RootedDigraphSpace`. -/
def IsAcyclicSpace (x : RootedDigraphSpace) : Prop :=
  Quotient.liftOn x (fun g ↦ g.digraph.IsAcyclic) fun _ _ h ↦ by
    obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
    exact propext e.toIso.isAcyclic_iff

private lemma inCompENatCardSpace_mk (g : RootedCountableDigraph) :
    inCompENatCardSpace (mkRootedDigraphSpace g) =
      inCompENatCard g.digraph g.root := by rfl

private lemma outCompENatCardSpace_mk (g : RootedCountableDigraph) :
    outCompENatCardSpace (mkRootedDigraphSpace g) =
      outCompENatCard g.digraph g.root := by rfl

private lemma sccENatCardSpace_mk (g : RootedCountableDigraph) :
    sccENatCardSpace (mkRootedDigraphSpace g) =
      sccENatCard g.digraph g.root := by rfl

private lemma inDegreeSpace_mk (g : RootedCountableDigraph) :
    inDegreeSpace (mkRootedDigraphSpace g) =
      (g.digraph.inNeighborSet g.root).ncard := by rfl

private lemma outDegreeSpace_mk (g : RootedCountableDigraph) :
    outDegreeSpace (mkRootedDigraphSpace g) =
      (g.digraph.outNeighborSet g.root).ncard := by rfl

private lemma isAcyclicSpace_mk (g : RootedCountableDigraph) :
    IsAcyclicSpace (mkRootedDigraphSpace g) ↔ g.digraph.IsAcyclic := by rfl

@[simp]
theorem inCompENatCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    inCompENatCardSpace (toRootedDigraphSpace D v hfin) = inCompENatCard D v := by
  rw [toRootedDigraphSpace_def, inCompENatCardSpace_mk,
    ← pointedIso_inCompENatCard_eq (iso_toRootedCountableDigraph _ _ _ _),
    fbReachDigraph_inCompENatCard_eq]

@[simp]
theorem outCompENatCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    outCompENatCardSpace (toRootedDigraphSpace D v hfin) = outCompENatCard D v := by
  rw [toRootedDigraphSpace_def, outCompENatCardSpace_mk,
    ← pointedIso_outCompENatCard_eq (iso_toRootedCountableDigraph _ _ _ _),
    fbReachDigraph_outCompENatCard_eq]

@[simp]
theorem sccENatCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    sccENatCardSpace (toRootedDigraphSpace D v hfin) = sccENatCard D v := by
  rw [toRootedDigraphSpace_def, sccENatCardSpace_mk,
    ← pointedIso_sccENatCard_eq (iso_toRootedCountableDigraph _ _ _ _),
    fbReachDigraph_sccENatCard_eq]

@[simp]
theorem inDegreeSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    inDegreeSpace (toRootedDigraphSpace D v hfin) = (D.inNeighborSet v).ncard := by
  rw [toRootedDigraphSpace_def, inDegreeSpace_mk,
    ← pointedIso_inNeighborSet_ncard_eq (iso_toRootedCountableDigraph _ _ _ _)]
  have hfin_reach : ((fbReachDigraph D v).inNeighborSet (fbReachRoot D v)).Finite :=
    (hfin.fbReach.finite 2).subset (inNeighborSet_subset_fbBallSet_two _ _)
  have hfin_D : (D.inNeighborSet v).Finite :=
    (hfin.finite 2).subset (inNeighborSet_subset_fbBallSet_two D v)
  rw [← Nat.cast_inj (R := ℕ∞), hfin_reach.cast_ncard_eq, hfin_D.cast_ncard_eq]
  exact fbReachDigraph_inNeighborSet_encard_eq D v

@[simp]
theorem outDegreeSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    outDegreeSpace (toRootedDigraphSpace D v hfin) = (D.outNeighborSet v).ncard := by
  rw [toRootedDigraphSpace_def, outDegreeSpace_mk,
    ← pointedIso_outNeighborSet_ncard_eq (iso_toRootedCountableDigraph _ _ _ _)]
  have hfin_reach : ((fbReachDigraph D v).outNeighborSet (fbReachRoot D v)).Finite :=
    (hfin.fbReach.finite 2).subset (outNeighborSet_subset_fbBallSet_two _ _)
  have hfin_D : (D.outNeighborSet v).Finite :=
    (hfin.finite 2).subset (outNeighborSet_subset_fbBallSet_two D v)
  rw [← Nat.cast_inj (R := ℕ∞), hfin_reach.cast_ncard_eq, hfin_D.cast_ncard_eq]
  exact fbReachDigraph_outNeighborSet_encard_eq D v

theorem inDegreeSpace_finToRootedDigraphSpace {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    inDegreeSpace (finToRootedDigraphSpace D v) = D.inDegree v := by
  rw [finToRootedDigraphSpace_def, inDegreeSpace_toRootedDigraphSpace, Digraph.inDegree_eq_ncard]

theorem outDegreeSpace_finToRootedDigraphSpace {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    outDegreeSpace (finToRootedDigraphSpace D v) = D.outDegree v := by
  rw [finToRootedDigraphSpace_def, outDegreeSpace_toRootedDigraphSpace, Digraph.outDegree_eq_ncard]

theorem one_le_inCompENatCardSpace (x : RootedDigraphSpace) : 1 ≤ inCompENatCardSpace x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [inCompENatCardSpace_mk]; exact one_le_inCompENatCard g.digraph g.root

theorem one_le_outCompENatCardSpace (x : RootedDigraphSpace) : 1 ≤ outCompENatCardSpace x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [outCompENatCardSpace_mk]; exact one_le_outCompENatCard g.digraph g.root

theorem one_le_sccENatCardSpace (x : RootedDigraphSpace) : 1 ≤ sccENatCardSpace x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [sccENatCardSpace_mk]; exact one_le_sccENatCard g.digraph g.root

theorem sccENatCardSpace_le_inCompENatCardSpace (x : RootedDigraphSpace) :
    sccENatCardSpace x ≤ inCompENatCardSpace x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [sccENatCardSpace_mk, inCompENatCardSpace_mk]; exact sccENatCard_le_inCompENatCard _ _

theorem sccENatCardSpace_le_outCompENatCardSpace (x : RootedDigraphSpace) :
    sccENatCardSpace x ≤ outCompENatCardSpace x := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [sccENatCardSpace_mk, outCompENatCardSpace_mk]; exact sccENatCard_le_outCompENatCard _ _

theorem quotientLift_mk {α : Type*} (f : RootedCountableDigraph → α)
    (h : ∀ g₁ g₂, IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root → f g₁ = f g₂)
    (g : RootedCountableDigraph) :
    Quotient.lift f h (mkRootedDigraphSpace g) = f g := by rfl

theorem quotientLift_toRootedDigraphSpace {α : Type*} (f : RootedCountableDigraph → α)
    (h : ∀ g₁ g₂, IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root → f g₁ = f g₂)
    {V : Type*} (D : Digraph V) (v : V) (hfin : IsBallFinite D v) :
    Quotient.lift f h (toRootedDigraphSpace D v hfin) =
      f (toRootedCountableDigraph (fbReachDigraph D v) (fbReachRoot D v) hfin.fbReach
        (isFBConnected_fbReachDigraph D v)) := by
  rw [toRootedDigraphSpace_def]
  exact quotientLift_mk f h _

private lemma inOutInterCardSpace_mk (k : ℕ) (g : RootedCountableDigraph) :
    inOutInterCardSpace k (mkRootedDigraphSpace g) =
      (inBallSet g.digraph g.root k ∩ outBallSet g.digraph g.root k).ncard := by rfl

private lemma inBoundaryCardSpace_mk (k : ℕ) (g : RootedCountableDigraph) :
    inBoundaryCardSpace k (mkRootedDigraphSpace g) = (inBallBoundary g.digraph g.root k).ncard := by
  rfl

private lemma outBoundaryCardSpace_mk (k : ℕ) (g : RootedCountableDigraph) :
    outBoundaryCardSpace k (mkRootedDigraphSpace g) =
      (outBallBoundary g.digraph g.root k).ncard := by rfl

@[simp]
theorem inOutInterCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V) (k : ℕ)
    (hfin : IsBallFinite D v) :
    inOutInterCardSpace k (toRootedDigraphSpace D v hfin) =
      (inBallSet D v k ∩ outBallSet D v k).ncard := by
  rw [toRootedDigraphSpace_def, inOutInterCardSpace_mk,
    ← pointedIso_inOutInter_ncard_eq k (iso_toRootedCountableDigraph _ _ _ _)]
  have him : (Subtype.val '' (inBallSet (fbReachDigraph D v) (fbReachRoot D v) k ∩
      outBallSet (fbReachDigraph D v) (fbReachRoot D v) k)) =
      inBallSet D v k ∩ outBallSet D v k := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inBallSet_iff, mem_outBallSet_iff,
      edist_fbReachDigraph_root_eq, edist_root_fbReachDigraph_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨⟨_, hz1⟩, hz2⟩ ↦ ⟨hz1, hz2⟩, fun ⟨hz1, hz2⟩ ↦ ⟨⟨?_, hz1⟩, hz2⟩⟩
    exact mem_fbReachSet_iff.mpr (.inl (hz1.trans_le le_top))
  rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]

@[simp]
theorem inBoundaryCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V) (k : ℕ)
    (hfin : IsBallFinite D v) :
    inBoundaryCardSpace k (toRootedDigraphSpace D v hfin) = (inBallBoundary D v k).ncard := by
  rw [toRootedDigraphSpace_def, inBoundaryCardSpace_mk,
    ← pointedIso_inBallBoundary_ncard_eq k (iso_toRootedCountableDigraph _ _ _ _)]
  have him : (Subtype.val '' inBallBoundary (fbReachDigraph D v) (fbReachRoot D v) k) =
      inBallBoundary D v k := by
    ext z
    simp only [Set.mem_image, mem_inBallBoundary_iff, edist_fbReachDigraph_root_eq,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨?_, hz⟩⟩
    exact fbBallSet_subset_fbReachSet D v (k + 1)
      (inBallBoundary_subset_fbBallSet_succ D v k (mem_inBallBoundary_iff.mpr hz))
  rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]

@[simp]
theorem outBoundaryCardSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V) (k : ℕ)
    (hfin : IsBallFinite D v) :
    outBoundaryCardSpace k (toRootedDigraphSpace D v hfin) = (outBallBoundary D v k).ncard := by
  rw [toRootedDigraphSpace_def, outBoundaryCardSpace_mk,
    ← pointedIso_outBallBoundary_ncard_eq k (iso_toRootedCountableDigraph _ _ _ _)]
  have him : (Subtype.val '' outBallBoundary (fbReachDigraph D v) (fbReachRoot D v) k) =
      outBallBoundary D v k := by
    ext z
    simp only [Set.mem_image, mem_outBallBoundary_iff, edist_root_fbReachDigraph_eq,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨?_, hz⟩⟩
    exact fbBallSet_subset_fbReachSet D v (k + 1)
      (outBallBoundary_subset_fbBallSet_succ D v k (mem_outBallBoundary_iff.mpr hz))
  rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem inOutInterCardSpace_finToRootedDigraphSpace {V : Type*} [Finite V] (D : Digraph V)
    (v : V) (k : ℕ) :
    inOutInterCardSpace k (finToRootedDigraphSpace D v) =
      (inBallSet D v k ∩ outBallSet D v k).ncard := by
  rw [finToRootedDigraphSpace_def, inOutInterCardSpace_toRootedDigraphSpace]

theorem inBoundaryCardSpace_finToRootedDigraphSpace {V : Type*} [Finite V] (D : Digraph V)
    (v : V) (k : ℕ) :
    inBoundaryCardSpace k (finToRootedDigraphSpace D v) = (inBallBoundary D v k).ncard := by
  rw [finToRootedDigraphSpace_def, inBoundaryCardSpace_toRootedDigraphSpace]

theorem outBoundaryCardSpace_finToRootedDigraphSpace {V : Type*} [Finite V] (D : Digraph V)
    (v : V) (k : ℕ) :
    outBoundaryCardSpace k (finToRootedDigraphSpace D v) = (outBallBoundary D v k).ncard := by
  rw [finToRootedDigraphSpace_def, outBoundaryCardSpace_toRootedDigraphSpace]

theorem isAcyclicSpace_toRootedDigraphSpace_iff {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    IsAcyclicSpace (toRootedDigraphSpace D v hfin) ↔ (fbReachDigraph D v).IsAcyclic := by
  rw [toRootedDigraphSpace_def, isAcyclicSpace_mk]
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp (iso_toRootedCountableDigraph _ _ _ _)
  exact e.toIso.isAcyclic_iff.symm

theorem isAcyclicSpace_toRootedDigraphSpace {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) (hfin : IsBallFinite D v) :
    IsAcyclicSpace (toRootedDigraphSpace D v hfin) := by
  rw [isAcyclicSpace_toRootedDigraphSpace_iff]
  exact hD.induce (fbReachSet D v)

theorem IsAcyclicSpace.sccENatCardSpace_eq_one {x : RootedDigraphSpace}
    (hx : IsAcyclicSpace x) : sccENatCardSpace x = 1 := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [isAcyclicSpace_mk] at hx
  rw [sccENatCardSpace_mk]
  have hs : sccVertexSet g.digraph g.root = {g.root} := by
    ext u
    rw [mem_sccVertexSet_iff, lt_top_iff_ne_top, lt_top_iff_ne_top,
      Digraph.edist_ne_top_iff_reflTransGen, Digraph.edist_ne_top_iff_reflTransGen,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ hx.eq_of_reflTransGen h1 h2, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
  rw [sccENatCard_def, hs, Set.encard_singleton]

theorem IsAcyclicSpace.inOutInterCardSpace_eq_one {x : RootedDigraphSpace}
    (hx : IsAcyclicSpace x) {k : ℕ} (hk : 1 ≤ k) : inOutInterCardSpace k x = 1 := by
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [isAcyclicSpace_mk] at hx
  have hs : inBallSet g.digraph g.root k ∩ outBallSet g.digraph g.root k = {g.root} := by
    ext u
    simp only [Set.mem_inter_iff, mem_inBallSet_iff, mem_outBallSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact hx.eq_of_reflTransGen (Digraph.edist_ne_top_iff_reflTransGen.mp h1.ne_top)
        (Digraph.edist_ne_top_iff_reflTransGen.mp h2.ne_top)
    · rintro rfl
      rw [Digraph.edist_self]
      exact ⟨by exact_mod_cast hk, by exact_mod_cast hk⟩
  change (inBallSet g.digraph g.root k ∩ outBallSet g.digraph g.root k).ncard = 1
  rw [hs, Set.ncard_singleton]

theorem inCompENatCard_ge_iff_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    (k : ℕ∞) ≤ inCompENatCardSpace x ↔ (k : ℕ∞) ≤ inCompENatCardSpace y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  rw [inCompENatCardSpace_toRootedDigraphSpace, inCompENatCardSpace_toRootedDigraphSpace]
  exact h.inCompENatCard_ge_iff hr hkr

theorem outCompENatCard_ge_iff_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    (k : ℕ∞) ≤ outCompENatCardSpace x ↔ (k : ℕ∞) ≤ outCompENatCardSpace y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  rw [outCompENatCardSpace_toRootedDigraphSpace, outCompENatCardSpace_toRootedDigraphSpace]
  exact h.outCompENatCard_ge_iff hr hkr

theorem inDegreeSpace_eq_of_ballClass_eq {r : ℕ} (hr : 2 ≤ r) {x y : RootedDigraphSpace}
    (h : ballClass r (by omega) x = ballClass r (by omega) y) :
    inDegreeSpace x = inDegreeSpace y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  rw [inDegreeSpace_toRootedDigraphSpace, inDegreeSpace_toRootedDigraphSpace]
  have hf1 : (g₁.digraph.inNeighborSet g₁.root).Finite :=
    (g₁.root_ballFinite.finite 2).subset (inNeighborSet_subset_fbBallSet_two g₁.digraph g₁.root)
  have hf2 : (g₂.digraph.inNeighborSet g₂.root).Finite :=
    (g₂.root_ballFinite.finite 2).subset (inNeighborSet_subset_fbBallSet_two g₂.digraph g₂.root)
  rw [← Nat.cast_inj (R := ℕ∞), hf1.cast_ncard_eq, hf2.cast_ncard_eq]
  exact h.fbBall_inNeighborSet_encard_eq hr

theorem outDegreeSpace_eq_of_ballClass_eq {r : ℕ} (hr : 2 ≤ r) {x y : RootedDigraphSpace}
    (h : ballClass r (by omega) x = ballClass r (by omega) y) :
    outDegreeSpace x = outDegreeSpace y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  rw [outDegreeSpace_toRootedDigraphSpace, outDegreeSpace_toRootedDigraphSpace]
  have hf1 : (g₁.digraph.outNeighborSet g₁.root).Finite :=
    (g₁.root_ballFinite.finite 2).subset (outNeighborSet_subset_fbBallSet_two g₁.digraph g₁.root)
  have hf2 : (g₂.digraph.outNeighborSet g₂.root).Finite :=
    (g₂.root_ballFinite.finite 2).subset (outNeighborSet_subset_fbBallSet_two g₂.digraph g₂.root)
  rw [← Nat.cast_inj (R := ℕ∞), hf1.cast_ncard_eq, hf2.cast_ncard_eq]
  exact h.fbBall_outNeighborSet_encard_eq hr

theorem inOutInterCardSpace_eq_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    inOutInterCardSpace k x = inOutInterCardSpace k y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have hf1 : (inBallSet g₁.digraph g₁.root k ∩ outBallSet g₁.digraph g₁.root k).Finite :=
    (g₁.root_ballFinite.finite k).subset
      ((inBallSet_subset_fbBallSet _ _ _).trans' Set.inter_subset_left)
  have hf2 : (inBallSet g₂.digraph g₂.root k ∩ outBallSet g₂.digraph g₂.root k).Finite :=
    (g₂.root_ballFinite.finite k).subset
      ((inBallSet_subset_fbBallSet _ _ _).trans' Set.inter_subset_left)
  rw [toRootedDigraphSpace_mk, toRootedDigraphSpace_mk]
  change (inBallSet g₁.digraph g₁.root k ∩ outBallSet g₁.digraph g₁.root k).ncard =
    (inBallSet g₂.digraph g₂.root k ∩ outBallSet g₂.digraph g₂.root k).ncard
  rw [← Nat.cast_inj (R := ℕ∞), hf1.cast_ncard_eq, hf2.cast_ncard_eq]
  exact e.fbBall_inOutInter_encard_eq hr hkr

theorem inBoundaryCardSpace_eq_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k < r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    inBoundaryCardSpace k x = inBoundaryCardSpace k y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have hf1 : (inBallBoundary g₁.digraph g₁.root k).Finite :=
    (g₁.root_ballFinite.finite (k + 1)).subset (inBallBoundary_subset_fbBallSet_succ _ _ _)
  have hf2 : (inBallBoundary g₂.digraph g₂.root k).Finite :=
    (g₂.root_ballFinite.finite (k + 1)).subset (inBallBoundary_subset_fbBallSet_succ _ _ _)
  rw [toRootedDigraphSpace_mk, toRootedDigraphSpace_mk]
  change (inBallBoundary g₁.digraph g₁.root k).ncard =
    (inBallBoundary g₂.digraph g₂.root k).ncard
  rw [← Nat.cast_inj (R := ℕ∞), hf1.cast_ncard_eq, hf2.cast_ncard_eq]
  exact e.fbBall_inBallBoundary_encard_eq hr hkr

theorem outBoundaryCardSpace_eq_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k < r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    outBoundaryCardSpace k x = outBoundaryCardSpace k y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have hf1 : (outBallBoundary g₁.digraph g₁.root k).Finite :=
    (g₁.root_ballFinite.finite (k + 1)).subset (outBallBoundary_subset_fbBallSet_succ _ _ _)
  have hf2 : (outBallBoundary g₂.digraph g₂.root k).Finite :=
    (g₂.root_ballFinite.finite (k + 1)).subset (outBallBoundary_subset_fbBallSet_succ _ _ _)
  rw [toRootedDigraphSpace_mk, toRootedDigraphSpace_mk]
  change (outBallBoundary g₁.digraph g₁.root k).ncard =
    (outBallBoundary g₂.digraph g₂.root k).ncard
  rw [← Nat.cast_inj (R := ℕ∞), hf1.cast_ncard_eq, hf2.cast_ncard_eq]
  exact e.fbBall_outBallBoundary_encard_eq hr hkr

theorem sccENatCardSpace_eq_of_ballClass_eq_of_lt {k : ℕ} (hk : 1 ≤ k)
    {x y : RootedDigraphSpace} (h : ballClass k hk x = ballClass k hk y)
    (hx : inCompENatCardSpace x < k ∨ outCompENatCardSpace x < k) :
    sccENatCardSpace x = sccENatCardSpace y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  have h1g : inCompENatCard g₁.digraph g₁.root < k ∨ outCompENatCard g₁.digraph g₁.root < k := by
    simpa using hx
  have h2g : inCompENatCard g₂.digraph g₂.root < k ∨ outCompENatCard g₂.digraph g₂.root < k := by
    rcases h1g with h1 | h1
    · left
      by_contra hge
      rw [not_lt] at hge
      have hge1 := (inCompENatCard_ge_iff_of_ballClass_eq hk le_rfl h).mpr (by
        rw [inCompENatCardSpace_toRootedDigraphSpace]; exact hge)
      rw [inCompENatCardSpace_toRootedDigraphSpace] at hge1
      exact absurd h1 (not_lt.mpr hge1)
    · right
      by_contra hge
      rw [not_lt] at hge
      have hge1 := (outCompENatCard_ge_iff_of_ballClass_eq hk le_rfl h).mpr (by
        rw [outCompENatCardSpace_toRootedDigraphSpace]; exact hge)
      rw [outCompENatCardSpace_toRootedDigraphSpace] at hge1
      exact absurd h1 (not_lt.mpr hge1)
  rw [ballClass_eq_iff_fbBall_iso] at h
  rw [toRootedDigraphSpace_mk, toRootedDigraphSpace_mk, sccENatCardSpace_mk, sccENatCardSpace_mk,
    ← sccENatCard_fbBallDigraph_eq_of_lt (D := g₁.digraph) (v := g₁.root) hk h1g,
    ← sccENatCard_fbBallDigraph_eq_of_lt (D := g₂.digraph) (v := g₂.root) hk h2g]
  exact pointedIso_sccENatCard_eq h

/-- Predicate indicating that an equivalence class in `RootedDigraphSpace` has a finite vertex set.
-/
def IsFiniteSpace (x : RootedDigraphSpace) : Prop :=
  Quotient.liftOn x (fun g ↦ Finite g.V) fun _ _ h ↦ by
    obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
    exact propext ⟨fun _ ↦ Finite.of_equiv _ e.toIso.toEquiv,
      fun _ ↦ Finite.of_equiv _ e.toIso.toEquiv.symm⟩

private lemma isFiniteSpace_mk (g : RootedCountableDigraph) :
    IsFiniteSpace (mkRootedDigraphSpace g) ↔ Finite g.V := by rfl

theorem isFiniteSpace_ballClass (r : ℕ) (hr : 1 ≤ r) (x : RootedDigraphSpace) :
    IsFiniteSpace (ballClass r hr x) := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  rw [ballClass_toRootedDigraphSpace, toRootedDigraphSpace_def, isFiniteSpace_mk]
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp (iso_toRootedCountableDigraph _ _ _ _)
  have : Finite (fbBallSet g.digraph g.root r) := (g.root_ballFinite.finite r).to_subtype
  have : Finite (fbReachSet (fbBallDigraph g.digraph g.root r) (fbBallRoot g.digraph g.root hr)) :=
    Subtype.finite
  exact Finite.of_equiv _ e.toIso.toEquiv

/-- The subspace of finite rooted digraph equivalence classes in `RootedDigraphSpace` is
countable. -/
theorem countable_finite_rootedDigraphSpace :
    Countable { x : RootedDigraphSpace // IsFiniteSpace x } := by
  classical
  let FinTemplate := Σ n : ℕ, Fin (n + 1) → Fin (n + 1) → Bool
  let decode : FinTemplate → { x : RootedDigraphSpace // IsFiniteSpace x } := fun t ↦
    let D : Digraph (Fin (t.1 + 1)) := ⟨fun i j ↦ t.2 i j = true⟩
    ⟨finToRootedDigraphSpace D 0, by
      rw [finToRootedDigraphSpace_def, toRootedDigraphSpace_def, isFiniteSpace_mk]
      obtain ⟨e⟩ := isPointedDigraphIso_iff.mp (iso_toRootedCountableDigraph _ _ _ _)
      have : Finite (fbReachSet D (0 : Fin (t.1 + 1))) := Subtype.finite
      exact Finite.of_equiv _ e.toIso.toEquiv⟩
  refine Function.Surjective.countable (f := decode) ?_
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := exists_rep_mkRootedDigraphSpace x
  rw [isFiniteSpace_mk] at hx
  have : Finite g.V := hx
  have : Nonempty g.V := ⟨g.root⟩
  have hpos : 0 < Nat.card g.V := Nat.card_pos
  set m := Nat.card g.V - 1
  have hm : Nat.card g.V = m + 1 := by omega
  let e0 : g.V ≃ Fin (m + 1) := Finite.equivFinOfCardEq hm
  let e : g.V ≃ Fin (m + 1) := e0.trans (Equiv.swap (e0 g.root) 0)
  have he0 : e g.root = 0 := Equiv.swap_apply_left (e0 g.root) 0
  let A : Fin (m + 1) → Fin (m + 1) → Bool := fun i j ↦
    decide (g.digraph.Adj (e.symm i) (e.symm j))
  refine ⟨⟨m, A⟩, Subtype.ext ?_⟩
  let D : Digraph (Fin (m + 1)) := ⟨fun i j ↦ A i j = true⟩
  have hiso : IsPointedDigraphIso D 0 g.digraph g.root := by
    refine isPointedDigraphIso_iff.mpr ⟨{ toIso := ?_, map_root' := ?_ }⟩
    · exact
        { toEquiv := e.symm
          map_rel_iff' := fun {a b} ↦ by simp [D, A] }
    · exact e.symm_apply_eq.mpr he0.symm
  have hcon : IsFBConnected D 0 :=
    hiso.isFBConnected_iff.mpr g.root_fbConnected
  change finToRootedDigraphSpace D 0 = mkRootedDigraphSpace g
  rw [finToRootedDigraphSpace_def, ← toRootedDigraphSpace_mk g,
    toRootedDigraphSpace_eq_iff_iso (isBallFinite_of_finite D 0) hcon
      g.root_ballFinite g.root_fbConnected]
  exact hiso

end LiftedInvariantsAndCountable

section RootedDigraphBridge

/-- View a `RootedCountableDigraph` as a `RootedDigraph`. -/
@[expose] def RootedCountableDigraph.toRootedDigraph (g : RootedCountableDigraph) : RootedDigraph :=
  ⟨g.V, g.digraph, g.root⟩

theorem RootedCountableDigraph.toRootedDigraph_isBallFinite (g : RootedCountableDigraph) :
    g.toRootedDigraph.IsBallFinite :=
  (RootedDigraph.isBallFinite_iff _).mpr g.ballFinite

theorem RootedCountableDigraph.toRootedDigraph_isFBConnected (g : RootedCountableDigraph) :
    g.toRootedDigraph.IsFBConnected :=
  (RootedDigraph.isFBConnected_iff _).mpr g.fbConnected

/-- Canonical `RootedCountableDigraph` representative of a ball-finite, forward-backward connected
`RootedDigraph`. -/
noncomputable def RootedDigraph.toRootedCountableDigraph (g : RootedDigraph)
    (hfin : g.IsBallFinite) (hconn : g.IsFBConnected) : RootedCountableDigraph :=
  Papers.arxiv_2403_02137.toRootedCountableDigraph g.digraph g.root
    ((RootedDigraph.isBallFinite_iff _).mp hfin)
    ((RootedDigraph.isFBConnected_iff _).mp hconn)

@[simp]
theorem RootedDigraph.toRootedCountableDigraph_def (g : RootedDigraph)
    (hfin : g.IsBallFinite) (hconn : g.IsFBConnected) :
    g.toRootedCountableDigraph hfin hconn =
      Papers.arxiv_2403_02137.toRootedCountableDigraph g.digraph g.root
        ((RootedDigraph.isBallFinite_iff _).mp hfin)
        ((RootedDigraph.isFBConnected_iff _).mp hconn) := by
  rfl

theorem RootedDigraph.isIso_toRootedCountableDigraph (g : RootedDigraph)
    (hfin : g.IsBallFinite) (hconn : g.IsFBConnected) :
    g.IsIso (g.toRootedCountableDigraph hfin hconn).toRootedDigraph :=
  (RootedDigraph.isIso_iff _ _).mpr
    (iso_toRootedCountableDigraph g.digraph g.root
      ((RootedDigraph.isBallFinite_iff _).mp hfin)
      ((RootedDigraph.isFBConnected_iff _).mp hconn))

/-- Canonical projection of any ball-finite `RootedDigraph` to `RootedDigraphSpace`. -/
noncomputable def RootedDigraph.toRootedDigraphSpace (g : RootedDigraph)
    (hfin : g.IsBallFinite) : RootedDigraphSpace :=
  Papers.arxiv_2403_02137.toRootedDigraphSpace g.digraph g.root
    ((RootedDigraph.isBallFinite_iff _).mp hfin)

@[simp]
theorem RootedDigraph.toRootedDigraphSpace_def (g : RootedDigraph) (hfin : g.IsBallFinite) :
    g.toRootedDigraphSpace hfin =
      Papers.arxiv_2403_02137.toRootedDigraphSpace g.digraph g.root
        ((RootedDigraph.isBallFinite_iff _).mp hfin) := by
  rfl

theorem RootedDigraph.toRootedDigraphSpace_eq_iff_isIso {g₁ g₂ : RootedDigraph}
    (hfin₁ : g₁.IsBallFinite) (hconn₁ : g₁.IsFBConnected)
    (hfin₂ : g₂.IsBallFinite) (hconn₂ : g₂.IsFBConnected) :
    g₁.toRootedDigraphSpace hfin₁ = g₂.toRootedDigraphSpace hfin₂ ↔ g₁.IsIso g₂ := by
  rw [RootedDigraph.toRootedDigraphSpace_def, RootedDigraph.toRootedDigraphSpace_def,
    RootedDigraph.isIso_iff]
  exact Papers.arxiv_2403_02137.toRootedDigraphSpace_eq_iff_iso
    ((RootedDigraph.isBallFinite_iff _).mp hfin₁)
    ((RootedDigraph.isFBConnected_iff _).mp hconn₁)
    ((RootedDigraph.isBallFinite_iff _).mp hfin₂)
    ((RootedDigraph.isFBConnected_iff _).mp hconn₂)

theorem RootedDigraph.toRootedDigraphSpace_eq_iff_forall_fbBall_isIso {g₁ g₂ : RootedDigraph}
    (hfin₁ : g₁.IsBallFinite) (hfin₂ : g₂.IsBallFinite) :
    g₁.toRootedDigraphSpace hfin₁ = g₂.toRootedDigraphSpace hfin₂ ↔
      ∀ r : ℕ, ∀ hr : 1 ≤ r, (g₁.fbBall r hr).IsIso (g₂.fbBall r hr) := by
  rw [RootedDigraph.toRootedDigraphSpace_def, RootedDigraph.toRootedDigraphSpace_def]
  simp_rw [RootedDigraph.isIso_iff]
  exact Papers.arxiv_2403_02137.toRootedDigraphSpace_eq_iff_forall_fbBall_iso
    ((RootedDigraph.isBallFinite_iff _).mp hfin₁)
    ((RootedDigraph.isBallFinite_iff _).mp hfin₂)

/-- Surjectivity of `RootedDigraph.toRootedDigraphSpace` onto `RootedDigraphSpace`. -/
theorem exists_rootedDigraph_toRootedDigraphSpace (x : RootedDigraphSpace) :
    ∃ g : RootedDigraph.{0}, ∃ hfin : g.IsBallFinite,
      g.IsFBConnected ∧ g.toRootedDigraphSpace hfin = x := by
  obtain ⟨c, hc⟩ := exists_toRootedDigraphSpace x
  refine ⟨c.toRootedDigraph, c.toRootedDigraph_isBallFinite,
    c.toRootedDigraph_isFBConnected, ?_⟩
  rw [RootedDigraph.toRootedDigraphSpace_def]
  exact hc

end RootedDigraphBridge

end Papers.arxiv_2403_02137
