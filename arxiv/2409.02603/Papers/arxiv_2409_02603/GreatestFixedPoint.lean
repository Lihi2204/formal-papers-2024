module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (v1),
   https://arxiv.org/abs/2409.02603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02603.Background
public import Papers.arxiv_2409_02603.Containers
public import Papers.arxiv_2409_02603.FixedPointPos

/-!
# Terminal Coalgebras of Container Functors

This module formalizes the greatest fixed point theorem of Section 4 of *Formalising Inductive
and Coinductive Containers* (`arXiv:2409.02603v1`) on canonical Mathlib `PFunctor.M`,
`PFunctorCoalg`, and `CategoryTheory.Endofunctor.Coalgebra` carriers:

- The unit-parameter carrier identification `greatestFpPUnitEquiv` (Section 3.1, Eq. (23)).
- The canonical coalgebra structure map `out` on `(posContainer P (mAlg S Q)).Obj X` and its
  bundled coalgebras `greatestFpCoalg` and `greatestFpEndofunctorCoalg`.
- Existence of the coalgebra morphism (`lem-beta-exists`): `corecTree` (`𝕓₁`), the retraction
  `corecTree_isRetraction` (`lem-retract`), `corecPos` (`𝕓₂`) via generalized `Pos` induction
  `posIndFun`, `corecMap` (`𝕓`), and `corecMap_comm`.
- Uniqueness of the coalgebra morphism (`lem-beta-unique`): componentwise commutativity equations
  `coalgHom_comm₁`–`coalgHom_comm₄`, the bisimulation relation `CorecEqRel` (`R`),
  `isBisimCorecEqRel` (`isBisimR`), `fstEq` via `mCoind`, `fstEqPos`, `fstEqPos_eq_children`
  (`lem-technical`), `sndEq` via `posIndFun` on `corecTree_isRetraction`, and
  `corecMapHom_unique`.
- The terminal coalgebra theorem (`thm-greatest-fp`): `greatestFp_isTerminalCoalg`,
  `greatestFp_isTerminal`, and Lambek's isomorphism `greatestFp_lambek_isIso` and
  `greatestFp_lambekEquiv`.

## Main declarations

- `Papers.arxiv_2409_02603.greatestFpPUnitEquiv`: equivalence at constant unit parameter.
- `Papers.arxiv_2409_02603.out`, `Papers.arxiv_2409_02603.greatestFpCoalg`,
  `Papers.arxiv_2409_02603.greatestFpEndofunctorCoalg`: canonical coalgebra structures.
- `Papers.arxiv_2409_02603.corecTree`, `Papers.arxiv_2409_02603.corecPos`,
  `Papers.arxiv_2409_02603.corecMap`, `Papers.arxiv_2409_02603.corecMap_comm`:
  anamorphism construction and square commutativity.
- `Papers.arxiv_2409_02603.fstEq`, `Papers.arxiv_2409_02603.fstEqPos`,
  `Papers.arxiv_2409_02603.fstEqPos_eq_children`, `Papers.arxiv_2409_02603.sndEq`,
  `Papers.arxiv_2409_02603.corecMapHom_unique`: uniqueness proof.
- `Papers.arxiv_2409_02603.greatestFp_isTerminalCoalg`,
  `Papers.arxiv_2409_02603.greatestFp_isTerminal`,
  `Papers.arxiv_2409_02603.greatestFp_lambekEquiv`: terminal coalgebra and Lambek isomorphism.

## Source correspondence

- `sections/settingup.tex`: Eq. (23): `greatestFpPUnitEquiv`.
- `sections/fixedpoints.tex`:
  - `out`: `out`, `greatestFpCoalg`, `greatestFpEndofunctorCoalg`.
  - `\label{lem-retract}`: `corecTree_isRetraction`.
  - `\label{lem-beta-exists}` (`𝕓₁`, `𝕓₂`, `𝕓`): `corecTree`, `corecPos`, `corecMap`,
    `corecMap_comm`, `corecMapHom`.
  - `comm₁`–`comm₄`: `coalgHom_comm₁`, `coalgHom_comm₂`, `coalgHom_comm₃`, `coalgHom_comm₄`.
  - `\label{lem-beta-unique}` (`R`, `isBisimR`, `fstEq`, `sndEq`): `CorecEqRel`,
    `isBisimCorecEqRel`, `fstEq`, `sndEq`, `corecMap_unique`, `corecMapHom_unique`.
  - `\eqref{eq-fstEqPos}` and `\label{lem-technical}`: `fstEqPos`, `fstEqPos_eq_children`.
  - `\label{thm-greatest-fp}`: `greatestFp_isTerminalCoalg`, `greatestFp_isTerminal`,
    `greatestFp_lambek_isIso`, `greatestFp_lambekEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_02603

open CategoryTheory CategoryTheory.Limits

universe u uI uS uP uQ uX uY uZ

section UnitAndCoalgebraStructure

/-- Identification of the greatest fixed-point container carrier evaluated at the constant unit
family `fun _ => PUnit.{u + 1}` with `PFunctor.M (PFunctor.mk S Q)`. -/
def greatestFpPUnitEquiv {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) :
    (posContainer P (mAlg S Q)).Obj (fun _ => PUnit.{u + 1}) ≃
      PFunctor.M (PFunctor.mk S Q) where
  toFun z := z.1
  invFun m := ⟨m, fun _ _ => PUnit.unit⟩
  left_inv z := by
    rcases z with ⟨m, k⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i p
    cases k i p
    rfl
  right_inv _ := rfl

@[simp]
theorem greatestFpPUnitEquiv_apply {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ)
    (z : (posContainer P (mAlg S Q)).Obj (fun _ => PUnit.{u + 1})) :
    greatestFpPUnitEquiv P Q z = z.1 :=
  rfl

@[simp]
theorem greatestFpPUnitEquiv_symm_apply {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (m : PFunctor.M (PFunctor.mk S Q)) :
    (greatestFpPUnitEquiv P Q).symm m = ⟨m, fun _ _ => PUnit.unit⟩ :=
  rfl

/-- Canonical coalgebra structure map `out` on `(posContainer P (mAlg S Q)).Obj X` for the
split container functor `SplitObj P Q X`, unfolding the root shape and sorting positions into
`Pos.here` and `Pos.child` subtrees. -/
def out {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    (posContainer P (mAlg S Q)).Obj X →
      SplitObj P Q X ((posContainer P (mAlg S Q)).Obj X)
  | ⟨m, k⟩ =>
    SplitObj.mk (PFunctor.M.head m)
      (fun i p => k i (Pos.here p))
      (fun q => ⟨PFunctor.M.children m q, fun i b => k i (Pos.child q b)⟩)

@[simp]
lemma out_mk {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (m : PFunctor.M (PFunctor.mk S Q))
    (k : ∀ i : I, Pos P (mAlg S Q) i m → X i) :
    out P Q X ⟨m, k⟩ =
      SplitObj.mk (PFunctor.M.head m)
        (fun i p => k i (Pos.here p))
        (fun q => ⟨PFunctor.M.children m q, fun i b => k i (Pos.child q b)⟩) :=
  rfl

/-- The greatest fixed-point container bundled as a `PFunctorCoalg (splitPFunctor P Q X)`. -/
def greatestFpCoalg {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    PFunctorCoalg.{max uI uS uP uX, uQ, max uI uS uP uQ uX} (splitPFunctor P Q X) where
  carrier := (posContainer P (mAlg S Q)).Obj X
  str z := splitObjEquivPFunctor P Q X _ (out P Q X z)

/-- The greatest fixed-point container bundled as a Mathlib
`CategoryTheory.Endofunctor.Coalgebra (splitFunctor P Q X)`. -/
def greatestFpEndofunctorCoalg {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    Endofunctor.Coalgebra (splitFunctor P Q X) where
  V := (posContainer P (mAlg S Q)).Obj X
  str := ↾(out P Q X)

@[simp]
lemma greatestFpEndofunctorCoalg_V {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    (greatestFpEndofunctorCoalg P Q X).V = (posContainer P (mAlg S Q)).Obj X :=
  rfl

end UnitAndCoalgebraStructure

section AnamorphismExistence

variable {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
  {X : I → Type uX} {Y : Type uY}

/-- Shape component `βs y := (β y).shape` of a coalgebra map `β : Y → SplitObj P Q X Y`. -/
def betaShape (β : Y → SplitObj P Q X Y) (y : Y) : S :=
  (β y).shape

/-- Parameter payload component `βg y := (β y).paramPayload` of a coalgebra map `β`. -/
def betaParam (β : Y → SplitObj P Q X Y) (y : Y) : ∀ i : I, P i (betaShape β y) → X i :=
  (β y).paramPayload

/-- Recursive payload component `βh y := (β y).recPayload` of a coalgebra map `β`. -/
def betaRec (β : Y → SplitObj P Q X Y) (y : Y) : Q (betaShape β y) → Y :=
  (β y).recPayload

@[simp]
lemma betaShape_apply (β : Y → SplitObj P Q X Y) (y : Y) :
    betaShape β y = (β y).shape :=
  rfl

@[simp]
lemma betaParam_apply (β : Y → SplitObj P Q X Y) (y : Y) :
    betaParam β y = (β y).paramPayload :=
  rfl

@[simp]
lemma betaRec_apply (β : Y → SplitObj P Q X Y) (y : Y) :
    betaRec β y = (β y).recPayload :=
  rfl

/-- Shape tree component `𝕓₁ : Y → PFunctor.M (PFunctor.mk S Q)` constructed by corecursion. -/
def corecTree (β : Y → SplitObj P Q X Y) : Y → PFunctor.M (PFunctor.mk S Q) :=
  PFunctor.M.corec fun y =>
    PFunctor.Obj.mk (P := PFunctor.mk S Q) (betaShape β y) (betaRec β y)

/-- Head of `corecTree β y` is `betaShape β y`. -/
@[simp]
theorem corecTree_head (β : Y → SplitObj P Q X Y) (y : Y) :
    PFunctor.M.head (corecTree β y) = betaShape β y :=
  rfl

private lemma mChildren_eq_of_dest_eq {F : PFunctor} {m : PFunctor.M F} {a : F.A}
    {f : F.B a → PFunctor.M F} (ha : PFunctor.M.head m = a)
    (h : PFunctor.M.dest m = PFunctor.Obj.mk a f) (q : F.B (PFunctor.M.head m)) :
    PFunctor.M.children m q = f (ha ▸ q) := by
  have hd : PFunctor.M.dest m = PFunctor.Obj.mk (PFunctor.M.head m) (PFunctor.M.children m) :=
    rfl
  rw [hd] at h
  cases h
  rfl

/-- Children of `corecTree β y` compute to `corecTree β (betaRec β y q)`. -/
@[simp]
theorem corecTree_children (β : Y → SplitObj P Q X Y) (y : Y)
    (q : Q (PFunctor.M.head (corecTree β y))) :
    PFunctor.M.children (corecTree β y) q = corecTree β (betaRec β y q) := by
  have hdest :
      PFunctor.M.dest (corecTree β y) =
        PFunctor.Obj.mk (P := PFunctor.mk S Q) (betaShape β y)
          (fun q' => corecTree β (betaRec β y q')) :=
    PFunctor.M.dest_corec
      (fun y' => PFunctor.Obj.mk (P := PFunctor.mk S Q) (betaShape β y') (betaRec β y')) y
  exact mChildren_eq_of_dest_eq (corecTree_head β y) hdest q

/-- `corecTree β` is an `(mAlg S Q)`-retraction with lift `betaRec β`. -/
def corecTree_isRetraction (β : Y → SplitObj P Q X Y) :
    PhiRetraction (mAlg S Q) (corecTree β) where
  lift y q := betaRec β y q
  comm y q := (corecTree_children β y q).symm

/-- Position payload component
`𝕓₂ : (y : Y) → ∀ ind, Pos P (mAlg S Q) ind (corecTree β y) → X ind` defined by generalized
`Pos` induction `posIndFun` on `corecTree_isRetraction β`. -/
def corecPos (β : Y → SplitObj P Q X Y) (y : Y) (ind : I)
    (p : Pos P (mAlg S Q) ind (corecTree β y)) : X ind :=
  posIndFun (corecTree_isRetraction β)
    (fun _ _ => X ind)
    (fun {y'} p' => betaParam β y' ind p')
    (fun _ _ rec => rec)
    y p

/-- Computation rule for `corecPos` at `Pos.here`. -/
@[simp]
theorem corecPos_here (β : Y → SplitObj P Q X Y) (y : Y) (ind : I)
    (p : P ind ((mAlg S Q).xi₀ (corecTree β y))) :
    corecPos β y ind (Pos.here p) = betaParam β y ind p :=
  rfl

/-- Computation rule for `corecPos` at `Pos.child`. -/
@[simp]
theorem corecPos_child (β : Y → SplitObj P Q X Y) (y : Y) (ind : I)
    (q : Q ((mAlg S Q).xi₀ (corecTree β y)))
    (p : Pos P (mAlg S Q) ind ((mAlg S Q).xi₁ (corecTree β y) q)) :
    corecPos β y ind (Pos.child q p) =
      corecPos β (betaRec β y q) ind (corecTree_children β y q ▸ p) :=
  posIndFun_child (corecTree_isRetraction β)
    (fun _ _ => X ind)
    (fun {y'} p' => betaParam β y' ind p')
    (fun _ _ rec => rec)
    y q p

private lemma posObj_ext {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} (hm : m₀ = m₁)
    {k₀ : ∀ i, Pos P (mAlg S Q) i m₀ → X i} {k₁ : ∀ i, Pos P (mAlg S Q) i m₁ → X i}
    (hk : ∀ i b, k₀ i (hm.symm ▸ b) = k₁ i b) :
    (⟨m₀, k₀⟩ : (posContainer P (mAlg S Q)).Obj X) = ⟨m₁, k₁⟩ := by
  subst hm
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i b
  exact hk i b

/-- Anamorphism `𝕓 : Y → (posContainer P (mAlg S Q)).Obj X` induced by a coalgebra
`β : Y → SplitObj P Q X Y`. -/
def corecMap (β : Y → SplitObj P Q X Y) (y : Y) : (posContainer P (mAlg S Q)).Obj X :=
  ⟨corecTree β y, corecPos β y⟩

/-- `corecMap β` satisfies the coalgebra homomorphism square
`out (corecMap β y) = splitMap P Q X (corecMap β) (β y)`. -/
theorem corecMap_comm (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX)
    (β : Y → SplitObj P Q X Y) (y : Y) :
    out P Q X (corecMap β y) = splitMap P Q X (corecMap β) (β y) := by
  dsimp only [corecMap, out]
  have hβ : β y = SplitObj.mk (betaShape β y) (betaParam β y) (betaRec β y) := rfl
  rw [hβ, splitMap_mk]
  refine Sigma.ext (corecTree_head β y) (heq_of_eq (Prod.ext ?_ ?_))
  · funext ind p
    exact corecPos_here β y ind p
  · funext q
    refine posObj_ext (corecTree_children β y q) (fun ind b => ?_)
    have hcast :
        (corecTree_children β y q).symm ▸ b =
          cast (congrArg (Pos P (mAlg S Q) ind) (corecTree_children β y q).symm) b := by
      have h : ∀ {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} (hm : m₀ = m₁)
          (b' : Pos P (mAlg S Q) ind m₀),
          hm ▸ b' = cast (congrArg (Pos P (mAlg S Q) ind) hm) b' := by
        intro m₀ m₁ hm b'
        subst hm
        rfl
      exact h (corecTree_children β y q).symm b
    have hq' := corecPos_child β y ind q
      (cast (congrArg (Pos P (mAlg S Q) ind) (corecTree_children β y q).symm) b)
    have htr : ∀ {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} (hm : m₀ = m₁)
        (b' : Pos P (mAlg S Q) ind m₁),
        hm ▸ cast (congrArg (Pos P (mAlg S Q) ind) hm.symm) b' = b' := by
      intro m₀ m₁ hm b'
      subst hm
      rfl
    exact (congrArg (fun p => corecPos β y ind (Pos.child q p)) hcast).trans
      (hq'.trans (congrArg (corecPos β (betaRec β y q) ind)
        (htr (corecTree_children β y q) b)))

/-- Canonical `PFunctorCoalgHom` from any coalgebra `A` into `greatestFpCoalg P Q X`. -/
def corecMapHom (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX)
    (A : PFunctorCoalg.{max uI uS uP uX, uQ, uY} (splitPFunctor P Q X)) :
    PFunctorCoalgHom A (greatestFpCoalg P Q X) where
  toFun := corecMap fun y => (splitObjEquivPFunctor P Q X A.carrier).symm (A.str y)
  comm y := by
    let β : A.carrier → SplitObj P Q X A.carrier :=
      fun a => (splitObjEquivPFunctor P Q X A.carrier).symm (A.str a)
    change (splitPFunctor P Q X).map (corecMap β) (A.str y) =
      splitObjEquivPFunctor P Q X _ (out P Q X (corecMap β y))
    have hstr : A.str y = splitObjEquivPFunctor P Q X A.carrier (β y) :=
      ((splitObjEquivPFunctor P Q X A.carrier).apply_symm_apply (A.str y)).symm
    rw [hstr, ← splitObjEquivPFunctor_map, corecMap_comm]

end AnamorphismExistence

section AnamorphismUniqueness

variable {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
  {X : I → Type uX} {Y : Type uY}

private lemma splitObj_paramPayload_eq {Z : Type uZ} {z₀ z₁ : SplitObj P Q X Z}
    (hz : z₀ = z₁) :
    (congrArg SplitObj.shape hz) ▸ z₀.paramPayload = z₁.paramPayload := by
  cases hz
  rfl

private lemma splitObj_recPayload_eq {Z : Type uZ} {z₀ z₁ : SplitObj P Q X Z}
    (hz : z₀ = z₁) :
    (congrArg SplitObj.shape hz) ▸ z₀.recPayload = z₁.recPayload := by
  cases hz
  rfl

private lemma splitObj_recPayload_fst_eq
    {z₀ z₁ : SplitObj P Q X ((posContainer P (mAlg S Q)).Obj X)}
    (hz : z₀ = z₁) :
    (congrArg SplitObj.shape hz) ▸ (fun q => (z₀.recPayload q).1) =
      fun q => (z₁.recPayload q).1 := by
  cases hz
  rfl

/-- First component `comm₁` extracted from coalgebra homomorphism commutativity for `t`:
`PFunctor.M.head (t y).1 = betaShape β y`. -/
theorem coalgHom_comm₁ {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    PFunctor.M.head (t y).1 = betaShape β y :=
  congrArg SplitObj.shape (hcomm y)

/-- Second component `comm₂` extracted from coalgebra homomorphism commutativity for `t`:
`PFunctor.M.children (t y).1` transported along `comm₁` equals
`fun q => (t (betaRec β y q)).1`. -/
theorem coalgHom_comm₂ {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    coalgHom_comm₁ t hcomm y ▸ PFunctor.M.children (t y).1 =
      fun q => (t (betaRec β y q)).1 :=
  splitObj_recPayload_fst_eq (hcomm y)

/-- Third component `comm₃` extracted from coalgebra homomorphism commutativity for `t`:
`Pos.here` payloads of `t` transported along `comm₁` equal `betaParam β y`. -/
theorem coalgHom_comm₃ {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    coalgHom_comm₁ t hcomm y ▸
        (fun (ind : I) (p : P ind (PFunctor.M.head (t y).1)) => (t y).2 ind (Pos.here p)) =
      betaParam β y :=
  splitObj_paramPayload_eq (hcomm y)

private lemma fun_transport_apply {A : S → Type uQ} {B : Type uZ}
    {s₀ s₁ : S} (hs : s₀ = s₁) {f₀ : A s₀ → B} {f₁ : A s₁ → B} (hf : hs ▸ f₀ = f₁)
    {q₀ : A s₀} {q₁ : A s₁} (hq : hs ▸ q₀ = q₁) : f₀ q₀ = f₁ q₁ := by
  subst hs
  subst hq
  exact congrFun hf q₀

private lemma posObj_snd_eq {z₀ z₁ : (posContainer P (mAlg S Q)).Obj X}
    (hz : z₀ = z₁) : (congrArg Sigma.fst hz) ▸ z₀.2 = z₁.2 := by
  cases hz
  rfl

/-- Pointwise evaluation of `coalgHom_comm₂` at dependent-equal positions `q₀` and `q₁`. -/
theorem coalgHom_comm₂_apply {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y)
    {q₀ : Q (PFunctor.M.head (t y).1)} {q₁ : Q (betaShape β y)}
    (hq : coalgHom_comm₁ t hcomm y ▸ q₀ = q₁) :
    PFunctor.M.children (t y).1 q₀ = (t (betaRec β y q₁)).1 :=
  fun_transport_apply (coalgHom_comm₁ t hcomm y) (coalgHom_comm₂ t hcomm y) hq

/-- Fourth component `comm₄` extracted from coalgebra homomorphism commutativity for `t`:
`Pos.child` payloads of `t` transported along `comm₂` equal `(t (betaRec β y q₁)).2`. -/
theorem coalgHom_comm₄ {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y)
    {q₀ : Q (PFunctor.M.head (t y).1)} {q₁ : Q (betaShape β y)}
    (hq : coalgHom_comm₁ t hcomm y ▸ q₀ = q₁) :
    coalgHom_comm₂_apply t hcomm y hq ▸
        (fun (ind : I) (b : Pos P (mAlg S Q) ind (PFunctor.M.children (t y).1 q₀)) =>
          (t y).2 ind (Pos.child q₀ b)) =
      fun ind => (t (betaRec β y q₁)).2 ind := by
  have hobj :
      (⟨PFunctor.M.children (t y).1 q₀,
          fun ind b => (t y).2 ind (Pos.child q₀ b)⟩ :
        (posContainer P (mAlg S Q)).Obj X) = t (betaRec β y q₁) :=
    fun_transport_apply (coalgHom_comm₁ t hcomm y) (splitObj_recPayload_eq (hcomm y)) hq
  exact posObj_snd_eq hobj

/-- Inductive bisimulation relation `R` relating `(t y).1` and `corecTree β y` for `y : Y`. -/
inductive CorecEqRel (β : Y → SplitObj P Q X Y)
    (t : Y → (posContainer P (mAlg S Q)).Obj X) :
    PFunctor.M (PFunctor.mk S Q) → PFunctor.M (PFunctor.mk S Q) → Type uY where
  /-- Witness relating `(t y).1` and `corecTree β y` for each `y : Y`. -/
  | intro (y : Y) : CorecEqRel β t (t y).1 (corecTree β y)

/-- Proof `isBisimR` that `CorecEqRel` is an `MRel`-bisimulation, using `coalgHom_comm₁` and
`coalgHom_comm₂`. -/
def isBisimCorecEqRel (β : Y → SplitObj P Q X Y)
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y))
    {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} :
    CorecEqRel β t m₀ m₁ → MRel (CorecEqRel β t) m₀ m₁
  | .intro y =>
    { shapeEq := (coalgHom_comm₁ t hcomm y).trans (corecTree_head β y).symm
      posRel := fun q₀ q₁ hq => by
        have h₁ : PFunctor.M.head (t y).1 = betaShape β y := coalgHom_comm₁ t hcomm y
        have hhead : PFunctor.M.head (corecTree β y) = betaShape β y := corecTree_head β y
        have hq' : h₁ ▸ q₀ = hhead ▸ q₁ := by
          cases hhead
          exact hq
        have hc₀ : PFunctor.M.children (t y).1 q₀ = (t (betaRec β y (hhead ▸ q₁))).1 :=
          coalgHom_comm₂_apply t hcomm y hq'
        have hc₁ : PFunctor.M.children (corecTree β y) q₁ =
            corecTree β (betaRec β y (hhead ▸ q₁)) :=
          corecTree_children β y q₁
        rw [hc₀, hc₁]
        exact CorecEqRel.intro (betaRec β y (hhead ▸ q₁)) }

/-- First component uniqueness (`fstEq`) via `mCoind` on `CorecEqRel` and `isBisimCorecEqRel`. -/
theorem fstEq {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    (t y).1 = corecTree β y :=
  mCoind (CorecEqRel β t) (isBisimCorecEqRel β t hcomm) (CorecEqRel.intro y)

/-- Dependent equality `fstEqPos` obtained by composing `coalgHom_comm₂` with `fstEq ∘ betaRec`. -/
theorem fstEqPos {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    coalgHom_comm₁ t hcomm y ▸ PFunctor.M.children (t y).1 =
      fun q => corecTree β (betaRec β y q) :=
  (coalgHom_comm₂ t hcomm y).trans (funext fun q => fstEq t hcomm (betaRec β y q))

private lemma mChildren_eq_of_eq {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} (hm : m₀ = m₁) :
    congrArg PFunctor.M.head hm ▸ PFunctor.M.children m₀ = PFunctor.M.children m₁ := by
  subst hm
  rfl

/-- Dependent child equality induced directly by `fstEq` and `corecTree_children`. -/
theorem fstEq_children {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    ((congrArg PFunctor.M.head (fstEq t hcomm y)).trans (corecTree_head β y)) ▸
        PFunctor.M.children (t y).1 =
      fun q => corecTree β (betaRec β y q) := by
  have hc :
      congrArg PFunctor.M.head (fstEq t hcomm y) ▸ PFunctor.M.children (t y).1 =
        PFunctor.M.children (corecTree β y) :=
    mChildren_eq_of_eq (fstEq t hcomm y)
  have hhead : PFunctor.M.head (corecTree β y) = betaShape β y := corecTree_head β y
  change (congrArg PFunctor.M.head (fstEq t hcomm y)).trans hhead ▸
      PFunctor.M.children (t y).1 = _
  have hc' :
      ((congrArg PFunctor.M.head (fstEq t hcomm y)).trans hhead) ▸
          PFunctor.M.children (t y).1 =
        hhead ▸ PFunctor.M.children (corecTree β y) := by
    have htr : ∀ {s₀ s₁ s₂ : S} (e₀ : s₀ = s₁) (e₁ : s₁ = s₂)
        {f₀ : Q s₀ → PFunctor.M (PFunctor.mk S Q)}
        {f₁ : Q s₁ → PFunctor.M (PFunctor.mk S Q)},
        e₀ ▸ f₀ = f₁ → (e₀.trans e₁) ▸ f₀ = e₁ ▸ f₁ := by
      intro s₀ s₁ s₂ e₀ e₁ f₀ f₁ hf
      subst e₀
      subst e₁
      exact hf
    exact htr (congrArg PFunctor.M.head (fstEq t hcomm y)) hhead hc
  refine hc'.trans ?_
  funext q
  exact corecTree_children β y q

/-- `fstEqPos` agrees with the dependent child equality induced by `fstEq` and
`corecTree_children`. -/
theorem fstEqPos_eq_children {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) (y : Y) :
    HEq (fstEqPos t hcomm y) (fstEq_children t hcomm y) := by
  have hhead :
      coalgHom_comm₁ t hcomm y =
        (congrArg PFunctor.M.head (fstEq t hcomm y)).trans (corecTree_head β y) :=
    Subsingleton.elim _ _
  cases hhead
  exact proof_irrel_heq _ _

private lemma pos_transport_here {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)}
    (hm : m₀ = m₁) (hh : (mAlg S Q).xi₀ m₀ = (mAlg S Q).xi₀ m₁) {ind : I}
    (p : P ind ((mAlg S Q).xi₀ m₁)) :
    hm.symm ▸ (Pos.here p : Pos P (mAlg S Q) ind m₁) =
      Pos.here (cast (congrArg (P ind) hh.symm) p) := by
  subst hm
  rfl

private lemma pos_transport_child {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)}
    (hm : m₀ = m₁) (hh : (mAlg S Q).xi₀ m₀ = (mAlg S Q).xi₀ m₁)
    {m₀' m₁' : PFunctor.M (PFunctor.mk S Q)}
    {q : Q ((mAlg S Q).xi₀ m₁)}
    (hc₀ : (mAlg S Q).xi₁ m₀ (cast (congrArg Q hh.symm) q) = m₀')
    (hc₁ : (mAlg S Q).xi₁ m₁ q = m₁')
    (hm' : m₀' = m₁') {ind : I}
    (p : Pos P (mAlg S Q) ind ((mAlg S Q).xi₁ m₁ q)) :
    hm.symm ▸ (Pos.child q p : Pos P (mAlg S Q) ind m₁) =
      Pos.child (cast (congrArg Q hh.symm) q)
        (cast (congrArg (Pos P (mAlg S Q) ind) hc₀.symm)
          (hm'.symm ▸ cast (congrArg (Pos P (mAlg S Q) ind) hc₁) p)) := by
  subst hm
  subst hc₀
  subst hc₁
  rfl

private lemma transport_fun_symm_apply {α : Type u} {A : α → Type uX} {B : Type uY}
    {a₀ a₁ : α} (h : a₀ = a₁) {f₀ : A a₀ → B} {f₁ : A a₁ → B} (hf : h ▸ f₀ = f₁)
    (x : A a₁) : f₀ (cast (congrArg A h.symm) x) = f₁ x := by
  subst h
  exact congrFun hf x

private lemma transport_pi_apply {α : Type u} {A : α → I → Type uX} {B : I → Type uY}
    {a₀ a₁ : α} (h : a₀ = a₁)
    {f₀ : ∀ i : I, A a₀ i → B i} {f₁ : ∀ i : I, A a₁ i → B i}
    (hf : h ▸ f₀ = f₁) (i : I) :
    h ▸ (f₀ i) = f₁ i := by
  subst h
  exact congrFun hf i

private lemma transport_cast_symm {s₀ s₁ : S} (hs : s₀ = s₁) (q : Q s₁) :
    hs ▸ cast (congrArg Q hs.symm) q = q := by
  subst hs
  rfl

private lemma pos_cast_eq_transport {m₀ m₁ : PFunctor.M (PFunctor.mk S Q)} (hm : m₀ = m₁)
    {ind : I} (p : Pos P (mAlg S Q) ind m₀) :
    cast (congrArg (Pos P (mAlg S Q) ind) hm) p = hm ▸ p := by
  subst hm
  rfl

/-- Second component uniqueness (`sndEq`) proved by generalized `Pos` induction `posIndFun` on
`corecTree_isRetraction`, using `coalgHom_comm₃`, `coalgHom_comm₄`, and the child transport identity
corresponding to `fstEqPos_eq_children`. -/
theorem sndEq {β : Y → SplitObj P Q X Y}
    (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y))
    (y : Y) (ind : I) (p : Pos P (mAlg S Q) ind (corecTree β y)) :
    (t y).2 ind ((fstEq t hcomm y).symm ▸ p) = corecPos β y ind p := by
  refine posIndFun (corecTree_isRetraction β)
    (fun y' p' => (t y').2 ind ((fstEq t hcomm y').symm ▸ p') = corecPos β y' ind p')
    (?_) (?_) y p
  · intro y' p'
    have h₁ : PFunctor.M.head (t y').1 = betaShape β y' := coalgHom_comm₁ t hcomm y'
    have hpos := congrArg (fun k => (t y').2 ind k)
      (pos_transport_here (fstEq t hcomm y') h₁ p')
    have h₃' :
        h₁ ▸ (fun (p₀ : P ind (PFunctor.M.head (t y').1)) =>
          (t y').2 ind (Pos.here p₀)) = betaParam β y' ind :=
      transport_pi_apply (A := fun s i => P i s) (B := X) h₁
        (coalgHom_comm₃ t hcomm y') ind
    have hstep := transport_fun_symm_apply h₁ h₃' p'
    exact hpos.trans (hstep.trans (corecPos_here β y' ind p').symm)
  · intro y' q p' ih
    have h₁ : PFunctor.M.head (t y').1 = betaShape β y' := coalgHom_comm₁ t hcomm y'
    let q₁ : Q (betaShape β y') := q
    let q₀ : Q (PFunctor.M.head (t y').1) := cast (congrArg Q h₁.symm) q₁
    have hq : h₁ ▸ q₀ = q₁ := transport_cast_symm h₁ q₁
    have hc₀ : PFunctor.M.children (t y').1 q₀ = (t (betaRec β y' q₁)).1 :=
      coalgHom_comm₂_apply t hcomm y' hq
    have hc₁ : PFunctor.M.children (corecTree β y') q = corecTree β (betaRec β y' q) :=
      corecTree_children β y' q
    have hpos := congrArg (fun k => (t y').2 ind k)
      (pos_transport_child (fstEq t hcomm y') h₁ hc₀ hc₁
        (fstEq t hcomm (betaRec β y' q)) p')
    have h₄' :
        hc₀ ▸ (fun b => (t y').2 ind (Pos.child q₀ b)) =
          (t (betaRec β y' q)).2 ind :=
      transport_pi_apply (A := fun m i => Pos P (mAlg S Q) i m) (B := X) hc₀
        (coalgHom_comm₄ t hcomm y' hq) ind
    have hstep :
        (t y').2 ind (Pos.child q₀
          (cast (congrArg (Pos P (mAlg S Q) ind) hc₀.symm)
            ((fstEq t hcomm (betaRec β y' q)).symm ▸
              cast (congrArg (Pos P (mAlg S Q) ind) hc₁) p'))) =
        (t (betaRec β y' q)).2 ind
          ((fstEq t hcomm (betaRec β y' q)).symm ▸
            cast (congrArg (Pos P (mAlg S Q) ind) hc₁) p') :=
      transport_fun_symm_apply hc₀ h₄' _
    have hcast :
        (t (betaRec β y' q)).2 ind
            ((fstEq t hcomm (betaRec β y' q)).symm ▸
              cast (congrArg (Pos P (mAlg S Q) ind) hc₁) p') =
          (t (betaRec β y' q)).2 ind
            ((fstEq t hcomm (betaRec β y' q)).symm ▸ (hc₁ ▸ p')) :=
      congrArg (fun x =>
        (t (betaRec β y' q)).2 ind ((fstEq t hcomm (betaRec β y' q)).symm ▸ x))
        (pos_cast_eq_transport (m₀ := (mAlg S Q).xi₁ (corecTree β y') q) hc₁ p')
    have ih' :
        (t (betaRec β y' q)).2 ind
            ((fstEq t hcomm (betaRec β y' q)).symm ▸
              cast (congrArg (Pos P (mAlg S Q) ind) hc₁) p') =
          corecPos β (betaRec β y' q) ind (hc₁ ▸ p') :=
      hcast.trans ih
    exact hpos.trans (hstep.trans (ih'.trans (corecPos_child β y' ind q p').symm))

/-- Uniqueness of functions `t : Y → (posContainer P (mAlg S Q)).Obj X` making the coalgebra
homomorphism square commute. -/
theorem corecMap_unique (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX)
    (β : Y → SplitObj P Q X Y) (t : Y → (posContainer P (mAlg S Q)).Obj X)
    (hcomm : ∀ y, out P Q X (t y) = splitMap P Q X t (β y)) :
    t = corecMap β := by
  funext y
  exact posObj_ext (fstEq t hcomm y) (fun ind p => sndEq t hcomm y ind p)

/-- Every coalgebra homomorphism `g` from `A` into `greatestFpCoalg P Q X` equals
`corecMapHom P Q X A`. -/
theorem corecMapHom_unique (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX)
    (A : PFunctorCoalg.{max uI uS uP uX, uQ, uY} (splitPFunctor P Q X))
    (g : PFunctorCoalgHom A (greatestFpCoalg P Q X)) :
    g = corecMapHom P Q X A := by
  ext y
  let β : A.carrier → SplitObj P Q X A.carrier :=
    fun a => (splitObjEquivPFunctor P Q X A.carrier).symm (A.str a)
  have hcomm : ∀ a, out P Q X (g.toFun a) = splitMap P Q X g.toFun (β a) := by
    intro a
    have hg := g.comm a
    have hstr : A.str a = splitObjEquivPFunctor P Q X A.carrier (β a) :=
      ((splitObjEquivPFunctor P Q X A.carrier).apply_symm_apply (A.str a)).symm
    change (splitPFunctor P Q X).map g.toFun (A.str a) =
      splitObjEquivPFunctor P Q X _ (out P Q X (g.toFun a)) at hg
    rw [hstr, ← splitObjEquivPFunctor_map] at hg
    exact ((splitObjEquivPFunctor P Q X _).injective hg).symm
  exact congrFun (corecMap_unique P Q X β g.toFun hcomm) y

end AnamorphismUniqueness

section MainTheorem

/-- `PFunctorCoalg` terminality: `greatestFpCoalg P Q X` is a terminal coalgebra for
`splitPFunctor P Q X` with respect to coalgebras in universe `uY`. -/
theorem greatestFp_isTerminalCoalg {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX) :
    IsTerminalPFunctorCoalg.{max uI uS uP uX, uQ, uY, max uI uS uP uQ uX}
      (greatestFpCoalg P Q X) := by
  intro A
  exact ⟨⟨⟨corecMapHom P Q X A⟩, fun g => corecMapHom_unique P Q X A g⟩⟩

/-- Categorical terminality: `greatestFpEndofunctorCoalg P Q X` is a terminal object in
`CategoryTheory.Endofunctor.Coalgebra (splitFunctor P Q X)`. -/
def greatestFp_isTerminal {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX) :
    IsTerminal (greatestFpEndofunctorCoalg P Q X) :=
  IsTerminal.ofUniqueHom
    (fun A =>
      { f := ↾(corecMap fun y => (A.str y : SplitObj P Q X A.V))
        h := by
          ext y
          exact (corecMap_comm P Q X (fun y => A.str y) y).symm })
    (fun A m => by
      ext y
      have hcomm : ∀ a, out P Q X (m.f a) = splitMap P Q X m.f (A.str a) := fun a =>
        (congrArg (fun k => k a) m.h).symm
      exact congrFun (corecMap_unique P Q X (fun y => A.str y) m.f hcomm) y)

/-- Lambek's theorem for `greatestFpEndofunctorCoalg P Q X`: the structure morphism `out` is an
isomorphism in `Type (max uI uS uP uQ uX)`. -/
theorem greatestFp_lambek_isIso {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX) :
    IsIso (greatestFpEndofunctorCoalg P Q X).str :=
  Endofunctor.Coalgebra.Terminal.str_isIso (greatestFp_isTerminal P Q X)

/-- Lambek's equivalence `(posContainer P (mAlg S Q)).Obj X ≃ SplitObj P Q X
((posContainer P (mAlg S Q)).Obj X)` whose forward map is `out P Q X`. -/
noncomputable def greatestFp_lambekEquiv {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX) :
    (posContainer P (mAlg S Q)).Obj X ≃
      SplitObj P Q X ((posContainer P (mAlg S Q)).Obj X) :=
  let _ : IsIso (greatestFpEndofunctorCoalg P Q X).str := greatestFp_lambek_isIso P Q X
  (CategoryTheory.asIso (greatestFpEndofunctorCoalg P Q X).str).toEquiv

@[simp]
theorem greatestFp_lambekEquiv_apply {I : Type uI} {S : Type uS}
    (P : I → S → Type uP) (Q : S → Type uQ) (X : I → Type uX)
    (z : (posContainer P (mAlg S Q)).Obj X) :
    greatestFp_lambekEquiv P Q X z = out P Q X z :=
  rfl

end MainTheorem

end Papers.arxiv_2409_02603
