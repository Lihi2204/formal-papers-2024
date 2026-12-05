module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v1),
   https://arxiv.org/abs/2402.15074v1, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.IterativeSets

/-!
# Transfinite Hierarchies of Subuniverses and Iterative Sets along Accessibility

This module formalizes the transfinite hierarchies of Tarski subuniverses and Aczel iterative sets
constructed by iterating the higher-order Mahlo operator `u^𝕄` along accessibility `TcAcc` in
Section 3.2 of Yuta Takahashi, *Interpretation of Inaccessible Sets in
Martin-Löf Type Theory with One Mahlo Universe* (`arXiv:2402.15074v1`):

1. **Iterator `Φ`**: `phiIter`, `phiIter_prog`, `phiAuxOp`.
2. **Transfinite hierarchy of subuniverses**: `subUniCode`, `SubUni`,
   `subUniDecodeCode`, `SubUniEl`, and the induced `TarskiUniverse` `subUniTarskiUniverse`.
3. **Transfinite hierarchy of iterative sets (`\label{def:trans}` & Section 3.2 shorthands)**:
   `iterSetCode`, `IterSetType`, `iterSetEquiv`, `iterSetMk`, `iterSetIdx`, `iterSetPred`,
   `iterSetEmbedW`, `iterSetEmbed`, `inaccSetV`, and the set-indexed shorthands `*OfSet`.
4. **Structural and extensionality properties (`\label{lem:lemsone}`(1–4))**: `SubBisimType`,
   `SubMemType`, `subBisimType_eta`, `isTransitiveV_inaccSetV`,
   `subMemType_iff_memType_iterSetEmbed`, and `subBisimType_iff_bisimType_iterSetEmbed`.
5. **Universe code reflection & operator closure helpers**: `subUniBaseCode`,
   `subUniFiberCode` (Lemma 3.19), `subUniFiberCodeOfSet`, `subUniOpFstCode`, `subUniOpSndCode`,
   `subUniWCode`, and `memType_inaccSetV_subUniOp` for Main Lemma 3.20.

All proofs hold under standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Main declarations
* `Papers.arxiv_2402_15074.phiIter`, `Papers.arxiv_2402_15074.phiAuxOp`
* `Papers.arxiv_2402_15074.subUniCode`, `Papers.arxiv_2402_15074.SubUni`,
  `Papers.arxiv_2402_15074.subUniDecodeCode`, `Papers.arxiv_2402_15074.SubUniEl`,
  `Papers.arxiv_2402_15074.subUniTarskiUniverse`
* `Papers.arxiv_2402_15074.iterSetCode`, `Papers.arxiv_2402_15074.IterSetType`,
  `Papers.arxiv_2402_15074.iterSetEmbed`, `Papers.arxiv_2402_15074.inaccSetV`,
  `Papers.arxiv_2402_15074.inaccSetVOfSet`
* `Papers.arxiv_2402_15074.SubBisimType`, `Papers.arxiv_2402_15074.SubMemType`,
  `Papers.arxiv_2402_15074.subBisimType_eta`,
  `Papers.arxiv_2402_15074.isTransitiveV_inaccSetV`,
  `Papers.arxiv_2402_15074.subMemType_iff_memType_iterSetEmbed`,
  `Papers.arxiv_2402_15074.subBisimType_iff_bisimType_iterSetEmbed`
* `Papers.arxiv_2402_15074.subUniFiberCode`, `Papers.arxiv_2402_15074.subUniOpFstCode`,
  `Papers.arxiv_2402_15074.subUniOpSndCode`, `Papers.arxiv_2402_15074.subUniWCode`,
  `Papers.arxiv_2402_15074.memType_inaccSetV_subUniOp`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Definition 3.14 (`\label{def:phi}`, lines 867–873): `phiIter`, `phiIter_prog`, `phiAuxOp`.
  - Definition 3.15 (`\label{def:subuni}`, lines 883–889): `subUniCode`, `SubUni`,
    `subUniDecodeCode`, `SubUniEl`, `subUniTarskiUniverse`.
  - Definition 3.16 (`\label{def:trans}`, lines 892–900) & shorthands (lines 1111–1121):
    `iterSetCode`, `IterSetType`, `iterSetEmbedW`, `iterSetEmbed`, `inaccSetV`, `*OfSet`.
  - Lemma 3.17(1–4) (`\label{lem:lemsone}`, lines 904–918): `subBisimType_eta`,
    `isTransitiveV_inaccSetV`, `subMemType_iff_memType_iterSetEmbed`,
    `subBisimType_iff_bisimType_iterSetEmbed`.
  - Lemma 3.19 (`\label{lem:code}`, lines 944–959) & Lemma 3.20 reflection steps
    (lines 998–1007, 1047–1092): `subUniFiberCode`, `subUniOpFstCode`, `subUniOpSndCode`,
    `subUniWCode`, `memType_inaccSetV_subUniOp`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2402_15074

public section

universe u v

section TransfiniteHierarchy

variable {M : Type v} [MahloUniverse.{u, v} M]
open TarskiUniverse MahloUniverse

/-! ### 1. Iterator `Φ` along Accessibility -/

/-- Iterator `Φ` of the higher-order Mahlo operator `uMahlo` along `TcAcc`. -/
@[expose] def phiIter (α : IterativeSet M) (t : TcAcc α) : FirstOrderOp M :=
  elimTcAcc (C := fun _ _ ↦ FirstOrderOp M) α t (fun γ _ ih ch ↦ uMahlo ⟨(tcV γ).head, ih⟩ ch)

/-- Structural unfolding equation for `phiIter` on `TcAcc.prog f`. -/
@[simp] theorem phiIter_prog (α : IterativeSet M)
    (f : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) (ch : Fam M) :
    phiIter α (.prog f) ch =
      uMahlo ⟨(tcV α).head, fun x ↦ phiIter ((tcV α).child x) (f x)⟩ ch := by rfl

/-- Auxiliary first-order operator `f^𝕄[idx (tc α), λ y. Φ (pred (tc α) y) (f' y), a, f]`
underlying `phiIter α (.prog f') ⟨a, f⟩`. -/
@[expose] def phiAuxOp (α : IterativeSet M) (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x))
    (a : M) (f : El a → M) : FirstOrderOp M :=
  fMahlo (tcV α).head (fun y ↦ phiIter ((tcV α).child y) (f' y)) a f

/-! ### 2. Transfinite Hierarchy of Subuniverses -/

/-- Subuniverse code `p₁(Φ α t (a, f)) : M` at stage `(α, t, a, f)`. -/
@[expose] def subUniCode (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) : M :=
  (phiIter α t ⟨a, f⟩).1

/-- Decoded subuniverse carrier `El (subUniCode α t a f)`. -/
abbrev SubUni (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) : Type u :=
  El (subUniCode α t a f)

/-- Decoding code map `p₂(Φ α t (a, f)) : SubUni α t a f → M`. -/
@[expose] def subUniDecodeCode (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) :
    SubUni α t a f → M := (phiIter α t ⟨a, f⟩).2

/-- Decoded element family `El (subUniDecodeCode α t a f x)`. -/
abbrev SubUniEl (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M) (x : SubUni α t a f) :
    Type u := El (subUniDecodeCode α t a f x)

/-- Computation equation `subUniCode α (.prog f') a f = uCode (phiAuxOp α f' a f)`. -/
@[simp] theorem subUniCode_prog (α : IterativeSet M)
    (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) (a : M) (f : El a → M) :
    subUniCode α (.prog f') a f = uCode (phiAuxOp α f' a f) := by rfl

/-- Computation equation for `subUniDecodeCode α (.prog f') a f` via `decodeSub` and `uEquiv`. -/
@[simp] theorem subUniDecodeCode_prog (α : IterativeSet M)
    (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) (a : M) (f : El a → M)
    (x : SubUni α (.prog f') a f) : subUniDecodeCode α (.prog f') a f x =
      decodeSub (phiAuxOp α f' a f) (uEquiv (phiAuxOp α f' a f) x) := by rfl

/-- Fiber equivalence `SubUniEl α (.prog f') a f ((uEquiv f*).symm c) ≃ SubEl f* c`. -/
@[expose] def subUniSymmElEquiv (α : IterativeSet M)
    (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x)) (a : M) (f : El a → M)
    (c : SubU (phiAuxOp α f' a f)) :
    SubUniEl α (.prog f') a f ((uEquiv (phiAuxOp α f' a f)).symm c) ≃ SubEl (phiAuxOp α f' a f) c :=
  Equiv.cast (congrArg (SubEl _) ((uEquiv (phiAuxOp α f' a f)).apply_symm_apply c))

section Stage
variable (α : IterativeSet M) (t : TcAcc α) (a : M) (f : El a → M)

/-- Every subuniverse `(SubUni α t a f, SubUniEl α t a f)` in the transfinite hierarchy forms a
`TarskiUniverse.{u, u}`, transported along `uEquiv (phiAuxOp α f' a f)` from
`MahloUniverse.subTarskiUniverse`. -/
@[expose, instance_reducible]
def subUniTarskiUniverse : TarskiUniverse.{u, u} (SubUni α t a f) where
  El := SubUniEl α t a f
  natCode := match t with | .prog f' => (uEquiv (phiAuxOp α f' a f)).symm (subNat _)
  natEquiv := match t with
    | .prog f' => (subUniSymmElEquiv α f' a f _).trans
        (TarskiUniverse.natEquiv (self := subTarskiUniverse (phiAuxOp α f' a f)))
  finCode n := match t with | .prog f' => (uEquiv (phiAuxOp α f' a f)).symm (subFin _ n)
  finEquiv n := match t with
    | .prog f' => (subUniSymmElEquiv α f' a f _).trans
        (TarskiUniverse.finEquiv (self := subTarskiUniverse (phiAuxOp α f' a f)) n)
  piCode := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (uEquiv fStar).symm (subPi fStar (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  piEquiv := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (subUniSymmElEquiv α f' a f _).trans (TarskiUniverse.piEquiv
        (self := subTarskiUniverse fStar) (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  sigmaCode := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (uEquiv fStar).symm (subSigma fStar (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  sigmaEquiv := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (subUniSymmElEquiv α f' a f _).trans (TarskiUniverse.sigmaEquiv
        (self := subTarskiUniverse fStar) (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  sumCode := match t with
    | .prog f' => fun c₁ c₂ ↦ let fStar := phiAuxOp α f' a f
      (uEquiv fStar).symm (subSum fStar (uEquiv fStar c₁) (uEquiv fStar c₂))
  sumEquiv := match t with
    | .prog f' => fun c₁ c₂ ↦ let fStar := phiAuxOp α f' a f
      (subUniSymmElEquiv α f' a f _).trans (TarskiUniverse.sumEquiv
        (self := subTarskiUniverse fStar) (uEquiv fStar c₁) (uEquiv fStar c₂))
  wCode := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (uEquiv fStar).symm (subW fStar (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  wEquiv := match t with
    | .prog f' => fun c d ↦ let fStar := phiAuxOp α f' a f
      (subUniSymmElEquiv α f' a f _).trans (TarskiUniverse.wEquiv
        (self := subTarskiUniverse fStar) (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x)))
  idCode := match t with
    | .prog f' => fun c x y ↦ let fStar := phiAuxOp α f' a f
      (uEquiv fStar).symm (subId fStar (uEquiv fStar c) x y)
  idRefl := match t with
    | .prog f' => fun c x ↦ let fStar := phiAuxOp α f' a f
      (subUniSymmElEquiv α f' a f _).symm
        (TarskiUniverse.idRefl (self := subTarskiUniverse fStar) (uEquiv fStar c) x)
  idElim := match t with
    | .prog f' => fun c C step {x y} d ↦
      let fStar := phiAuxOp α f' a f
      let e := subUniSymmElEquiv α f' a f (subId fStar (uEquiv fStar c) x y)
      Eq.rec (motive := fun d' _ ↦ C x y d')
        (TarskiUniverse.idElim (self := subTarskiUniverse fStar) (uEquiv fStar c)
          (fun x' y' d' ↦ C x' y' ((subUniSymmElEquiv α f' a f
            (subId fStar (uEquiv fStar c) x' y')).symm d'))
          step (e d))
        (e.symm_apply_apply d)
  idElim_refl := match t with
    | .prog f' => fun c C step v ↦ by
      let fStar := phiAuxOp α f' a f
      let e := subUniSymmElEquiv α f' a f (subId fStar (uEquiv fStar c) v v)
      refine (eqRec_equiv_symm_apply e (fun d' ↦ C v v d')
        (fun d' ↦ TarskiUniverse.idElim (self := subTarskiUniverse fStar) (uEquiv fStar c)
          (fun x' y' d'' ↦ C x' y' ((subUniSymmElEquiv α f' a f
            (subId fStar (uEquiv fStar c) x' y')).symm d''))
          step d')
        (TarskiUniverse.idRefl (self := subTarskiUniverse fStar)
          (uEquiv fStar c) v) _).trans ?_
      exact TarskiUniverse.idElim_refl (self := subTarskiUniverse fStar) (uEquiv fStar c)
        (fun x' y' d'' ↦ C x' y' ((subUniSymmElEquiv α f' a f
          (subId fStar (uEquiv fStar c) x' y')).symm d''))
        step v

attribute [instance] subUniTarskiUniverse

/-- Compatibility of `wCode` in `SubUni α t a f` with `wCode` in `M` via `subUniDecodeCode`. -/
@[simp] theorem subUniDecodeCode_wCode (c : SubUni α t a f)
    (d : SubUniEl α t a f c → SubUni α t a f) :
    subUniDecodeCode α t a f (TarskiUniverse.wCode (U := SubUni α t a f) c d) =
      wCode (subUniDecodeCode α t a f c) (fun x ↦ subUniDecodeCode α t a f (d x)) := by
  rcases t with ⟨f'⟩; let fStar := phiAuxOp α f' a f
  change decodeSub fStar (uEquiv fStar ((uEquiv fStar).symm
      (subW fStar (uEquiv fStar c) (fun x ↦ uEquiv fStar (d x))))) =
    wCode (decodeSub fStar (uEquiv fStar c)) (fun x ↦ decodeSub fStar (uEquiv fStar (d x)))
  rw [(uEquiv fStar).apply_symm_apply, decodeSub_subW]

/-! ### 3. Transfinite Hierarchy of Iterative Sets and Set-Indexed Shorthands -/

/-- Code `wCode (subUniCode α t a f) (subUniDecodeCode α t a f) : M` for the stage set type. -/
@[expose] def iterSetCode : M := wCode (subUniCode α t a f) (subUniDecodeCode α t a f)

/-- Decoded type `El (iterSetCode α t a f)` of subuniverse sets at stage `(α, t, a, f)`. -/
abbrev IterSetType : Type u := El (iterSetCode α t a f)

/-- Canonical equivalence `IterSetType α t a f ≃ WType (SubUniEl α t a f)` given by `wEquiv`. -/
@[expose] def iterSetEquiv : IterSetType α t a f ≃ WType (SubUniEl α t a f) :=
  wEquiv (subUniCode α t a f) (subUniDecodeCode α t a f)

/-- Tree constructor `sup(b, g)` on `IterSetType α t a f` via `iterSetEquiv`. -/
@[expose] def iterSetMk (b : SubUni α t a f)
    (g : SubUniEl α t a f b → IterSetType α t a f) : IterSetType α t a f :=
  (iterSetEquiv α t a f).symm ⟨b, fun y ↦ iterSetEquiv α t a f (g y)⟩

/-- Root index projection `idx x : SubUni α t a f` for `x : IterSetType α t a f`. -/
@[expose] def iterSetIdx (x : IterSetType α t a f) : SubUni α t a f :=
  (iterSetEquiv α t a f x).head

/-- Immediate-subtree family `pred x` for `x : IterSetType α t a f`. -/
@[expose] def iterSetPred (x : IterSetType α t a f)
    (y : SubUniEl α t a f (iterSetIdx α t a f x)) : IterSetType α t a f :=
  (iterSetEquiv α t a f).symm ((iterSetEquiv α t a f x).child y)

/-- Structural `η`-equality `x = sup(idx x, pred x)` on `IterSetType α t a f`. -/
theorem eta_iterSetType (x : IterSetType α t a f) :
    x = iterSetMk α t a f (iterSetIdx α t a f x) (iterSetPred α t a f x) := by
  dsimp only [iterSetMk, iterSetIdx, iterSetPred]
  have hchild : (fun y ↦ iterSetEquiv α t a f
      ((iterSetEquiv α t a f).symm ((iterSetEquiv α t a f x).child y))) =
      (iterSetEquiv α t a f x).child := by
    funext y; exact (iterSetEquiv α t a f).apply_symm_apply _
  rw [hchild, WType.mk_head_child, Equiv.symm_apply_apply]

/-- Recursive tree embedding `WType (SubUniEl α t a f) → IterativeSet M`. -/
@[expose] def iterSetEmbedW : WType (SubUniEl α t a f) → IterativeSet M
  | ⟨b, g⟩ => ⟨subUniDecodeCode α t a f b, fun x ↦ iterSetEmbedW (g x)⟩

@[simp] theorem iterSetEmbedW_mk (b : SubUni α t a f)
    (g : SubUniEl α t a f b → WType (SubUniEl α t a f)) :
    iterSetEmbedW α t a f (WType.mk b g) =
      WType.mk (subUniDecodeCode α t a f b) (fun x ↦ iterSetEmbedW α t a f (g x)) := by rfl

/-- Embedding `h^{\alpha, t}_{(a, f)} : IterSetType α t a f → IterativeSet M`. -/
@[expose] def iterSetEmbed : IterSetType α t a f → IterativeSet M :=
  fun x ↦ iterSetEmbedW α t a f (iterSetEquiv α t a f x)

/-- Computation equation `h(sup(b, g)) = sup(decode b, λ x. h(g x))`. -/
@[simp] theorem iterSetEmbed_mk (b : SubUni α t a f)
    (g : SubUniEl α t a f b → IterSetType α t a f) :
    iterSetEmbed α t a f (iterSetMk α t a f b g) =
      WType.mk (subUniDecodeCode α t a f b) (fun x ↦ iterSetEmbed α t a f (g x)) := by
  dsimp only [iterSetEmbed, iterSetMk]; rw [(iterSetEquiv α t a f).apply_symm_apply]; rfl

/-- The `α`-inaccessible set `V^{\alpha, t}_{(a, f)}`. -/
@[expose] def inaccSetV : IterativeSet M :=
  WType.mk (iterSetCode α t a f) (iterSetEmbed α t a f)

@[simp] theorem inaccSetV_head : (inaccSetV α t a f).head = iterSetCode α t a f := by rfl

@[simp] theorem inaccSetV_child (x : IterSetType α t a f) :
    (inaccSetV α t a f).child x = iterSetEmbed α t a f x := by rfl

/-! ### 4. Subuniverse Bisimulation, Membership, and Transitivity -/

/-- Constructive bisimulation `x ≐^{\alpha, t}_{(a, f)} y` on `IterSetType α t a f`. -/
@[expose] def SubBisimType (x y : IterSetType α t a f) : Type u :=
  BisimType (U := SubUni α t a f) (iterSetEquiv α t a f x) (iterSetEquiv α t a f y)

/-- Constructive membership `x ∈^{\alpha, t}_{(a, f)} y` on `IterSetType α t a f`. -/
@[expose] def SubMemType (x y : IterSetType α t a f) : Type u :=
  MemType (U := SubUni α t a f) (iterSetEquiv α t a f x) (iterSetEquiv α t a f y)

/-- Subuniverse bisimulation `x ≐^{\alpha, t}_{(a, f)} sup(idx x, pred x)` for every
`x : IterSetType α t a f`. -/
def subBisimType_eta (x : IterSetType α t a f) :
    SubBisimType α t a f x (iterSetMk α t a f (iterSetIdx α t a f x) (iterSetPred α t a f x)) :=
  bisimType_of_eq (U := SubUni α t a f)
    (congrArg (iterSetEquiv α t a f) (eta_iterSetType α t a f x))

private def memType_inaccSetV_of_childW :
    ∀ (w : WType (SubUniEl α t a f)) (z : El (iterSetEmbedW α t a f w).head),
      MemType ((iterSetEmbedW α t a f w).child z) (inaccSetV α t a f)
  | ⟨_, g⟩, z =>
    ⟨(iterSetEquiv α t a f).symm (g z), bisimType_of_eq
      (congrArg (iterSetEmbedW α t a f) ((iterSetEquiv α t a f).apply_symm_apply (g z))).symm⟩

/-- Every stage `inaccSetV α t a f` is a transitive iterative set (`IsTransitiveV`). -/
def isTransitiveV_inaccSetV : IsTransitiveV (inaccSetV α t a f) :=
  fun x z ↦ memType_inaccSetV_of_childW α t a f (iterSetEquiv α t a f x) z

private def bisimType_iff_bisimType_iterSetEmbedW :
    ∀ w₁ w₂ : IterativeSet (SubUni α t a f),
      TypeIff (BisimType (U := SubUni α t a f) w₁ w₂)
        (BisimType (iterSetEmbedW α t a f w₁) (iterSetEmbedW α t a f w₂))
  | ⟨_, g₁⟩, ⟨_, g₂⟩ =>
    ⟨fun ⟨h₁, h₂⟩ ↦
      ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i
        ⟨j, (bisimType_iff_bisimType_iterSetEmbedW (g₁ i) (g₂ j)).1 hij⟩,
       fun j ↦ let ⟨i, hij⟩ := h₂ j
        ⟨i, (bisimType_iff_bisimType_iterSetEmbedW (g₁ i) (g₂ j)).1 hij⟩⟩,
     fun ⟨k₁, k₂⟩ ↦
      ⟨fun i ↦ let ⟨j, kij⟩ := k₁ i
        ⟨j, (bisimType_iff_bisimType_iterSetEmbedW (g₁ i) (g₂ j)).2 kij⟩,
       fun j ↦ let ⟨i, kij⟩ := k₂ j
        ⟨i, (bisimType_iff_bisimType_iterSetEmbedW (g₁ i) (g₂ j)).2 kij⟩⟩⟩

/-- Subuniverse bisimulation `x ≐^{\alpha, t}_{(a, f)} y` holds if and only if
`iterSetEmbed α t a f x ≐ iterSetEmbed α t a f y` holds in `IterativeSet M`. -/
def subBisimType_iff_bisimType_iterSetEmbed (x y : IterSetType α t a f) :
    TypeIff (SubBisimType α t a f x y)
      (BisimType (iterSetEmbed α t a f x) (iterSetEmbed α t a f y)) :=
  bisimType_iff_bisimType_iterSetEmbedW α t a f (iterSetEquiv α t a f x) (iterSetEquiv α t a f y)

private def memType_iff_memType_iterSetEmbedW :
    ∀ w₁ w₂ : IterativeSet (SubUni α t a f),
      TypeIff (MemType (U := SubUni α t a f) w₁ w₂)
        (MemType (iterSetEmbedW α t a f w₁) (iterSetEmbedW α t a f w₂))
  | w₁, ⟨_, g₂⟩ =>
    ⟨fun ⟨j, hj⟩ ↦ ⟨j, (bisimType_iff_bisimType_iterSetEmbedW α t a f w₁ (g₂ j)).1 hj⟩,
     fun ⟨j, hj⟩ ↦ ⟨j, (bisimType_iff_bisimType_iterSetEmbedW α t a f w₁ (g₂ j)).2 hj⟩⟩

/-- Subuniverse membership `x ∈^{\alpha, t}_{(a, f)} y` holds if and only if
`iterSetEmbed α t a f x ∈ iterSetEmbed α t a f y` holds in `IterativeSet M`. -/
def subMemType_iff_memType_iterSetEmbed (x y : IterSetType α t a f) :
    TypeIff (SubMemType α t a f x y)
      (MemType (iterSetEmbed α t a f x) (iterSetEmbed α t a f y)) :=
  memType_iff_memType_iterSetEmbedW α t a f (iterSetEquiv α t a f x) (iterSetEquiv α t a f y)

end Stage

/-! ### 5. Set-Indexed Shorthands -/

section SetShorthands
variable (α : IterativeSet M) (t : TcAcc α) (β : IterativeSet M)

/-- Set-indexed subuniverse code with `(a, f) = (idx β, λ x. idx (pred β x))`. -/
@[expose] def subUniCodeOfSet : M := subUniCode α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed subuniverse carrier `U^{\alpha, t}_β`. -/
abbrev SubUniOfSet : Type u := SubUni α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed subuniverse decoding code map. -/
@[expose] def subUniDecodeCodeOfSet : SubUniOfSet α t β → M :=
  subUniDecodeCode α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed subuniverse element family `T^{\alpha, t}_β`. -/
abbrev SubUniElOfSet (x : SubUniOfSet α t β) : Type u :=
  SubUniEl α t β.head (fun x ↦ (β.child x).head) x
/-- Set-indexed iterative-set code. -/
@[expose] def iterSetCodeOfSet : M := iterSetCode α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed internal iterative-set type `V^{\alpha, t}_β`. -/
abbrev IterSetTypeOfSet : Type u := IterSetType α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed iterative-set embedding `h^{\alpha, t}_β`. -/
@[expose] def iterSetEmbedOfSet : IterSetTypeOfSet α t β → IterativeSet M :=
  iterSetEmbed α t β.head (fun x ↦ (β.child x).head)
/-- Set-indexed inaccessible iterative set `V^{\alpha, t}_β`. -/
@[expose] def inaccSetVOfSet : IterativeSet M := inaccSetV α t β.head (fun x ↦ (β.child x).head)
end SetShorthands

/-! ### 6. Subuniverse Code Reflection and Operator Reflection Helpers -/

/-- Base-code reflection: `SubUni α t a g` contains a code decoding to `a`. -/
def subUniBaseCode (α : IterativeSet M) (t : TcAcc α) (a : M) (g : El a → M) :
    { c : SubUni α t a g // subUniDecodeCode α t a g c = a } :=
  match t with
  | .prog f' =>
    let fStar := phiAuxOp α f' a g
    let d := emptySubFamily fStar
    let w : Fam M := ⟨decodeSub fStar d.1, fun z ↦ decodeSub fStar (d.2 z)⟩
    let idx := (fMahloDomEquiv (tcV α).head (fun y ↦ phiIter ((tcV α).child y) (f' y)) a w).symm
      (.inl (.inl (.inl 0)))
    ⟨(uEquiv fStar).symm (res1Of fStar d.1 d.2 idx), by
      exact (congrArg (decodeSub fStar) ((uEquiv fStar).apply_symm_apply _)).trans
        ((decodeSub_res1Of fStar d.1 d.2 idx).trans
          (fMahlo_snd_symm _ _ a g w (.inl (.inl (.inl 0)))))⟩

/-- Fiber-code reflection: for every `x : El a`, `SubUni α t a g` contains a code `c` satisfying
`subUniDecodeCode α t a g c = g x`. -/
def subUniFiberCode (α : IterativeSet M) (t : TcAcc α) (a : M) (g : El a → M) (x : El a) :
    { c : SubUni α t a g // subUniDecodeCode α t a g c = g x } :=
  match t with
  | .prog f' =>
    let fStar := phiAuxOp α f' a g
    let d := emptySubFamily fStar
    let w : Fam M := ⟨decodeSub fStar d.1, fun z ↦ decodeSub fStar (d.2 z)⟩
    let idx := (fMahloDomEquiv (tcV α).head (fun y ↦ phiIter ((tcV α).child y) (f' y)) a w).symm
      (.inl (.inl (.inr x)))
    ⟨(uEquiv fStar).symm (res1Of fStar d.1 d.2 idx), by
      exact (congrArg (decodeSub fStar) ((uEquiv fStar).apply_symm_apply _)).trans
        ((decodeSub_res1Of fStar d.1 d.2 idx).trans
          (fMahlo_snd_symm _ _ a g w (.inl (.inl (.inr x)))))⟩

/-- Specialization of `subUniFiberCode` to `SubUniOfSet α t β`. -/
def subUniFiberCodeOfSet (α : IterativeSet M) (t : TcAcc α) (β : IterativeSet M)
    (x : El β.head) :
    { c : SubUniOfSet α t β // subUniDecodeCodeOfSet α t β c = (β.child x).head } :=
  subUniFiberCode α t β.head (fun z ↦ (β.child z).head) x

section OpReflection
variable (α : IterativeSet M) (f' : ∀ x : El (tcV α).head, TcAcc ((tcV α).child x))
  (a : M) (f : El a → M) (b : SubUni α (.prog f') a f)
  (g : SubUniEl α (.prog f') a f b → SubUni α (.prog f') a f) (u : El (tcV α).head)

/-- Reflected subuniverse code `res¹_{f*}(b, g, ij u)` in `SubUni α (.prog f') a f`. -/
def subUniOpFstCode : SubUni α (.prog f') a f :=
  let fStar := phiAuxOp α f' a f
  let b' : SubU fStar := uEquiv fStar b
  let g' : SubEl fStar b' → SubU fStar := fun x ↦ uEquiv fStar (g x)
  let w : Fam M := ⟨decodeSub fStar b', fun x ↦ decodeSub fStar (g' x)⟩
  let idx := (fMahloDomEquiv (tcV α).head (fun y ↦ phiIter ((tcV α).child y) (f' y)) a w).symm
    (.inl (.inr u))
  (uEquiv fStar).symm (res1Of fStar b' g' idx)

/-- Computation equation for `subUniDecodeCode` on `subUniOpFstCode`. -/
theorem subUniDecodeCode_subUniOpFstCode :
    subUniDecodeCode α (.prog f') a f (subUniOpFstCode α f' a f b g u) =
      subUniCode ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) := by
  exact (congrArg (decodeSub (phiAuxOp α f' a f))
      ((uEquiv (phiAuxOp α f' a f)).apply_symm_apply _)).trans
    ((decodeSub_res1Of _ _ _ _).trans (fMahlo_snd_symm (tcV α).head
      (fun y ↦ phiIter ((tcV α).child y) (f' y)) a f _ (.inl (.inr u))))

/-- Canonical equivalence identifying `SubUniEl α (.prog f') a f (subUniOpFstCode ...)` with
`SubUni ((tcV α).child u) (f' u) b* g*`. -/
def subUniOpFstElEquiv :
    SubUniEl α (.prog f') a f (subUniOpFstCode α f' a f b g u) ≃
      SubUni ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) :=
  Equiv.cast (congrArg El (subUniDecodeCode_subUniOpFstCode α f' a f b g u))

/-- Reflected decoding family `res¹_{f*}(b, g, j(u, z))` in `SubUni α (.prog f') a f`. -/
def subUniOpSndCode (z : SubUni ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
    (fun x ↦ subUniDecodeCode α (.prog f') a f (g x))) : SubUni α (.prog f') a f :=
  let fStar := phiAuxOp α f' a f
  let b' : SubU fStar := uEquiv fStar b
  let g' : SubEl fStar b' → SubU fStar := fun x ↦ uEquiv fStar (g x)
  let w : Fam M := ⟨decodeSub fStar b', fun x ↦ decodeSub fStar (g' x)⟩
  let idx := (fMahloDomEquiv (tcV α).head (fun y ↦ phiIter ((tcV α).child y) (f' y)) a w).symm
    (.inr ⟨u, z⟩)
  (uEquiv fStar).symm (res1Of fStar b' g' idx)

/-- Computation equation for `subUniDecodeCode` on `subUniOpSndCode`. -/
theorem subUniDecodeCode_subUniOpSndCode
    (z : SubUni ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
      (fun x ↦ subUniDecodeCode α (.prog f') a f (g x))) :
    subUniDecodeCode α (.prog f') a f (subUniOpSndCode α f' a f b g u z) =
      subUniDecodeCode ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) z := by
  exact (congrArg (decodeSub (phiAuxOp α f' a f))
      ((uEquiv (phiAuxOp α f' a f)).apply_symm_apply _)).trans
    ((decodeSub_res1Of _ _ _ _).trans (fMahlo_snd_symm (tcV α).head
      (fun y ↦ phiIter ((tcV α).child y) (f' y)) a f
      ⟨subUniDecodeCode α (.prog f') a f b, fun x ↦ subUniDecodeCode α (.prog f') a f (g x)⟩
      (.inr ⟨u, z⟩)))

/-- Reflected `W`-type code inside `SubUni α (.prog f') a f`. -/
def subUniWCode : SubUni α (.prog f') a f :=
  TarskiUniverse.wCode (U := SubUni α (.prog f') a f) (subUniOpFstCode α f' a f b g u)
    (fun x ↦ subUniOpSndCode α f' a f b g u (subUniOpFstElEquiv α f' a f b g u x))

/-- Decoding equation for `subUniWCode` into `wCode` on `(subUniOpFstCode, subUniOpSndCode)`. -/
theorem subUniDecodeCode_subUniWCode :
    subUniDecodeCode α (.prog f') a f (subUniWCode α f' a f b g u) =
      wCode (subUniDecodeCode α (.prog f') a f (subUniOpFstCode α f' a f b g u))
        (fun x ↦ subUniDecodeCode α (.prog f') a f
          (subUniOpSndCode α f' a f b g u (subUniOpFstElEquiv α f' a f b g u x))) := by
  exact subUniDecodeCode_wCode α (.prog f') a f _ _

private lemma wCode_eq_of_eq {a₁ a₂ : M} (p : a₁ = a₂) (k : El a₂ → M) :
    wCode a₁ (fun x ↦ k (Equiv.cast (congrArg El p) x)) = wCode a₂ k := by cases p; rfl

/-- Exact equality identifying `subUniDecodeCode ... (subUniWCode ...)` with `iterSetCode` at
stage `((tcV α).child u, f' u, b*, g*)`. -/
theorem subUniDecodeCode_subUniWCode_eq_iterSetCode :
    subUniDecodeCode α (.prog f') a f (subUniWCode α f' a f b g u) =
      iterSetCode ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) := by
  rw [subUniDecodeCode_subUniWCode]
  have hfun : (fun x ↦ subUniDecodeCode α (.prog f') a f
        (subUniOpSndCode α f' a f b g u (subUniOpFstElEquiv α f' a f b g u x))) =
      (fun x ↦ subUniDecodeCode ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun y ↦ subUniDecodeCode α (.prog f') a f (g y))
        (Equiv.cast (congrArg El (subUniDecodeCode_subUniOpFstCode α f' a f b g u)) x)) := by
    funext x; exact subUniDecodeCode_subUniOpSndCode α f' a f b g u _
  rw [hfun]; exact wCode_eq_of_eq (subUniDecodeCode_subUniOpFstCode α f' a f b g u) _

private def liftChildTree :
    WType (SubUniEl ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
      (fun x ↦ subUniDecodeCode α (.prog f') a f (g x))) → IterSetType α (.prog f') a f
  | ⟨d, q⟩ => iterSetMk α (.prog f') a f (subUniOpSndCode α f' a f b g u d) fun y ↦
      liftChildTree (q (transportEl (subUniDecodeCode_subUniOpSndCode α f' a f b g u d) y))

private def bisimType_iterSetEmbed_liftChildTree :
    ∀ v : WType (SubUniEl ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
        (fun x ↦ subUniDecodeCode α (.prog f') a f (g x))),
      BisimType (iterSetEmbed α (.prog f') a f (liftChildTree α f' a f b g u v))
        (iterSetEmbedW ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
          (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) v)
  | ⟨d, q⟩ =>
    let hd := subUniDecodeCode_subUniOpSndCode α f' a f b g u d
    have heq : iterSetEmbed α (.prog f') a f (liftChildTree α f' a f b g u ⟨d, q⟩) =
        WType.mk (subUniDecodeCode ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
          (fun x ↦ subUniDecodeCode α (.prog f') a f (g x)) d)
          (fun z ↦ iterSetEmbed α (.prog f') a f (liftChildTree α f' a f b g u (q z))) := by
      change iterSetEmbed α (.prog f') a f (iterSetMk α (.prog f') a f _ _) = _
      rw [iterSetEmbed_mk]
      exact mk_transportEl_eq hd
        (fun z ↦ iterSetEmbed α (.prog f') a f (liftChildTree α f' a f b g u (q z)))
    (bisimType_of_eq heq).trans <| bisimType_mk_of_pointwise _ _ _
      (fun z ↦ bisimType_iterSetEmbed_liftChildTree (q z))

/-- Operator-closure membership step: for any reflected family `(b, g)` in
`SubUni α (.prog f') a f` and any `u : El (tcV α).head`, the child-stage set
`inaccSetV ((tcV α).child u) (f' u) b* g*` belongs to `inaccSetV α (.prog f') a f`. -/
def memType_inaccSetV_subUniOp :
    MemType (inaccSetV ((tcV α).child u) (f' u) (subUniDecodeCode α (.prog f') a f b)
      (fun x ↦ subUniDecodeCode α (.prog f') a f (g x))) (inaccSetV α (.prog f') a f) :=
  let bStar := subUniDecodeCode α (.prog f') a f b
  let gStar := fun x ↦ subUniDecodeCode α (.prog f') a f (g x)
  let hw := subUniDecodeCode_subUniWCode_eq_iterSetCode α f' a f b g u
  let vPrime : IterSetType α (.prog f') a f := iterSetMk α (.prog f') a f
    (subUniWCode α f' a f b g u)
    (fun y ↦ liftChildTree α f' a f b g u
      (iterSetEquiv ((tcV α).child u) (f' u) bStar gStar (transportEl hw y)))
  have heq : iterSetEmbed α (.prog f') a f vPrime =
      WType.mk (iterSetCode ((tcV α).child u) (f' u) bStar gStar)
        (fun x ↦ iterSetEmbed α (.prog f') a f (liftChildTree α f' a f b g u
          (iterSetEquiv ((tcV α).child u) (f' u) bStar gStar x))) := by
    dsimp only [vPrime]; rw [iterSetEmbed_mk]
    exact mk_transportEl_eq hw (fun x ↦ iterSetEmbed α (.prog f') a f
      (liftChildTree α f' a f b g u (iterSetEquiv ((tcV α).child u) (f' u) bStar gStar x)))
  ⟨vPrime, ((bisimType_of_eq heq).trans <| bisimType_mk_of_pointwise _ _ _
    (fun x ↦ bisimType_iterSetEmbed_liftChildTree α f' a f b g u
      (iterSetEquiv ((tcV α).child u) (f' u) bStar gStar x))).symm⟩

end OpReflection
end TransfiniteHierarchy
end
end Papers.arxiv_2402_15074
