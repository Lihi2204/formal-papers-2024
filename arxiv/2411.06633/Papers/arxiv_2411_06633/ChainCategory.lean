module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06633.ProjectionAlgebra

/-!
# Chain Category of a Projection Algebra

Formalization of the path category `PathCat P` (`defn:PP`) of a projection algebra `P`, its
left and right restrictions (`\eqref{eq:q|p}`, `\eqref{eq:p|r}`, `lem:leql1`–`lem:leql4` and their
duals), its `BiorderedCat` structure, the minimal biordered congruence `ChainRel`, the chain
category `ChainCat P` (`defn:CP`) with its universal property and functoriality in `P`,
opposite duality `PathCat.dualEquiv`, and a nontrivial witness on `drcProjAlg RectBandTwo`.

## Main declarations

- **Path category**: `PathCat`, `PathCat.toList`,
  `PathCat.singleton`, `PathCat.pair`, `PathCat.instSmallAlgCat`,
  `pathObjEquiv`, `PathCat.objPartialOrder`, `PathCat.rev`.
- **Restrictions and biordered structure**: `leftRestrictTail`,
  `isProjChain_leftRestrictTail`, `chainLast_leftRestrictTail`,
  `paLE_chainLast_leftRestrictTail`, `leftRestrictTail_id`,
  `leftRestrictTail_leftRestrictTail`, `leftRestrictTail_append`,
  `leftRestrictPath`, `toList_leftRestrictPath_getElem`,
  `rightRestrictPair`, `isProjChain_rightRestrictPair`,
  `rightRestrictPair_id`, `rightRestrictPair_rightRestrictPair`,
  `rightRestrictPair_append`, `rightRestrictPath`,
  `toList_rightRestrictPath_getElem`, `PathCat.instBiorderedCat`,
  `pathCat_obj_le_iff`, `pathCat_leql_iff`, `pathCat_leqr_iff`,
  `pathCat_leftRestrict`, `pathCat_rightRestrict`,
  `PathCat.dualEquiv`.
- **Chain congruence and chain category**: `ChainRel`, `ChainRel.head_eq`,
  `ChainRel.last_eq`, `ChainRel.congr_of_isVCongruence`,
  `instIsBiorderedCongruenceChainRel`, `ChainCat`, `chainMk`,
  `chainOf`, `chainPair`, `chainPair_self`,
  `chainOf_injective`, `chainObjEquiv`, `chainObj_le_iff`,
  `chainOf_le_iff`, `chainCat_dom_chainMk`, `chainCat_ran_chainMk`,
  `chainCat_dom_chainPair`, `chainCat_ran_chainPair`,
  `chainCat_comp_chainMk`, `chainCat_leftRestrict_chainPair`,
  `chainCat_rightRestrict_chainPair`, `chainCat_leftRestrict_chainMk`,
  `chainCat_rightRestrict_chainMk`, `ChainCat.liftFunctor`,
  `ChainCat.liftBiorderedHom`, `ChainCat.liftBiorderedHom_chainMk`.
- **Functoriality and witness**: `pathCatMap`, `chainCatMap`,
  `pathCatFunctor`, `chainCatFunctor`,
  `RectBandTwo.exists_nontrivial_chain_rectBandTwo`.

## Source correspondence

- `DRC.tex`, Section 4.3 (`\label{subsect:CP}`, lines 1324–1450):
  `\label{defn:PP}`, `\eqref{eq:q|p}`, `\eqref{eq:p|r}`, `\label{lem:leql1}`–`\label{lem:leql4}`,
  and `\label{defn:CP}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open ProjectionAlgebra (th de)

universe u v w

/-! ### 1. Path category `PathCat P` (`defn:PP`) -/

/-- A $P$-path in a projection algebra `P` (`defn:PP`): a nonempty $\mathcal{F}$-chain
`p₁ 𝔽 p₂ 𝔽 ⋯ 𝔽 pₖ` given by `head = p₁`, `tail = [p₂, …, pₖ]`, and `chain`. -/
@[ext] structure PathCat (P : Type u) [ProjectionAlgebra P] : Type u where
  /-- Initial projection $p_1$ of the path. -/ head : P
  /-- Remaining projections $[p_2, \ldots, p_k]$ of the path. -/ tail : List P
  /-- Proof that `head :: tail` is an $\mathcal{F}$-chain. -/ chain : IsProjChain head tail

namespace PathCat
section Basic
variable {P : Type u} [ProjectionAlgebra P]

/-- Underlying nonempty list `a.head :: a.tail` of a path `a`. -/
def toList (a : PathCat P) : List P := a.head :: a.tail
lemma toList_def (a : PathCat P) : a.toList = a.head :: a.tail := rfl
lemma toList_injective : Function.Injective (@toList P _) := fun _ _ h ↦
  PathCat.ext (List.head_eq_of_cons_eq h) (List.tail_eq_of_cons_eq h)

/-- Singleton path `(p)` associated to a projection `p : P`. -/
def singleton (p : P) : PathCat P := ⟨p, [], isProjChain_nil p⟩
lemma singleton_def (p : P) : singleton p = ⟨p, [], isProjChain_nil p⟩ := rfl
@[simp, grind =] lemma head_singleton (p : P) : (singleton p).head = p := rfl
@[simp, grind =] lemma tail_singleton (p : P) : (singleton p).tail = [] := rfl
@[simp, grind =] lemma toList_singleton (p : P) : (singleton p).toList = [p] := rfl

/-- Injectivity of `PathCat.singleton`. -/
lemma singleton_injective : Function.Injective (@singleton P _) := fun _ _ h ↦ congrArg head h
@[simp] lemma singleton_inj {p q : P} : singleton p = singleton q ↔ p = q :=
  singleton_injective.eq_iff

/-- Two-element path `(p, q)` associated to a related pair `h : projF p q`. -/
def pair {p q : P} (h : projF p q) : PathCat P := ⟨p, [q], ⟨h, isProjChain_nil q⟩⟩
lemma pair_def {p q : P} (h : projF p q) : pair h = ⟨p, [q], ⟨h, isProjChain_nil q⟩⟩ := rfl
@[simp, grind =] lemma head_pair {p q : P} (h : projF p q) : (pair h).head = p := rfl
@[simp, grind =] lemma tail_pair {p q : P} (h : projF p q) : (pair h).tail = [q] := rfl
@[simp, grind =] lemma toList_pair {p q : P} (h : projF p q) : (pair h).toList = [p, q] := rfl

/-- Single-sorted small category structure on `PathCat P` (`defn:PP`). -/
instance instSmallAlgCat : SmallAlgCat (PathCat P) where
  dom a := singleton a.head
  ran a := singleton (chainLast a.head a.tail)
  comp a b h := ⟨a.head, a.tail ++ b.tail, a.chain.append b.chain (congrArg head h)⟩
  dom_comp _ := rfl
  ran_comp {a b} h := congrArg singleton (chainLast_append a.tail b.tail (congrArg head h))
  dom_dom _ := rfl; ran_dom _ := rfl; dom_ran _ := rfl; ran_ran _ := rfl
  dom_comp_self _ := PathCat.ext rfl rfl
  comp_ran_self a := PathCat.ext rfl (List.append_nil a.tail)
  comp_assoc _ _ := PathCat.ext rfl (List.append_assoc _ _ _)
end Basic
end PathCat

section PathCatSmallAlgAPI
variable {P : Type u} [ProjectionAlgebra P]
@[simp, grind =] lemma pathCat_dom (a : PathCat P) :
    SmallAlgCat.dom a = PathCat.singleton a.head := rfl
@[simp, grind =] lemma pathCat_ran (a : PathCat P) :
    SmallAlgCat.ran a = PathCat.singleton (chainLast a.head a.tail) := rfl
@[simp, grind =] lemma pathCat_comp (a b : PathCat P) (h : SmallAlgCat.ran a = SmallAlgCat.dom b) :
    SmallAlgCat.comp a b h =
      ⟨a.head, a.tail ++ b.tail, a.chain.append b.chain (congrArg PathCat.head h)⟩ := rfl

/-- Objects of `PathCat P` are singleton paths: `x.1 = PathCat.singleton x.1.head`. -/
lemma pathObj_eq_singleton (x : SmallAlgCat.Obj (PathCat P)) :
    x.1 = PathCat.singleton x.1.head := x.2.symm.trans (pathCat_dom x.1)
end PathCatSmallAlgAPI

/-- Canonical equivalence `SmallAlgCat.Obj (PathCat P) ≃ P` (`defn:PP`). -/
def pathObjEquiv (P : Type u) [ProjectionAlgebra P] : SmallAlgCat.Obj (PathCat P) ≃ P where
  toFun x := x.1.head; invFun p := ⟨PathCat.singleton p, rfl⟩
  left_inv x := SmallAlgCat.Obj.ext (pathObj_eq_singleton x).symm; right_inv _ := rfl

section PathObjEquivAPI
variable {P : Type u} [ProjectionAlgebra P]
@[simp, grind =] lemma pathObjEquiv_apply (x : SmallAlgCat.Obj (PathCat P)) :
    pathObjEquiv P x = x.1.head := rfl
@[simp, grind =] lemma pathObjEquiv_symm_val (p : P) :
    ((pathObjEquiv P).symm p).1 = PathCat.singleton p := rfl
end PathObjEquivAPI

/-- Partial order on `SmallAlgCat.Obj (PathCat P)` induced from `paLE` (`@[instance_reducible]`
to avoid typeclass diamonds with `instPartialOrderObj`). -/
@[instance_reducible]
def PathCat.objPartialOrder (P : Type u) [ProjectionAlgebra P] :
    PartialOrder (SmallAlgCat.Obj (PathCat P)) where
  le p q := paLE p.1.head q.1.head
  le_refl p := paLE_refl p.1.head
  le_trans _ _ _ := paLE_trans
  le_antisymm p q hpq hqp := SmallAlgCat.Obj.ext (by
    rw [pathObj_eq_singleton p, pathObj_eq_singleton q, paLE_antisymm hpq hqp])

/-! ### 2. Left and right restrictions (`\eqref{eq:q|p}`, `\eqref{eq:p|r}`, `lem:leql1`–`4`) -/

section Restrictions
variable {P : Type u} [ProjectionAlgebra P]

/-- Tail of the left restriction of a path with tail `ps` to `q` (`\eqref{eq:q|p}`):
sends `[p₂, …, pₖ]` to `[th p₂ q, th p₃ (th p₂ q), …]`. -/
def leftRestrictTail (q : P) : List P → List P
  | [] => []
  | p :: ps => th p q :: leftRestrictTail (th p q) ps

@[simp, grind =] lemma leftRestrictTail_nil (q : P) : leftRestrictTail q [] = [] := rfl
@[simp, grind =] lemma leftRestrictTail_cons (q p : P) (ps : List P) :
    leftRestrictTail q (p :: ps) = th p q :: leftRestrictTail (th p q) ps := rfl

@[simp, grind =] lemma leftRestrictTail_length (q : P) (ps : List P) :
    (leftRestrictTail q ps).length = ps.length := by
  induction ps generalizing q with | nil => rfl | cons p ps ih => simp [ih]

lemma leftRestrictTail_getElem (q : P) (ps : List P) (i : Nat)
    (hi : i < (leftRestrictTail q ps).length) :
    (leftRestrictTail q ps)[i] = thChain (ps.take (i + 1)) q := by
  induction ps generalizing q i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [leftRestrictTail_cons, List.getElem_cons_succ, List.take_succ_cons, thChain_cons]
      exact ih (th p q) i (by simpa using hi)

/-- Left restriction preserves the $\mathcal{F}$-chain property (`lem:leql1`). -/
theorem isProjChain_leftRestrictTail {q p : P} {ps : List P}
    (hp : IsProjChain p ps) (hq : paLE q p) : IsProjChain q (leftRestrictTail q ps) := by
  induction ps generalizing q p with
  | nil => exact isProjChain_nil q
  | cons p₂ ps ih =>
    rw [isProjChain_cons] at hp
    exact ⟨projF_th_of_projF_paLE hp.1 hq, ih hp.2 (th_paLE p₂ q)⟩

/-- Range formula for `leftRestrictTail` in terms of `thChain`. -/
theorem chainLast_leftRestrictTail (q : P) (ps : List P) :
    chainLast q (leftRestrictTail q ps) = thChain ps q := by
  induction ps generalizing q with
  | nil => rfl | cons p ps ih => rw [leftRestrictTail_cons, chainLast_cons, thChain_cons, ih]

/-- Range order bound for `leftRestrictTail` (`lem:leql1`). -/
theorem paLE_chainLast_leftRestrictTail {q p : P} (hq : paLE q p) (ps : List P) :
    paLE (chainLast q (leftRestrictTail q ps)) (chainLast p ps) := by
  induction ps generalizing q p with
  | nil => exact hq
  | cons p₂ ps ih =>
    rw [leftRestrictTail_cons, chainLast_cons, chainLast_cons]; exact ih (th_paLE p₂ q)

/-- Left restriction at the domain of a path is the identity (`lem:leql2`). -/
theorem leftRestrictTail_id {p : P} {ps : List P} (hp : IsProjChain p ps) :
    leftRestrictTail p ps = ps := by
  induction ps generalizing p with
  | nil => rfl
  | cons p₂ ps ih => rw [isProjChain_cons] at hp; rw [leftRestrictTail_cons, hp.1.2.symm, ih hp.2]

private lemma th_th_paLE {r q : P} (p : P) (hrq : paLE r q) : th (th p q) r = th p r := by
  calc th (th p q) r = th (th p q) (th q r) := by rw [← paLE_eq_th hrq]
    _ = th p (th q r) := ProjectionAlgebra.th_th_th p q r
    _ = th p r := by rw [← paLE_eq_th hrq]

/-- Iterated left restriction law (`lem:leql3`). -/
theorem leftRestrictTail_leftRestrictTail {r q : P} (hrq : paLE r q) (ps : List P) :
    leftRestrictTail r (leftRestrictTail q ps) = leftRestrictTail r ps := by
  induction ps generalizing r q with
  | nil => rfl
  | cons p ps ih =>
    have hstep := th_th_paLE p hrq
    have hrq' : paLE (th p r) (th p q) := by rw [paLE_iff, ← hstep, th_th]
    rw [leftRestrictTail_cons, leftRestrictTail_cons, leftRestrictTail_cons, hstep, ih hrq']

/-- Left restriction distributes over path concatenation (`lem:leql4`). -/
theorem leftRestrictTail_append (q : P) (ps qs : List P) :
    leftRestrictTail q (ps ++ qs) =
      leftRestrictTail q ps ++ leftRestrictTail (chainLast q (leftRestrictTail q ps)) qs := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append, leftRestrictTail_cons, leftRestrictTail_cons, chainLast_cons,
      List.cons_append, ih (th p q)]

/-- Left restriction of a path `a` to `q ≤ a.head` (`\eqref{eq:q|p}`). -/
def leftRestrictPath {q : P} (a : PathCat P) (hq : paLE q a.head) : PathCat P :=
  ⟨q, leftRestrictTail q a.tail, isProjChain_leftRestrictTail a.chain hq⟩

@[simp, grind =] lemma leftRestrictPath_head {q : P} (a : PathCat P) (hq : paLE q a.head) :
    (leftRestrictPath a hq).head = q := rfl
@[simp, grind =] lemma leftRestrictPath_tail {q : P} (a : PathCat P) (hq : paLE q a.head) :
    (leftRestrictPath a hq).tail = leftRestrictTail q a.tail := rfl
@[simp, grind =] lemma leftRestrictPath_toList {q : P} (a : PathCat P) (hq : paLE q a.head) :
    (leftRestrictPath a hq).toList = q :: leftRestrictTail q a.tail := rfl

/-- Elementwise formula `\eqref{eq:q|p}` for `(leftRestrictPath a hq).toList`. -/
theorem toList_leftRestrictPath_getElem {q : P} (a : PathCat P) (hq : paLE q a.head)
    (i : Nat) (hi : i < (leftRestrictPath a hq).toList.length) :
    (leftRestrictPath a hq).toList[i] = thChain (a.toList.take (i + 1)) q ∧
      (leftRestrictPath a hq).toList[i] = thChain (a.tail.take i) q := by
  cases i with
  | zero =>
    change q = thChain (a.toList.take 1) q ∧ q = thChain (a.tail.take 0) q
    rw [PathCat.toList_def, List.take_succ_cons, List.take_zero, thChain_cons, thChain_nil]
    exact ⟨paLE_eq_th hq, rfl⟩
  | succ i =>
    have hi' : i < (leftRestrictTail q a.tail).length := by
      simpa [leftRestrictPath_toList] using hi
    have heq := leftRestrictTail_getElem q a.tail i hi'
    change (leftRestrictTail q a.tail)[i] = thChain (a.toList.take (i + 2)) q ∧
      (leftRestrictTail q a.tail)[i] = thChain (a.tail.take (i + 1)) q
    rw [PathCat.toList_def, List.take_succ_cons, thChain_cons, ← paLE_eq_th hq]
    exact ⟨heq, heq⟩

/-- Right restriction pair `(head, tail)` of a path `(p₁ :: ps)` to `r` (`\eqref{eq:p|r}`). -/
def rightRestrictPair (r : P) : P → List P → P × List P
  | _, [] => (r, [])
  | p₁, p₂ :: ps => let res := rightRestrictPair r p₂ ps; (de p₁ res.1, res.1 :: res.2)

@[simp, grind =] lemma rightRestrictPair_nil (r p₁ : P) :
    rightRestrictPair r p₁ [] = (r, []) := rfl
@[simp, grind =] lemma rightRestrictPair_cons (r p₁ p₂ : P) (ps : List P) :
    rightRestrictPair r p₁ (p₂ :: ps) =
      let res := rightRestrictPair r p₂ ps; (de p₁ res.1, res.1 :: res.2) := rfl

@[simp, grind =] lemma rightRestrictPair_length (r p₁ : P) (ps : List P) :
    (rightRestrictPair r p₁ ps).2.length = ps.length := by
  induction ps generalizing p₁ with | nil => rfl | cons p₂ ps ih => simp [ih]

/-- Range formula for `rightRestrictPair`. -/
theorem chainLast_rightRestrictPair (r p₁ : P) (ps : List P) :
    chainLast (rightRestrictPair r p₁ ps).1 (rightRestrictPair r p₁ ps).2 = r := by
  induction ps generalizing p₁ with
  | nil => rfl | cons p₂ ps ih => rw [rightRestrictPair_cons, chainLast_cons]; exact ih p₂

/-- Domain order bound for `rightRestrictPair` (dual to `lem:leql1`). -/
theorem paLE_fst_rightRestrictPair {r p₁ : P} {ps : List P} (hr : paLE r (chainLast p₁ ps)) :
    paLE (rightRestrictPair r p₁ ps).1 p₁ := by
  cases ps with | nil => exact hr | cons _ _ => exact de_paLE p₁ _

/-- Right restriction preserves the $\mathcal{F}$-chain property (dual to `lem:leql1`). -/
theorem isProjChain_rightRestrictPair {r p₁ : P} {ps : List P}
    (hp : IsProjChain p₁ ps) (hr : paLE r (chainLast p₁ ps)) :
    IsProjChain (rightRestrictPair r p₁ ps).1 (rightRestrictPair r p₁ ps).2 := by
  induction ps generalizing p₁ with
  | nil => exact isProjChain_nil r
  | cons p₂ ps ih =>
    rw [isProjChain_cons] at hp; rw [chainLast_cons] at hr
    exact ⟨projF_de_of_projF_paLE hp.1 (paLE_fst_rightRestrictPair hr), ih hp.2 hr⟩

/-- Right restriction at the range of a path is the identity (dual to `lem:leql2`). -/
theorem rightRestrictPair_id {p₁ : P} {ps : List P} (hp : IsProjChain p₁ ps) :
    rightRestrictPair (chainLast p₁ ps) p₁ ps = (p₁, ps) := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih =>
    rw [isProjChain_cons] at hp; rw [chainLast_cons, rightRestrictPair_cons, ih hp.2]
    exact Prod.ext hp.1.1.symm rfl

private lemma de_de_paLE {r s : P} (p : P) (hrs : paLE r s) : de (de p s) r = de p r := by
  have hs := paLE_eq_de hrs
  calc de (de p s) r = de (de p s) (de s r) := by rw [← hs]
    _ = de p (de s r) := ProjectionAlgebra.de_de_de p s r
    _ = de p r := by rw [← hs]

private lemma paLE_rightRestrictPair_fst {r s : P} (hrs : paLE r s) (p₁ : P) (ps : List P) :
    paLE (rightRestrictPair r p₁ ps).1 (rightRestrictPair s p₁ ps).1 := by
  induction ps generalizing p₁ with
  | nil => exact hrs
  | cons p₂ ps ih =>
    have hs := de_de_paLE p₁ (ih p₂)
    exact paLE_iff_eq_de.mpr (by simp only [rightRestrictPair_cons]; rw [de_de_apply_right, hs])

/-- Iterated right restriction law (dual to `lem:leql3`). -/
theorem rightRestrictPair_rightRestrictPair {r s : P} (hrs : paLE r s) (p₁ : P) (ps : List P) :
    let res := rightRestrictPair s p₁ ps
    rightRestrictPair r res.1 res.2 = rightRestrictPair r p₁ ps := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih =>
    dsimp only; rw [rightRestrictPair_cons, rightRestrictPair_cons, rightRestrictPair_cons]
    have hih := ih p₂; dsimp only at hih; rw [hih]
    exact Prod.ext (de_de_paLE p₁ (paLE_rightRestrictPair_fst hrs p₂ ps)) rfl

/-- Right restriction distributes over path concatenation (dual to `lem:leql4`). -/
theorem rightRestrictPair_append (r p₁ : P) (ps qs : List P) :
    rightRestrictPair r p₁ (ps ++ qs) =
      let resQ := rightRestrictPair r (chainLast p₁ ps) qs
      let resP := rightRestrictPair resQ.1 p₁ ps
      (resP.1, resP.2 ++ resQ.2) := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih =>
    dsimp only
    rw [List.cons_append, rightRestrictPair_cons, chainLast_cons, rightRestrictPair_cons, ih p₂]
    rfl

/-- Right restriction of a path `a` to `r ≤ chainLast a.head a.tail` (`\eqref{eq:p|r}`). -/
def rightRestrictPath (a : PathCat P) {r : P} (hr : paLE r (chainLast a.head a.tail)) :
    PathCat P :=
  let res := rightRestrictPair r a.head a.tail
  ⟨res.1, res.2, isProjChain_rightRestrictPair a.chain hr⟩

@[simp, grind =] lemma rightRestrictPath_head (a : PathCat P) {r : P}
    (hr : paLE r (chainLast a.head a.tail)) :
    (rightRestrictPath a hr).head = (rightRestrictPair r a.head a.tail).1 := rfl
@[simp, grind =] lemma rightRestrictPath_tail (a : PathCat P) {r : P}
    (hr : paLE r (chainLast a.head a.tail)) :
    (rightRestrictPath a hr).tail = (rightRestrictPair r a.head a.tail).2 := rfl
@[simp, grind =] lemma rightRestrictPath_toList (a : PathCat P) {r : P}
    (hr : paLE r (chainLast a.head a.tail)) :
    (rightRestrictPath a hr).toList =
      (rightRestrictPair r a.head a.tail).1 :: (rightRestrictPair r a.head a.tail).2 := rfl

private lemma rightRestrictPair_list_getElem (r p₁ : P) (ps : List P)
    (hr : paLE r (chainLast p₁ ps)) (i : Nat)
    (hi : i < ((rightRestrictPair r p₁ ps).1 :: (rightRestrictPair r p₁ ps).2).length) :
    ((rightRestrictPair r p₁ ps).1 :: (rightRestrictPair r p₁ ps).2)[i] =
      deChain ((p₁ :: ps).drop i) r := by
  induction ps generalizing p₁ i with
  | nil => cases i with | zero => exact paLE_eq_de hr | succ _ => simp at hi
  | cons p₂ ps ih =>
    rw [chainLast_cons] at hr
    cases i with
    | zero =>
      simp only [rightRestrictPair_cons, List.getElem_cons_zero, List.drop_zero, deChain_cons]
      exact congrArg (de p₁) (ih p₂ hr 0 (by simp))
    | succ i =>
      simp only [rightRestrictPair_cons, List.getElem_cons_succ, List.drop_succ_cons]
      exact ih p₂ hr i (by simpa using hi)

/-- Elementwise formula `\eqref{eq:p|r}` for `(rightRestrictPath a hr).toList`. -/
theorem toList_rightRestrictPath_getElem (a : PathCat P) {r : P}
    (hr : paLE r (chainLast a.head a.tail)) (i : Nat)
    (hi : i < (rightRestrictPath a hr).toList.length) :
    (rightRestrictPath a hr).toList[i] = deChain (a.toList.drop i) r :=
  rightRestrictPair_list_getElem r a.head a.tail hr i hi
end Restrictions

/-! ### 3. Biordered category structure on `PathCat P` -/

/-- Biordered category structure on the path category `PathCat P` (`defn:PP`, `lem:leql1`–
`lem:leql4` and duals). Marked `@[instance_reducible]` so `toSmallAlgCat` stays definitionally
equal to `PathCat.instSmallAlgCat` at reducible transparency. -/
@[instance_reducible]
instance PathCat.instBiorderedCat {P : Type u} [ProjectionAlgebra P] :
    BiorderedCat (PathCat P) :=
  @BiorderedCat.ofRestrictions (PathCat P) PathCat.instSmallAlgCat (PathCat.objPartialOrder P)
    (fun _ a h ↦ leftRestrictPath a h)
    (fun a _ h ↦ rightRestrictPath a h)
    (fun {p a} h ↦ ⟨(pathObj_eq_singleton p).symm, paLE_chainLast_leftRestrictTail h a.tail⟩)
    (fun {a q} h ↦ by
      refine ⟨?_, paLE_fst_rightRestrictPair h⟩
      change PathCat.singleton (chainLast (rightRestrictPair q.1.head a.head a.tail).1
        (rightRestrictPair q.1.head a.head a.tail).2) = q.1
      rw [chainLast_rightRestrictPair, ← pathObj_eq_singleton q])
    (fun a ↦ PathCat.ext rfl (leftRestrictTail_id a.chain))
    (fun a ↦ let hid := rightRestrictPair_id a.chain
      PathCat.ext (congrArg Prod.fst hid) (congrArg Prod.snd hid))
    (fun {p _ a} hpq _ ↦ PathCat.ext rfl (leftRestrictTail_leftRestrictTail hpq a.tail))
    (fun {a _ _} hrs _ ↦ let hid := rightRestrictPair_rightRestrictPair hrs a.head a.tail
      PathCat.ext (congrArg Prod.fst hid) (congrArg Prod.snd hid))
    (fun {p a b} _ _ ↦ PathCat.ext rfl (leftRestrictTail_append p.1.head a.tail b.tail))
    (fun {a b r} hrb hab ↦ by
      have hhead : chainLast a.head a.tail = b.head := congrArg PathCat.head hab
      have happ := rightRestrictPair_append r.1.head a.head a.tail b.tail
      dsimp only at happ; rw [hhead] at happ
      apply PathCat.ext
      · change (rightRestrictPair r.1.head a.head (a.tail ++ b.tail)).1 =
          (rightRestrictPair (rightRestrictPair r.1.head b.head b.tail).1 a.head a.tail).1
        rw [happ]
      · change (rightRestrictPair r.1.head a.head (a.tail ++ b.tail)).2 =
          (rightRestrictPair (rightRestrictPair r.1.head b.head b.tail).1 a.head a.tail).2 ++
            (rightRestrictPair r.1.head b.head b.tail).2
        rw [happ])
    (fun {p q} _ ↦ PathCat.ext rfl (by
      change leftRestrictTail p.1.head q.1.tail = p.1.tail
      rw [pathObj_eq_singleton q, pathObj_eq_singleton p]; rfl))
    (fun {p q} _ ↦ PathCat.ext
      (by
        change (rightRestrictPair p.1.head q.1.head q.1.tail).1 = p.1.head
        rw [pathObj_eq_singleton q]; rfl)
      (by
        change (rightRestrictPair p.1.head q.1.head q.1.tail).2 = p.1.tail
        rw [pathObj_eq_singleton q, pathObj_eq_singleton p]; rfl))

section PathCatBiorderedAPI
variable {P : Type u} [ProjectionAlgebra P]

/-- Left order `leql` on `PathCat P` in terms of `paLE` and `leftRestrictTail`. -/
theorem pathCat_leql_iff {a b : PathCat P} :
    LeftOrderedCat.leql a b ↔ paLE a.head b.head ∧ a.tail = leftRestrictTail a.head b.tail :=
  ⟨fun ⟨h, ha⟩ ↦ ⟨h, (congrArg PathCat.tail ha).trans (leftRestrictPath_tail b h)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, PathCat.ext rfl h2⟩⟩

/-- Right order `leqr` on `PathCat P` in terms of `paLE` and `rightRestrictPair`. -/
theorem pathCat_leqr_iff {a b : PathCat P} :
    RightOrderedCat.leqr a b ↔
      paLE (chainLast a.head a.tail) (chainLast b.head b.tail) ∧
        (a.head, a.tail) = rightRestrictPair (chainLast a.head a.tail) b.head b.tail :=
  ⟨fun ⟨h, ha⟩ ↦ ⟨h, (congrArg (fun x ↦ (x.head, x.tail)) ha).trans
    (Prod.ext (rightRestrictPath_head b h) (rightRestrictPath_tail b h))⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, PathCat.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)⟩⟩

/-- Object order on `SmallAlgCat.Obj (PathCat P)` coincides with `paLE` on `head`. -/
theorem pathCat_obj_le_iff {p q : SmallAlgCat.Obj (PathCat P)} :
    p ≤ q ↔ paLE p.1.head q.1.head := by
  rw [obj_le_iff_leql, pathCat_leql_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [pathObj_eq_singleton p, pathObj_eq_singleton q]; rfl

lemma paLE_of_pathCat_leql_dom {p : SmallAlgCat.Obj (PathCat P)} {a : PathCat P}
    (h : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) : paLE p.1.head a.head :=
  (pathCat_obj_le_iff (q := SmallAlgCat.domObj a)).mp (obj_le_iff_leql.mpr (by simpa using h))

lemma paLE_of_pathCat_leqr_ran {q : SmallAlgCat.Obj (PathCat P)} {a : PathCat P}
    (h : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) : paLE q.1.head (chainLast a.head a.tail) :=
  (pathCat_obj_le_iff (q := SmallAlgCat.ranObj a)).mp (obj_le_iff_leqr.mpr (by simpa using h))

@[simp, grind =] theorem pathCat_leftRestrict {p : SmallAlgCat.Obj (PathCat P)} {a : PathCat P}
    (h : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    leftRestrict p a h =
      leftRestrictPath (q := p.1.head) a (paLE_of_pathCat_leql_dom h) := by
  have hle : LeftOrderedCat.leql (leftRestrictPath (q := p.1.head) a (paLE_of_pathCat_leql_dom h))
      a := pathCat_leql_iff.mpr ⟨paLE_of_pathCat_leql_dom h, rfl⟩
  exact (leftRestrict_unique h hle (pathObj_eq_singleton p).symm).symm

@[simp, grind =] theorem pathCat_rightRestrict {a : PathCat P} {q : SmallAlgCat.Obj (PathCat P)}
    (h : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    rightRestrict a q h =
      rightRestrictPath a (r := q.1.head) (paLE_of_pathCat_leqr_ran h) := by
  have hle : RightOrderedCat.leqr (rightRestrictPath a (r := q.1.head) (paLE_of_pathCat_leqr_ran h))
      a := pathCat_leqr_iff.mpr
    ⟨by rw [rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]
        exact paLE_of_pathCat_leqr_ran h,
      by rw [rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]⟩
  exact (rightRestrict_unique h hle
    (by rw [pathCat_ran, rightRestrictPath_head, rightRestrictPath_tail,
      chainLast_rightRestrictPair, ← pathObj_eq_singleton q])).symm
end PathCatBiorderedAPI

/-! ### 4. Chain congruence `ChainRel` and chain category `ChainCat P` (`defn:CP`) -/

/-- The congruence relation $\approx$ on `PathCat P` generated by `(p, p) ≈ (p)` (`defn:CP`). -/
inductive ChainRel {P : Type u} [ProjectionAlgebra P] : PathCat P → PathCat P → Prop
  | of (p : P) : ChainRel (PathCat.pair (projF_refl p)) (PathCat.singleton p)
  | refl (a : PathCat P) : ChainRel a a
  | symm {a b : PathCat P} : ChainRel a b → ChainRel b a
  | trans {a b c : PathCat P} : ChainRel a b → ChainRel b c → ChainRel a c
  | comp {a b c d : PathCat P} (hab : ChainRel a b) (hcd : ChainRel c d)
      (hac : SmallAlgCat.ran a = SmallAlgCat.dom c)
      (hbd : SmallAlgCat.ran b = SmallAlgCat.dom d) :
      ChainRel (SmallAlgCat.comp a c hac) (SmallAlgCat.comp b d hbd)

namespace ChainRel
section Properties
variable {P : Type u} [ProjectionAlgebra P]

/-- Paths related by `ChainRel` have the same initial projection. -/
theorem head_eq {a b : PathCat P} (h : ChainRel a b) : a.head = b.head := by
  induction h with
  | of _ | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp _ _ _ _ ih1 _ => exact ih1

/-- Paths related by `ChainRel` have the same terminal projection. -/
theorem last_eq {a b : PathCat P} (h : ChainRel a b) :
    chainLast a.head a.tail = chainLast b.head b.tail := by
  induction h with
  | of _ | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp _ _ hac hbd _ ih2 =>
    simp only [pathCat_comp]
    rw [chainLast_append _ _ (congrArg PathCat.head hac),
      chainLast_append _ _ (congrArg PathCat.head hbd)]
    exact ih2

/-- `ChainRel` is the minimal $v$-congruence identifying `(p, p)` with `(p)` (`defn:CP`). -/
theorem congr_of_isVCongruence {r : PathCat P → PathCat P → Prop} [hr : IsVCongruence r]
    (hof : ∀ p : P, r (PathCat.pair (projF_refl p)) (PathCat.singleton p))
    {a b : PathCat P} (h : ChainRel a b) : r a b := by
  induction h with
  | of p => exact hof p
  | refl a => exact hr.equiv.refl a
  | symm _ ih => exact hr.equiv.symm ih
  | trans _ _ ih1 ih2 => exact hr.equiv.trans ih1 ih2
  | comp _ _ hac hbd ih1 ih2 => exact IsVCongruence.comp_congr ih1 ih2 hac hbd

/-- Any functor out of `PathCat P` collapsing `(p, p)` to `(p)` is invariant under `ChainRel`. -/
theorem map_eq_of_functor {D : Type v} [SmallAlgCat D]
    (f : SmallAlgCat.Functor (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p))
    {a b : PathCat P} (h : ChainRel a b) : f a = f b := by
  induction h with
  | of p => exact hf p
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp _ _ _ _ ih1 ih2 => rw [f.map_comp', f.map_comp']; exact SmallAlgCat.comp_congr ih1 ih2 _ _
end Properties
end ChainRel

private lemma chainRel_leftRestrictPath {P : Type u} [ProjectionAlgebra P]
    {a b : PathCat P} (hab : ChainRel a b) {q : P}
    (ha : paLE q a.head) (hb : paLE q b.head) :
    ChainRel (leftRestrictPath a ha) (leftRestrictPath b hb) := by
  induction hab generalizing q with
  | of p =>
    have hq : th p q = q := (paLE_eq_th ha).symm
    have h1 : leftRestrictPath (PathCat.pair (projF_refl p)) ha =
        PathCat.pair (projF_refl q) := PathCat.ext rfl (by simp [hq])
    have h2 : leftRestrictPath (PathCat.singleton p) hb = PathCat.singleton q := rfl
    rw [h1, h2]; exact ChainRel.of q
  | refl _ => exact ChainRel.refl _
  | symm _ ih => exact ChainRel.symm (ih hb ha)
  | trans h1 _ ih1 ih2 =>
    have hc : paLE q _ := h1.head_eq ▸ ha
    exact ChainRel.trans (ih1 ha hc) (ih2 hc hb)
  | @comp a b c d hab hcd hac hbd ih1 ih2 =>
    have iha := ih1 ha hb
    have hlast : chainLast q (leftRestrictTail q a.tail) =
        chainLast q (leftRestrictTail q b.tail) := iha.last_eq
    have hac' : chainLast a.head a.tail = c.head := congrArg PathCat.head hac
    have hbd' : chainLast b.head b.tail = d.head := congrArg PathCat.head hbd
    have hc : paLE (chainLast q (leftRestrictTail q a.tail)) c.head := by
      rw [← hac']; exact paLE_chainLast_leftRestrictTail ha a.tail
    have hd : paLE (chainLast q (leftRestrictTail q a.tail)) d.head := by
      rw [hlast, ← hbd']; exact paLE_chainLast_leftRestrictTail hb b.tail
    have ihc := ih2 hc hd
    have hL : leftRestrictPath (SmallAlgCat.comp a c hac) ha =
        SmallAlgCat.comp (leftRestrictPath a ha) (leftRestrictPath c hc)
          (by simp [leftRestrictPath_head, leftRestrictPath_tail]) :=
      PathCat.ext rfl (leftRestrictTail_append q a.tail c.tail)
    have hR : leftRestrictPath (SmallAlgCat.comp b d hbd) hb =
        SmallAlgCat.comp (leftRestrictPath b hb) (leftRestrictPath d hd)
          (by simp [leftRestrictPath_head, leftRestrictPath_tail, hlast]) :=
      PathCat.ext rfl (by
        simp only [leftRestrictPath_tail, pathCat_comp, leftRestrictTail_append]
        exact congrArg (leftRestrictTail q b.tail ++ ·)
          (congrArg (fun x ↦ leftRestrictTail x d.tail) hlast.symm))
    rw [hL, hR]
    exact ChainRel.comp iha ihc _ _

private lemma chainRel_rightRestrictPath {P : Type u} [ProjectionAlgebra P]
    {a b : PathCat P} (hab : ChainRel a b) {r : P}
    (ha : paLE r (chainLast a.head a.tail)) (hb : paLE r (chainLast b.head b.tail)) :
    ChainRel (rightRestrictPath a ha) (rightRestrictPath b hb) := by
  induction hab generalizing r with
  | of p =>
    have hr : de p r = r := (paLE_eq_de ha).symm
    have h1 : rightRestrictPath (PathCat.pair (projF_refl p)) ha =
        PathCat.pair (projF_refl r) := PathCat.ext (by simp [hr]) rfl
    have h2 : rightRestrictPath (PathCat.singleton p) hb = PathCat.singleton r := rfl
    rw [h1, h2]; exact ChainRel.of r
  | refl _ => exact ChainRel.refl _
  | symm _ ih => exact ChainRel.symm (ih hb ha)
  | trans h1 _ ih1 ih2 =>
    have hc : paLE r _ := h1.last_eq ▸ ha
    exact ChainRel.trans (ih1 ha hc) (ih2 hc hb)
  | @comp a b c d hab hcd hac hbd ih1 ih2 =>
    have hac' : chainLast a.head a.tail = c.head := congrArg PathCat.head hac
    have hbd' : chainLast b.head b.tail = d.head := congrArg PathCat.head hbd
    have hc : paLE r (chainLast c.head c.tail) := by
      simpa [chainLast_append _ _ hac'] using ha
    have hd : paLE r (chainLast d.head d.tail) := by
      simpa [chainLast_append _ _ hbd'] using hb
    have ihc := ih2 hc hd
    have hhead : (rightRestrictPair r c.head c.tail).1 =
        (rightRestrictPair r d.head d.tail).1 := ihc.head_eq
    have ha' : paLE (rightRestrictPair r c.head c.tail).1 (chainLast a.head a.tail) := by
      rw [hac']; exact paLE_fst_rightRestrictPair hc
    have hb' : paLE (rightRestrictPair r c.head c.tail).1 (chainLast b.head b.tail) := by
      rw [hhead, hbd']; exact paLE_fst_rightRestrictPair hd
    have iha := ih1 ha' hb'
    have hL : rightRestrictPath (SmallAlgCat.comp a c hac) ha =
        SmallAlgCat.comp (rightRestrictPath a ha') (rightRestrictPath c hc)
          (by simp [chainLast_rightRestrictPair]) := by
      have happ := rightRestrictPair_append r a.head a.tail c.tail
      dsimp only at happ; rw [hac'] at happ
      apply PathCat.ext
      · change (rightRestrictPair r a.head (a.tail ++ c.tail)).1 =
          (rightRestrictPair (rightRestrictPair r c.head c.tail).1 a.head a.tail).1
        rw [happ]
      · change (rightRestrictPair r a.head (a.tail ++ c.tail)).2 =
          (rightRestrictPair (rightRestrictPair r c.head c.tail).1 a.head a.tail).2 ++
            (rightRestrictPair r c.head c.tail).2
        rw [happ]
    have hR : rightRestrictPath (SmallAlgCat.comp b d hbd) hb =
        SmallAlgCat.comp (rightRestrictPath b hb') (rightRestrictPath d hd)
          (by simp [chainLast_rightRestrictPair, hhead]) := by
      have happ := rightRestrictPair_append r b.head b.tail d.tail
      dsimp only at happ; rw [hbd'] at happ
      apply PathCat.ext
      · change (rightRestrictPair r b.head (b.tail ++ d.tail)).1 =
          (rightRestrictPair (rightRestrictPair r c.head c.tail).1 b.head b.tail).1
        rw [happ, hhead]
      · change (rightRestrictPair r b.head (b.tail ++ d.tail)).2 =
          (rightRestrictPair (rightRestrictPair r c.head c.tail).1 b.head b.tail).2 ++
            (rightRestrictPair r d.head d.tail).2
        rw [happ, hhead]
    rw [hL, hR]
    exact ChainRel.comp iha ihc _ _

/-- `ChainRel` is a biordered congruence on `PathCat P` (`defn:CP`). -/
instance instIsBiorderedCongruenceChainRel {P : Type u} [ProjectionAlgebra P] :
    IsBiorderedCongruence (@ChainRel P _) where
  equiv := ⟨ChainRel.refl, ChainRel.symm, ChainRel.trans⟩
  dom_eq h := congrArg PathCat.singleton h.head_eq
  ran_eq h := congrArg PathCat.singleton h.last_eq
  comp_left h hua hub := ChainRel.comp (ChainRel.refl _) h hua hub
  comp_right h hav hbv := ChainRel.comp h (ChainRel.refl _) hav hbv
  leftRestrict_compat {a b} hr p hpa := by
    rw [pathCat_leftRestrict, pathCat_leftRestrict]
    exact chainRel_leftRestrictPath hr _ _
  rightRestrict_compat {a b} hr q hqa := by
    rw [pathCat_rightRestrict, pathCat_rightRestrict]
    exact chainRel_rightRestrictPath hr _ _

/-- The chain category $\mathcal{C}(P) = \mathbf{P}(P) / {\approx}$ of a projection algebra `P`
(`defn:CP`). -/
abbrev ChainCat (P : Type u) [ProjectionAlgebra P] : Type u :=
  QuotientBiorderedCat (@ChainRel P _)

section ChainCatAPI
variable {P : Type u} [ProjectionAlgebra P]

/-- Canonical quotient projection `PathCat P → ChainCat P`. -/
def chainMk (a : PathCat P) : ChainCat P := QuotientBiordered.mk (@ChainRel P _) a
lemma chainMk_def (a : PathCat P) : chainMk a = QuotientBiordered.mk (@ChainRel P _) a := rfl
lemma chainMk_surjective : Function.Surjective (@chainMk P _) := Quotient.mk_surjective
lemma chainMk_eq_iff {a b : PathCat P} : chainMk a = chainMk b ↔ ChainRel a b :=
  ⟨QuotientBiordered.qexact (@ChainRel P _), QuotientBiordered.qsound (@ChainRel P _)⟩

/-- The singleton chain `[p]` associated to a projection `p : P` (`defn:CP`). -/
def chainOf (p : P) : ChainCat P := chainMk (PathCat.singleton p)
lemma chainOf_def (p : P) : chainOf p = chainMk (PathCat.singleton p) := rfl

/-- The two-element chain `[p, q]` associated to `h : projF p q`. -/
def chainPair {p q : P} (h : projF p q) : ChainCat P := chainMk (PathCat.pair h)
lemma chainPair_def {p q : P} (h : projF p q) : chainPair h = chainMk (PathCat.pair h) := rfl

/-- Idempotence of `[p, p]` in `ChainCat P`: `[p, p] = [p]` (`defn:CP`). -/
@[simp, grind =] theorem chainPair_self (p : P) : chainPair (projF_refl p) = chainOf p :=
  QuotientBiordered.qsound (@ChainRel P _) (ChainRel.of p)

/-- Injectivity of `chainOf : P → ChainCat P`. -/
theorem chainOf_injective : Function.Injective (@chainOf P _) := fun _ _ h ↦
  (chainMk_eq_iff.mp h).head_eq

@[simp] theorem chainOf_inj {p q : P} : chainOf p = chainOf q ↔ p = q :=
  chainOf_injective.eq_iff

@[simp, grind =] theorem chainCat_dom_chainMk (a : PathCat P) :
    SmallAlgCat.dom (chainMk a) = chainOf a.head := rfl
@[simp, grind =] theorem chainCat_ran_chainMk (a : PathCat P) :
    SmallAlgCat.ran (chainMk a) = chainOf (chainLast a.head a.tail) := rfl
@[simp, grind =] theorem chainCat_dom_chainPair {p q : P} (h : projF p q) :
    SmallAlgCat.dom (chainPair h) = chainOf p := rfl
@[simp, grind =] theorem chainCat_ran_chainPair {p q : P} (h : projF p q) :
    SmallAlgCat.ran (chainPair h) = chainOf q := rfl
@[simp, grind =] theorem chainCat_dom_chainOf (p : P) :
    SmallAlgCat.dom (chainOf p) = chainOf p := rfl
@[simp, grind =] theorem chainCat_ran_chainOf (p : P) :
    SmallAlgCat.ran (chainOf p) = chainOf p := rfl

/-- Composition of `chainMk` representatives in `ChainCat P`. -/
theorem chainCat_comp_chainMk_of {a b : PathCat P}
    (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
    (h : SmallAlgCat.ran (chainMk a) = SmallAlgCat.dom (chainMk b)) :
    SmallAlgCat.comp (chainMk a) (chainMk b) h = chainMk (SmallAlgCat.comp a b hab) :=
  QuotientBiordered.comp_eq_mk (@ChainRel P _) rfl rfl hab

@[simp, grind =] theorem chainCat_comp_chainMk (a b : PathCat P)
    (h : SmallAlgCat.ran (chainMk a) = SmallAlgCat.dom (chainMk b)) :
    SmallAlgCat.comp (chainMk a) (chainMk b) h =
      chainMk (SmallAlgCat.comp a b (QuotientBiordered.ran_mk_eq_dom_mk (@ChainRel P _) h)) :=
  QuotientBiordered.comp_eq_mk (@ChainRel P _) rfl rfl _
end ChainCatAPI

/-- Canonical equivalence `SmallAlgCat.Obj (ChainCat P) ≃ P` sending `chainOf p` to `p`
(`defn:CP`). -/
noncomputable def chainObjEquiv (P : Type u) [ProjectionAlgebra P] :
    SmallAlgCat.Obj (ChainCat P) ≃ P where
  toFun x := (Quotient.out x.1).head
  invFun p := ⟨chainOf p, rfl⟩
  left_inv x := SmallAlgCat.Obj.ext (by
    change chainOf (Quotient.out x.1).head = x.1
    rw [← chainCat_dom_chainMk, chainMk_def, QuotientBiordered.out_eq (@ChainRel P _) x.1]
    exact x.2)
  right_inv p := (QuotientBiordered.mk_out (@ChainRel P _) (PathCat.singleton p)).head_eq

section ChainCatObjAPI
variable {P : Type u} [ProjectionAlgebra P]

@[simp, grind =] lemma chainObjEquiv_symm_val (p : P) :
    ((chainObjEquiv P).symm p).1 = chainOf p := rfl

@[simp, grind =] lemma chainObjEquiv_domObj_chainMk (a : PathCat P) :
    chainObjEquiv P (SmallAlgCat.domObj (chainMk a)) = a.head := by
  have h : SmallAlgCat.domObj (chainMk a) = (chainObjEquiv P).symm a.head :=
    SmallAlgCat.Obj.ext rfl
  rw [h, Equiv.apply_symm_apply]

@[simp, grind =] lemma chainObjEquiv_ranObj_chainMk (a : PathCat P) :
    chainObjEquiv P (SmallAlgCat.ranObj (chainMk a)) = chainLast a.head a.tail := by
  have h : SmallAlgCat.ranObj (chainMk a) = (chainObjEquiv P).symm (chainLast a.head a.tail) :=
    SmallAlgCat.Obj.ext rfl
  rw [h, Equiv.apply_symm_apply]

@[simp, grind =] lemma chainObjEquiv_domObj_chainPair {p q : P} (h : projF p q) :
    chainObjEquiv P (SmallAlgCat.domObj (chainPair h)) = p :=
  chainObjEquiv_domObj_chainMk (PathCat.pair h)

@[simp, grind =] lemma chainObjEquiv_ranObj_chainPair {p q : P} (h : projF p q) :
    chainObjEquiv P (SmallAlgCat.ranObj (chainPair h)) = q :=
  chainObjEquiv_ranObj_chainMk (PathCat.pair h)

/-- The object partial order on `SmallAlgCat.Obj (ChainCat P)` matches `paLE`. -/
theorem chainObj_le_iff {p q : SmallAlgCat.Obj (ChainCat P)} :
    p ≤ q ↔ paLE (chainObjEquiv P p) (chainObjEquiv P q) := by
  constructor
  · intro hpq
    have hle := obj_le_iff_leql.mp hpq
    rw [← QuotientBiordered.out_eq (@ChainRel P _) p.1,
      ← QuotientBiordered.out_eq (@ChainRel P _) q.1] at hle
    obtain ⟨a', b', ha', hb', hab'⟩ := (quotient_leql_iff (@ChainRel P _) _ _).mp hle
    have hpa : paLE a'.head b'.head := (pathCat_leql_iff.mp hab').1
    change paLE (Quotient.out p.1).head (Quotient.out q.1).head
    rw [ha'.head_eq, hb'.head_eq]; exact hpa
  · intro hpq
    apply obj_le_iff_leql.mpr
    have hp : p.1 = chainOf (chainObjEquiv P p) :=
      (congrArg Subtype.val ((chainObjEquiv P).left_inv p)).symm
    have hq : q.1 = chainOf (chainObjEquiv P q) :=
      (congrArg Subtype.val ((chainObjEquiv P).left_inv q)).symm
    rw [hp, hq]
    exact (quotient_leql_iff (@ChainRel P _) _ _).mpr
      ⟨_, _, ChainRel.refl _, ChainRel.refl _, pathCat_leql_iff.mpr ⟨hpq, rfl⟩⟩

/-- Order on embedded singleton objects `chainOf p ≤ chainOf q` in `ChainCat P`. -/
theorem chainOf_le_iff {p q : P}
    {hp : SmallAlgCat.dom (chainOf p) = chainOf p}
    {hq : SmallAlgCat.dom (chainOf q) = chainOf q} :
    (⟨chainOf p, hp⟩ : SmallAlgCat.Obj (ChainCat P)) ≤ ⟨chainOf q, hq⟩ ↔ paLE p q := by
  have hp' : (⟨chainOf p, hp⟩ : SmallAlgCat.Obj (ChainCat P)) = (chainObjEquiv P).symm p :=
    SmallAlgCat.Obj.ext rfl
  have hq' : (⟨chainOf q, hq⟩ : SmallAlgCat.Obj (ChainCat P)) = (chainObjEquiv P).symm q :=
    SmallAlgCat.Obj.ext rfl
  rw [hp', hq', chainObj_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma chainCat_paLE_of_leql_dom {r : P} {a : PathCat P}
    (h : LeftOrderedCat.leql ((chainObjEquiv P).symm r).1 (SmallAlgCat.dom (chainMk a))) :
    paLE r a.head := by
  have hle : (chainObjEquiv P).symm r ≤ SmallAlgCat.domObj (chainMk a) := obj_le_iff_leql.mpr h
  rw [chainObj_le_iff, Equiv.apply_symm_apply, chainObjEquiv_domObj_chainMk] at hle
  exact hle

lemma chainCat_paLE_of_leqr_ran {r : P} {a : PathCat P}
    (h : RightOrderedCat.leqr ((chainObjEquiv P).symm r).1 (SmallAlgCat.ran (chainMk a))) :
    paLE r (chainLast a.head a.tail) := by
  have hle : (chainObjEquiv P).symm r ≤ SmallAlgCat.ranObj (chainMk a) := obj_le_iff_leqr.mpr h
  rw [chainObj_le_iff, Equiv.apply_symm_apply, chainObjEquiv_ranObj_chainMk] at hle
  exact hle

/-- Left restriction of a chain representative in `ChainCat P` (`defn:CP`). -/
@[simp, grind =] theorem chainCat_leftRestrict_chainMk (r : P) (a : PathCat P)
    (h : LeftOrderedCat.leql ((chainObjEquiv P).symm r).1 (SmallAlgCat.dom (chainMk a))) :
    leftRestrict ((chainObjEquiv P).symm r) (chainMk a) h =
      chainMk (leftRestrictPath a (chainCat_paLE_of_leql_dom h)) :=
  (leftRestrict_unique h ((quotient_leql_iff (@ChainRel P _) _ a).mpr
    ⟨_, a, ChainRel.refl _, ChainRel.refl a,
      pathCat_leql_iff.mpr ⟨chainCat_paLE_of_leql_dom h, rfl⟩⟩) rfl).symm

/-- Right restriction of a chain representative in `ChainCat P` (`defn:CP`). -/
@[simp, grind =] theorem chainCat_rightRestrict_chainMk (a : PathCat P) (r : P)
    (h : RightOrderedCat.leqr ((chainObjEquiv P).symm r).1 (SmallAlgCat.ran (chainMk a))) :
    rightRestrict (chainMk a) ((chainObjEquiv P).symm r) h =
      chainMk (rightRestrictPath a (chainCat_paLE_of_leqr_ran h)) :=
  (rightRestrict_unique h ((quotient_leqr_iff (@ChainRel P _) _ a).mpr
    ⟨_, a, ChainRel.refl _, ChainRel.refl a,
      pathCat_leqr_iff.mpr ⟨by
        rw [rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]
        exact chainCat_paLE_of_leqr_ran h,
      by rw [rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]⟩⟩)
    (by
      change chainOf (chainLast (rightRestrictPath a _).head (rightRestrictPath a _).tail) =
        chainOf r
      rw [rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair])).symm

/-- Left restriction of a two-element chain `[p, q]` in `ChainCat P`. -/
@[simp, grind =] theorem chainCat_leftRestrict_chainPair {p q r : P} (hpq : projF p q)
    (hrp : LeftOrderedCat.leql ((chainObjEquiv P).symm r).1 (SmallAlgCat.dom (chainPair hpq))) :
    leftRestrict ((chainObjEquiv P).symm r) (chainPair hpq) hrp =
      chainPair (projF_th_of_projF_paLE hpq (chainCat_paLE_of_leql_dom hrp)) := by
  simp only [chainPair_def]; rw [chainCat_leftRestrict_chainMk]; rfl

/-- Right restriction of a two-element chain `[p, q]` in `ChainCat P`. -/
@[simp, grind =] theorem chainCat_rightRestrict_chainPair {p q s : P} (hpq : projF p q)
    (hsq : RightOrderedCat.leqr ((chainObjEquiv P).symm s).1 (SmallAlgCat.ran (chainPair hpq))) :
    rightRestrict (chainPair hpq) ((chainObjEquiv P).symm s) hsq =
      chainPair (projF_de_of_projF_paLE hpq (chainCat_paLE_of_leqr_ran hsq)) := by
  simp only [chainPair_def]; rw [chainCat_rightRestrict_chainMk]; rfl
end ChainCatObjAPI

namespace ChainCat
section UniversalProperty
variable {P : Type u} [ProjectionAlgebra P]

/-- Lift a single-sorted functor out of `PathCat P` collapsing `(p, p)` to `(p)` to `ChainCat P`. -/
noncomputable def liftFunctor {D : Type v} [SmallAlgCat D]
    (f : SmallAlgCat.Functor (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p)) :
    SmallAlgCat.Functor (ChainCat P) D where
  toFun := Quotient.lift f (fun _ _ h ↦ ChainRel.map_eq_of_functor f hf h)
  map_dom α := Quotient.inductionOn α fun a ↦ by
    change Quotient.lift f _ (SmallAlgCat.dom (chainMk a)) = SmallAlgCat.dom (f a)
    rw [chainCat_dom_chainMk]; exact f.map_dom' a
  map_ran α := Quotient.inductionOn α fun a ↦ by
    change Quotient.lift f _ (SmallAlgCat.ran (chainMk a)) = SmallAlgCat.ran (f a)
    rw [chainCat_ran_chainMk]; exact f.map_ran' a
  map_comp {α β} h := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    have hab := QuotientBiordered.ran_mk_eq_dom_mk (@ChainRel P _) h
    change Quotient.lift f _ (SmallAlgCat.comp (chainMk a) (chainMk b) h) = _
    rw [chainCat_comp_chainMk_of hab h]
    exact f.map_comp_eq hab _

@[simp, grind =] lemma liftFunctor_chainMk {D : Type v} [SmallAlgCat D]
    (f : SmallAlgCat.Functor (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p))
    (a : PathCat P) : liftFunctor f hf (chainMk a) = f a := rfl

/-- Universal property of `ChainCat P`: lift a biordered morphism out of `PathCat P` collapsing
`(p, p)` to `(p)` to a biordered morphism out of `ChainCat P`. -/
noncomputable def liftBiorderedHom {D : Type v} [BiorderedCat D]
    (f : BiorderedHom (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p)) :
    BiorderedHom (ChainCat P) D where
  toFunctor := liftFunctor f.toFunctor hf
  map_leql {α β} h := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    obtain ⟨a', b', ha, hb, hab⟩ := (quotient_leql_iff (@ChainRel P _) a b).mp h
    have hfa := ChainRel.map_eq_of_functor f.toFunctor hf ha
    have hfb := ChainRel.map_eq_of_functor f.toFunctor hf hb
    change LeftOrderedCat.leql (f.toFunctor a) (f.toFunctor b)
    rw [hfa, hfb]; exact f.map_leql' hab
  map_leqr {α β} h := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    obtain ⟨a', b', ha, hb, hab⟩ := (quotient_leqr_iff (@ChainRel P _) a b).mp h
    have hfa := ChainRel.map_eq_of_functor f.toFunctor hf ha
    have hfb := ChainRel.map_eq_of_functor f.toFunctor hf hb
    change RightOrderedCat.leqr (f.toFunctor a) (f.toFunctor b)
    rw [hfa, hfb]; exact f.map_leqr' hab

@[simp, grind =] lemma liftBiorderedHom_chainMk {D : Type v} [BiorderedCat D]
    (f : BiorderedHom (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p))
    (a : PathCat P) : liftBiorderedHom f hf (chainMk a) = f a := rfl

@[simp, grind =] lemma liftBiorderedHom_chainOf {D : Type v} [BiorderedCat D]
    (f : BiorderedHom (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p))
    (p : P) : liftBiorderedHom f hf (chainOf p) = f (PathCat.singleton p) := rfl

@[simp, grind =] lemma liftBiorderedHom_chainPair {D : Type v} [BiorderedCat D]
    (f : BiorderedHom (PathCat P) D)
    (hf : ∀ p : P, f (PathCat.pair (projF_refl p)) = f (PathCat.singleton p))
    {p q : P} (hpq : projF p q) :
    liftBiorderedHom f hf (chainPair hpq) = f (PathCat.pair hpq) := rfl
end UniversalProperty
end ChainCat

/-! ### 5. Functoriality in `P` and opposite duality of `PathCat P` -/

section Functoriality
lemma chainLast_map {P : Type u} {Q : Type v} (f : P → Q) (p : P) (ps : List P) :
    chainLast (f p) (ps.map f) = f (chainLast p ps) := by
  induction ps generalizing p with
  | nil => simp only [List.map_nil, chainLast_nil]
  | cons q qs ih => simp only [List.map_cons, chainLast_cons]; exact ih q

lemma PAHom.map_isProjChain {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) :
    ∀ {p : P} {ps : List P}, IsProjChain p ps → IsProjChain (f p) (ps.map f)
  | p, [], _ => isProjChain_nil (f p)
  | _, _ :: _, hc => ⟨f.map_projF hc.1, f.map_isProjChain hc.2⟩

private lemma PAHom.map_leftRestrictTail {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (q : P) (ps : List P) :
    (leftRestrictTail q ps).map f = leftRestrictTail (f q) (ps.map f) := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih => simp only [leftRestrictTail_cons, List.map_cons, f.map_th', ih]

private lemma PAHom.map_rightRestrictPair {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (r p₁ : P) (ps : List P) :
    (f (rightRestrictPair r p₁ ps).1, (rightRestrictPair r p₁ ps).2.map f) =
      rightRestrictPair (f r) (f p₁) (ps.map f) := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih =>
    simp only [rightRestrictPair_cons, List.map_cons]
    rw [← ih p₂]; simp only [f.map_de']

/-- Biordered morphism `PathCat P → PathCat Q` induced by `f : PAHom P Q`. -/
def pathCatMap {P : Type u} {Q : Type v} [ProjectionAlgebra P] [ProjectionAlgebra Q]
    (f : PAHom P Q) : BiorderedHom (PathCat P) (PathCat Q) where
  toFun a := ⟨f a.head, a.tail.map f, f.map_isProjChain a.chain⟩
  map_dom _ := rfl
  map_ran a := PathCat.ext (chainLast_map f a.head a.tail).symm rfl
  map_comp _ := PathCat.ext rfl (List.map_append)
  map_leql {a b} hab := by
    obtain ⟨h1, h2⟩ := pathCat_leql_iff.mp hab
    exact pathCat_leql_iff.mpr ⟨f.map_paLE h1, by
      change a.tail.map f = leftRestrictTail (f a.head) (b.tail.map f)
      rw [h2, f.map_leftRestrictTail]⟩
  map_leqr {a b} hab := by
    obtain ⟨h1, h2⟩ := pathCat_leqr_iff.mp hab
    refine pathCat_leqr_iff.mpr ⟨?_, ?_⟩
    · simp only; rw [chainLast_map, chainLast_map]; exact f.map_paLE h1
    have hp := congrArg (fun p ↦ (f p.1, p.2.map f)) h2
    simpa [chainLast_map, f.map_rightRestrictPair] using hp

@[simp, grind =] lemma pathCatMap_head {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (a : PathCat P) :
    (pathCatMap f a).head = f a.head := rfl
@[simp, grind =] lemma pathCatMap_tail {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (a : PathCat P) :
    (pathCatMap f a).tail = a.tail.map f := rfl
@[simp, grind =] lemma pathCatMap_toList {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (a : PathCat P) :
    (pathCatMap f a).toList = a.toList.map f := rfl
@[simp, grind =] lemma pathCatMap_singleton {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (p : P) :
    pathCatMap f (PathCat.singleton p) = PathCat.singleton (f p) := rfl
@[simp, grind =] lemma pathCatMap_pair {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) {p q : P} (h : projF p q) :
    pathCatMap f (PathCat.pair h) = PathCat.pair (f.map_projF h) := rfl

@[simp] lemma pathCatMap_id (P : Type u) [ProjectionAlgebra P] :
    pathCatMap (PAHom.id P) = BiorderedHom.id (PathCat P) :=
  BiorderedHom.ext fun a ↦ PathCat.ext rfl (List.map_id a.tail)

@[simp] lemma pathCatMap_comp {P : Type u} {Q : Type v} {R : Type w}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] [ProjectionAlgebra R]
    (g : PAHom Q R) (f : PAHom P Q) :
    pathCatMap (g.comp f) = (pathCatMap g).comp (pathCatMap f) :=
  BiorderedHom.ext fun a ↦ PathCat.ext rfl (by simp)

/-- Canonical quotient biordered morphism `PathCat P → ChainCat P`. -/
noncomputable def chainMkHom (P : Type u) [ProjectionAlgebra P] :
    BiorderedHom (PathCat P) (ChainCat P) where
  toFun := chainMk
  map_dom _ := rfl; map_ran _ := rfl
  map_comp hab := (chainCat_comp_chainMk_of hab (congrArg chainMk hab)).symm
  map_leql {a b} hab := (quotient_leql_iff (@ChainRel P _) a b).mpr
    ⟨a, b, ChainRel.refl a, ChainRel.refl b, hab⟩
  map_leqr {a b} hab := (quotient_leqr_iff (@ChainRel P _) a b).mpr
    ⟨a, b, ChainRel.refl a, ChainRel.refl b, hab⟩

@[simp, grind =] lemma chainMkHom_apply {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    chainMkHom P a = chainMk a := rfl

/-- Biordered morphism `ChainCat P → ChainCat Q` induced by `f : PAHom P Q`. -/
noncomputable def chainCatMap {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) :
    BiorderedHom (ChainCat P) (ChainCat Q) :=
  ChainCat.liftBiorderedHom ((chainMkHom Q).comp (pathCatMap f)) fun p ↦
    QuotientBiordered.qsound (@ChainRel Q _) (ChainRel.of (f p))

@[simp, grind =] lemma chainCatMap_chainMk {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (a : PathCat P) :
    chainCatMap f (chainMk a) = chainMk (pathCatMap f a) := rfl
@[simp, grind =] lemma chainCatMap_chainOf {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) (p : P) :
    chainCatMap f (chainOf p) = chainOf (f p) := rfl
@[simp, grind =] lemma chainCatMap_chainPair {P : Type u} {Q : Type v}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] (f : PAHom P Q) {p q : P} (h : projF p q) :
    chainCatMap f (chainPair h) = chainPair (f.map_projF h) := rfl

@[simp] lemma chainCatMap_id (P : Type u) [ProjectionAlgebra P] :
    chainCatMap (PAHom.id P) = BiorderedHom.id (ChainCat P) :=
  BiorderedHom.ext fun α ↦ Quotient.inductionOn α fun a ↦ by
    change chainMk (pathCatMap (PAHom.id P) a) = chainMk a; rw [pathCatMap_id]; rfl

@[simp] lemma chainCatMap_comp {P : Type u} {Q : Type v} {R : Type w}
    [ProjectionAlgebra P] [ProjectionAlgebra Q] [ProjectionAlgebra R]
    (g : PAHom Q R) (f : PAHom P Q) :
    chainCatMap (g.comp f) = (chainCatMap g).comp (chainCatMap f) :=
  BiorderedHom.ext fun α ↦ Quotient.inductionOn α fun a ↦ by
    change chainMk (pathCatMap (g.comp f) a) = chainMk (pathCatMap g (pathCatMap f a))
    rw [pathCatMap_comp]; rfl

/-- Functor `PACat.{u} ⥤ BCCat.{u}` sending `P` to `PathCat P`. -/
def pathCatFunctor : PACat.{u} ⥤ BCCat.{u} where
  obj P := BCCat.of (PathCat P); map f := BCCat.ofHom (pathCatMap f.hom)
  map_id _ := BCCat.hom_ext (pathCatMap_id _); map_comp _ _ := BCCat.hom_ext (pathCatMap_comp _ _)

/-- Functor `PACat.{u} ⥤ BCCat.{u}` sending `P` to `ChainCat P`. -/
noncomputable def chainCatFunctor : PACat.{u} ⥤ BCCat.{u} where
  obj P := BCCat.of (ChainCat P); map f := BCCat.ofHom (chainCatMap f.hom)
  map_id _ := BCCat.hom_ext (chainCatMap_id _); map_comp _ _ := BCCat.hom_ext (chainCatMap_comp _ _)
end Functoriality

section PathCatDuality
/-- Reverse a nonempty list presented as `(head, tail)` into `(last, reversedInit)`. -/
def revAux {P : Type u} : P → List P → P × List P
  | p, [] => (p, [])
  | p, q :: qs => let res := revAux q qs; (res.1, res.2 ++ [p])

lemma revAux_fst {P : Type u} (p : P) (ps : List P) :
    (revAux p ps).1 = chainLast p ps := by
  induction ps generalizing p with | nil => rfl | cons q qs ih => simp [revAux, ih q]

lemma revAux_cons_eq_reverse {P : Type u} (p : P) (ps : List P) :
    (revAux p ps).1 :: (revAux p ps).2 = (p :: ps).reverse := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    (conv_rhs => rw [List.reverse_cons])
    rw [← ih q]; rfl

lemma chainLast_revAux {P : Type u} (p : P) (ps : List P) :
    chainLast (revAux p ps).1 (revAux p ps).2 = p := by
  induction ps generalizing p with
  | nil => rfl | cons q qs _ => simp only [revAux]; rw [chainLast_append _ [p] rfl]; rfl

lemma isProjChain_revAux {P : Type u} [ProjectionAlgebra P] {p : P} {ps : List P}
    (hp : IsProjChain p ps) :
    IsProjChain (DualProjAlg.ofDual (revAux p ps).1) ((revAux p ps).2.map DualProjAlg.ofDual) := by
  induction ps generalizing p with
  | nil => exact isProjChain_nil _
  | cons q qs ih =>
    rw [isProjChain_cons] at hp; simp only [revAux, List.map_append, List.map_singleton]
    refine (ih hp.2).append ⟨projF_ofDual_iff.mpr hp.1, isProjChain_nil _⟩ ?_
    rw [chainLast_map, chainLast_revAux]

/-- Reverse a path in `PathCat P` to a path in `PathCat (DualProjAlg P)`. -/
def PathCat.rev {P : Type u} [ProjectionAlgebra P] (a : PathCat P) : PathCat (DualProjAlg P) :=
  ⟨DualProjAlg.ofDual (revAux a.head a.tail).1, (revAux a.head a.tail).2.map DualProjAlg.ofDual,
    isProjChain_revAux a.chain⟩

lemma PathCat.rev_head {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    a.rev.head = DualProjAlg.ofDual (chainLast a.head a.tail) :=
  congrArg DualProjAlg.ofDual (revAux_fst a.head a.tail)

lemma PathCat.rev_toList {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    a.rev.toList = a.toList.reverse.map DualProjAlg.ofDual := by
  simp only [PathCat.toList_def, PathCat.rev, ← List.map_cons, revAux_cons_eq_reverse]

lemma PathCat.chainLast_rev {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    chainLast a.rev.head a.rev.tail = DualProjAlg.ofDual a.head := by
  change chainLast (DualProjAlg.ofDual (revAux a.head a.tail).1)
    ((revAux a.head a.tail).2.map DualProjAlg.ofDual) = DualProjAlg.ofDual a.head
  rw [chainLast_map, chainLast_revAux]

private lemma getLastD_cons_eq_chainLast {P : Type u} (d p : P)
    (ps : List P) : (p :: ps).getLastD d = chainLast p ps := by
  induction ps generalizing d p with
  | nil => rfl
  | cons q qs ih => rw [List.getLastD_cons, chainLast_cons]; exact ih p q

private lemma revAux_rightRestrictPair {P : Type u} [ProjectionAlgebra P]
    (r p₁ : P) (ps : List P) :
    ((rightRestrictPair r p₁ ps).1 :: (rightRestrictPair r p₁ ps).2).reverse.map
        DualProjAlg.ofDual =
      DualProjAlg.ofDual r ::
        leftRestrictTail (DualProjAlg.ofDual r) ((revAux p₁ ps).2.map DualProjAlg.ofDual) := by
  induction ps generalizing p₁ with
  | nil => rfl
  | cons p₂ ps ih =>
    simp only [rightRestrictPair_cons, revAux, List.map_append, List.map_singleton,
      leftRestrictTail_append]
    have hcons : ((de p₁ (rightRestrictPair r p₂ ps).1 :: (rightRestrictPair r p₂ ps).1 ::
        (rightRestrictPair r p₂ ps).2).reverse.map DualProjAlg.ofDual) =
        ((rightRestrictPair r p₂ ps).1 :: (rightRestrictPair r p₂ ps).2).reverse.map
          DualProjAlg.ofDual ++ [DualProjAlg.ofDual (de p₁ (rightRestrictPair r p₂ ps).1)] := by
      simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [hcons, ih p₂, List.cons_append]
    congr 1; congr 1
    have hlast : chainLast (DualProjAlg.ofDual r)
        (leftRestrictTail (DualProjAlg.ofDual r) ((revAux p₂ ps).2.map DualProjAlg.ofDual)) =
        DualProjAlg.ofDual (rightRestrictPair r p₂ ps).1 := by
      have hc := congrArg (fun l ↦ l.getLastD (DualProjAlg.ofDual r)) (ih p₂).symm
      rw [getLastD_cons_eq_chainLast, List.reverse_cons, List.map_append, List.map_singleton] at hc
      simpa using hc
    rw [hlast]; rfl

private lemma rev_rightRestrictPath {P : Type u} [ProjectionAlgebra P] (a : PathCat P) {r : P}
    (hr : paLE r (chainLast a.head a.tail)) :
    (rightRestrictPath a hr).rev = leftRestrictPath a.rev (by
      rw [PathCat.rev_head]; exact paLE_ofDual_iff.mpr hr) := by
  apply PathCat.toList_injective
  rw [PathCat.rev_toList, rightRestrictPath_toList, revAux_rightRestrictPair]; rfl

/-- Canonical projection-algebra isomorphism `DualProjAlg (DualProjAlg P) → P`. -/
def toDualPAHom (P : Type u) [ProjectionAlgebra P] :
    PAHom (DualProjAlg (DualProjAlg P)) P where
  toFun x := x.toDual.toDual; map_th _ _ := rfl; map_de _ _ := rfl

/-- Canonical projection-algebra isomorphism `P → DualProjAlg (DualProjAlg P)`. -/
def ofDualPAHom (P : Type u) [ProjectionAlgebra P] :
    PAHom P (DualProjAlg (DualProjAlg P)) where
  toFun p := DualProjAlg.ofDual (DualProjAlg.ofDual p); map_th _ _ := rfl; map_de _ _ := rfl

/-- Reverse a path in `PathCat (DualProjAlg P)` back to a path in `PathCat P`. -/
def PathCat.unrev {P : Type u} [ProjectionAlgebra P] (b : PathCat (DualProjAlg P)) :
    PathCat P := pathCatMap (toDualPAHom P) b.rev

/-- Double reversal via `PathCat.unrev` is the identity on `PathCat P`. -/
lemma PathCat.unrev_rev {P : Type u} [ProjectionAlgebra P] (a : PathCat P) :
    PathCat.unrev a.rev = a := by
  apply PathCat.toList_injective
  simp only [PathCat.unrev, pathCatMap_toList, PathCat.rev_toList, List.map_reverse,
    List.reverse_reverse, List.map_map]
  change List.map id a.toList = a.toList
  exact List.map_id a.toList

/-- Reversing `PathCat.unrev b` recovers `b`. -/
lemma PathCat.rev_unrev {P : Type u} [ProjectionAlgebra P] (b : PathCat (DualProjAlg P)) :
    (PathCat.unrev b).rev = b := by
  apply PathCat.toList_injective
  simp only [PathCat.rev_toList, PathCat.unrev, pathCatMap_toList, List.map_reverse,
    List.reverse_reverse, List.map_map]
  change List.map id b.toList = b.toList
  exact List.map_id b.toList

/-- Reversal of paths interchanges `leql` in `PathCat (DualProjAlg P)` and `leqr` in `PathCat P`. -/
lemma rev_leqr_iff {P : Type u} [ProjectionAlgebra P] {a b : PathCat P} :
    LeftOrderedCat.leql a.rev b.rev ↔ RightOrderedCat.leqr a b := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := pathCat_leql_iff.mp h
    have hr : paLE (chainLast a.head a.tail) (chainLast b.head b.tail) := by
      rw [PathCat.rev_head, PathCat.rev_head] at h1
      exact paLE_ofDual_iff.mp h1
    have heq : a.rev = leftRestrictPath b.rev h1 := PathCat.ext rfl h2
    have hrev : leftRestrictPath b.rev h1 = (rightRestrictPath b hr).rev := by
      rw [rev_rightRestrictPath b hr]
      exact PathCat.ext (PathCat.rev_head a) (by
        rw [leftRestrictPath_tail, leftRestrictPath_tail, PathCat.rev_head])
    have ha : a = rightRestrictPath b hr := by
      calc a = PathCat.unrev a.rev := (PathCat.unrev_rev a).symm
        _ = PathCat.unrev (rightRestrictPath b hr).rev := congrArg PathCat.unrev (heq.trans hrev)
        _ = rightRestrictPath b hr := PathCat.unrev_rev _
    exact pathCat_leqr_iff.mpr
      ⟨by rw [ha, rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]
          exact hr,
       by rw [ha, rightRestrictPath_head, rightRestrictPath_tail, chainLast_rightRestrictPair]⟩
  · intro h
    obtain ⟨h1, h2⟩ := pathCat_leqr_iff.mp h
    have ha : a = rightRestrictPath b h1 :=
      PathCat.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
    rw [ha, rev_rightRestrictPath]
    exact pathCat_leql_iff.mpr ⟨by
      rw [leftRestrictPath_head, PathCat.rev_head]
      exact paLE_ofDual_iff.mpr h1, rfl⟩

/-- Reversal of paths interchanges `leqr` in `PathCat (DualProjAlg P)` and `leql` in `PathCat P`. -/
lemma rev_leql_iff {P : Type u} [ProjectionAlgebra P] {a b : PathCat P} :
    RightOrderedCat.leqr a.rev b.rev ↔ LeftOrderedCat.leql a b := by
  rw [← rev_leqr_iff]
  constructor
  · intro h
    have h' := (pathCatMap (toDualPAHom P)).map_leql' h
    have ha : pathCatMap (toDualPAHom P) a.rev.rev = a := PathCat.unrev_rev a
    have hb : pathCatMap (toDualPAHom P) b.rev.rev = b := PathCat.unrev_rev b
    rwa [ha, hb] at h'
  · intro h
    have h' := (pathCatMap (ofDualPAHom P)).map_leql' h
    have ha : pathCatMap (ofDualPAHom P) a = a.rev.rev := by
      apply PathCat.toList_injective
      simp only [pathCatMap_toList, PathCat.rev_toList, List.map_reverse,
        List.reverse_reverse, List.map_map]
      change List.map (⇑(ofDualPAHom P)) a.toList = List.map (⇑(ofDualPAHom P)) a.toList
      rfl
    have hb : pathCatMap (ofDualPAHom P) b = b.rev.rev := by
      apply PathCat.toList_injective
      simp only [pathCatMap_toList, PathCat.rev_toList, List.map_reverse,
        List.reverse_reverse, List.map_map]
      change List.map (⇑(ofDualPAHom P)) b.toList = List.map (⇑(ofDualPAHom P)) b.toList
      rfl
    rwa [ha, hb] at h'

/-- Opposite biordered equivalence `BiorderedOp (PathCat P) ≃ PathCat (DualProjAlg P)`.
-/
def PathCat.dualEquiv (P : Type u) [ProjectionAlgebra P] :
    BiorderedEquiv (BiorderedOp (PathCat P)) (PathCat (DualProjAlg P)) where
  toFun x := x.unop.rev; invFun b := BiorderedOp.op (PathCat.unrev b)
  left_inv x := BiorderedOp.ext (PathCat.unrev_rev x.unop)
  right_inv b := PathCat.rev_unrev b
  map_dom' x := PathCat.ext (by
    have hd : (SmallAlgCat.dom x).unop = SmallAlgCat.ran x.unop := rfl
    change (SmallAlgCat.dom x).unop.rev.head = (SmallAlgCat.dom x.unop.rev).head
    rw [hd, pathCat_ran, pathCat_dom, PathCat.head_singleton, PathCat.rev_head,
      PathCat.head_singleton, PathCat.tail_singleton, chainLast_nil, PathCat.rev_head]) rfl
  map_ran' x := PathCat.ext (by
    have hr : (SmallAlgCat.ran x).unop = SmallAlgCat.dom x.unop := rfl
    change (SmallAlgCat.ran x).unop.rev.head = (SmallAlgCat.ran x.unop.rev).head
    rw [hr, pathCat_dom, pathCat_ran, PathCat.head_singleton, PathCat.rev_head,
      PathCat.head_singleton, PathCat.tail_singleton, chainLast_nil, PathCat.chainLast_rev]) rfl
  map_comp' {x y} h := by
    apply PathCat.toList_injective
    have hc : SmallAlgCat.ran y.unop = SmallAlgCat.dom x.unop :=
      (congrArg BiorderedOp.unop h).symm
    have hhead : y.unop.rev.head = DualProjAlg.ofDual x.unop.head :=
      (PathCat.rev_head y.unop).trans (congrArg DualProjAlg.ofDual (congrArg PathCat.head hc))
    have hx : x.unop.rev.toList =
        (x.unop.tail.reverse.map DualProjAlg.ofDual) ++ [DualProjAlg.ofDual x.unop.head] := by
      rw [PathCat.rev_toList, PathCat.toList_def, List.reverse_cons, List.map_append,
        List.map_singleton]
    have hy : y.unop.rev.toList =
        (y.unop.tail.reverse.map DualProjAlg.ofDual) ++ [DualProjAlg.ofDual y.unop.head] := by
      rw [PathCat.rev_toList, PathCat.toList_def, List.reverse_cons, List.map_append,
        List.map_singleton]
    change (SmallAlgCat.comp y.unop x.unop hc).rev.toList = x.unop.rev.toList ++ y.unop.rev.tail
    rw [PathCat.rev_toList, PathCat.toList_def, pathCat_comp, List.reverse_cons,
      List.reverse_append, List.map_append, List.map_append, List.map_singleton, List.append_assoc]
    rw [hx, List.append_assoc]
    congr 1
    rw [← hy, PathCat.toList_def, hhead]
    rfl
  map_leql_iff' := rev_leqr_iff; map_leqr_iff' := rev_leql_iff
end PathCatDuality

/-! ### 6. Concrete nontrivial witness on `drcProjAlg RectBandTwo` -/

namespace RectBandTwo
/-- In `ChainCat (Proj RectBandTwo)` (equipped with `drcProjAlg RectBandTwo`), the distinct
projections `(0, 0)` and `(1, 1)` yield a nontrivial non-collapsed chain `chainPair h` with
`dom ≠ ran`, and its left restriction along `p ≤ p` recovers `chainPair h`. -/
theorem exists_nontrivial_chain_rectBandTwo :
    let inst := drcProjAlg RectBandTwo
    ∃ (p q : Proj RectBandTwo) (h : projF p q),
      SmallAlgCat.dom (chainPair h) ≠ SmallAlgCat.ran (chainPair h) ∧
      chainPair h ≠ chainOf p ∧ chainPair h ≠ chainOf q ∧
      leftRestrict ((chainObjEquiv (Proj RectBandTwo)).symm p) (chainPair h)
        (by rw [chainObjEquiv_symm_val, chainCat_dom_chainPair]; exact LeftOrderedCat.leql_refl _) =
        chainPair h := by
  let inst := drcProjAlg RectBandTwo
  let p : Proj RectBandTwo := ⟨⟨0, 0⟩, rfl⟩
  let q : Proj RectBandTwo := ⟨⟨1, 1⟩, rfl⟩
  have hpq : projF p q := ⟨Proj.ext rfl, Proj.ext rfl⟩
  refine ⟨p, q, hpq, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [chainCat_dom_chainPair, chainCat_ran_chainPair] at heq
    exact absurd (congrArg Subtype.val (chainOf_injective heq)) (by decide)
  · intro heq; have hran := congrArg SmallAlgCat.ran heq
    rw [chainCat_ran_chainPair, chainCat_ran_chainOf] at hran
    exact absurd (congrArg Subtype.val (chainOf_injective hran)) (by decide)
  · intro heq; have hdom := congrArg SmallAlgCat.dom heq
    rw [chainCat_dom_chainPair, chainCat_dom_chainOf] at hdom
    exact absurd (congrArg Subtype.val (chainOf_injective hdom)) (by decide)
  · rw [chainCat_leftRestrict_chainPair]
    exact congrArg chainMk (PathCat.ext rfl (congrArg (fun x ↦ [x]) hpq.2))
end RectBandTwo

end Papers.arxiv_2411_06633
