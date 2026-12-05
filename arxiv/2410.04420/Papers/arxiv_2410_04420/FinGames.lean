module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2410_04420.ATS
public import Papers.arxiv_2410_04420.AsynGame
import TauCeti.Computability.Primrec.Bitwise

/-!
# Finite `Primcodable` Encodings of Asynchronous and ATS Safety Games

This module defines concrete `Primcodable` finite representations for `k`-process deadlock-free
global safety asynchronous games (`FinAsynSafetyGame k`) and `k`-process non-deterministic global
safety ATS games (`FinATSSafetyGame k`), together with their canonical semantic interpretations
into `AsynGame.deadlockFreeSafety` and `ATSGame.safety`, primitive-recursive list combinators,
and the exact subset-bitmask bijection `Set (Fin N) ≃ Fin (2 ^ N)`.

## Main definitions

* `listProd`: finite Cartesian product of lists of natural numbers, with `primrec_listProd`.
* `setFinEquivBitmask`: exact bijection `Set (Fin N) ≃ Fin (2 ^ N)` via binary bitmasks.
* `FinAsynSafetyGame`: `Primcodable` encoding of finite `k`-process deterministic asynchronous
  automata safety games, with semantic interpretation `toAsynGame` and decision predicate
  `HasWinningStrategy`.
* `FinATSSafetyGame`: `Primcodable` encoding of finite `k`-process non-deterministic ATS global
  safety games, with semantic interpretation `toATSGame` and decision predicate
  `HasWinningStrategy`.
-/

namespace Papers.arxiv_2410_04420

public section

/-! ### Primitive Recursive List and Bitmask Utilities -/

/-- Cartesian product of a list of finite lists of natural numbers. -/
def listProd (xss : List (List ℕ)) : List (List ℕ) :=
  xss.foldr (fun xs acc => xs.flatMap fun x => acc.map (x :: ·)) [[]]

theorem listProd_nil : listProd [] = [[]] := by
  rfl

theorem listProd_cons (xs : List ℕ) (xss : List (List ℕ)) :
    listProd (xs :: xss) = xs.flatMap fun x => (listProd xss).map (x :: ·) := by
  rfl

theorem mem_listProd_iff {xss : List (List ℕ)} {v : List ℕ} :
    v ∈ listProd xss ↔
      v.length = xss.length ∧ ∀ (i : ℕ) (hi : i < xss.length), v.getD i 0 ∈ xss[i] := by
  induction xss generalizing v with
  | nil =>
    rw [listProd_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ hi => by cases hi⟩
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | cons xs rest ih =>
    rw [listProd_cons, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hmem⟩
      rw [List.mem_map] at hmem
      obtain ⟨ys, hys, rfl⟩ := hmem
      obtain ⟨hlen, hget⟩ := (ih (v := ys)).1 hys
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact hx
      | succ i =>
        have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
        exact hget i hi'
    · rintro ⟨hlen, hget⟩
      cases v with
      | nil => simp at hlen
      | cons x ys =>
        have hlen' : ys.length = rest.length := Nat.succ.inj hlen
        have hx : x ∈ xs := hget 0 (Nat.zero_lt_succ _)
        have hys : ys ∈ listProd rest := (ih (v := ys)).2 ⟨hlen', fun i hi =>
          hget (i + 1) (Nat.succ_lt_succ hi)⟩
        exact ⟨x, hx, List.mem_map.2 ⟨ys, hys, rfl⟩⟩

theorem primrec_listProd : Primrec listProd := by
  let step : List (List ℕ) → List ℕ × List (List ℕ) → List (List ℕ) :=
    fun _ p => p.1.flatMap fun x => p.2.map (x :: ·)
  have hstep : Primrec₂ step := by
    refine Primrec.list_flatMap
      (f := fun z : List (List ℕ) × List ℕ × List (List ℕ) => z.2.1)
      (g := fun z x => z.2.2.map (x :: ·))
      (Primrec.fst.comp Primrec.snd) ?_
    exact Primrec.list_map
      (f := fun w : (List (List ℕ) × List ℕ × List (List ℕ)) × ℕ => w.1.2.2)
      (g := fun w ys => w.2 :: ys)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_foldr (α := List (List ℕ)) (β := List ℕ) (σ := List (List ℕ))
    Primrec.id (Primrec.const ([[]] : List (List ℕ))) hstep).of_eq (fun _ => rfl)

theorem primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) := by
  let g : α → β × Option β → Option β := fun a x => bif p a x.1 then some x.1 else x.2
  have hg : Primrec₂ g :=
    Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have heq : ∀ a, (f a).foldr (fun x acc => g a (x, acc)) none = (f a).find? (p a) := by
    intro a
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.find?_cons, List.foldr_cons, ih, g]
      cases p a x <;> rfl
  exact (Primrec.list_foldr hf (Primrec.const (none : Option β)) hg).of_eq heq

theorem primrec_list_filter_param {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have heq : ∀ a, (f a).flatMap (fun x => bif p a x then [x] else []) = (f a).filter (p a) := by
    intro a
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.flatMap_cons, ih]
      cases p a x <;> simp
  refine (Primrec.list_flatMap hf ?_).of_eq heq
  exact Primrec.cond (hp.comp Primrec.fst Primrec.snd)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List β)))
    (Primrec.const ([] : List β))

theorem primrec_list_mem {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ∈ g a) := by
  have heq : ∀ a, (g a).any (fun y => y == f a) = decide (f a ∈ g a) := by
    intro a
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    exact ⟨fun ⟨y, hy, hyf⟩ => hyf ▸ hy, fun h => ⟨f a, h, rfl⟩⟩
  refine (Primrec.list_any hg ?_).of_eq heq
  exact Primrec.beq.comp Primrec.snd (hf.comp Primrec.fst)

theorem primrec_option_isSome {α : Type*} [Primcodable α] :
    Primrec (@Option.isSome α) := by
  have heq : ∀ o : Option α, Option.casesOn o false (fun _ => true) = o.isSome := by
    intro o; cases o <;> rfl
  exact (Primrec.option_casesOn Primrec.id (Primrec.const false)
    (Primrec₂.const true)).of_eq heq

theorem primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {d : α → β} (hf : Primrec f) (hd : Primrec d) :
    Primrec fun a => (f a).getD (d a) := by
  have heq : ∀ a, Option.casesOn (f a) (d a) (fun b => b) = (f a).getD (d a) := by
    intro a; cases f a <;> rfl
  exact (Primrec.option_casesOn hf hd Primrec₂.right).of_eq heq

/-! ### Exact Subset-Bitmask Bijection `Set (Fin N) ≃ Fin (2 ^ N)` -/

private noncomputable def setMaskAux : (n : ℕ) → (Fin n → Prop) → ℕ
  | 0, _ => 0
  | n + 1, P =>
    setMaskAux n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      @ite ℕ (P ⟨n, Nat.lt_succ_self n⟩) (Classical.propDecidable _) (2 ^ n) 0

private theorem setMaskAux_lt : ∀ (n : ℕ) (P : Fin n → Prop), setMaskAux n P < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, P => by
    have ih := setMaskAux_lt n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold setMaskAux
    classical
    rw [Nat.pow_succ, Nat.mul_two]
    split_ifs <;> omega

private theorem testBit_add_two_pow_of_lt {m n i : ℕ} (hi : i < n) :
    (m + 2 ^ n).testBit i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hi)]
  have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 ^ (n - i) := by
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have heven : 2 ^ (n - i) % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hi)
    rw [hk, Nat.pow_succ]
    omega
  rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]

private theorem testBit_add_two_pow_self {m n : ℕ} (hm : m < 2 ^ n) :
    (m + 2 ^ n).testBit n = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (m + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right m (Nat.two_pow_pos n), Nat.div_eq_of_lt hm]
  rw [hdiv]
  rfl

private theorem testBit_setMaskAux :
    ∀ (n : ℕ) (P : Fin n → Prop) (i : Fin n), (setMaskAux n P).testBit i.val = true ↔ P i
  | 0, _, i => Fin.elim0 i
  | n + 1, P, ⟨i, hi⟩ => by
    unfold setMaskAux
    classical
    have hlt := setMaskAux_lt n (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    by_cases hin : i = n
    · subst hin
      split_ifs with hp
      · simp only [testBit_add_two_pow_self hlt, true_iff]; exact hp
      · simp only [Nat.add_zero, Nat.testBit_lt_two_pow hlt, Bool.false_eq_true, false_iff]
        exact hp
    · have hi' : i < n := by omega
      have ih := testBit_setMaskAux n (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i, hi'⟩
      split_ifs
      · rw [testBit_add_two_pow_of_lt hi']; exact ih
      · rw [Nat.add_zero]; exact ih

/-- Exact bijection between subsets of `Fin N` and `N`-bit natural numbers `< 2 ^ N`. -/
noncomputable def setFinEquivBitmask (N : ℕ) : Set (Fin N) ≃ Fin (2 ^ N) where
  toFun X := ⟨setMaskAux N (fun i => i ∈ X), setMaskAux_lt N _⟩
  invFun m := {a : Fin N | m.val.testBit a.val = true}
  left_inv X := by
    ext a
    exact testBit_setMaskAux N (fun i => i ∈ X) a
  right_inv m := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    dsimp only
    by_cases hi : i < N
    · apply Bool.eq_iff_iff.2
      exact testBit_setMaskAux N (fun j : Fin N => m.val.testBit j.val = true) ⟨i, hi⟩
    · have h1 : setMaskAux N (fun j : Fin N => j ∈ {a : Fin N | m.val.testBit a.val = true}) <
          2 ^ i :=
        lt_of_lt_of_le (setMaskAux_lt N _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : m.val < 2 ^ i :=
        lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem testBit_setFinEquivBitmask (N : ℕ) (X : Set (Fin N)) (a : Fin N) :
    (setFinEquivBitmask N X).val.testBit a.val = true ↔ a ∈ X :=
  testBit_setMaskAux N (fun i => i ∈ X) a

theorem mem_setFinEquivBitmask_symm_iff (N : ℕ) (m : Fin (2 ^ N)) (a : Fin N) :
    a ∈ (setFinEquivBitmask N).symm m ↔ m.val.testBit a.val = true :=
  Iff.rfl

/-! ### Shared Process-Size and Location Helpers -/

/-- Local state-space size of process `p`, clamped to at least `1` so every local state space
is canonically nonempty. -/
def localSizeAt (numStates : List ℕ) (p : ℕ) : ℕ :=
  max (numStates.getD p 1) 1

theorem localSizeAt_eq (numStates : List ℕ) (p : ℕ) :
    localSizeAt numStates p = max (numStates.getD p 1) 1 := by
  unfold localSizeAt; rfl

theorem localSizeAt_pos (numStates : List ℕ) (p : ℕ) : 0 < localSizeAt numStates p :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)

theorem primrec_localSizeAt : Primrec₂ localSizeAt :=
  Primrec.nat_max.comp ((Primrec.list_getD 1).comp Primrec.fst Primrec.snd) (Primrec.const 1)

/-- Computable process-location membership from bitmasks `locMask : List ℕ`, falling back to
process `0` if a mask has no bits set in `0 .. k - 1` so every action has nonempty location when
`k > 0`. -/
def maskInLoc (k : ℕ) (locMask : List ℕ) (a p : ℕ) : Bool :=
  let m := locMask.getD a 1
  if (List.range k).any (fun q => m.testBit q) then
    m.testBit p
  else
    p == 0

theorem maskInLoc_eq (k : ℕ) (locMask : List ℕ) (a p : ℕ) :
    maskInLoc k locMask a p =
      if (List.range k).any (fun q => (locMask.getD a 1).testBit q) then
        (locMask.getD a 1).testBit p
      else
        p == 0 := by
  unfold maskInLoc; rfl

theorem maskInLoc_eq_testBit {k : ℕ} {locMask : List ℕ} {a p q : ℕ}
    (hq : q < k) (hbit : (locMask.getD a 1).testBit q = true) :
    maskInLoc k locMask a p = (locMask.getD a 1).testBit p := by
  unfold maskInLoc
  have hany : (List.range k).any (fun r => (locMask.getD a 1).testBit r) = true :=
    List.any_eq_true.2 ⟨q, List.mem_range.2 hq, hbit⟩
  simp only [hany, ↓reduceIte]

theorem maskInLoc_nonempty {k : ℕ} (hk : 0 < k) (locMask : List ℕ) (a : ℕ) :
    ∃ p : Fin k, maskInLoc k locMask a p.val = true := by
  unfold maskInLoc
  cases hany : (List.range k).any (fun q => (locMask.getD a 1).testBit q) with
  | true =>
    obtain ⟨q, hq_mem, hq_bit⟩ := List.any_eq_true.1 hany
    exact ⟨⟨q, List.mem_range.1 hq_mem⟩, by simp only [hany, ↓reduceIte, hq_bit]⟩
  | false =>
    exact ⟨⟨0, hk⟩, by simp only [hany, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]⟩

theorem primrec_maskInLoc (k : ℕ) :
    Primrec fun x : List ℕ × ℕ × ℕ => maskInLoc k x.1 x.2.1 x.2.2 := by
  unfold maskInLoc
  have hm : Primrec fun x : List ℕ × ℕ × ℕ => x.1.getD x.2.1 1 :=
    (Primrec.list_getD 1).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hcond : Primrec fun x : List ℕ × ℕ × ℕ =>
      (List.range k).any (fun q => (x.1.getD x.2.1 1).testBit q) :=
    Primrec.list_any (Primrec.const (List.range k))
      (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
  exact Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const true)) hcond)
    (Primrec.nat_testBit.comp hm (Primrec.snd.comp Primrec.snd))
    (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))

/-- Distributed alphabet induced by `(k, numActs, locMask)`. -/
def finDistAlphabet (k numActs : ℕ) (locMask : List ℕ) :
    DistAlphabet (Fin k) (Fin (if k = 0 then 0 else numActs)) where
  loc a := {p : Fin k | maskInLoc k locMask a.val p.val = true}
  loc_nonempty a := by
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      have hlt := a.isLt
      simp only [hk0, ↓reduceIte] at hlt
      omega
    exact maskInLoc_nonempty hk locMask a.val

theorem mem_finDistAlphabet_loc_iff {k numActs : ℕ} {locMask : List ℕ}
    (a : Fin (if k = 0 then 0 else numActs)) (p : Fin k) :
    p ∈ (finDistAlphabet k numActs locMask).loc a ↔ maskInLoc k locMask a.val p.val = true :=
  Iff.rfl

/-- Encode a global state vector `∀ p : Fin k, Fin (localSizeAt numStates p.val)` as a length-`k`
list of natural numbers. -/
def stateVec {k : ℕ} {numStates : List ℕ}
    (s : ∀ p : Fin k, Fin (localSizeAt numStates p.val)) : List ℕ :=
  (List.finRange k).map fun p => (s p).val

theorem stateVec_length {k : ℕ} {numStates : List ℕ}
    (s : ∀ p : Fin k, Fin (localSizeAt numStates p.val)) :
    (stateVec s).length = k := by
  simp only [stateVec, List.length_map, List.length_finRange]

theorem stateVec_getD {k : ℕ} {numStates : List ℕ}
    (s : ∀ p : Fin k, Fin (localSizeAt numStates p.val)) (p : Fin k) :
    (stateVec s).getD p.val 0 = (s p).val := by
  have hlt : p.val < (stateVec s).length := by rw [stateVec_length]; exact p.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [stateVec, List.getElem_map]
  have hfin : (List.finRange k)[p.val]'(by rw [List.length_finRange]; exact p.isLt) = p := by
    apply Fin.ext
    simp
  rw [hfin]

/-! ### Finite `k`-Process Deadlock-Free Safety Asynchronous Games -/

/-- Concrete finite `k`-process deterministic asynchronous automaton safety game encoding. -/
@[ext]
structure FinAsynSafetyGame (k : ℕ) where
  /-- Local state-space sizes `[|S₀|, ..., |S_{k-1}|]` (clamped to `≥ 1`). -/
  numStates : List ℕ
  /-- Number of actions `|Σ|`. -/
  numActs : ℕ
  /-- Bitmask of participating processes `loc(a)` for each action `a < numActs`. -/
  locMask : List ℕ
  /-- Environment ownership flag `isEnv(a)` for each action `a < numActs`. -/
  isEnv : List Bool
  /-- Local transition table entries `(a, srcVec, dstVec)`. -/
  transitions : List (ℕ × List ℕ × List ℕ)
  /-- Initial local state vector `[s₀(0), ..., s₀(k-1)]`. -/
  init : List ℕ
  /-- Safe global state vectors (each of length `k`). -/
  safe : List (List ℕ)

namespace FinAsynSafetyGame

/-- Canonical tuple equivalence equipping `FinAsynSafetyGame k` with a `Primcodable` instance. -/
@[expose] def equivTuple (k : ℕ) :
    FinAsynSafetyGame k ≃
      List ℕ × ℕ × List ℕ × List Bool × List (ℕ × List ℕ × List ℕ) × List ℕ × List (List ℕ) where
  toFun G := (G.numStates, G.numActs, G.locMask, G.isEnv, G.transitions, G.init, G.safe)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable (k : ℕ) : Primcodable (FinAsynSafetyGame k) :=
  Primcodable.ofEquiv _ (equivTuple k)

theorem primrec_numStates {k : ℕ} : Primrec (FinAsynSafetyGame.numStates (k := k)) :=
  Primrec.fst.comp (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_numActs {k : ℕ} : Primrec (FinAsynSafetyGame.numActs (k := k)) :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_locMask {k : ℕ} : Primrec (FinAsynSafetyGame.locMask (k := k)) :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
    (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_isEnv {k : ℕ} : Primrec (FinAsynSafetyGame.isEnv (k := k)) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_transitions {k : ℕ} : Primrec (FinAsynSafetyGame.transitions (k := k)) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_init {k : ℕ} : Primrec (FinAsynSafetyGame.init (k := k)) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp
    (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_safe {k : ℕ} : Primrec (FinAsynSafetyGame.safe (k := k)) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp
    (Primrec.of_equiv (α := _) (e := equivTuple k))

theorem primrec_mk {α : Type*} [Primcodable α] {k : ℕ}
    {fNS : α → List ℕ} {fNA : α → ℕ} {fLM : α → List ℕ} {fIE : α → List Bool}
    {fTr : α → List (ℕ × List ℕ × List ℕ)} {fIn : α → List ℕ} {fSf : α → List (List ℕ)}
    (hNS : Primrec fNS) (hNA : Primrec fNA) (hLM : Primrec fLM) (hIE : Primrec fIE)
    (hTr : Primrec fTr) (hIn : Primrec fIn) (hSf : Primrec fSf) :
    Primrec fun a =>
      (⟨fNS a, fNA a, fLM a, fIE a, fTr a, fIn a, fSf a⟩ : FinAsynSafetyGame k) :=
  (Primrec.of_equiv_symm (α := _) (e := equivTuple k)).comp
    (hNS.pair (hNA.pair (hLM.pair (hIE.pair (hTr.pair (hIn.pair hSf))))))

/-- Effective number of actions (`0` when `k = 0`, otherwise `G.numActs`). -/
@[expose] def toNumActs {k : ℕ} (G : FinAsynSafetyGame k) : ℕ :=
  if k = 0 then 0 else G.numActs

theorem toNumActs_eq {k : ℕ} (G : FinAsynSafetyGame k) :
    G.toNumActs = if k = 0 then 0 else G.numActs := rfl

/-- Distributed alphabet of `G`. -/
@[expose] def toAlpha {k : ℕ} (G : FinAsynSafetyGame k) :
    DistAlphabet (Fin k) (Fin G.toNumActs) :=
  finDistAlphabet k G.numActs G.locMask

theorem mem_toAlpha_loc_iff {k : ℕ} (G : FinAsynSafetyGame k)
    (a : Fin G.toNumActs) (p : Fin k) :
    p ∈ G.toAlpha.loc a ↔ maskInLoc k G.locMask a.val p.val = true :=
  mem_finDistAlphabet_loc_iff a p

/-- Deterministic first-matching transition lookup at raw action `a` and state vector `v`. -/
def stepEntry {k : ℕ} (G : FinAsynSafetyGame k) (a : ℕ) (v : List ℕ) :
    Option (ℕ × List ℕ × List ℕ) :=
  G.transitions.find? fun t =>
    t.1 == a &&
    (List.range k).all fun p =>
      !(maskInLoc k G.locMask a p) ||
      (t.2.1.getD p 0 == v.getD p 0 &&
       decide (t.2.2.getD p 0 < localSizeAt G.numStates p))

theorem stepEntry_eq {k : ℕ} (G : FinAsynSafetyGame k) (a : ℕ) (v : List ℕ) :
    G.stepEntry a v =
      G.transitions.find? fun t =>
        t.1 == a &&
        (List.range k).all fun p =>
          !(maskInLoc k G.locMask a p) ||
          (t.2.1.getD p 0 == v.getD p 0 &&
           decide (t.2.2.getD p 0 < localSizeAt G.numStates p)) := by
  unfold stepEntry; rfl

theorem primrec_stepEntry (k : ℕ) :
    Primrec fun x : FinAsynSafetyGame k × ℕ × List ℕ => stepEntry x.1 x.2.1 x.2.2 := by
  unfold stepEntry
  refine primrec_list_find? (primrec_transitions.comp Primrec.fst) ?_
  have hG : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ht1 : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.1 := Primrec.fst.comp Primrec.snd
  have htsrc : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have htdst : Primrec fun z : (FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.and.comp (Primrec.beq.comp ht1 ha) ?_
  refine Primrec.list_all (Primrec.const (List.range k)) ?_
  have hin : Primrec fun w :
      ((FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
      maskInLoc k w.1.1.1.locMask w.1.1.2.1 w.2 :=
    (primrec_maskInLoc k).comp
      ((primrec_locMask.comp (hG.comp Primrec.fst)).pair ((ha.comp Primrec.fst).pair Primrec.snd))
  have hsrc : Primrec fun w :
      ((FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
      w.1.2.2.1.getD w.2 0 == w.1.1.2.2.getD w.2 0 :=
    Primrec.beq.comp ((Primrec.list_getD 0).comp (htsrc.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (hv.comp Primrec.fst) Primrec.snd)
  have hdst : Primrec fun w :
      ((FinAsynSafetyGame k × ℕ × List ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
      decide (w.1.2.2.2.getD w.2 0 < localSizeAt w.1.1.1.numStates w.2) :=
    PrimrecRel.decide Primrec.nat_lt |>.comp
      ((Primrec.list_getD 0).comp (htdst.comp Primrec.fst) Primrec.snd)
      (primrec_localSizeAt.comp (primrec_numStates.comp (hG.comp Primrec.fst)) Primrec.snd)
  exact Primrec.or.comp (Primrec.not.comp hin) (Primrec.and.comp hsrc hdst)

/-- The deterministic asynchronous automaton induced by `G`. -/
@[expose] def toDAA {k : ℕ} (G : FinAsynSafetyGame k) : DAA G.toAlpha where
  LocalState p := Fin (localSizeAt G.numStates p.val)
  nonempty_local p := ⟨⟨0, localSizeAt_pos G.numStates p.val⟩⟩
  delta a sa :=
    (G.transitions.find? fun t =>
      t.1 == a.val &&
      (List.finRange k).all fun p =>
        if hp : maskInLoc k G.locMask a.val p.val = true then
          t.2.1.getD p.val 0 == (sa ⟨p, (mem_finDistAlphabet_loc_iff a p).2 hp⟩).val &&
          decide (t.2.2.getD p.val 0 < localSizeAt G.numStates p.val)
        else true).map fun t ⟨p, _⟩ =>
      ⟨t.2.2.getD p.val 0 % localSizeAt G.numStates p.val,
        Nat.mod_lt _ (localSizeAt_pos G.numStates p.val)⟩

private theorem find?_delta_eq_stepEntry {k : ℕ} (G : FinAsynSafetyGame k)
    (a : Fin G.toNumActs) (s : G.toDAA.GlobalState) :
    (G.transitions.find? fun t =>
      t.1 == a.val &&
      (List.finRange k).all fun p =>
        if hp : maskInLoc k G.locMask a.val p.val = true then
          t.2.1.getD p.val 0 ==
            (G.toDAA.restrictAct a s ⟨p, (mem_finDistAlphabet_loc_iff a p).2 hp⟩).val &&
          decide (t.2.2.getD p.val 0 < localSizeAt G.numStates p.val)
        else true) = G.stepEntry a.val (stateVec s) := by
  unfold stepEntry
  congr 1
  funext t
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_finRange, List.mem_range, true_implies]
  constructor
  · intro h p hp
    have h1 := h ⟨p, hp⟩
    by_cases hloc : maskInLoc k G.locMask a.val p = true
    · simp only [hloc, ↓reduceDIte, Bool.not_true, Bool.false_or, DAA.restrictAct_apply] at h1 ⊢
      rwa [stateVec_getD s ⟨p, hp⟩]
    · simp only [Bool.eq_false_iff.2 hloc, Bool.not_false, Bool.true_or]
  · intro h p
    have h1 := h p.val p.isLt
    by_cases hloc : maskInLoc k G.locMask a.val p.val = true
    · simp only [hloc, ↓reduceDIte, Bool.not_true, Bool.false_or, DAA.restrictAct_apply] at h1 ⊢
      rwa [stateVec_getD s p] at h1
    · exact dite_eq_right_iff.2 fun h => absurd h hloc

theorem toDAA_delta_restrictAct_eq {k : ℕ} (G : FinAsynSafetyGame k)
    (a : Fin G.toNumActs) (s : G.toDAA.GlobalState) :
    G.toDAA.delta a (G.toDAA.restrictAct a s) =
      (G.stepEntry a.val (stateVec s)).map fun t ⟨p, _⟩ =>
        ⟨t.2.2.getD p.val 0 % localSizeAt G.numStates p.val,
          Nat.mod_lt _ (localSizeAt_pos G.numStates p.val)⟩ := by
  change Option.map _ _ = _
  rw [find?_delta_eq_stepEntry]
  rfl

theorem toDAA_globalStep_eq_some_iff {k : ℕ} (G : FinAsynSafetyGame k)
    (a : Fin G.toNumActs) (s s' : G.toDAA.GlobalState) :
    G.toDAA.globalStep a s = some s' ↔
      ∃ t, G.stepEntry a.val (stateVec s) = some t ∧
        (∀ p : Fin k, maskInLoc k G.locMask a.val p.val = true →
          (s' p).val = t.2.2.getD p.val 0) ∧
        (∀ p : Fin k, maskInLoc k G.locMask a.val p.val ≠ true → s' p = s p) := by
  rw [DAA.globalStep_eq_some_iff, toDAA_delta_restrictAct_eq]
  constructor
  · rintro ⟨t', hmap, hloc_eq, hother⟩
    cases hfind : G.stepEntry a.val (stateVec s) with
    | none => rw [hfind] at hmap; cases hmap
    | some t =>
      rw [hfind, Option.map_some, Option.some.injEq] at hmap
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hpred
      refine ⟨t, rfl, fun p hp => ?_, fun p hp => hother p hp⟩
      have hlt : t.2.2.getD p.val 0 < localSizeAt G.numStates p.val := by
        rcases hpred.2 p.val p.isLt with hfalse | ⟨_, hlt⟩
        · exact absurd hp (by rw [hfalse]; decide)
        · exact hlt
      have hp' : p ∈ G.toAlpha.loc a := (mem_finDistAlphabet_loc_iff a p).2 hp
      have hval := congrArg Fin.val ((hloc_eq ⟨p, hp'⟩).trans (congrFun hmap.symm ⟨p, hp'⟩))
      dsimp only at hval
      rwa [Nat.mod_eq_of_lt hlt] at hval
  · rintro ⟨t, hfind, hloc_eq, hother⟩
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hpred
    refine ⟨G.toDAA.restrictAct a s', ?_, fun _ => (DAA.restrictAct_apply _ _ _ _).symm,
      fun p hp => hother p hp⟩
    rw [hfind, Option.map_some, Option.some.injEq]
    funext ⟨p, hp⟩
    have hp_loc : maskInLoc k G.locMask a.val p.val = true := (mem_finDistAlphabet_loc_iff a p).1 hp
    have hlt : t.2.2.getD p.val 0 < localSizeAt G.numStates p.val := by
      rcases hpred.2 p.val p.isLt with hfalse | ⟨_, hlt⟩
      · exact absurd hp_loc (by rw [hfalse]; decide)
      · exact hlt
    apply Fin.ext
    rw [DAA.restrictAct_apply]
    dsimp only
    rw [Nat.mod_eq_of_lt hlt, hloc_eq p hp_loc]

theorem toDAA_enabled_iff {k : ℕ} (G : FinAsynSafetyGame k)
    (s : G.toDAA.GlobalState) (a : Fin G.toNumActs) :
    G.toDAA.enabled s a ↔ (G.stepEntry a.val (stateVec s)).isSome = true := by
  rw [G.toDAA.enabled_iff_exists_globalStep]
  constructor
  · rintro ⟨s', hs'⟩
    obtain ⟨t, hfind, _, _⟩ := (G.toDAA_globalStep_eq_some_iff a s s').1 hs'
    rw [hfind]; rfl
  · intro hsome
    cases hfind : G.stepEntry a.val (stateVec s) with
    | none => rw [hfind] at hsome; cases hsome
    | some t =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hpred
      let s' : G.toDAA.GlobalState := fun p =>
        if maskInLoc k G.locMask a.val p.val = true then
          ⟨t.2.2.getD p.val 0 % localSizeAt G.numStates p.val,
            Nat.mod_lt _ (localSizeAt_pos G.numStates p.val)⟩
        else s p
      refine ⟨s', (G.toDAA_globalStep_eq_some_iff a s s').2 ⟨t, hfind, fun p hp => ?_,
        fun p hp => ?_⟩⟩
      · have hlt : t.2.2.getD p.val 0 < localSizeAt G.numStates p.val := by
          rcases hpred.2 p.val p.isLt with hfalse | ⟨_, hlt⟩
          · exact absurd hp (by rw [hfalse]; decide)
          · exact hlt
        simp only [s', hp, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · exact ite_eq_right_iff.2 fun h => absurd h hp

theorem toDAA_locallyEnabled_iff {k : ℕ} (G : FinAsynSafetyGame k)
    (p : Fin k) (si : G.toDAA.LocalState p) (a : Fin G.toNumActs) :
    G.toDAA.locallyEnabled p si a ↔
      (maskInLoc k G.locMask a.val p.val = true ∧
        G.transitions.any (fun t =>
          t.1 == a.val &&
          t.2.1.getD p.val 0 == si.val &&
          (List.range k).all fun q =>
            !(maskInLoc k G.locMask a.val q) ||
            (decide (t.2.1.getD q 0 < localSizeAt G.numStates q) &&
             decide (t.2.2.getD q 0 < localSizeAt G.numStates q))) = true) := by
  rw [G.toDAA.locallyEnabled_iff]
  constructor
  · rintro ⟨hp, sa, hsap, hsome⟩
    have hp_mask : maskInLoc k G.locMask a.val p.val = true :=
      (mem_finDistAlphabet_loc_iff a p).1 hp
    refine ⟨hp_mask, ?_⟩
    cases hfind : G.transitions.find? (fun t =>
        t.1 == a.val &&
        (List.finRange k).all fun q =>
          if hq : maskInLoc k G.locMask a.val q.val = true then
            t.2.1.getD q.val 0 == (sa ⟨q, (mem_finDistAlphabet_loc_iff a q).2 hq⟩).val &&
            decide (t.2.2.getD q.val 0 < localSizeAt G.numStates q.val)
          else true) with
    | none =>
      change (Option.map _ _).isSome = true at hsome
      rw [hfind] at hsome
      cases hsome
    | some t =>
      have ht_mem := List.mem_of_find?_eq_some hfind
      have ht_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
        true_implies] at ht_pred
      refine List.any_eq_true.2 ⟨t, ht_mem, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      have hp_eq := ht_pred.2 p
      simp only [hp_mask, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_eq
      refine ⟨⟨ht_pred.1, hp_eq.1.trans (congrArg Fin.val hsap)⟩, fun q hq => ?_⟩
      by_cases hqloc : maskInLoc k G.locMask a.val q = true
      · refine Or.inr ?_
        have hq_eq := ht_pred.2 ⟨q, hq⟩
        simp only [hqloc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq_eq
        exact ⟨hq_eq.1 ▸ (sa ⟨⟨q, hq⟩, (mem_finDistAlphabet_loc_iff a ⟨q, hq⟩).2 hqloc⟩).isLt,
          hq_eq.2⟩
      · exact Or.inl (Bool.eq_false_iff.2 hqloc)
  · rintro ⟨hp, hany⟩
    obtain ⟨t, ht_mem, ht_pred⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at ht_pred
    have hlt_src : ∀ q : G.toAlpha.loc a, t.2.1.getD q.1.val 0 < localSizeAt G.numStates q.1.val :=
      fun ⟨q, hq⟩ => by
        have hqm : maskInLoc k G.locMask a.val q.val = true :=
          (mem_finDistAlphabet_loc_iff a q).1 hq
        rcases ht_pred.2 q.val q.isLt with hfalse | ⟨h1, _⟩
        · exact absurd hqm (by rw [hfalse]; decide)
        · exact h1
    have hlt_dst : ∀ q : G.toAlpha.loc a, t.2.2.getD q.1.val 0 < localSizeAt G.numStates q.1.val :=
      fun ⟨q, hq⟩ => by
        have hqm : maskInLoc k G.locMask a.val q.val = true :=
          (mem_finDistAlphabet_loc_iff a q).1 hq
        rcases ht_pred.2 q.val q.isLt with hfalse | ⟨_, h2⟩
        · exact absurd hqm (by rw [hfalse]; decide)
        · exact h2
    let s : G.toDAA.GlobalState := fun q =>
      if hq : maskInLoc k G.locMask a.val q.val = true then
        ⟨t.2.1.getD q.val 0, hlt_src ⟨q, (mem_finDistAlphabet_loc_iff a q).2 hq⟩⟩
      else ⟨0, localSizeAt_pos G.numStates q.val⟩
    have hsp : s p = si := by
      apply Fin.ext
      simp only [s, hp, ↓reduceDIte, ht_pred.1.2]
    have hstep_some : (G.stepEntry a.val (stateVec s)).isSome = true := by
      unfold stepEntry
      rw [List.find?_isSome]
      refine ⟨t, ht_mem, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨ht_pred.1.1, fun q hq => ?_⟩
      by_cases hqloc : maskInLoc k G.locMask a.val q = true
      · refine Or.inr ?_
        rw [stateVec_getD s ⟨q, hq⟩]
        simp only [s, hqloc, ↓reduceDIte, true_and]
        exact hlt_dst ⟨⟨q, hq⟩, (mem_finDistAlphabet_loc_iff a ⟨q, hq⟩).2 hqloc⟩
      · exact Or.inl (Bool.eq_false_iff.2 hqloc)
    have hen : G.toDAA.enabled s a := (G.toDAA_enabled_iff s a).2 hstep_some
    have hloc_en := G.toDAA.locallyEnabled_of_enabled hen ((mem_finDistAlphabet_loc_iff a p).2 hp)
    rw [hsp] at hloc_en
    exact (G.toDAA.locallyEnabled_iff p si a).1 hloc_en

/-- Initial global state of `G`. -/
def toInit {k : ℕ} (G : FinAsynSafetyGame k) : G.toDAA.GlobalState :=
  fun p => ⟨G.init.getD p.val 0 % localSizeAt G.numStates p.val,
    Nat.mod_lt _ (localSizeAt_pos G.numStates p.val)⟩

theorem toInit_val {k : ℕ} (G : FinAsynSafetyGame k) (p : Fin k) :
    (G.toInit p).val = G.init.getD p.val 0 % localSizeAt G.numStates p.val := by
  unfold toInit
  rfl

/-- Environment action predicate of `G`. -/
def toIsEnv {k : ℕ} (G : FinAsynSafetyGame k) (a : Fin G.toNumActs) : Prop :=
  G.isEnv.getD a.val false = true

theorem toIsEnv_iff {k : ℕ} (G : FinAsynSafetyGame k) (a : Fin G.toNumActs) :
    G.toIsEnv a ↔ G.isEnv.getD a.val false = true :=
  Iff.rfl

/-- Safe global state set of `G`. -/
def toSafe {k : ℕ} (G : FinAsynSafetyGame k) : Set G.toDAA.GlobalState :=
  {s | stateVec s ∈ G.safe}

theorem mem_toSafe_iff {k : ℕ} (G : FinAsynSafetyGame k) (s : G.toDAA.GlobalState) :
    s ∈ G.toSafe ↔ stateVec s ∈ G.safe :=
  Iff.rfl

/-- Canonical deadlock-free global safety asynchronous game represented by `G`. -/
@[expose] def toAsynGame {k : ℕ} (G : FinAsynSafetyGame k) : AsynGame G.toAlpha :=
  AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe

/-- Decision problem: existence of a winning distributed strategy in finite `k`-process
deadlock-free safety asynchronous game `G`. -/
def HasWinningStrategy {k : ℕ} (G : FinAsynSafetyGame k) : Prop :=
  G.toAsynGame.HasWinningStrategy

theorem hasWinningStrategy_iff {k : ℕ} (G : FinAsynSafetyGame k) :
    G.HasWinningStrategy ↔ G.toAsynGame.HasWinningStrategy :=
  Iff.rfl

end FinAsynSafetyGame

/-! ### Finite `k`-Process Non-Deterministic ATS Global Safety Games -/

/-- Concrete finite `k`-process non-deterministic ATS global safety game encoding. -/
@[ext]
structure FinATSSafetyGame (k : ℕ) where
  /-- Local state-space sizes `[|S₀|, ..., |S_{k-1}|]` (clamped to `≥ 1`). -/
  numStates : List ℕ
  /-- Number of actions `|Σ|`. -/
  numActs : ℕ
  /-- Bitmask of participating processes `loc(a)` for each action `a < numActs`. -/
  locMask : List ℕ
  /-- Non-deterministic local transition relation entries `(a, srcVec, dstVec)`. -/
  transitions : List (ℕ × List ℕ × List ℕ)
  /-- Initial local state vector `[s₀(0), ..., s₀(k-1)]`. -/
  init : List ℕ
  /-- Safe global state vectors (each of length `k`). -/
  safe : List (List ℕ)

namespace FinATSSafetyGame

/-- Canonical tuple equivalence equipping `FinATSSafetyGame k` with a `Primcodable` instance. -/
@[expose] def equivTuple (k : ℕ) :
    FinATSSafetyGame k ≃
      List ℕ × ℕ × List ℕ × List (ℕ × List ℕ × List ℕ) × List ℕ × List (List ℕ) where
  toFun H := (H.numStates, H.numActs, H.locMask, H.transitions, H.init, H.safe)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable (k : ℕ) : Primcodable (FinATSSafetyGame k) :=
  Primcodable.ofEquiv _ (equivTuple k)

theorem primrec_mk {α : Type*} [Primcodable α] {k : ℕ}
    {fNS : α → List ℕ} {fNA : α → ℕ} {fLM : α → List ℕ}
    {fTr : α → List (ℕ × List ℕ × List ℕ)} {fIn : α → List ℕ} {fSf : α → List (List ℕ)}
    (hNS : Primrec fNS) (hNA : Primrec fNA) (hLM : Primrec fLM)
    (hTr : Primrec fTr) (hIn : Primrec fIn) (hSf : Primrec fSf) :
    Primrec fun a =>
      (⟨fNS a, fNA a, fLM a, fTr a, fIn a, fSf a⟩ : FinATSSafetyGame k) :=
  (Primrec.of_equiv_symm (α := _) (e := equivTuple k)).comp
    (hNS.pair (hNA.pair (hLM.pair (hTr.pair (hIn.pair hSf)))))

/-- Effective number of actions (`0` when `k = 0`, otherwise `H.numActs`). -/
@[expose] def toNumActs {k : ℕ} (H : FinATSSafetyGame k) : ℕ :=
  if k = 0 then 0 else H.numActs

theorem toNumActs_eq {k : ℕ} (H : FinATSSafetyGame k) :
    H.toNumActs = if k = 0 then 0 else H.numActs := rfl

/-- Distributed alphabet of `H`. -/
@[expose] def toAlpha {k : ℕ} (H : FinATSSafetyGame k) :
    DistAlphabet (Fin k) (Fin H.toNumActs) :=
  finDistAlphabet k H.numActs H.locMask

theorem mem_toAlpha_loc_iff {k : ℕ} (H : FinATSSafetyGame k)
    (a : Fin H.toNumActs) (p : Fin k) :
    p ∈ H.toAlpha.loc a ↔ maskInLoc k H.locMask a.val p.val = true :=
  mem_finDistAlphabet_loc_iff a p

/-- The non-deterministic asynchronous transition system induced by `H`. -/
@[expose] def toATS {k : ℕ} (H : FinATSSafetyGame k) : ATS H.toAlpha where
  LocalState p := Fin (localSizeAt H.numStates p.val)
  nonempty_local p := ⟨⟨0, localSizeAt_pos H.numStates p.val⟩⟩
  delta a sa sa' :=
    ∃ t ∈ H.transitions,
      t.1 = a.val ∧
      ∀ p : H.toAlpha.loc a,
        t.2.1.getD p.1.val 0 = (sa p).val ∧ t.2.2.getD p.1.val 0 = (sa' p).val

theorem toATS_globalDelta_iff {k : ℕ} (H : FinATSSafetyGame k)
    (a : Fin H.toNumActs) (s s' : H.toATS.GlobalState) :
    H.toATS.globalDelta a s s' ↔
      (∃ t ∈ H.transitions, t.1 = a.val ∧
        ∀ p : Fin k, maskInLoc k H.locMask a.val p.val = true →
          t.2.1.getD p.val 0 = (s p).val ∧ t.2.2.getD p.val 0 = (s' p).val) ∧
      (∀ p : Fin k, maskInLoc k H.locMask a.val p.val ≠ true → s p = s' p) := by
  rw [ATS.globalDelta_iff]
  constructor
  · rintro ⟨⟨t, ht, ha, hloc⟩, hother⟩
    refine ⟨⟨t, ht, ha, fun p hp => ?_⟩, fun p hp => hother p hp⟩
    have hp' : p ∈ H.toAlpha.loc a := (mem_finDistAlphabet_loc_iff a p).2 hp
    simpa only [ATS.restrictAct_apply] using hloc ⟨p, hp'⟩
  · rintro ⟨⟨t, ht, ha, hloc⟩, hother⟩
    refine ⟨⟨t, ht, ha, fun ⟨p, hp⟩ => ?_⟩, fun p hp => hother p hp⟩
    have hp' : maskInLoc k H.locMask a.val p.val = true := (mem_finDistAlphabet_loc_iff a p).1 hp
    simpa only [ATS.restrictAct_apply] using hloc p hp'

/-- Initial global state of `H`. -/
def toInit {k : ℕ} (H : FinATSSafetyGame k) : H.toATS.GlobalState :=
  fun p => ⟨H.init.getD p.val 0 % localSizeAt H.numStates p.val,
    Nat.mod_lt _ (localSizeAt_pos H.numStates p.val)⟩

theorem toInit_val {k : ℕ} (H : FinATSSafetyGame k) (p : Fin k) :
    (H.toInit p).val = H.init.getD p.val 0 % localSizeAt H.numStates p.val := by
  unfold toInit
  rfl

/-- Safe global state set of `H`. -/
def toSafe {k : ℕ} (H : FinATSSafetyGame k) : Set H.toATS.GlobalState :=
  {s | stateVec s ∈ H.safe}

theorem mem_toSafe_iff {k : ℕ} (H : FinATSSafetyGame k) (s : H.toATS.GlobalState) :
    s ∈ H.toSafe ↔ stateVec s ∈ H.safe :=
  Iff.rfl

/-- Canonical global safety ATS game represented by `H`. -/
@[expose] def toATSGame {k : ℕ} (H : FinATSSafetyGame k) : ATSGame H.toAlpha :=
  ATSGame.safety H.toATS H.toInit H.toSafe

/-- Decision problem: existence of a winning distributed strategy in finite `k`-process global
safety ATS game `H`. -/
def HasWinningStrategy {k : ℕ} (H : FinATSSafetyGame k) : Prop :=
  H.toATSGame.HasWinningStrategy

theorem hasWinningStrategy_iff {k : ℕ} (H : FinATSSafetyGame k) :
    H.HasWinningStrategy ↔ H.toATSGame.HasWinningStrategy :=
  Iff.rfl

end FinATSSafetyGame

end

end Papers.arxiv_2410_04420
