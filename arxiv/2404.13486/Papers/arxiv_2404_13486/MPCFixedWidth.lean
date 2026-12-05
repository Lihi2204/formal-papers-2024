module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2404_13486.MPCScaling

import Mathlib.Tactic.Linarith

/-!
# Fixed-Width `Fin (2 ^ w)` MPC Word Vectors, State Saving, Sorting, and Searching

This module provides the fixed-width `Fin (2 ^ w)` word-vector representation `WVec w k`, the
state-preserving wrapper `MPCProtocol.withSaved`, and fixed-width `Fin (2 ^ w)` compilations of
ColumnSort (`fwSortWVec`) and offline rank searching (`fwSearchWVec`). Paired with
`MPCFixedScan.lean`, these primitives let Section 3 and Section 4 compose protocols directly inside
`MPCProtocol m (Fin (2 ^ w))`.

## Main definitions

- `WVec w k`: length-`k` vector of `w`-bit words `Fin (2 ^ w)` with lexicographic `LinearOrder`.
- `packPair`, `unpackPair`, `MPCProtocol.withSaved`: length-prefixed state-preserving wrapper on
  `MPCProtocol m (Fin (2 ^ w))`.
- `fwSortWVec`: fixed-width ColumnSort on `WVec w k`.
- `fwSearchWVec`: fixed-width offline rank search on `WVec w k`.

## Main results

- `MPCProtocol.withSaved_run_and_space`
- `fwSortWVec_correct_and_space`
- `fwSearchWVec_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section WordVectors

/-- Length-`k` vector of `w`-bit words `Fin (2 ^ w)`. -/
@[ext]
structure WVec (w k : ℕ) where
  /-- Underlying length-`k` list of words. -/
  toList : List (Fin (2 ^ w))
  /-- Exact length invariant. -/
  hlen : toList.length = k

/-- Construct a `WVec w k` from a function `Fin k → Fin (2 ^ w)`. -/
def WVec.ofFn {w k : ℕ} (f : Fin k → Fin (2 ^ w)) : WVec w k :=
  ⟨List.ofFn f, List.length_ofFn⟩

/-- Read coordinate `i : Fin k` of `v : WVec w k`. -/
def WVec.get {w k : ℕ} (v : WVec w k) (i : Fin k) : Fin (2 ^ w) :=
  v.toList[i.val]'(by rw [v.hlen]; exact i.isLt)

/-- Total length-checked decoder from `List (Fin (2 ^ w))` to `Option (WVec w k)`. -/
def WVec.ofList? {w : ℕ} (k : ℕ) (l : List (Fin (2 ^ w))) : Option (WVec w k) :=
  if h : l.length = k then some ⟨l, h⟩ else none

/-- Decoding `v.toList` recovers `some v`. -/
theorem WVec.ofList?_toList {w k : ℕ} (v : WVec w k) :
    WVec.ofList? k v.toList = some v := by
  unfold WVec.ofList?
  simp [v.hlen]

/-- All-zero `WVec w k`. -/
def WVec.zero (w k : ℕ) : WVec w k :=
  ⟨List.replicate k (encodeNatWord w 0), List.length_replicate⟩

/-- Two-word vector constructor. -/
def wvec2 {w : ℕ} (a b : Fin (2 ^ w)) : WVec w 2 := ⟨[a, b], rfl⟩

/-- Three-word vector constructor. -/
def wvec3 {w : ℕ} (a b c : Fin (2 ^ w)) : WVec w 3 := ⟨[a, b, c], rfl⟩

/-- Four-word vector constructor. -/
def wvec4 {w : ℕ} (a b c d : Fin (2 ^ w)) : WVec w 4 := ⟨[a, b, c, d], rfl⟩

/-- Five-word vector constructor. -/
def wvec5 {w : ℕ} (a b c d e : Fin (2 ^ w)) : WVec w 5 := ⟨[a, b, c, d, e], rfl⟩

/-- Six-word vector constructor. -/
def wvec6 {w : ℕ} (a b c d e f : Fin (2 ^ w)) : WVec w 6 := ⟨[a, b, c, d, e, f], rfl⟩

/-- Prepend one word to `WVec w k`. -/
def WVec.cons {w k : ℕ} (a : Fin (2 ^ w)) (v : WVec w k) : WVec w (k + 1) :=
  ⟨a :: v.toList, by simp [v.hlen]⟩

/-- Append two `WVec`s. -/
def WVec.append {w k₁ k₂ : ℕ} (v₁ : WVec w k₁) (v₂ : WVec w k₂) : WVec w (k₁ + k₂) :=
  ⟨v₁.toList ++ v₂.toList, by simp [v₁.hlen, v₂.hlen]⟩

/-- Underlying list of `wvec2 a b`. -/
theorem wvec2_toList {w : ℕ} (a b : Fin (2 ^ w)) : (wvec2 a b).toList = [a, b] := by rfl

/-- Underlying list of `wvec3 a b c`. -/
theorem wvec3_toList {w : ℕ} (a b c : Fin (2 ^ w)) : (wvec3 a b c).toList = [a, b, c] := by rfl

/-- Underlying list of `wvec4 a b c d`. -/
theorem wvec4_toList {w : ℕ} (a b c d : Fin (2 ^ w)) :
    (wvec4 a b c d).toList = [a, b, c, d] := by rfl

/-- Underlying list of `wvec5 a b c d e`. -/
theorem wvec5_toList {w : ℕ} (a b c d e : Fin (2 ^ w)) :
    (wvec5 a b c d e).toList = [a, b, c, d, e] := by rfl

/-- Underlying list of `wvec6 a b c d e f`. -/
theorem wvec6_toList {w : ℕ} (a b c d e f : Fin (2 ^ w)) :
    (wvec6 a b c d e f).toList = [a, b, c, d, e, f] := by rfl

/-- Underlying list of `WVec.cons a v`. -/
theorem WVec.cons_toList {w k : ℕ} (a : Fin (2 ^ w)) (v : WVec w k) :
    (WVec.cons a v).toList = a :: v.toList := by rfl

/-- Underlying list of `WVec.append v₁ v₂`. -/
theorem WVec.append_toList {w k₁ k₂ : ℕ} (v₁ : WVec w k₁) (v₂ : WVec w k₂) :
    (WVec.append v₁ v₂).toList = v₁.toList ++ v₂.toList := by rfl

/-- Lexicographic `LinearOrder` on `WVec w k` lifted from `List (Fin (2 ^ w))`. -/
instance instLinearOrderWVec (w k : ℕ) : LinearOrder (WVec w k) :=
  LinearOrder.lift' WVec.toList (fun _ _ h ↦ WVec.ext h)

/-- Strict lexicographic comparison on `WVec w k`. -/
theorem WVec.lt_iff {w k : ℕ} (v₁ v₂ : WVec w k) :
    v₁ < v₂ ↔ List.Lex (· < ·) v₁.toList v₂.toList := by
  change v₁.toList < v₂.toList ↔ _
  exact List.lt_iff_lex_lt v₁.toList v₂.toList

/-- Non-strict lexicographic comparison on `WVec w k`. -/
theorem WVec.le_iff {w k : ℕ} (v₁ v₂ : WVec w k) :
    v₁ ≤ v₂ ↔ v₁ < v₂ ∨ v₁ = v₂ :=
  le_iff_lt_or_eq

/-- Strict comparison of `WVec.cons`. -/
theorem WVec.cons_lt_iff {w k : ℕ} (a₁ a₂ : Fin (2 ^ w)) (v₁ v₂ : WVec w k) :
    WVec.cons a₁ v₁ < WVec.cons a₂ v₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ v₁ < v₂) := by
  rw [WVec.lt_iff, WVec.lt_iff]
  change List.Lex (· < ·) (a₁ :: v₁.toList) (a₂ :: v₂.toList) ↔ _
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htl => exact Or.inr ⟨rfl, htl⟩
  · rintro (hlt | ⟨rfl, htl⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons htl

/-- Strict comparison of `wvec2` matches `Lex (ℕ × ℕ)`. -/
theorem wvec2_lt_iff {w : ℕ} (a₁ b₁ a₂ b₂ : Fin (2 ^ w)) :
    wvec2 a₁ b₁ < wvec2 a₂ b₂ ↔ toLex (a₁.val, b₁.val) < toLex (a₂.val, b₂.val) := by
  rw [WVec.lt_iff, Prod.Lex.lt_iff]
  simp only [wvec2, ofLex_toLex]
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htl =>
      cases htl with
      | rel hlt2 => exact Or.inr ⟨rfl, hlt2⟩
      | cons hnil => cases hnil
  · rintro (hlt | ⟨heq, hlt2⟩)
    · exact List.Lex.rel hlt
    · have ha : a₁ = a₂ := Fin.ext heq
      subst ha; exact List.Lex.cons (List.Lex.rel hlt2)

/-- Strict comparison of `wvec3` matches `Lex (ℕ × Lex (ℕ × ℕ))`. -/
theorem wvec3_lt_iff {w : ℕ} (a₁ b₁ c₁ a₂ b₂ c₂ : Fin (2 ^ w)) :
    wvec3 a₁ b₁ c₁ < wvec3 a₂ b₂ c₂ ↔
      toLex (a₁.val, toLex (b₁.val, c₁.val)) < toLex (a₂.val, toLex (b₂.val, c₂.val)) := by
  rw [WVec.lt_iff, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  simp only [wvec3, ofLex_toLex]
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htl =>
      cases htl with
      | rel hlt2 => exact Or.inr ⟨rfl, Or.inl hlt2⟩
      | cons htl2 =>
        cases htl2 with
        | rel hlt3 => exact Or.inr ⟨rfl, Or.inr ⟨rfl, hlt3⟩⟩
        | cons hnil => cases hnil
  · rintro (hlt | ⟨heq, hlt2 | ⟨heq2, hlt3⟩⟩)
    · exact List.Lex.rel hlt
    · have ha : a₁ = a₂ := Fin.ext heq; subst ha
      exact List.Lex.cons (List.Lex.rel hlt2)
    · have ha : a₁ = a₂ := Fin.ext heq; subst ha
      have hb : b₁ = b₂ := Fin.ext heq2; subst hb
      exact List.Lex.cons (List.Lex.cons (List.Lex.rel hlt3))

/-- Non-strict comparison of `wvec3` matches `Lex (ℕ × Lex (ℕ × ℕ))`. -/
theorem wvec3_le_iff {w : ℕ} (a₁ b₁ c₁ a₂ b₂ c₂ : Fin (2 ^ w)) :
    wvec3 a₁ b₁ c₁ ≤ wvec3 a₂ b₂ c₂ ↔
      toLex (a₁.val, toLex (b₁.val, c₁.val)) ≤ toLex (a₂.val, toLex (b₂.val, c₂.val)) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, wvec3_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have hL : (wvec3 a₁ b₁ c₁).toList = (wvec3 a₂ b₂ c₂).toList := congrArg WVec.toList h
      simp only [wvec3, List.cons.injEq, and_true] at hL
      rcases hL with ⟨rfl, rfl, rfl⟩; rfl
  · rintro (h | h)
    · exact Or.inl h
    · right
      have h' : (a₁.val, toLex (b₁.val, c₁.val)) = (a₂.val, toLex (b₂.val, c₂.val)) :=
        toLex.injective h
      have h1 : a₁.val = a₂.val := congrArg Prod.fst h'
      have h23 : (b₁.val, c₁.val) = (b₂.val, c₂.val) := toLex.injective (congrArg Prod.snd h')
      rw [Fin.ext h1, Fin.ext (congrArg Prod.fst h23), Fin.ext (congrArg Prod.snd h23)]

/-- Length of `(l.flatMap WVec.toList)` equals `k * l.length`. -/
theorem length_flatMap_wvec {w k : ℕ} (l : List (WVec w k)) :
    (l.flatMap WVec.toList).length = k * l.length := by
  induction l with
  | nil => simp
  | cons v t ih => simp [v.hlen, ih]; ring

/-- Helper: `decodeStream` of `l.flatMap WVec.toList` using `WVec.ofList? k` recovers `l`. -/
theorem decodeStream_wvec {w k : ℕ} (hk : 0 < k) (l : List (WVec w k)) :
    decodeStream k hk (WVec.ofList? k) (l.flatMap WVec.toList) = l :=
  decodeStream_flatMap_enc_of_good k hk (fun _ ↦ True) WVec.toList (WVec.ofList? k)
    (fun v ↦ v.hlen) (fun v _ ↦ WVec.ofList?_toList v) l (fun _ _ ↦ trivial)

end WordVectors

section WithSavedCombinator

/-- Length-prefixed concatenation of two `Fin (2 ^ w)` streams. -/
def packPair (w : ℕ) (active saved : List (Fin (2 ^ w))) : List (Fin (2 ^ w)) :=
  encodeNatWord w active.length :: (active ++ saved)

/-- Length-prefixed split recovering `(active, saved)` from `packPair w active saved`. -/
def unpackPair {w : ℕ} : List (Fin (2 ^ w)) → List (Fin (2 ^ w)) × List (Fin (2 ^ w))
  | [] => ([], [])
  | len :: rest => (rest.take len.val, rest.drop len.val)

/-- Length of `packPair w active saved` equals `1 + active.length + saved.length`. -/
theorem packPair_length (w : ℕ) (active saved : List (Fin (2 ^ w))) :
    (packPair w active saved).length = 1 + active.length + saved.length := by
  simp [packPair]; omega

/-- `unpackPair (packPair w active saved) = (active, saved)` whenever `active.length < 2 ^ w`. -/
theorem unpackPair_packPair {w : ℕ} {active saved : List (Fin (2 ^ w))}
    (h : active.length < 2 ^ w) :
    unpackPair (packPair w active saved) = (active, saved) := by
  simp only [packPair, unpackPair, encodeNatWord_val h]
  exact Prod.ext List.take_left List.drop_left

private def tagEnc (w : ℕ) : (Fin (2 ^ w) ⊕ Fin (2 ^ w)) → List (Fin (2 ^ w))
  | Sum.inl x => [encodeNatWord w 0, x]
  | Sum.inr y => [encodeNatWord w 1, y]

private def tagDec (w : ℕ) : List (Fin (2 ^ w)) → Option (Fin (2 ^ w) ⊕ Fin (2 ^ w))
  | [t, x] => if t.val = 0 then some (Sum.inl x) else if t.val = 1 then some (Sum.inr x) else none
  | _ => none

private lemma tagEnc_length (w : ℕ) (z : Fin (2 ^ w) ⊕ Fin (2 ^ w)) :
    (tagEnc w z).length = 2 := by
  cases z <;> rfl

private lemma tagDec_tagEnc {w : ℕ} (h1 : 1 < 2 ^ w) (z : Fin (2 ^ w) ⊕ Fin (2 ^ w)) :
    tagDec w (tagEnc w z) = some z := by
  cases z with
  | inl x => simp only [tagEnc, tagDec, encodeNatWord_val (by omega : 0 < 2 ^ w), ↓reduceIte]
  | inr y => simp only [tagEnc, tagDec, encodeNatWord_val h1,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]

/-- Run `P : MPCProtocol m (Fin (2 ^ w))` for `R` rounds on the `active` component of
`packPair w active saved`, preserving `saved` untouched on every machine, in `R + 2` rounds. -/
def MPCProtocol.withSaved {m w : ℕ} (P : MPCProtocol m (Fin (2 ^ w))) (R : ℕ) :
    MPCProtocol m (Fin (2 ^ w)) :=
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (a, b) := unpackPair mem
    (a.map Sum.inl ++ b.map Sum.inr).flatMap (tagEnc w)
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (P.liftLeft (B := Fin (2 ^ w))).compileFixed 2 (by omega) (tagEnc w) (tagDec w)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let dec := decodeStream 2 (by omega) (tagDec w) mem
    packPair w (leftItems dec) (rightItems dec)
  pre.seq 1 (core.seq R post)

/-- Correctness and space bound for `MPCProtocol.withSaved`. -/
theorem MPCProtocol.withSaved_run_and_space {m w R sP sS : ℕ}
    (h1 : 1 < 2 ^ w) (hsP : sP < 2 ^ w)
    {P : MPCProtocol m (Fin (2 ^ w))}
    {active saved : Fin m → List (Fin (2 ^ w))}
    (hP : P.RespectsSpace active R sP)
    (hS : ∀ u, (saved u).length ≤ sS) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (active u) (saved u)
    (∀ u : Fin m, (P.withSaved R).run init (R + 2) u = packPair w (P.run active R u) (saved u)) ∧
    (P.withSaved R).RespectsSpace init (R + 2) (2 * (sP + sS) + 1) := by
  intro init
  have hP' := (MPCProtocol.respectsSpace_iff ..).mp hP
  let initSum : Fin m → List (Fin (2 ^ w) ⊕ Fin (2 ^ w)) :=
    fun u ↦ (active u).map Sum.inl ++ (saved u).map Sum.inr
  have hleft_init : ∀ u, leftItems (initSum u) = active u := fun u ↦ by
    dsimp only [initSum]
    rw [leftItems_append, leftItems_map_inl, leftItems_map_inr, List.append_nil]
  have hright_init : ∀ u, rightItems (initSum u) = saved u := fun u ↦ by
    dsimp only [initSum]
    rw [rightItems_append, rightItems_map_inl, rightItems_map_inr, List.nil_append]
  have hlen2 : ∀ l : List (Fin (2 ^ w) ⊕ Fin (2 ^ w)),
      (l.flatMap (tagEnc w)).length = 2 * l.length := fun l ↦ by
    induction l with | nil => simp | cons z t ih => simp [tagEnc_length, ih]; omega
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (a, b) := unpackPair mem
    (a.map Sum.inl ++ b.map Sum.inr).flatMap (tagEnc w)
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (P.liftLeft (B := Fin (2 ^ w))).compileFixed 2 (by omega) (tagEnc w) (tagDec w)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let dec := decodeStream 2 (by omega) (tagDec w) mem
    packPair w (leftItems dec) (rightItems dec)
  have hpre_run : pre.run init 1 = fun u ↦ (initSum u).flatMap (tagEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]
    have ha_lt : (active u).length < 2 ^ w := lt_of_le_of_lt (hP'.1 u) hsP
    dsimp only [init]
    rw [unpackPair_packPair ha_lt]
  have hpre_sp : pre.RespectsSpace init 1 (2 * (sP + sS) + 1) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, packPair]; simp only [List.length_cons, List.length_append]
        have := hP'.1 u; have := hS u; omega)
      (fun u ↦ by
        have ha_lt : (active u).length < 2 ^ w := lt_of_le_of_lt (hP'.1 u) hsP
        dsimp only [init]
        rw [unpackPair_packPair ha_lt]
        dsimp only []
        rw [hlen2, List.length_append, List.length_map, List.length_map]
        have := hP'.1 u; have := hS u; omega)
  have hlift_sp : (P.liftLeft (B := Fin (2 ^ w))).RespectsSpace initSum R (sP + sS) :=
    MPCProtocol.respectsSpace_liftLeft
      (by
        have hfn : (fun u ↦ leftItems (initSum u)) = active := funext hleft_init
        rw [hfn]; exact hP)
      (fun u ↦ by rw [hright_init u]; exact hS u)
  have hlift_sp' := (MPCProtocol.respectsSpace_iff ..).mp hlift_sp
  have hcore_run : core.run (fun u ↦ (initSum u).flatMap (tagEnc w)) R =
      fun u ↦ ((P.liftLeft (B := Fin (2 ^ w))).run initSum R u).flatMap (tagEnc w) :=
    MPCProtocol.compileFixed_run_of_good 2 (by omega) (fun _ ↦ True) (tagEnc w) (tagDec w)
      (tagEnc_length w) (fun z _ ↦ tagDec_tagEnc h1 z)
      (P.liftLeft (B := Fin (2 ^ w))) initSum R (fun _ _ _ ↦ trivial)
      (fun _ _ _ _ _ ↦ trivial) R le_rfl
  have hcore_sp : core.RespectsSpace (fun u ↦ (initSum u).flatMap (tagEnc w)) R
      (2 * (sP + sS) + 1) :=
    MPCProtocol.respectsSpace_mono
      (MPCProtocol.compileFixed_respectsSpace_of_good 2 (by omega) (fun _ ↦ True)
        (tagEnc w) (tagDec w) (tagEnc_length w) (fun z _ ↦ tagDec_tagEnc h1 z) hlift_sp
        (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial))
      (by omega)
  have hpost_run : post.run
      (fun u ↦ ((P.liftLeft (B := Fin (2 ^ w))).run initSum R u).flatMap (tagEnc w)) 1 =
      fun u ↦ packPair w (P.run active R u) (saved u) := by
    funext u; rw [MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 2 (by omega) (fun _ ↦ True) (tagEnc w) (tagDec w)
      (tagEnc_length w) (fun z _ ↦ tagDec_tagEnc h1 z) _ (fun _ _ ↦ trivial)]
    have hlr := MPCProtocol.run_liftLeft P initSum R u
    have hfn : (fun v ↦ leftItems (initSum v)) = active := funext hleft_init
    dsimp only []
    rw [hlr.1, hlr.2, hfn, hright_init u]
  have hpost_sp : post.RespectsSpace
      (fun u ↦ ((P.liftLeft (B := Fin (2 ^ w))).run initSum R u).flatMap (tagEnc w)) 1
      (2 * (sP + sS) + 1) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen2]
        have := hlift_sp'.2.2 R le_rfl u; omega)
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 2 (by omega) (fun _ ↦ True) (tagEnc w) (tagDec w)
          (tagEnc_length w) (fun z _ ↦ tagDec_tagEnc h1 z) _ (fun _ _ ↦ trivial)]
        have hlr := MPCProtocol.run_liftLeft P initSum R u
        have hfn : (fun v ↦ leftItems (initSum v)) = active := funext hleft_init
        dsimp only []
        rw [hlr.1, hlr.2, hfn, hright_init u]
        dsimp only [packPair]; simp only [List.length_cons, List.length_append]
        have := hP'.2.2 R le_rfl u; have := hS u; omega)
  have hRsplit : R + 2 = 1 + (R + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold MPCProtocol.withSaved
    change (pre.seq 1 (core.seq R post)).run init (1 + (R + 1)) u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, hpost_run]
  · rw [hRsplit]; unfold MPCProtocol.withSaved
    change (pre.seq 1 (core.seq R post)).RespectsSpace init (1 + (R + 1)) (2 * (sP + sS) + 1)
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    exact hpost_sp

end WithSavedCombinator

section FixedWidthSort

private def wSortEnc {w k : ℕ} : (ℕ × WithTop (WVec w k)) → List (Fin (2 ^ w))
  | (off, WithTop.some v) => encodeNatWord w 0 :: encodeNatWord w off :: v.toList
  | (off, ⊤) => encodeNatWord w 1 :: encodeNatWord w off :: (WVec.zero w k).toList

private def wSortDec (w k : ℕ) : List (Fin (2 ^ w)) → Option (ℕ × WithTop (WVec w k))
  | t :: off :: rest =>
      if t.val = 0 then (WVec.ofList? k rest).map fun v ↦ (off.val, WithTop.some v)
      else if t.val = 1 then if rest.length = k then some (off.val, ⊤) else none
      else none
  | _ => none

private lemma wSortEnc_length (w k : ℕ) (p : ℕ × WithTop (WVec w k)) :
    (wSortEnc (w := w) (k := k) p).length = k + 2 := by
  cases p with | mk _ x => cases x with
  | top => simp [wSortEnc, WVec.zero]
  | coe v => simp [wSortEnc, v.hlen]

private lemma wSortDec_wSortEnc {w k b_sort : ℕ} (h1 : 1 < 2 ^ w) (hb : b_sort < 2 ^ w)
    (p : ℕ × WithTop (WVec w k)) (hp : p.1 < b_sort) :
    wSortDec w k (wSortEnc p) = some p := by
  cases p with
  | mk off x =>
    cases x with
    | top =>
      simp only [wSortEnc, wSortDec, encodeNatWord_val h1, encodeNatWord_val (lt_trans hp hb),
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, WVec.zero, List.length_replicate]
    | coe v =>
      simp only [wSortEnc, wSortDec, encodeNatWord_val (by omega : 0 < 2 ^ w),
        encodeNatWord_val (lt_trans hp hb), ↓reduceIte, WVec.ofList?_toList, Option.map_some]

/-- Fixed-width ColumnSort protocol on `WVec w k` operating purely over `Fin (2 ^ w)`. -/
def fwSortWVec (k b_sort w : ℕ) (hk : 0 < k) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let pre : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream k hk (WVec.ofList? k) mem).flatMap fun v ↦ wSortEnc (0, WithTop.some v)
  let core : MPCProtocol cs.prod (Fin (2 ^ w)) :=
    (mpcSortArrayProto (α := WVec w k) b_sort cs hcs1).compileFixed (k + 2) (by omega)
      wSortEnc (wSortDec w k)
  let post : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    ((decodeStream (k + 2) (by omega) (wSortDec w k) mem).filterMap fun p ↦
      match p with | (_, WithTop.some v) => some v | (_, ⊤) => none).flatMap WVec.toList
  pre.seq 1 (core.seq (colSortRounds cs.length + 2) post)

/-- Correctness and space bound for `fwSortWVec`. -/
theorem fwSortWVec_correct_and_space {k b_sort w : ℕ} (hk : 0 < k) (hbs : 0 < b_sort)
    (h2bs : 2 ∣ b_sort) (h1 : 1 < 2 ^ w) (hb_w : b_sort < 2 ^ w)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b_sort)
    (xs : Fin cs.prod → List (WVec w k)) (hxs : ∀ u, (xs u).length ≤ b_sort) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦ (xs u).flatMap WVec.toList
    let sorted := ((List.finRange cs.prod).flatMap xs).mergeSort (fun x y ↦ decide (x ≤ y))
    let R := colSortRounds cs.length + 4
    (∀ u : Fin cs.prod,
      (fwSortWVec k b_sort w hk cs hcs1).run init R u =
        (distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).flatMap WVec.toList) ∧
    (fwSortWVec k b_sort w hk cs hcs1).RespectsSpace init R ((k + 2) * b_sort) := by
  intro hcs1 init sorted R
  let initMsg : Fin cs.prod → List (ℕ × WithTop (WVec w k)) :=
    fun u ↦ (xs u).map fun v ↦ (0, WithTop.some v)
  have hlen : ∀ l : List (ℕ × WithTop (WVec w k)),
      (l.flatMap (wSortEnc (w := w) (k := k))).length = (k + 2) * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [wSortEnc_length, ih]; ring
  let pre : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream k hk (WVec.ofList? k) mem).flatMap fun v ↦ wSortEnc (0, WithTop.some v)
  let core : MPCProtocol cs.prod (Fin (2 ^ w)) :=
    (mpcSortArrayProto (α := WVec w k) b_sort cs hcs1).compileFixed (k + 2) (by omega)
      wSortEnc (wSortDec w k)
  let post : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    ((decodeStream (k + 2) (by omega) (wSortDec w k) mem).filterMap fun p ↦
      match p with | (_, WithTop.some v) => some v | (_, ⊤) => none).flatMap WVec.toList
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap wSortEnc := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, initMsg]
    rw [decodeStream_wvec hk, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 ((k + 2) * b_sort) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; rw [length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left k (hxs u)) (Nat.mul_le_mul_right b_sort (by omega)))
      (fun u ↦ by
        dsimp only [init]; rw [decodeStream_wvec hk, ← List.flatMap_map
          (f := fun v ↦ (0, WithTop.some v)), hlen, List.length_map]
        exact Nat.mul_le_mul_left (k + 2) (hxs u))
  have hsort := mpcSortArrayProto_correct_and_space hbs h2bs cs hcs xs hxs
  have hpg := mpcSortArrayProto_preservesGood hbs h2bs cs hcs xs hxs
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap wSortEnc) (colSortRounds cs.length + 2) =
      fun u ↦ ((distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
        fun a ↦ (0, WithTop.some a)).flatMap wSortEnc := by
    have hr := MPCProtocol.compileFixed_run_of_good (k + 2) (by omega)
      (fun p : ℕ × WithTop (WVec w k) ↦ p.1 < b_sort) wSortEnc (wSortDec w k)
      (wSortEnc_length w k) (fun p hp ↦ wSortDec_wSortEnc h1 hb_w p hp)
      (mpcSortArrayProto (α := WVec w k) b_sort cs hcs1) initMsg (colSortRounds cs.length + 2)
      ((MPCProtocol.preservesGood_iff ..).mp hpg).1 ((MPCProtocol.preservesGood_iff ..).mp hpg).2
      (colSortRounds cs.length + 2) le_rfl
    rw [hr]; funext u; exact congrArg _ (hsort.1 u)
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap wSortEnc)
      (colSortRounds cs.length + 2) ((k + 2) * b_sort) :=
    MPCProtocol.compileFixed_respectsSpace_of_good (k + 2) (by omega)
      (fun p : ℕ × WithTop (WVec w k) ↦ p.1 < b_sort) wSortEnc (wSortDec w k)
      (wSortEnc_length w k) (fun p hp ↦ wSortDec_wSortEnc h1 hb_w p hp) hsort.2
      ((MPCProtocol.preservesGood_iff ..).mp hpg).1 ((MPCProtocol.preservesGood_iff ..).mp hpg).2
  have hfm : ∀ l : List (WVec w k),
      ((l.map fun v ↦ (0, WithTop.some v)).filterMap fun p ↦
        match p with | (_, WithTop.some v) => some v | (_, ⊤) => none) = l := fun l ↦ by
    induction l with | nil => rfl | cons v t ih => simp [ih]
  have hpost_run : post.run
      (fun u ↦ ((distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
        fun a ↦ (0, WithTop.some a)).flatMap wSortEnc) 1 =
      fun u ↦ (distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).flatMap
        WVec.toList := by
    funext u; rw [MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good (k + 2) (by omega)
      (fun p : ℕ × WithTop (WVec w k) ↦ p.1 < b_sort) wSortEnc (wSortDec w k)
      (wSortEnc_length w k) (fun p hp ↦ wSortDec_wSortEnc h1 hb_w p hp) _
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hbs), hfm]
  have hpost_sp : post.RespectsSpace
      (fun u ↦ ((distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
        fun a ↦ (0, WithTop.some a)).flatMap wSortEnc) 1 ((k + 2) * b_sort) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen, List.length_map]
        exact Nat.mul_le_mul_left (k + 2) (distArray_length_le hbs _ u))
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good (k + 2) (by omega)
          (fun p : ℕ × WithTop (WVec w k) ↦ p.1 < b_sort) wSortEnc (wSortDec w k)
          (wSortEnc_length w k) (fun p hp ↦ wSortDec_wSortEnc h1 hb_w p hp) _
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hbs), hfm,
          length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left k (distArray_length_le hbs _ u))
          (Nat.mul_le_mul_right b_sort (by omega)))
  have hRsplit : R = 1 + ((colSortRounds cs.length + 2) + 1) := by dsimp only [R]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold fwSortWVec
    change (pre.seq 1 (core.seq (colSortRounds cs.length + 2) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, hpost_run]
  · rw [hRsplit]; unfold fwSortWVec
    change (pre.seq 1 (core.seq (colSortRounds cs.length + 2) post)).RespectsSpace init _ _
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    exact hpost_sp

end FixedWidthSort

section FixedWidthSearch

private def wSearchEnc {w k NIdx M : ℕ} :
    SearchMsg (WVec w k) NIdx M → List (Fin (2 ^ w))
  | SearchMsg.inArr a =>
      encodeNatWord w 0 :: encodeNatWord w 0 :: encodeNatWord w 0 :: encodeNatWord w 0 :: a.toList
  | SearchMsg.inQry q =>
      encodeNatWord w 1 :: encodeNatWord w 0 :: encodeNatWord w 0 :: encodeNatWord w 0 :: q.toList
  | SearchMsg.sort (off, ⊤) =>
      encodeNatWord w 2 :: encodeNatWord w off :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (WVec.zero w k).toList
  | SearchMsg.sort (off, WithTop.some key) =>
      encodeNatWord w 3 :: encodeNatWord w off ::
        encodeNatWord w (if (ofLex (ofLex key).2).1 then 1 else 0) ::
        encodeNatWord w (ofLex (ofLex key).2).2.val :: (ofLex key).1.toList
  | SearchMsg.scan (Sum.inl (Sum.inl (lv, cid, v))) =>
      encodeNatWord w 4 :: encodeNatWord w lv :: encodeNatWord w cid :: encodeNatWord w v.val ::
        (WVec.zero w k).toList
  | SearchMsg.scan (Sum.inl (Sum.inr (lv, v))) =>
      encodeNatWord w 5 :: encodeNatWord w lv :: encodeNatWord w 0 :: encodeNatWord w v.val ::
        (WVec.zero w k).toList
  | SearchMsg.scan (Sum.inr (a, b)) =>
      encodeNatWord w 6 :: encodeNatWord w a.val :: encodeNatWord w b.val :: encodeNatWord w 0 ::
        (WVec.zero w k).toList
  | SearchMsg.tag isArr idx =>
      encodeNatWord w 7 :: encodeNatWord w (if isArr then 1 else 0) :: encodeNatWord w idx.val ::
        encodeNatWord w 0 :: (WVec.zero w k).toList
  | SearchMsg.routed off r =>
      encodeNatWord w 8 :: encodeNatWord w off :: encodeNatWord w r.val :: encodeNatWord w 0 ::
        (WVec.zero w k).toList
  | SearchMsg.outRank r =>
      encodeNatWord w 9 :: encodeNatWord w r.val :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (WVec.zero w k).toList

private def wSearchDec (w k NIdx M : ℕ) :
    List (Fin (2 ^ w)) → Option (SearchMsg (WVec w k) NIdx M)
  | t :: a :: b :: c :: rest =>
      if t.val = 0 then (WVec.ofList? k rest).map SearchMsg.inArr
      else if t.val = 1 then (WVec.ofList? k rest).map SearchMsg.inQry
      else if t.val = 2 then if rest.length = k then some (SearchMsg.sort (a.val, ⊤)) else none
      else if t.val = 3 then
        if h : c.val < NIdx then
          (WVec.ofList? k rest).map fun kv ↦
            SearchMsg.sort (a.val, WithTop.some
              (toLex (kv, toLex (decide (b.val = 1), ⟨c.val, h⟩))))
        else none
      else if t.val = 4 then
        if h : c.val < M ∧ rest.length = k then
          some (SearchMsg.scan (Sum.inl (Sum.inl (a.val, b.val, ⟨c.val, h.1⟩))))
        else none
      else if t.val = 5 then
        if h : c.val < M ∧ rest.length = k then
          some (SearchMsg.scan (Sum.inl (Sum.inr (a.val, ⟨c.val, h.1⟩))))
        else none
      else if t.val = 6 then
        if h : a.val < M ∧ b.val < M ∧ rest.length = k then
          some (SearchMsg.scan (Sum.inr (⟨a.val, h.1⟩, ⟨b.val, h.2.1⟩)))
        else none
      else if t.val = 7 then
        if h : b.val < NIdx ∧ rest.length = k then
          some (SearchMsg.tag (decide (a.val = 1)) ⟨b.val, h.1⟩)
        else none
      else if t.val = 8 then
        if h : b.val < M ∧ rest.length = k then
          some (SearchMsg.routed a.val ⟨b.val, h.1⟩)
        else none
      else if t.val = 9 then
        if h : a.val < M ∧ rest.length = k then
          some (SearchMsg.outRank ⟨a.val, h.1⟩)
        else none
      else none
  | _ => none

private lemma wSearchEnc_length {w k NIdx M : ℕ} (msg : SearchMsg (WVec w k) NIdx M) :
    (wSearchEnc msg).length = k + 4 := by
  cases msg with
  | inArr a => simp [wSearchEnc, a.hlen]
  | inQry q => simp [wSearchEnc, q.hlen]
  | sort p => cases p with | mk _ x => cases x with
    | top => simp [wSearchEnc, WVec.zero]
    | coe kv => simp [wSearchEnc, (ofLex kv).1.hlen]
  | scan z => cases z with
    | inl t => cases t <;> simp [wSearchEnc, WVec.zero]
    | inr _ => simp [wSearchEnc, WVec.zero]
  | tag _ _ => simp [wSearchEnc, WVec.zero]
  | routed _ _ => simp [wSearchEnc, WVec.zero]
  | outRank _ => simp [wSearchEnc, WVec.zero]

private lemma wSearchDec_wSearchEnc {w k B L b_sort NIdx M : ℕ}
    (h10 : 10 < 2 ^ w) (hL : L < 2 ^ w) (hB : B < 2 ^ w)
    (hbs : b_sort < 2 ^ w) (hNIdx : NIdx < 2 ^ w) (hM : M < 2 ^ w)
    (msg : SearchMsg (WVec w k) NIdx M) (hgood : SearchMsgGood B L b_sort msg) :
    wSearchDec w k NIdx M (wSearchEnc msg) = some msg := by
  cases msg with
  | inArr a =>
    simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 0 < 2 ^ w), ↓reduceIte,
      WVec.ofList?_toList, Option.map_some]
  | inQry q =>
    simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 1 < 2 ^ w),
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, WVec.ofList?_toList, Option.map_some]
  | sort p =>
    have hp : p.1 < b_sort := (searchMsgGood_sort p).mp hgood
    rcases p with ⟨off, x⟩
    cases x with
    | top =>
      simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 2 < 2 ^ w),
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        encodeNatWord_val (lt_trans hp hbs), WVec.zero, List.length_replicate]
    | coe kv =>
      dsimp only [wSearchEnc, wSearchDec]
      rw [encodeNatWord_val (by omega : 3 < 2 ^ w)]
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [encodeNatWord_val (lt_trans hp hbs),
        encodeNatWord_val (lt_trans (ofLex (ofLex kv).2).2.isLt hNIdx)]
      cases hb : (ofLex (ofLex kv).2).1
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
          (ofLex (ofLex kv).2).2.isLt, ↓reduceDIte, WVec.ofList?_toList, Option.map_some]
        simp [← hb]
      · simp only [↓reduceIte, encodeNatWord_val (by omega : 1 < 2 ^ w),
          (ofLex (ofLex kv).2).2.isLt, ↓reduceDIte, WVec.ofList?_toList, Option.map_some]
        simp [← hb]
  | scan s =>
    cases s with
    | inl t =>
      have ht : TreeMsgGood B L t := (searchMsgGood_scan_inl t).mp hgood
      cases t with
      | inl p =>
        rcases p with ⟨lv, cid, v⟩
        rcases (treeMsgGood_inl B L lv cid v).mp ht with ⟨hl, hcid⟩
        simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 4 < 2 ^ w),
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
          encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB),
          encodeNatWord_val (lt_trans v.isLt hM), WVec.zero, List.length_replicate,
          v.isLt, and_self, ↓reduceDIte, Fin.eta]
      | inr p =>
        rcases p with ⟨lv, v⟩
        have hl : lv ≤ L := (treeMsgGood_inr B L lv v).mp ht
        simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 5 < 2 ^ w),
          show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
          show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
          show (5 : ℕ) ≠ 4 by decide, ↓reduceIte,
          encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans v.isLt hM),
          WVec.zero, List.length_replicate, v.isLt, and_self, ↓reduceDIte, Fin.eta]
    | inr p =>
      rcases p with ⟨a, b⟩
      simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 6 < 2 ^ w),
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
        show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide,
        show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte,
        encodeNatWord_val (lt_trans a.isLt hM), encodeNatWord_val (lt_trans b.isLt hM),
        WVec.zero, List.length_replicate, a.isLt, b.isLt, and_self, ↓reduceDIte, Fin.eta]
  | tag isArr idx =>
    simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 7 < 2 ^ w),
      show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
      show (7 : ℕ) ≠ 6 by decide, ↓reduceIte, encodeNatWord_val (lt_trans idx.isLt hNIdx),
      WVec.zero, List.length_replicate, idx.isLt, and_self, ↓reduceDIte, Fin.eta]
    cases isArr
    · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w)]; simp
    · simp only [↓reduceIte, encodeNatWord_val (by omega : 1 < 2 ^ w)]; simp
  | routed off r =>
    have hoff : off < b_sort := (searchMsgGood_routed off r).mp hgood
    simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 8 < 2 ^ w),
      show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide,
      show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 3 by decide,
      show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
      show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide, ↓reduceIte,
      encodeNatWord_val (lt_trans hoff hbs), encodeNatWord_val (lt_trans r.isLt hM),
      WVec.zero, List.length_replicate, r.isLt, and_self, ↓reduceDIte, Fin.eta]
  | outRank r =>
    simp only [wSearchEnc, wSearchDec, encodeNatWord_val (by omega : 9 < 2 ^ w),
      show (9 : ℕ) ≠ 0 by decide, show (9 : ℕ) ≠ 1 by decide,
      show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 3 by decide,
      show (9 : ℕ) ≠ 4 by decide, show (9 : ℕ) ≠ 5 by decide,
      show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
      show (9 : ℕ) ≠ 8 by decide, ↓reduceIte,
      encodeNatWord_val (lt_trans r.isLt hM), WVec.zero, List.length_replicate,
      r.isLt, and_self, ↓reduceDIte, Fin.eta]

/-- Fixed-width offline rank search protocol on `WVec w k` operating purely over `Fin (2 ^ w)`.
Input on machine `u` is `packPair w ((distArray b A u).flatMap WVec.toList)
((distArray b Q u).flatMap WVec.toList)`; output is
`distArray b (fun j ↦ encodeNatWord w (rankLt A (Q j))) u`. -/
def fwSearchWVec (k : ℕ) (hk : 0 < k) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c)
    (B L b b_sort w : ℕ) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let NIdx := cs.prod * b
  let M := cs.prod * b_sort + 1
  let pre : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (aWords, qWords) := unpackPair mem
    let as := decodeStream k hk (WVec.ofList? k) aWords
    let qs := decodeStream k hk (WVec.ofList? k) qWords
    (as.flatMap fun a ↦ wSearchEnc (NIdx := NIdx) (M := M) (SearchMsg.inArr a)) ++
      (qs.flatMap fun q ↦ wSearchEnc (NIdx := NIdx) (M := M) (SearchMsg.inQry q))
  let core : MPCProtocol cs.prod (Fin (2 ^ w)) :=
    (mpcSearchProto (K := WVec w k) cs hcs1 B L b b_sort).compileFixed (k + 4) (by omega)
      wSearchEnc (wSearchDec w k NIdx M)
  let post : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 4) (by omega) (wSearchDec w k NIdx M) mem).filterMap fun msg ↦
      match msg with | SearchMsg.outRank r => some (encodeNatWord w r.val) | _ => none
  pre.seq 1 (core.seq (colSortRounds cs.length + 2 * L + 8) post)

/-- Correctness and space bound for `fwSearchWVec`. -/
theorem fwSearchWVec_correct_and_space {k B L b b_sort w nA nQ : ℕ}
    (hk : 0 < k) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b)
    (h2b_le : 2 * b ≤ b_sort) (h2bs : 2 ∣ b_sort)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b_sort) (hmL : cs.prod ≤ B ^ L)
    (hnA : nA ≤ cs.prod * b) (hnQ : nQ ≤ cs.prod * b)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hkb_w : k * b < 2 ^ w) (hM_w : cs.prod * b_sort + 1 < 2 ^ w)
    (A : Fin nA → WVec w k) (Q : Fin nQ → WVec w k) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b A u).flatMap WVec.toList)
        ((distArray b Q u).flatMap WVec.toList)
    let R := colSortRounds cs.length + 2 * L + 10
    (∀ u : Fin cs.prod,
      (fwSearchWVec k hk cs hcs1 B L b b_sort w).run init R u =
        distArray b (fun j : Fin nQ ↦ encodeNatWord w (rankLt A (Q j))) u) ∧
    (fwSearchWVec k hk cs hcs1 B L b b_sort w).RespectsSpace init R
      ((k + 4) * ((L + 1) * B + 1 + 2 * b_sort) + 1) := by
  intro hcs1 init R
  let m := cs.prod
  let NIdx := m * b
  let M := m * b_sort + 1
  let s := (k + 4) * ((L + 1) * B + 1 + 2 * b_sort) + 1
  have hm : 0 < m := by
    have haux : ∀ l : List ℕ, (∀ c ∈ l, 1 ≤ c) → 0 < l.prod := fun l hl ↦ by
      induction l with | nil => simp | cons c t ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hl c List.mem_cons_self) (ih fun x hx ↦ hl x (List.mem_cons_of_mem c hx))
    exact haux cs hcs1
  have hbs_w : b_sort < 2 ^ w := by
    have : b_sort ≤ m * b_sort := Nat.le_mul_of_pos_left b_sort hm
    change m * b_sort + 1 < 2 ^ w at hM_w; omega
  have hNIdx_w : NIdx < 2 ^ w := by
    have : m * b ≤ m * b_sort := Nat.mul_le_mul_left m (by omega)
    change m * b_sort + 1 < 2 ^ w at hM_w; dsimp only [NIdx]; omega
  let initMsg : Fin m → List (SearchMsg (WVec w k) NIdx M) := fun u ↦
    (distArray b A u).map SearchMsg.inArr ++ (distArray b Q u).map SearchMsg.inQry
  have hlen : ∀ l : List (SearchMsg (WVec w k) NIdx M),
      (l.flatMap wSearchEnc).length = (k + 4) * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [wSearchEnc_length, ih]; ring
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (aWords, qWords) := unpackPair mem
    let as := decodeStream k hk (WVec.ofList? k) aWords
    let qs := decodeStream k hk (WVec.ofList? k) qWords
    (as.flatMap fun a ↦ wSearchEnc (NIdx := NIdx) (M := M) (SearchMsg.inArr a)) ++
      (qs.flatMap fun q ↦ wSearchEnc (NIdx := NIdx) (M := M) (SearchMsg.inQry q))
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcSearchProto (K := WVec w k) cs hcs1 B L b b_sort).compileFixed (k + 4) (by omega)
      wSearchEnc (wSearchDec w k NIdx M)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 4) (by omega) (wSearchDec w k NIdx M) mem).filterMap fun msg ↦
      match msg with | SearchMsg.outRank r => some (encodeNatWord w r.val) | _ => none
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap wSearchEnc := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, initMsg]
    have ha_lt : ((distArray (m := m) b A u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left k (distArray_length_le hb A u)) hkb_w
    rw [unpackPair_packPair ha_lt, decodeStream_wvec hk, decodeStream_wvec hk,
      List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 s :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, packPair, s]
        rw [List.length_cons, List.length_append, length_flatMap_wvec, length_flatMap_wvec]
        have h1 := distArray_length_le hb A u
        have h2 := distArray_length_le hb Q u
        have hmul1 : k * (distArray (m := m) b A u).length ≤ k * b := Nat.mul_le_mul_left k h1
        have hmul2 : k * (distArray (m := m) b Q u).length ≤ k * b := Nat.mul_le_mul_left k h2
        have h2b : 2 * (k * b) ≤ (k + 4) * b_sort := by
          calc 2 * (k * b) = k * (2 * b) := by ring
            _ ≤ k * b_sort := Nat.mul_le_mul_left k h2b_le
            _ ≤ (k + 4) * b_sort := Nat.mul_le_mul_right b_sort (by omega)
        have hle2 : (k + 4) * b_sort ≤ (k + 4) * ((L + 1) * B + 1 + 2 * b_sort) :=
          Nat.mul_le_mul_left (k + 4) (by omega)
        omega)
      (fun u ↦ by
        dsimp only [init]
        have ha_lt : ((distArray (m := m) b A u).flatMap WVec.toList).length < 2 ^ w := by
          rw [length_flatMap_wvec]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left k (distArray_length_le hb A u)) hkb_w
        rw [unpackPair_packPair ha_lt, decodeStream_wvec hk, decodeStream_wvec hk,
          ← List.flatMap_map (f := SearchMsg.inArr (NIdx := NIdx) (M := M)),
          ← List.flatMap_map (f := SearchMsg.inQry (NIdx := NIdx) (M := M)),
          ← List.flatMap_append, hlen, List.length_append, List.length_map, List.length_map]
        have h1 := distArray_length_le hb A u
        have h2 := distArray_length_le hb Q u
        have h3 : (distArray (m := m) b A u).length + (distArray (m := m) b Q u).length ≤
            (L + 1) * B + 1 + 2 * b_sort := by omega
        exact le_trans (Nat.mul_le_mul_left (k + 4) h3) (Nat.le_succ _))
  have hsearch := mpcSearchProto_correct_and_space hB hL hb h2b_le h2bs hcs hmL hnA hnQ A Q
  have hdec : ∀ msg : SearchMsg (WVec w k) NIdx M,
      SearchMsgGood B L b_sort msg → wSearchDec w k NIdx M (wSearchEnc msg) = some msg :=
    fun msg hg ↦ wSearchDec_wSearchEnc h10 hL_w hB_w hbs_w hNIdx_w hM_w msg hg
  let rankFn : Fin nQ → Fin M := fun j ↦
    ⟨rankLt A (Q j), by
      have hle : rankLt A (Q j) ≤ nA := by
        rw [rankLt_eq_card_filter]; exact le_trans (Finset.card_le_univ _) (by simp)
      have hmul : m * b ≤ m * b_sort := Nat.mul_le_mul_left m (by omega)
      change nA ≤ m * b at hnA; dsimp only [M]; omega⟩
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap wSearchEnc)
      (colSortRounds cs.length + 2 * L + 8) =
      fun u ↦ ((distArray b rankFn u).map
        (SearchMsg.outRank (K := WVec w k) (NIdx := NIdx))).flatMap wSearchEnc := by
    have hr := MPCProtocol.compileFixed_run_of_good (k + 4) (by omega) (SearchMsgGood B L b_sort)
      wSearchEnc (wSearchDec w k NIdx M) (wSearchEnc_length (w := w) (k := k)) hdec
      (mpcSearchProto (K := WVec w k) cs hcs1 B L b b_sort) initMsg
      (colSortRounds cs.length + 2 * L + 8)
      ((MPCProtocol.preservesGood_iff ..).mp hsearch.2.2).1
      ((MPCProtocol.preservesGood_iff ..).mp hsearch.2.2).2
      (colSortRounds cs.length + 2 * L + 8) le_rfl
    rw [hr]; funext u; exact congrArg _ (hsearch.1 u)
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap wSearchEnc)
      (colSortRounds cs.length + 2 * L + 8) s :=
    MPCProtocol.respectsSpace_mono
      (MPCProtocol.compileFixed_respectsSpace_of_good (k + 4) (by omega) (SearchMsgGood B L b_sort)
        wSearchEnc (wSearchDec w k NIdx M) (wSearchEnc_length (w := w) (k := k)) hdec hsearch.2.1
        ((MPCProtocol.preservesGood_iff ..).mp hsearch.2.2).1
        ((MPCProtocol.preservesGood_iff ..).mp hsearch.2.2).2)
      (Nat.le_succ _)
  have hRsplit : R = 1 + ((colSortRounds cs.length + 2 * L + 8) + 1) := by dsimp only [R]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold fwSearchWVec
    change (pre.seq 1 (core.seq (colSortRounds cs.length + 2 * L + 8) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good (k + 4) (by omega) (SearchMsgGood B L b_sort)
      wSearchEnc (wSearchDec w k NIdx M) (wSearchEnc_length (w := w) (k := k)) hdec _
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact searchMsgGood_outRank _)]
    rw [distArray_eq_filterMap, distArray_eq_filterMap, List.map_filterMap,
      List.filterMap_filterMap]
    refine List.filterMap_congr fun j _ ↦ ?_
    by_cases hdiv : j.val / b = u.val <;> simp [hdiv, rankFn]
  · rw [hRsplit]; unfold fwSearchWVec
    change (pre.seq 1 (core.seq (colSortRounds cs.length + 2 * L + 8) post)).RespectsSpace init _ s
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen, List.length_map]
        have := distArray_length_le (m := m) hb rankFn u
        have hle : (distArray (m := m) b rankFn u).length ≤ (L + 1) * B + 1 + 2 * b_sort := by
          omega
        exact le_trans (Nat.mul_le_mul_left (k + 4) hle) (Nat.le_succ _))
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good (k + 4) (by omega) (SearchMsgGood B L b_sort)
          wSearchEnc (wSearchDec w k NIdx M) (wSearchEnc_length (w := w) (k := k)) hdec _
          (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact searchMsgGood_outRank _)]
        refine le_trans (List.length_filterMap_le _ _) ?_
        rw [List.length_map]
        have := distArray_length_le (m := m) hb rankFn u
        have hle1 : (distArray (m := m) b rankFn u).length ≤ (L + 1) * B + 1 + 2 * b_sort := by
          omega
        exact le_trans (le_trans hle1 (Nat.le_mul_of_pos_left _ (by omega))) (Nat.le_succ _))

end FixedWidthSearch

end Papers.arxiv_2404_13486
