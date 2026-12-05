module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00688.LinearOrders
public import Cslib.Foundations.Data.BitString
import Mathlib.Data.Fintype.Perm

/-!
# Binary String Vocabulary, Boolean Functions, and Permutation-Pebble Splitting

This module defines the binary string vocabulary `τ_string = ⟨<, S ; min, max⟩` from Section 2 of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`), connects it
to `Cslib.BitString` and `Cslib.BooleanFunction`, establishes the forgetful reduct to `τ_ord`, and
proves the core structural lemmas reused throughout Section 5:

## Main definitions

- `StringRel`, `stringLang`: the vocabulary `⟨<, S ; min, max⟩`.
- `stringStructure`, `stringBoard`, `stringPebbled`: the `τ_string`-structure `B_w` of an `n`-bit
  string `w : Cslib.BitString n` (`n ≥ 1`).
- `DefinesBooleanFunction`: a `τ_string`-sentence separating `f⁻¹(true)` from `f⁻¹(false)`.
- `forgetBit`: the carrier-preserving reduct from `τ_string` to `τ_ord`.

## Main results

- `spoilerWinsWithPattern_of_forgetBit`: transferring `τ_ord` strategies to `τ_string`.
- `string_trivial_upper`: any two disjoint sets of `n`-bit strings are separated in `n`
  existential rounds.
- `split_by_permutations`: `m` existential moves (`m ≤ n`, `|𝒜| ≤ m!`) split `𝒜` into singleton
  isomorphism classes so parallel play applies with a uniform suffix pattern.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language Structure

/-! ### String vocabulary `τ_string = ⟨<, S ; min, max⟩` -/

/-- Relation symbols of `τ_string`: binary strict order `<` and unary bit predicate `S`. -/
inductive StringRel : ℕ → Type
  /-- Strict linear order `<`. -/
  | lt : StringRel 2
  /-- Unary bit predicate `S` (`S(i)` holds iff `w_i = 1`). -/
  | bit : StringRel 1
  deriving DecidableEq

instance instFiniteSigmaStringRel : Finite (Σ l, StringRel l) := by
  refine Finite.of_equiv Bool
    ⟨fun b => if b then ⟨2, .lt⟩ else ⟨1, .bit⟩,
     fun | ⟨2, .lt⟩ => true | ⟨1, .bit⟩ => false,
     fun b => by cases b <;> rfl, ?_⟩
  rintro ⟨_, r⟩
  cases r <;> rfl

/-- The vocabulary `τ_string = ⟨<, S ; min, max⟩` of binary strings (Section 2). -/
@[expose] def stringLang : Language.{0, 0} where
  Functions
    | 0 => OrdConst
    | _ + 1 => PEmpty
  Relations := StringRel

instance instHasNoHigherFunctionsStringLang : HasNoHigherFunctions stringLang where
  isEmpty_functions _ := inferInstanceAs (IsEmpty PEmpty)

instance instFiniteStringLangRelations : Finite (Σ l, stringLang.Relations l) :=
  instFiniteSigmaStringRel

instance instFintypeStringLangConstants : Fintype stringLang.Constants :=
  instFintypeOrdConst

instance instFiniteStringLangConstants : Finite stringLang.Constants :=
  inferInstanceAs (Finite OrdConst)

/-- Standard `τ_string`-structure `B_w` for an `n`-bit string `w : Cslib.BitString n` (`n ≥ 1`),
with universe `Fin n`, `<` as standard order, `S(i) ↔ w i = true`, `min = 0`, `max = n - 1`. -/
@[expose, instance_reducible] def stringStructure {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n) :
    stringLang.Structure (Fin n) where
  funMap {k} f _ :=
    match k, f with
    | 0, .min => ⟨0, hn⟩
    | 0, .max => ⟨n - 1, by omega⟩
    | _ + 1, f => PEmpty.elim f
  RelMap {k} R v :=
    match k, R with
    | 2, .lt => v 0 < v 1
    | 1, .bit => w (v 0) = true

/-- The unpebbled `τ_string`-board `B_w` of an `n`-bit string `w` (`n ≥ 1`). -/
@[expose] def stringBoard {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n) :
    PebbledStructure.{0, 0, 0} stringLang 0 where
  carrier := Fin n
  struct := stringStructure hn w
  nonempty := ⟨⟨0, hn⟩⟩
  pebbles := Fin.elim0

/-- A `k`-pebbled `τ_string`-board on `w : Cslib.BitString n` (`n ≥ 1`). -/
@[expose] def stringPebbled {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n) {k : ℕ}
    (a : Fin k → Fin n) : PebbledStructure.{0, 0, 0} stringLang k where
  carrier := Fin n
  struct := stringStructure hn w
  nonempty := ⟨⟨0, hn⟩⟩
  pebbles := a

/-- Set of unpebbled `τ_string`-boards corresponding to a set `S` of `n`-bit strings. -/
@[expose] def stringBoardSet {n : ℕ} (hn : 1 ≤ n) (S : Set (Cslib.BitString n)) :
    Set (PebbledStructure.{0, 0, 0} stringLang 0) :=
  stringBoard hn '' S

theorem mem_stringBoardSet_iff {n : ℕ} (hn : 1 ≤ n) {S : Set (Cslib.BitString n)}
    {A : PebbledStructure.{0, 0, 0} stringLang 0} :
    A ∈ stringBoardSet hn S ↔ ∃ w ∈ S, stringBoard hn w = A := Iff.rfl

theorem stringBoardSet_singleton {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n) :
    stringBoardSet hn {w} = {stringBoard hn w} :=
  Set.image_singleton

theorem card_bitString (n : ℕ) : Fintype.card (Cslib.BitString n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem ncard_univ_bitString (n : ℕ) : (Set.univ : Set (Cslib.BitString n)).ncard = 2 ^ n := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_bitString]

/-- A `τ_string`-sentence `φ` defines a Boolean function `f : Cslib.BooleanFunction n` (`n ≥ 1`)
if `φ` separates `{ B_w | f w = true }` from `{ B_w | f w = false }` (Section 1). -/
def DefinesBooleanFunction {n : ℕ} (hn : 1 ≤ n) (φ : stringLang.Sentence)
    (f : Cslib.BooleanFunction n) : Prop :=
  Separates φ (stringBoardSet hn { w | f w = true }) (stringBoardSet hn { w | f w = false })

theorem definesBooleanFunction_iff {n : ℕ} (hn : 1 ≤ n) {φ : stringLang.Sentence}
    {f : Cslib.BooleanFunction n} :
    DefinesBooleanFunction hn φ f ↔
      (∀ w : Cslib.BitString n, (stringBoard hn w).Satisfies φ ↔ f w = true) := by
  unfold DefinesBooleanFunction
  rw [separates_iff]
  constructor
  · rintro ⟨hT, hF⟩ w
    constructor
    · intro hsat
      cases hf : f w with
      | true => rfl
      | false => exact (hF _ ⟨w, hf, rfl⟩ hsat).elim
    · intro hf
      exact hT _ ⟨w, hf, rfl⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (h w).2 hw
    · rintro _ ⟨w, hw, rfl⟩ hsat
      have ht := (h w).1 hsat
      rw [hw] at ht
      exact Bool.false_ne_true ht

theorem stringBoard_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (stringBoard hn) := by
  intro w₁ w₂ h
  have hstruct : stringStructure hn w₁ = stringStructure hn w₂ := by
    have hheq : HEq (stringBoard hn w₁).struct (stringBoard hn w₂).struct := by rw [h]
    exact eq_of_heq hheq
  funext i
  have hrel : (stringStructure hn w₁).RelMap (n := 1) (StringRel.bit : stringLang.Relations 1)
      ![i] ↔ (stringStructure hn w₂).RelMap (n := 1) (StringRel.bit : stringLang.Relations 1)
      ![i] := by
    rw [hstruct]
  change w₁ i = true ↔ w₂ i = true at hrel
  cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all

/-! ### Forgetful reduct `τ_string → τ_ord` -/

/-- The `τ_ord`-reduct of a `τ_string`-structure obtained by forgetting the unary predicate `S`. -/
@[expose, instance_reducible] def forgetBitStruct {M : Type*} (S : stringLang.Structure M) :
    ordLang.Structure M where
  funMap {_} f v := S.funMap f v
  RelMap {k} R v :=
    match k, R with
    | 2, .lt => S.RelMap (n := 2) (StringRel.lt : stringLang.Relations 2) v

/-- Forget the unary predicate `S` on a `k`-pebbled `τ_string`-board, yielding a `k`-pebbled
`τ_ord`-board with the same carrier and pebbles. -/
@[expose] def forgetBit {k : ℕ} (A : PebbledStructure.{0, 0, 0} stringLang k) :
    PebbledStructure.{0, 0, 0} ordLang k where
  carrier := A.carrier
  struct := forgetBitStruct A.struct
  nonempty := A.nonempty
  pebbles := A.pebbles

theorem forgetBit_evalAtom {k : ℕ} (A : PebbledStructure.{0, 0, 0} stringLang k)
    (x : Fin k ⊕ ordLang.Constants) :
    (forgetBit A).evalAtom x = A.evalAtom x := by
  rcases x with i | c
  · change (forgetBit A).evalAtom (.inl i) = A.evalAtom (.inl i)
    rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl]
    rfl
  · let c' : stringLang.Constants := c
    change (forgetBit A).evalAtom (.inr c) = A.evalAtom (.inr c')
    rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr]
    rfl

theorem MatchingPair.toForgetBit {k : ℕ} {A B : PebbledStructure.{0, 0, 0} stringLang k}
    (h : MatchingPair A B) : MatchingPair (forgetBit A) (forgetBit B) := by
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · have heq := h.eq_iff x y
    change (forgetBit A).evalAtom x = (forgetBit A).evalAtom y ↔
      (forgetBit B).evalAtom x = (forgetBit B).evalAtom y
    rw [forgetBit_evalAtom, forgetBit_evalAtom, forgetBit_evalAtom, forgetBit_evalAtom]
    exact heq
  · cases R with
    | lt =>
      let Rlt : stringLang.Relations 2 := StringRel.lt
      have hrel := h.rel_iff Rlt f
      let gA : Fin 2 → A.carrier := fun i => (forgetBit A).evalAtom (f i)
      let gB : Fin 2 → B.carrier := fun i => (forgetBit B).evalAtom (f i)
      change A.struct.RelMap Rlt gA ↔ B.struct.RelMap Rlt gB
      have hA : gA = A.evalAtom ∘ f := funext fun i => forgetBit_evalAtom A (f i)
      have hB : gB = B.evalAtom ∘ f := funext fun i => forgetBit_evalAtom B (f i)
      rw [hA, hB]
      exact hrel

/-- Transfer a winning fixed-pattern strategy on `τ_ord`-reducts back to `τ_string`. -/
theorem spoilerWinsWithPattern_of_forgetBit {P : List Quantifier} {k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} stringLang k)}
    (hwin : SpoilerWinsWithPattern ordLang P (forgetBit '' 𝒜) (forgetBit '' ℬ)) :
    SpoilerWinsWithPattern stringLang P 𝒜 ℬ :=
  spoilerWinsWithPattern_of_forget forgetBit (fun _ => rfl) (fun _ _ => rfl)
    (fun h => h.toForgetBit) hwin

/-- The prefix interval `[min, pebble i]` on a pebbled `n`-bit string board has length
`(a i).val`. -/
theorem hasIntervalLen_forgetBit_prefix {n : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n) {k : ℕ}
    (a : Fin k → Fin n) (i : Fin k) :
    HasIntervalLen (forgetBit (stringPebbled hn w a)) (.inr .min) (.inl i) (a i).val := by
  refine ⟨n, Equiv.refl (Fin n), fun x y => Iff.rfl, ?_⟩
  let cMin : ordLang.Constants := OrdConst.min
  have hmin : ((forgetBit (stringPebbled hn w a)).evalAtom (.inr cMin) : Fin n).val = 0 := by
    rw [PebbledStructure.evalAtom_inr]; rfl
  have hi : ((forgetBit (stringPebbled hn w a)).evalAtom (.inl i) : Fin n).val = (a i).val := by
    rw [PebbledStructure.evalAtom_inl]; rfl
  change ((forgetBit (stringPebbled hn w a)).evalAtom (.inr cMin) : Fin n).val + (a i).val =
    ((forgetBit (stringPebbled hn w a)).evalAtom (.inl i) : Fin n).val
  rw [hmin, hi]
  omega

/-- Strict order relation `<` on a `τ_string`-structure. -/
@[expose] def StrLt {k : ℕ} (A : PebbledStructure.{0, 0, 0} stringLang k) (x y : A.carrier) :
    Prop :=
  A.struct.RelMap (n := 2) (StringRel.lt : stringLang.Relations 2) ![x, y]

/-- Unary bit relation `S` on a `τ_string`-structure. -/
@[expose] def StrBit {k : ℕ} (A : PebbledStructure.{0, 0, 0} stringLang k) (x : A.carrier) :
    Prop :=
  A.struct.RelMap (n := 1) (StringRel.bit : stringLang.Relations 1) ![x]

theorem MatchingPair.strLt_iff {k : ℕ} {A B : PebbledStructure.{0, 0, 0} stringLang k}
    (hm : MatchingPair A B) (x y : Fin k ⊕ stringLang.Constants) :
    StrLt A (A.evalAtom x) (A.evalAtom y) ↔ StrLt B (B.evalAtom x) (B.evalAtom y) := by
  have hrel := hm.rel_iff (StringRel.lt : stringLang.Relations 2) ![x, y]
  have hcomp : ∀ (C : PebbledStructure.{0, 0, 0} stringLang k),
      C.evalAtom ∘ ![x, y] = ![C.evalAtom x, C.evalAtom y] := by
    intro C; funext i; fin_cases i <;> rfl
  rw [hcomp A, hcomp B] at hrel
  exact hrel

theorem MatchingPair.strBit_iff {k : ℕ} {A B : PebbledStructure.{0, 0, 0} stringLang k}
    (hm : MatchingPair A B) (x : Fin k ⊕ stringLang.Constants) :
    StrBit A (A.evalAtom x) ↔ StrBit B (B.evalAtom x) := by
  have hrel := hm.rel_iff (StringRel.bit : stringLang.Relations 1) ![x]
  have hcomp : ∀ (C : PebbledStructure.{0, 0, 0} stringLang k),
      C.evalAtom ∘ ![x] = ![C.evalAtom x] := by
    intro C; funext i; fin_cases i; rfl
  rw [hcomp A, hcomp B] at hrel
  exact hrel

/-! ### Multi-step existential pebble placement, trivial `≤ n` bound, and permutation splitting -/

/-- Append `m` pebbles given by `f : Fin m → A.carrier` onto `A`. -/
@[expose] def addPebbles {L : Language.{0, 0}} {k m : ℕ}
    (A : PebbledStructure.{0, 0, 0} L k) (f : Fin m → A.carrier) :
    PebbledStructure.{0, 0, 0} L (k + m) where
  carrier := A.carrier
  struct := A.struct
  nonempty := A.nonempty
  pebbles := Fin.append A.pebbles f

private theorem addPebbles_transport {L : Language.{0, 0}} {k m : ℕ}
    {X Y : PebbledStructure.{0, 0, 0} L k} (h : Y = X) (f : Fin m → Y.carrier) :
    addPebbles X (fun i => h ▸ f i) = addPebbles Y f := by
  subst h; rfl

theorem addPebbles_zero {L : Language.{0, 0}} {k : ℕ}
    (A : PebbledStructure.{0, 0, 0} L k) (f : Fin 0 → A.carrier) :
    addPebbles A f = A := by
  cases A with
  | mk carrier struct nonempty pebbles =>
    simp only [addPebbles, PebbledStructure.mk.injEq, heq_eq_eq, true_and]
    funext i
    exact Fin.append_left pebbles f i

theorem evalAtom_addPebbles_right {L : Language.{0, 0}} {k m : ℕ}
    (A : PebbledStructure.{0, 0, 0} L k) (f : Fin m → A.carrier) (i : Fin m) :
    (addPebbles A f).evalAtom (.inl (Fin.natAdd k i)) = f i := by
  rw [PebbledStructure.evalAtom_inl]
  exact Fin.append_right A.pebbles f i

theorem evalAtom_addPebbles_left {L : Language.{0, 0}} {k m : ℕ}
    (A : PebbledStructure.{0, 0, 0} L k) (f : Fin m → A.carrier) (i : Fin k) :
    (addPebbles A f).evalAtom (.inl (Fin.castAdd m i)) = A.pebbles i := by
  rw [PebbledStructure.evalAtom_inl]
  exact Fin.append_left A.pebbles f i

theorem evalAtom_addPebbles_stringPebbled {n k m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (a : Fin k → Fin n) (f : Fin m → Fin n) (i : Fin m) :
    ((addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.natAdd k i)) : Fin n) = f i := by
  rw [PebbledStructure.evalAtom_inl]
  exact Fin.append_right a f i

theorem evalAtom_addPebbles_stringPebbled_left {n k m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (a : Fin k → Fin n) (f : Fin m → Fin n) (i : Fin k) :
    ((addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.castAdd m i)) : Fin n) = a i := by
  rw [PebbledStructure.evalAtom_inl]
  exact Fin.append_left a f i

theorem evalAtom_addPebbles_stringPebbled_min {n k m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (a : Fin k → Fin n) (f : Fin m → Fin n) :
    let cMin : stringLang.Constants := OrdConst.min
    ((addPebbles (stringPebbled hn w a) f).evalAtom (.inr cMin) : Fin n) = ⟨0, hn⟩ := by
  let cMin : stringLang.Constants := OrdConst.min
  change ((addPebbles (stringPebbled hn w a) f).evalAtom (.inr cMin) : Fin n) = ⟨0, hn⟩
  rw [PebbledStructure.evalAtom_inr]
  rfl

theorem stringPebbled_eq_iff {n k : ℕ} (hn : 1 ≤ n) {w₁ w₂ : Cslib.BitString n}
    {a₁ a₂ : Fin k → Fin n} :
    stringPebbled hn w₁ a₁ = stringPebbled hn w₂ a₂ ↔ w₁ = w₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    have hstruct : stringStructure hn w₁ = stringStructure hn w₂ := by
      have hheq : HEq (stringPebbled hn w₁ a₁).struct (stringPebbled hn w₂ a₂).struct := by rw [h]
      exact eq_of_heq hheq
    have hw : w₁ = w₂ := by
      funext i
      have hrel : (stringStructure hn w₁).RelMap (n := 1) (StringRel.bit : stringLang.Relations 1)
          ![i] ↔ (stringStructure hn w₂).RelMap (n := 1) (StringRel.bit : stringLang.Relations 1)
          ![i] := by rw [hstruct]
      change w₁ i = true ↔ w₂ i = true at hrel
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    have ha : a₁ = a₂ := by
      have hheq : HEq (stringPebbled hn w₁ a₁).pebbles (stringPebbled hn w₂ a₂).pebbles := by rw [h]
      exact eq_of_heq hheq
    exact ⟨hw, ha⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem evalAtom_addPebbles_stringBoard {n m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (f : Fin m → Fin n) (i : Fin m) :
    ((addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 i)) : Fin n) = f i := by
  rw [PebbledStructure.evalAtom_inl]
  exact Fin.append_right Fin.elim0 f i

theorem strLt_addPebbles_stringPebbled {n k m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (a : Fin k → Fin n) (f : Fin m → Fin n) (i j : Fin m) :
    StrLt (addPebbles (stringPebbled hn w a) f)
      ((addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.natAdd k i)))
      ((addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.natAdd k j))) ↔ f i < f j := by
  let x : Fin n := (addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.natAdd k i))
  let y : Fin n := (addPebbles (stringPebbled hn w a) f).evalAtom (.inl (Fin.natAdd k j))
  change x < y ↔ f i < f j
  have hx : x = f i := evalAtom_addPebbles_stringPebbled hn w a f i
  have hy : y = f j := evalAtom_addPebbles_stringPebbled hn w a f j
  rw [hx, hy]

theorem strLt_addPebbles_stringBoard {n m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (f : Fin m → Fin n) (i j : Fin m) :
    StrLt (addPebbles (stringBoard hn w) f)
      ((addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 i)))
      ((addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 j))) ↔ f i < f j := by
  let x : Fin n := (addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 i))
  let y : Fin n := (addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 j))
  change x < y ↔ f i < f j
  have hx : x = f i := evalAtom_addPebbles_stringBoard hn w f i
  have hy : y = f j := evalAtom_addPebbles_stringBoard hn w f j
  rw [hx, hy]

theorem strBit_addPebbles_stringBoard {n m : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (f : Fin m → Fin n) (i : Fin m) :
    StrBit (addPebbles (stringBoard hn w) f)
      ((addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 i))) ↔ w (f i) = true := by
  let x : Fin n := (addPebbles (stringBoard hn w) f).evalAtom (.inl (Fin.natAdd 0 i))
  change w x = true ↔ w (f i) = true
  have hx : x = f i := evalAtom_addPebbles_stringBoard hn w f i
  rw [hx]

theorem spoilerWinsWithPattern_castCount {L : Language.{0, 0}} {k k' : ℕ} (h : k = k')
    {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} L k)}
    (hwin : SpoilerWinsWithPattern L P 𝒜 ℬ) :
    SpoilerWinsWithPattern L P (PebbledStructure.castCount h '' 𝒜)
      (PebbledStructure.castCount h '' ℬ) := by
  subst h
  have hid : (PebbledStructure.castCount (L := L) (rfl : k = k)) = id :=
    funext fun A => A.castCount_rfl
  rw [hid, Set.image_id, Set.image_id]
  exact hwin

theorem addPebbles_shift {L : Language.{0, 0}} {k m : ℕ}
    (A : PebbledStructure.{0, 0, 0} L k) (f : Fin (m + 1) → A.carrier) :
    (addPebbles A f).castCount (by omega : k + (m + 1) = k + 1 + m) =
      addPebbles (A.addPebble (f ⟨0, Nat.zero_lt_succ m⟩)) (fun i : Fin m => f i.succ) := by
  refine PebbledStructure.eq_of_pebbles_eq rfl HEq.rfl (heq_of_eq ?_)
  rw [PebbledStructure.castCount_pebbles]
  change (Fin.append A.pebbles f) ∘ Fin.cast (by omega : k + 1 + m = k + (m + 1)) =
    Fin.append (Fin.snoc A.pebbles (f ⟨0, Nat.zero_lt_succ m⟩)) (fun i : Fin m => f i.succ)
  funext i
  simp only [Function.comp_apply]
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.lastCases with
    | last =>
      have hcast : Fin.cast (by omega : k + 1 + m = k + (m + 1)) (Fin.castAdd m (Fin.last k)) =
          Fin.natAdd k ⟨0, Nat.zero_lt_succ m⟩ := by ext; simp
      rw [hcast, Fin.append_right, Fin.append_left, Fin.snoc_last]
    | cast j' =>
      have hcast : Fin.cast (by omega : k + 1 + m = k + (m + 1)) (Fin.castAdd m j'.castSucc) =
          Fin.castAdd (m + 1) j' := by ext; simp
      rw [hcast, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
  | right j =>
    have hcast : Fin.cast (by omega : k + 1 + m = k + (m + 1)) (Fin.natAdd (k + 1) j) =
        Fin.natAdd k j.succ := by ext; simp; omega
    rw [hcast, Fin.append_right, Fin.append_right]

/-- Existential batch-move helper: if Spoiler assigns an `m`-tuple of moves to each board in `𝒜`
and wins from the resulting position against all `m`-extensions of `ℬ` with pattern `P`, then
Spoiler wins `(𝒜, ℬ)` with pattern `List.replicate m .ex ++ P`. -/
theorem spoilerWinsWithPattern_replicate_ex {L : Language.{0, 0}} :
    ∀ (m : ℕ) {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} L k)}
      (moves : ∀ A : 𝒜, Fin m → A.1.carrier),
      SpoilerWinsWithPattern L P
        { A' | ∃ A : 𝒜, A' = addPebbles A.1 (moves A) }
        { B' | ∃ B ∈ ℬ, ∃ g : Fin m → B.carrier, B' = addPebbles B g } →
      SpoilerWinsWithPattern L (List.replicate m .ex ++ P) 𝒜 ℬ
  | 0, k, P, 𝒜, ℬ, moves, hwin => by
    simp only [List.replicate_zero, List.nil_append]
    refine hwin.mono ?_ ?_
    · intro A hA; exact ⟨⟨A, hA⟩, (addPebbles_zero A _).symm⟩
    · intro B hB; exact ⟨B, hB, Fin.elim0, (addPebbles_zero B _).symm⟩
  | m + 1, k, P, 𝒜, ℬ, moves, hwin => by
    rw [List.replicate_succ, List.cons_append, spoilerWinsWithPattern_ex_iff]
    let move₀ : ∀ A : 𝒜, A.1.carrier := fun A => moves A ⟨0, Nat.zero_lt_succ m⟩
    let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} L (k + 1)) :=
      { A' | ∃ A : 𝒜, A' = A.1.addPebble (move₀ A) }
    have hpull : ∀ A₁ : 𝒜₁, ∃ A : 𝒜, A₁.1 = A.1.addPebble (move₀ A) := fun A₁ => A₁.2
    let moves₁ : ∀ A₁ : 𝒜₁, Fin m → A₁.1.carrier := fun A₁ i =>
      (hpull A₁).choose_spec.symm ▸ moves (hpull A₁).choose i.succ
    refine ⟨move₀, spoilerWinsWithPattern_replicate_ex m moves₁ ?_⟩
    have hcast := spoilerWinsWithPattern_castCount (by omega : k + (m + 1) = k + 1 + m) hwin
    refine hcast.mono ?_ ?_
    · rintro A'' ⟨A₁, rfl⟩
      let A := (hpull A₁).choose
      have hA₁ : A.1.addPebble (move₀ A) = A₁.1 := (hpull A₁).choose_spec.symm
      refine ⟨addPebbles A.1 (moves A), ⟨A, rfl⟩, ?_⟩
      rw [addPebbles_shift]
      exact (addPebbles_transport hA₁ (fun i : Fin m => moves A i.succ)).symm
    · rintro B'' ⟨B₁, hB₁, g₁, rfl⟩
      obtain ⟨B, hB, b₀, rfl⟩ := mem_obliviousExtend_iff.1 hB₁
      let g : Fin (m + 1) → B.carrier := Fin.cons b₀ g₁
      refine ⟨addPebbles B g, ⟨B, hB, g, rfl⟩, ?_⟩
      rw [addPebbles_shift]
      rfl

/-- **Trivial `≤ n` upper bound** (Section 1 & Section 5): for every `n ≥ 1`, any two disjoint
sets of `n`-bit strings are separated by `n` existential moves (hence a sentence with at most `n`
quantifiers). -/
theorem string_trivial_upper {n : ℕ} (hn : 1 ≤ n) (S T : Set (Cslib.BitString n))
    (hdisj : Disjoint S T) :
    SpoilerWinsWithPattern stringLang (List.replicate n .ex)
      (stringBoardSet hn S) (stringBoardSet hn T) := by
  have hrep : List.replicate n Quantifier.ex = List.replicate n Quantifier.ex ++ [] := by simp
  rw [hrep]
  have hboard : ∀ A : stringBoardSet hn S, ∃ w ∈ S, stringBoard hn w = A.1 := fun A => A.2
  let moves : ∀ A : stringBoardSet hn S, Fin n → A.1.carrier := fun A i =>
    (hboard A).choose_spec.2 ▸ i
  refine spoilerWinsWithPattern_replicate_ex n moves ?_
  rw [spoilerWinsWithPattern_nil_iff]
  rintro _ ⟨A, rfl⟩ _ ⟨B, hB, g, rfl⟩ hm
  let w : Cslib.BitString n := (hboard A).choose
  have hwS : w ∈ S := (hboard A).choose_spec.1
  have hAeq : stringBoard hn w = A.1 := (hboard A).choose_spec.2
  obtain ⟨w', hw'T, rfl⟩ := hB
  let g' : Fin n → Fin n := g
  have hAp : addPebbles A.1 (moves A) =
      addPebbles (stringBoard hn w) (fun i : Fin n => (i : Fin n)) :=
    addPebbles_transport hAeq (fun i : Fin n => (i : (stringBoard hn w).carrier))
  rw [hAp] at hm
  have hgi_lt : ∀ i j : Fin n, i < j → g' i < g' j := by
    intro i j hij
    have hlt := (hm.strLt_iff (.inl (Fin.natAdd 0 i)) (.inl (Fin.natAdd 0 j))).1
    have hA : StrLt (addPebbles (stringBoard hn w) (fun i : Fin n => i))
        ((addPebbles (stringBoard hn w) (fun i : Fin n => i)).evalAtom (.inl (Fin.natAdd 0 i)))
        ((addPebbles (stringBoard hn w) (fun i : Fin n => i)).evalAtom (.inl (Fin.natAdd 0 j))) :=
      (strLt_addPebbles_stringBoard hn w id i j).2 hij
    exact (strLt_addPebbles_stringBoard hn w' g' i j).1 (hlt hA)
  have hg_mono : StrictMono g' := fun _ _ h => hgi_lt _ _ h
  have hg_id : ∀ i : Fin n, g' i = i := fun i => by
    have hle : ∀ j : ℕ, (hj : j < n) → j ≤ (g' ⟨j, hj⟩).val := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hlt := hg_mono (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by
          simp [Fin.lt_def])
        have hprev := ih (by omega)
        rw [Fin.lt_def] at hlt
        omega
    have hge : ∀ d : ℕ, ∀ j : ℕ, (hj : j < n) → j + d = n - 1 → (g' ⟨j, hj⟩).val ≤ j := by
      intro d
      induction d with
      | zero =>
        intro j hj hsum
        have := (g' ⟨j, hj⟩).isLt; omega
      | succ d ih =>
        intro j hj hsum
        have hlt := hg_mono (show (⟨j, hj⟩ : Fin n) < ⟨j + 1, by omega⟩ by
          simp [Fin.lt_def])
        have hnext := ih (j + 1) (by omega) (by omega)
        rw [Fin.lt_def] at hlt
        omega
    ext
    exact le_antisymm (hge (n - 1 - i.val) i.val i.isLt (by omega)) (hle i.val i.isLt)
  have hweq : w = w' := by
    funext i
    have hbit := hm.strBit_iff (.inl (Fin.natAdd 0 i))
    have hAbit : StrBit (addPebbles (stringBoard hn w) (fun i : Fin n => i))
        ((addPebbles (stringBoard hn w) (fun i : Fin n => i)).evalAtom (.inl (Fin.natAdd 0 i))) ↔
        w i = true :=
      strBit_addPebbles_stringBoard hn w id i
    have hBbit : StrBit (addPebbles (stringBoard hn w') g)
        ((addPebbles (stringBoard hn w') g).evalAtom (.inl (Fin.natAdd 0 i))) ↔ w' i = true := by
      simpa only [hg_id i] using strBit_addPebbles_stringBoard hn w' g' i
    have hiff : w i = true ↔ w' i = true := hAbit.symm.trans (hbit.trans hBbit)
    cases h1 : w i <;> cases h2 : w' i <;> simp_all
  subst hweq
  exact Set.disjoint_left.1 hdisj hwS hw'T

/-- Two permutations on `Fin m` with the same pairwise strict order are equal. -/
private theorem perm_eq_of_lt_iff {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (h : ∀ i j : Fin m, π₁ i < π₁ j ↔ π₂ i < π₂ j) : π₁ = π₂ := by
  ext i
  have hcard : ∀ (π : Equiv.Perm (Fin m)) (x : Fin m),
      Fintype.card { j : Fin m // π j < π x } = (π x).val := fun π x => by
    have hbij : { j : Fin m // π j < π x } ≃ Fin (π x).val :=
      { toFun := fun j => ⟨(π j.1).val, j.2⟩
        invFun := fun k => ⟨π.symm ⟨k.val, lt_trans k.isLt (π x).isLt⟩, by simp [Fin.lt_def]⟩
        left_inv := fun j => by ext; simp
        right_inv := fun k => by ext; simp }
    simpa using Fintype.card_congr hbij
  rw [← hcard π₁ i, ← hcard π₂ i]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => h j i)

/-- **Permutation-pebble isomorphism-class splitting** (used in Theorems `thm:one-vs-all-n`,
`thm:3+epsilon-upper`, and `thm:all-vs-all upper bound`): given `m ≤ n`, a finite set `𝒜` of
`k`-pebbled `n`-bit string boards with an injection `π : 𝒜 ↪ Equiv.Perm (Fin m)`, and a uniform
suffix pattern `P` winning every resulting singleton subgame `(A', ℬ'_{A'})`, Spoiler wins
`(𝒜, ℬ)` with pattern `List.replicate m .ex ++ P`. -/
theorem split_by_permutations {n k m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} stringLang k)}
    (h𝒜 : ∀ A ∈ 𝒜, ∃ (w : Cslib.BitString n) (a : Fin k → Fin n), A = stringPebbled hn w a)
    (π : 𝒜 ↪ Equiv.Perm (Fin m))
    (hsub : ∀ (A : 𝒜) (w : Cslib.BitString n) (a : Fin k → Fin n),
      A.1 = stringPebbled hn w a →
      let fA : Fin m → Fin n := fun i => ⟨(π A i).val, lt_of_lt_of_le (π A i).isLt hmn⟩
      SpoilerWinsWithPattern stringLang P
        { addPebbles (stringPebbled hn w a) fA }
        { B' | (∃ B ∈ ℬ, ∃ g : Fin m → B.carrier, B' = addPebbles B g) ∧
          MatchingPair (addPebbles (stringPebbled hn w a) fA) B' }) :
    SpoilerWinsWithPattern stringLang (List.replicate m .ex ++ P) 𝒜 ℬ := by
  let moves : ∀ A : 𝒜, Fin m → A.1.carrier := fun A i =>
    (h𝒜 A.1 A.2).choose_spec.choose_spec.symm ▸
      (⟨(π A i).val, lt_of_lt_of_le (π A i).isLt hmn⟩ : Fin n)
  have hAp : ∀ A : 𝒜, addPebbles A.1 (moves A) =
      addPebbles (stringPebbled hn (h𝒜 A.1 A.2).choose (h𝒜 A.1 A.2).choose_spec.choose)
        (fun i : Fin m => ⟨(π A i).val, lt_of_lt_of_le (π A i).isLt hmn⟩) := fun A =>
    addPebbles_transport (h𝒜 A.1 A.2).choose_spec.choose_spec.symm
      (fun i : Fin m => (⟨(π A i).val, lt_of_lt_of_le (π A i).isLt hmn⟩ : Fin n))
  refine spoilerWinsWithPattern_replicate_ex m moves ?_
  let 𝒜' : Set (PebbledStructure.{0, 0, 0} stringLang (k + m)) :=
    { A' | ∃ A : 𝒜, A' = addPebbles A.1 (moves A) }
  let ℬ' : Set (PebbledStructure.{0, 0, 0} stringLang (k + m)) :=
    { B' | ∃ B ∈ ℬ, ∃ g : Fin m → B.carrier, B' = addPebbles B g }
  let ℬ'_live : Set (PebbledStructure.{0, 0, 0} stringLang (k + m)) :=
    { B' ∈ ℬ' | ∃ A : 𝒜, MatchingPair (addPebbles A.1 (moves A)) B' }
  refine spoilerWinsWithPattern_filter_right (ℬ' := ℬ'_live) ?_ ?_
  · rintro B' hB' hnot _ ⟨A, rfl⟩ hm
    exact hnot ⟨hB', A, hm⟩
  · have hdistinct : ∀ A₁ A₂ : 𝒜,
        MatchingPair (addPebbles A₁.1 (moves A₁)) (addPebbles A₂.1 (moves A₂)) → A₁ = A₂ := by
      intro A₁ A₂ hm
      apply π.injective
      apply perm_eq_of_lt_iff
      intro i j
      have hlt := hm.strLt_iff (.inl (Fin.natAdd k i)) (.inl (Fin.natAdd k j))
      have hside : ∀ (A : 𝒜),
          StrLt (addPebbles A.1 (moves A))
            ((addPebbles A.1 (moves A)).evalAtom (.inl (Fin.natAdd k i)))
            ((addPebbles A.1 (moves A)).evalAtom (.inl (Fin.natAdd k j))) ↔
          π A i < π A j := fun A => by
        rw [hAp A]
        exact strLt_addPebbles_stringPebbled hn (h𝒜 A.1 A.2).choose
          (h𝒜 A.1 A.2).choose_spec.choose
          (fun t : Fin m => ⟨(π A t).val, lt_of_lt_of_le (π A t).isLt hmn⟩) i j
      exact (hside A₁).symm.trans (hlt.trans (hside A₂))
    let 𝒜i : 𝒜 → Set (PebbledStructure.{0, 0, 0} stringLang (k + m)) := fun A =>
      { addPebbles A.1 (moves A) }
    let ℬi : 𝒜 → Set (PebbledStructure.{0, 0, 0} stringLang (k + m)) := fun A =>
      { B' ∈ ℬ' | MatchingPair (addPebbles A.1 (moves A)) B' }
    have hpartA : 𝒜' ⊆ ⋃ A : 𝒜, 𝒜i A := by
      rintro _ ⟨A, rfl⟩; exact Set.mem_iUnion.2 ⟨A, rfl⟩
    have hpartB : ℬ'_live ⊆ ⋃ A : 𝒜, ℬi A := by
      rintro B' ⟨hB', A, hm⟩; exact Set.mem_iUnion.2 ⟨A, hB', hm⟩
    refine (generalizedParallelPlay (𝒜 := 𝒜i) (ℬ := ℬi) (P := P) ?_ ?_).mono hpartA hpartB
    · intro A
      refine ⟨P, List.Sublist.refl P, ?_⟩
      have hw := hsub A (h𝒜 A.1 A.2).choose (h𝒜 A.1 A.2).choose_spec.choose
        (h𝒜 A.1 A.2).choose_spec.choose_spec
      dsimp only [𝒜i, ℬi]
      rw [hAp A]
      exact hw
    · rintro A₁ A₂ hne _ rfl B' ⟨_, hm₂⟩ hm₁
      exact hne (hdistinct A₁ A₂ (hm₁.trans hm₂.symm))

end Papers.arxiv_2407_00688
