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

public import Papers.arxiv_2407_00688.ParallelPlay
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum

/-!
# Linear Order Vocabulary, Ehrenfeucht–Fraïssé Games, and Quantifier Rank

This module defines the linear order vocabulary `τ_ord = ⟨< ; min, max⟩` and the linear orders
`L_ℓ` of length `ℓ ≥ 1` (on `ℓ + 1` elements) from Section 2 of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`), proves
the easy direction of Ehrenfeucht–Fraïssé games for vocabularies with relations and constants,
and proves Theorem `rosey-fact` (`minQR ℓ = 1 + Nat.log 2 ℓ`).

## Main definitions

- `ordLang`: the vocabulary `⟨< ; min, max⟩`.
- `ordStructure`, `linearOrderBoard`, `LLe`, `LGt`, `LNe`: finite linear orders `L_ℓ` and their
  collections `L_{≤ ℓ}`, `L_{> ℓ}`, and `L_{≠ ℓ}`.
- `minQR`, `minQN`, `minQNStarting`: the functions `r(ℓ)`, `q(ℓ)`, `q_∃(ℓ)`, `q_∀(ℓ)`.
- `EFDuplicatorWins`: `r`-round Ehrenfeucht–Fraïssé game preserving relations and constants.
- `GapClose`: thresholded integer gap indistinguishability (reused for strings in Section 5).

## Main results

- `EFDuplicatorWins.satisfies_iff`: winning positions satisfy the same formulas of quantifier
  rank at most `r`.
- `minQR_eq` (Theorem `rosey-fact`): for every `ℓ ≥ 1`, `minQR ℓ = 1 + Nat.log 2 ℓ`.
- `spoilerWinsWithPattern_of_forget`: transferring a winning strategy along any carrier-preserving
  reduct map (such as forgetting the unary predicate `S` from strings to linear orders).
-/

public section

universe u v w w'

namespace Papers.arxiv_2407_00688

open FirstOrder Language Structure

/-! ### Ehrenfeucht–Fraïssé games with constants -/

section EFGame

/-- `EFDuplicatorWins r A B` asserts that Duplicator has a winning strategy in the `r`-round
Ehrenfeucht–Fraïssé game between pebbled `L`-structures `A` and `B`, where partial isomorphisms
preserve both relations and constants. -/
@[expose] def EFDuplicatorWins {L : Language.{u, v}} :
    ℕ → ∀ {k : ℕ}, PebbledStructure.{u, v, w} L k → PebbledStructure.{u, v, w'} L k → Prop
  | 0, _, A, B => MatchingPair A B
  | r + 1, _, A, B => MatchingPair A B ∧
      (∀ a : A.carrier, ∃ b : B.carrier, EFDuplicatorWins r (A.addPebble a) (B.addPebble b)) ∧
      (∀ b : B.carrier, ∃ a : A.carrier, EFDuplicatorWins r (A.addPebble a) (B.addPebble b))

theorem EFDuplicatorWins.matchingPair {L : Language.{u, v}} {r k : ℕ}
    {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k}
    (h : EFDuplicatorWins r A B) : MatchingPair A B := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

/-- **Ehrenfeucht–Fraïssé easy direction (with constants)**: if Duplicator wins the `r`-round
EF game from `(A, B)`, then `A` and `B` satisfy the same bounded formulas of quantifier rank
at most `r`. -/
theorem EFDuplicatorWins.satisfies_iff {L : Language.{u, v}} [HasNoHigherFunctions L] :
    ∀ {r k : ℕ} {A : PebbledStructure.{u, v, w} L k} {B : PebbledStructure.{u, v, w'} L k},
      EFDuplicatorWins r A B →
      ∀ {φ : L.BoundedFormula Empty k}, Cslib.Logic.FO.quantifierRank φ ≤ r →
        (A.Satisfies φ ↔ B.Satisfies φ)
  | r, _, A, B, h, φ, hqr => by
    induction φ generalizing r with
    | falsum => exact h.matchingPair.satisfies_iff_of_isQF BoundedFormula.IsQF.falsum
    | equal t₁ t₂ =>
      exact h.matchingPair.satisfies_iff_of_isQF (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
    | rel R ts =>
      exact h.matchingPair.satisfies_iff_of_isQF (BoundedFormula.IsAtomic.rel R ts).isQF
    | imp φ₁ φ₂ ih₁ ih₂ =>
      rw [Cslib.Logic.FO.quantifierRank_imp, max_le_iff] at hqr
      rw [PebbledStructure.satisfies_imp_iff, PebbledStructure.satisfies_imp_iff]
      exact imp_congr (ih₁ r A B h hqr.1) (ih₂ r A B h hqr.2)
    | all φ ih =>
      rw [Cslib.Logic.FO.quantifierRank_all] at hqr
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [PebbledStructure.satisfies_all_iff, PebbledStructure.satisfies_all_iff]
      constructor
      · intro hA b
        obtain ⟨a, hab⟩ := h.2.2 b
        exact (ih m (A.addPebble a) (B.addPebble b) hab (by omega)).1 (hA a)
      · intro hB a
        obtain ⟨b, hab⟩ := h.2.1 a
        exact (ih m (A.addPebble a) (B.addPebble b) hab (by omega)).2 (hB b)

/-- A back-and-forth family yields `EFDuplicatorWins`. -/
theorem efDuplicatorWins_of_backAndForth {L : Language.{u, v}}
    (I : ℕ → ∀ {k : ℕ}, PebbledStructure.{u, v, w} L k → PebbledStructure.{u, v, w'} L k → Prop)
    (hmatch : ∀ {r k} {A : PebbledStructure L k} {B : PebbledStructure L k},
      I r A B → MatchingPair A B)
    (hforth : ∀ {r k} {A : PebbledStructure L k} {B : PebbledStructure L k},
      I (r + 1) A B → ∀ a : A.carrier, ∃ b : B.carrier, I r (A.addPebble a) (B.addPebble b))
    (hback : ∀ {r k} {A : PebbledStructure L k} {B : PebbledStructure L k},
      I (r + 1) A B → ∀ b : B.carrier, ∃ a : A.carrier, I r (A.addPebble a) (B.addPebble b)) :
    ∀ {r k : ℕ} {A : PebbledStructure L k} {B : PebbledStructure L k},
      I r A B → EFDuplicatorWins r A B
  | 0, _, _, _, h => hmatch h
  | _ + 1, _, _, _, h =>
      ⟨hmatch h,
        fun a => (hforth h a).imp fun _ hb =>
          efDuplicatorWins_of_backAndForth I hmatch hforth hback hb,
        fun b => (hback h b).imp fun _ ha =>
          efDuplicatorWins_of_backAndForth I hmatch hforth hback ha⟩

end EFGame

/-! ### Strategy transfer across language reducts -/

section LanguageTransfer

/-- Transfer a winning fixed-pattern strategy along a carrier-preserving reduct map `F`
(for example, forgetting the unary predicate `S` from strings to linear orders). -/
theorem spoilerWinsWithPattern_of_forget {L₁ L₂ : Language.{u, v}}
    (F : ∀ {k : ℕ}, PebbledStructure.{u, v, w} L₁ k → PebbledStructure.{u, v, w} L₂ k)
    (hcarrier : ∀ {k} (A : PebbledStructure L₁ k), (F A).carrier = A.carrier)
    (hadd : ∀ {k} (A : PebbledStructure L₁ k) (a : A.carrier),
      F (A.addPebble a) = (F A).addPebble (hcarrier A ▸ a))
    (hmatch : ∀ {k} {A B : PebbledStructure L₁ k}, MatchingPair A B → MatchingPair (F A) (F B))
    {P : List Quantifier} {k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L₁ k)}
    (hwin : SpoilerWinsWithPattern L₂ P (F '' 𝒜) (F '' ℬ)) :
    SpoilerWinsWithPattern L₁ P 𝒜 ℬ := by
  induction P generalizing k with
  | nil =>
    rw [spoilerWinsWithPattern_nil_iff] at hwin ⊢
    exact fun A hA B hB hm => hwin (F A) ⟨A, hA, rfl⟩ (F B) ⟨B, hB, rfl⟩ (hmatch hm)
  | cons q P ih =>
    cases q with
    | ex =>
      obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_ex_iff.1 hwin
      rw [spoilerWinsWithPattern_ex_iff]
      let move₁ : ∀ A : 𝒜, A.1.carrier := fun A =>
        (hcarrier A.1) ▸ move ⟨F A.1, ⟨A.1, A.2, rfl⟩⟩
      refine ⟨move₁, ih (hnext.mono ?_ ?_)⟩
      · rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
        refine ⟨⟨F A.1, ⟨A.1, A.2, rfl⟩⟩, ?_⟩
        rw [hadd A.1 (move₁ A)]
        congr 1
        simp only [move₁, eqRec_eq_cast, cast_cast, cast_eq]
      · rintro _ ⟨_, hmem, rfl⟩
        obtain ⟨B, hB, b, rfl⟩ := mem_obliviousExtend_iff.1 hmem
        exact mem_obliviousExtend_iff.2 ⟨F B, ⟨B, hB, rfl⟩, hcarrier B ▸ b, hadd B b⟩
    | all =>
      obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_all_iff.1 hwin
      rw [spoilerWinsWithPattern_all_iff]
      let move₁ : ∀ B : ℬ, B.1.carrier := fun B =>
        (hcarrier B.1) ▸ move ⟨F B.1, ⟨B.1, B.2, rfl⟩⟩
      refine ⟨move₁, ih (hnext.mono ?_ ?_)⟩
      · rintro _ ⟨_, hmem, rfl⟩
        obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hmem
        exact mem_obliviousExtend_iff.2 ⟨F A, ⟨A, hA, rfl⟩, hcarrier A ▸ a, hadd A a⟩
      · rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
        refine ⟨⟨F B.1, ⟨B.1, B.2, rfl⟩⟩, ?_⟩
        rw [hadd B.1 (move₁ B)]
        congr 1
        simp only [move₁, eqRec_eq_cast, cast_cast, cast_eq]

end LanguageTransfer

/-! ### Linear order vocabulary `τ_ord = ⟨< ; min, max⟩` -/

/-- Constant symbols `min` and `max` of `τ_ord` (and `τ_string`). -/
inductive OrdConst : Type
  /-- Minimum element constant `min`. -/
  | min
  /-- Maximum element constant `max`. -/
  | max
  deriving DecidableEq, Repr

/-- Equivalence between `OrdConst` and `Bool`. -/
def OrdConst.equivBool : OrdConst ≃ Bool where
  toFun
    | .min => false
    | .max => true
  invFun
    | false => .min
    | true => .max
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeOrdConst : Fintype OrdConst :=
  Fintype.ofEquiv Bool OrdConst.equivBool.symm

/-- Relation symbols of `τ_ord`: a single binary strict order relation `<`. -/
inductive OrdRel : ℕ → Type
  /-- Strict linear order `<`. -/
  | lt : OrdRel 2
  deriving DecidableEq

instance instFiniteSigmaOrdRel : Finite (Σ l, OrdRel l) := by
  refine Finite.of_equiv Unit ⟨fun _ => ⟨2, .lt⟩, fun _ => (), fun _ => rfl, ?_⟩
  rintro ⟨_, r⟩
  cases r
  rfl

/-- The vocabulary `τ_ord = ⟨< ; min, max⟩` of linear orders (Section 2). -/
@[expose] def ordLang : Language.{0, 0} where
  Functions
    | 0 => OrdConst
    | _ + 1 => PEmpty
  Relations := OrdRel

instance instHasNoHigherFunctionsOrdLang : HasNoHigherFunctions ordLang where
  isEmpty_functions _ := inferInstanceAs (IsEmpty PEmpty)

instance instFiniteOrdLangRelations : Finite (Σ l, ordLang.Relations l) :=
  instFiniteSigmaOrdRel

instance instFintypeOrdLangConstants : Fintype ordLang.Constants :=
  instFintypeOrdConst

instance instFiniteOrdLangConstants : Finite ordLang.Constants :=
  inferInstanceAs (Finite OrdConst)

/-- Standard `τ_ord`-structure `L_ℓ` on `Fin (ℓ + 1)` (length `ℓ`, universe size `ℓ + 1`),
interpreting `<` as the standard strict order, `min` as `0`, and `max` as `ℓ`. -/
@[expose, instance_reducible] def ordStructure (ℓ : ℕ) : ordLang.Structure (Fin (ℓ + 1)) where
  funMap {n} f _ :=
    match n, f with
    | 0, .min => ⟨0, Nat.zero_lt_succ ℓ⟩
    | 0, .max => ⟨ℓ, Nat.lt_succ_self ℓ⟩
    | _ + 1, f => PEmpty.elim f
  RelMap {n} R v :=
    match n, R with
    | 2, .lt => v 0 < v 1

/-- The unpebbled linear order board `L_ℓ` of length `ℓ`. -/
@[expose] def linearOrderBoard (ℓ : ℕ) : PebbledStructure.{0, 0, 0} ordLang 0 where
  carrier := Fin (ℓ + 1)
  struct := ordStructure ℓ
  nonempty := ⟨⟨0, Nat.zero_lt_succ ℓ⟩⟩
  pebbles := Fin.elim0

/-- The set `L_{≤ ℓ}` of finite linear orders of length `1 ≤ m ≤ ℓ` (Section 2). -/
def LLe (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} ordLang 0) :=
  { A | ∃ m : ℕ, 1 ≤ m ∧ m ≤ ℓ ∧ A = linearOrderBoard m }

theorem mem_LLe_iff {ℓ : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang 0} :
    A ∈ LLe ℓ ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ ℓ ∧ A = linearOrderBoard m := Iff.rfl

/-- The set `L_{> ℓ}` of finite linear orders of length `m > ℓ` (Section 2). -/
def LGt (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} ordLang 0) :=
  { A | ∃ m : ℕ, ℓ < m ∧ A = linearOrderBoard m }

theorem mem_LGt_iff {ℓ : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang 0} :
    A ∈ LGt ℓ ↔ ∃ m : ℕ, ℓ < m ∧ A = linearOrderBoard m := Iff.rfl

/-- The set `L_{≠ ℓ}` of all finite linear orders of length `m ≥ 1` with `m ≠ ℓ`. -/
def LNe (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} ordLang 0) :=
  { A | ∃ m : ℕ, 1 ≤ m ∧ m ≠ ℓ ∧ A = linearOrderBoard m }

theorem mem_LNe_iff {ℓ : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang 0} :
    A ∈ LNe ℓ ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≠ ℓ ∧ A = linearOrderBoard m := Iff.rfl

/-- Minimum quantifier rank `r(ℓ)` needed to separate `L_{≤ ℓ}` from `L_{> ℓ}` (Section 4). -/
noncomputable def minQR (ℓ : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ φ : ordLang.Sentence,
    Cslib.Logic.FO.quantifierRank φ ≤ r ∧ Separates φ (LLe ℓ) (LGt ℓ) }

theorem minQR_le {ℓ r : ℕ} {φ : ordLang.Sentence}
    (hqr : Cslib.Logic.FO.quantifierRank φ ≤ r) (hsep : Separates φ (LLe ℓ) (LGt ℓ)) :
    minQR ℓ ≤ r :=
  Nat.sInf_le ⟨φ, hqr, hsep⟩

/-- Minimum quantifier number `q(ℓ)` needed to separate `L_{≤ ℓ}` from `L_{> ℓ}` (Section 4). -/
noncomputable def minQN (ℓ : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ φ : ordLang.Sentence, quantifierCount φ ≤ r ∧ Separates φ (LLe ℓ) (LGt ℓ) }

theorem minQN_le {ℓ r : ℕ} {φ : ordLang.Sentence}
    (hqc : quantifierCount φ ≤ r) (hsep : Separates φ (LLe ℓ) (LGt ℓ)) :
    minQN ℓ ≤ r :=
  Nat.sInf_le ⟨φ, hqc, hsep⟩

theorem le_minQN {ℓ m : ℕ}
    (hne : ∃ r, ∃ φ : ordLang.Sentence, quantifierCount φ ≤ r ∧ Separates φ (LLe ℓ) (LGt ℓ))
    (hle : ∀ r, (∃ φ : ordLang.Sentence, quantifierCount φ ≤ r ∧ Separates φ (LLe ℓ) (LGt ℓ)) →
      m ≤ r) :
    m ≤ minQN ℓ :=
  le_csInf hne hle

/-- Minimum quantifier number `q_Q(ℓ)` needed to separate `L_{≤ ℓ}` from `L_{> ℓ}` by a prenex
sentence starting with quantifier `Q ∈ {∃, ∀}` (Section 4). -/
noncomputable def minQNStarting (Q : Quantifier) (ℓ : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ P : List Quantifier, P.length = r ∧ P.head? = some Q ∧
    ∃ φ : ordLang.Sentence, HasPrefix P φ ∧ Separates φ (LLe ℓ) (LGt ℓ) }

theorem minQNStarting_le {Q : Quantifier} {ℓ : ℕ} {P : List Quantifier}
    (hhead : P.head? = some Q) {φ : ordLang.Sentence}
    (hpre : HasPrefix P φ) (hsep : Separates φ (LLe ℓ) (LGt ℓ)) :
    minQNStarting Q ℓ ≤ P.length :=
  Nat.sInf_le ⟨P, rfl, hhead, φ, hpre, hsep⟩

/-! ### Gap-threshold EF invariant and Theorem `rosey-fact` -/

/-- Two integer gaps are indistinguishable at threshold `P`: they are equal, or both at least `P`,
or both at most `-P`. -/
@[expose] def GapClose (P x y : ℤ) : Prop :=
  x = y ∨ (P ≤ x ∧ P ≤ y) ∨ (x ≤ -P ∧ y ≤ -P)

theorem gapClose_iff {P x y : ℤ} :
    GapClose P x y ↔ x = y ∨ (P ≤ x ∧ P ≤ y) ∨ (x ≤ -P ∧ y ≤ -P) := Iff.rfl

theorem GapClose.mono {P Q x y : ℤ} (hPQ : Q ≤ P) (h : GapClose P x y) : GapClose Q x y := by
  unfold GapClose at *; omega

theorem GapClose.neg {P x y : ℤ} (h : GapClose P x y) : GapClose P (-x) (-y) := by
  unfold GapClose at *; omega

theorem GapClose.symm {P x y : ℤ} (h : GapClose P x y) : GapClose P y x := by
  unfold GapClose at *; omega

/-- Splitting a positive gap indistinguishable at threshold `2 * P` into two positive parts. -/
theorem GapClose.split {P G H u : ℤ} (hP : 1 ≤ P) (hH : 0 < H)
    (h : GapClose (2 * P) G H) (hu : 0 < u) (huG : u < G) :
    ∃ v : ℤ, 0 < v ∧ v < H ∧ GapClose P u v ∧ GapClose P (G - u) (H - v) := by
  unfold GapClose at *
  rcases h with h | h | h
  · exact ⟨u, by omega, by omega, by omega, by omega⟩
  · by_cases hu' : u < P
    · exact ⟨u, by omega, by omega, by omega, by omega⟩
    · by_cases hu'' : G - u < P
      · exact ⟨H - (G - u), by omega, by omega, by omega, by omega⟩
      · exact ⟨P, by omega, by omega, by omega, by omega⟩
  · omega

/-- A `k`-pebbled `τ_ord`-structure on `Fin (m + 1)`. -/
@[expose] def ordPebbled (m : ℕ) {k : ℕ} (a : Fin k → Fin (m + 1)) :
    PebbledStructure.{0, 0, 0} ordLang k where
  carrier := Fin (m + 1)
  struct := ordStructure m
  nonempty := ⟨⟨0, Nat.zero_lt_succ m⟩⟩
  pebbles := a

/-- Coordinate of a pebble or constant in `ordPebbled m a`. -/
def ordCoord {m k : ℕ} (a : Fin k → Fin (m + 1)) : Fin k ⊕ ordLang.Constants → ℤ
  | .inl i => (a i).val
  | .inr .min => 0
  | .inr .max => m

theorem ordCoord_eq_evalAtom_val {m k : ℕ} (a : Fin k → Fin (m + 1))
    (x : Fin k ⊕ ordLang.Constants) :
    ordCoord a x = (((ordPebbled m a).evalAtom x : Fin (m + 1)).val : ℤ) := by
  rcases x with i | c
  · rw [PebbledStructure.evalAtom_inl]; rfl
  · rw [PebbledStructure.evalAtom_inr]
    cases c <;> rfl

theorem ordCoord_bounds {m k : ℕ} (a : Fin k → Fin (m + 1)) (x : Fin k ⊕ ordLang.Constants) :
    0 ≤ ordCoord a x ∧ ordCoord a x ≤ m := by
  rw [ordCoord_eq_evalAtom_val]
  exact ⟨Nat.cast_nonneg _, by have := ((ordPebbled m a).evalAtom x).isLt; omega⟩

/-- The `r`-round EF invariant on two pebbled linear orders: all pairwise gaps between pebbles
and endpoints (`min = 0`, `max = m`) satisfy `GapClose (2 ^ r)`. -/
private def OrdGood {m n k : ℕ} (r : ℕ) (a : Fin k → Fin (m + 1)) (b : Fin k → Fin (n + 1)) :
    Prop :=
  ∀ x y : Fin k ⊕ ordLang.Constants,
    GapClose (2 ^ r) (ordCoord a y - ordCoord a x) (ordCoord b y - ordCoord b x)

private theorem OrdGood.matchingPair {m n k r : ℕ} {a : Fin k → Fin (m + 1)}
    {b : Fin k → Fin (n + 1)} (h : OrdGood r a b) :
    MatchingPair (ordPebbled m a) (ordPebbled n b) := by
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hlt : ∀ x y, ordCoord a x < ordCoord a y ↔ ordCoord b x < ordCoord b y := fun x y => by
    have hxy := h x y
    unfold GapClose at hxy
    omega
  have heq : ∀ x y, ordCoord a x = ordCoord a y ↔ ordCoord b x = ordCoord b y := fun x y => by
    have hxy := h x y
    unfold GapClose at hxy
    omega
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · let xA : Fin (m + 1) := (ordPebbled m a).evalAtom x
    let yA : Fin (m + 1) := (ordPebbled m a).evalAtom y
    let xB : Fin (n + 1) := (ordPebbled n b).evalAtom x
    let yB : Fin (n + 1) := (ordPebbled n b).evalAtom y
    change xA = yA ↔ xB = yB
    have hA : xA = yA ↔ ordCoord a x = ordCoord a y := by
      rw [ordCoord_eq_evalAtom_val, ordCoord_eq_evalAtom_val, Fin.ext_iff]
      change xA.val = yA.val ↔ (xA.val : ℤ) = (yA.val : ℤ)
      omega
    have hB : xB = yB ↔ ordCoord b x = ordCoord b y := by
      rw [ordCoord_eq_evalAtom_val, ordCoord_eq_evalAtom_val, Fin.ext_iff]
      change xB.val = yB.val ↔ (xB.val : ℤ) = (yB.val : ℤ)
      omega
    exact (hA.trans (heq x y)).trans hB.symm
  · cases R with
    | lt =>
      let a0 : Fin (m + 1) := (ordPebbled m a).evalAtom (f 0)
      let a1 : Fin (m + 1) := (ordPebbled m a).evalAtom (f 1)
      let b0 : Fin (n + 1) := (ordPebbled n b).evalAtom (f 0)
      let b1 : Fin (n + 1) := (ordPebbled n b).evalAtom (f 1)
      change a0 < a1 ↔ b0 < b1
      have hA : a0 < a1 ↔ ordCoord a (f 0) < ordCoord a (f 1) := by
        rw [ordCoord_eq_evalAtom_val, ordCoord_eq_evalAtom_val, Fin.lt_def]
        change a0.val < a1.val ↔ (a0.val : ℤ) < (a1.val : ℤ)
        omega
      have hB : b0 < b1 ↔ ordCoord b (f 0) < ordCoord b (f 1) := by
        rw [ordCoord_eq_evalAtom_val, ordCoord_eq_evalAtom_val, Fin.lt_def]
        change b0.val < b1.val ↔ (b0.val : ℤ) < (b1.val : ℤ)
        omega
      exact (hA.trans (hlt (f 0) (f 1))).trans hB.symm

private theorem OrdGood.snoc {m n k r : ℕ} {a : Fin k → Fin (m + 1)} {b : Fin k → Fin (n + 1)}
    (h : OrdGood (r + 1) a b) (c : Fin (m + 1)) (d : Fin (n + 1))
    (hnew : ∀ x : Fin k ⊕ ordLang.Constants,
      GapClose (2 ^ r) ((c.val : ℤ) - ordCoord a x) ((d.val : ℤ) - ordCoord b x)) :
    OrdGood r (Fin.snoc a c) (Fin.snoc b d) := by
  have liftCoord : ∀ {m' : ℕ} (u : Fin k → Fin (m' + 1)) (v : Fin (m' + 1))
      (x : Fin (k + 1) ⊕ ordLang.Constants),
      (∃ x' : Fin k ⊕ ordLang.Constants, ordCoord (Fin.snoc u v) x = ordCoord u x' ∧
        ∀ {n' : ℕ} (w : Fin k → Fin (n' + 1)) (z : Fin (n' + 1)),
          ordCoord (Fin.snoc w z) x = ordCoord w x') ∨
      (x = .inl (Fin.last k)) := by
    intro m' u v x
    rcases x with i | c'
    · induction i using Fin.lastCases with
      | last => exact Or.inr rfl
      | cast j =>
        left
        refine ⟨.inl j, by simp [ordCoord], fun w z => by simp [ordCoord]⟩
    · left
      refine ⟨.inr c', by cases c' <;> rfl, fun _ _ => by cases c' <;> rfl⟩
  intro x y
  rcases liftCoord a c x with ⟨x', hxA, hxB⟩ | rfl <;>
    rcases liftCoord a c y with ⟨y', hyA, hyB⟩ | rfl
  · rw [hxA, hxB b d, hyA, hyB b d]
    exact (h x' y').mono (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
  · rw [hxA, hxB b d]
    simpa [ordCoord] using hnew x'
  · rw [hyA, hyB b d]
    have hn := (hnew y').neg
    simpa [ordCoord, neg_sub] using hn
  · simp [GapClose]

private theorem OrdGood.forth {m n k r : ℕ} {a : Fin k → Fin (m + 1)} {b : Fin k → Fin (n + 1)}
    (h : OrdGood (r + 1) a b) (c : Fin (m + 1)) :
    ∃ d : Fin (n + 1), OrdGood r (Fin.snoc a c) (Fin.snoc b d) := by
  have hP : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 : ∀ x y, GapClose (2 * 2 ^ r) (ordCoord a y - ordCoord a x)
      (ordCoord b y - ordCoord b x) := fun x y => by
    simpa only [pow_succ, mul_comm] using h x y
  by_cases hx : ∃ x : Fin k ⊕ ordLang.Constants, ordCoord a x = c.val
  · obtain ⟨x₀, hx₀⟩ := hx
    refine ⟨(ordPebbled n b).evalAtom x₀, h.snoc c _ fun x => ?_⟩
    rw [← ordCoord_eq_evalAtom_val b x₀, ← hx₀]
    exact (h x x₀).mono (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
  · push Not at hx
    classical
    have hc0 : (0 : ℤ) < c.val := by
      have hne := hx (.inr .min)
      simp only [ordCoord] at hne
      omega
    have hcm : (c.val : ℤ) < m := by
      have hne := hx (.inr .max)
      simp only [ordCoord] at hne
      have := c.isLt
      omega
    obtain ⟨pl, hmem_l, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun x : Fin k ⊕ ordLang.Constants => ordCoord a x < c.val)
      (ordCoord a)
      ⟨.inr .min, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [ordCoord] using hc0⟩⟩
    obtain ⟨pr, hmem_r, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun x : Fin k ⊕ ordLang.Constants => (c.val : ℤ) < ordCoord a x)
      (ordCoord a)
      ⟨.inr .max, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [ordCoord] using hcm⟩⟩
    have hpl := (Finset.mem_filter.1 hmem_l).2
    have hpr := (Finset.mem_filter.1 hmem_r).2
    have hG := h2 pl pr
    have hHpos : 0 < ordCoord b pr - ordCoord b pl := by unfold GapClose at hG; omega
    obtain ⟨v, hv0, hvH, hv1, hv2⟩ :=
      GapClose.split (u := (c.val : ℤ) - ordCoord a pl) hP hHpos hG (by omega) (by omega)
    have hbl := ordCoord_bounds b pl
    have hbr := ordCoord_bounds b pr
    let d : Fin (n + 1) := ⟨(ordCoord b pl + v).toNat, by omega⟩
    have hd : (d.val : ℤ) = ordCoord b pl + v := by
      simp only [d]; omega
    refine ⟨d, h.snoc c d fun x => ?_⟩
    rw [hd]
    rcases lt_or_gt_of_ne (hx x) with hlt | hgt
    · have hle := hmax x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
      have hp := h2 x pl
      unfold GapClose at hp hv1 ⊢
      omega
    · have hle := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
      have hp := h2 pr x
      unfold GapClose at hp hv2 ⊢
      omega

private theorem OrdGood.symm {m n k r : ℕ} {a : Fin k → Fin (m + 1)} {b : Fin k → Fin (n + 1)}
    (h : OrdGood r a b) : OrdGood r b a :=
  fun x y => (h x y).symm

/-- Duplicator wins the `r`-round EF game (with `min, max` constants) on `L_m` and `L_n` whenever
both lengths are at least `2 ^ r`. -/
theorem efDuplicatorWins_linearOrderBoard {m n r : ℕ} (hm : 2 ^ r ≤ m) (hn : 2 ^ r ≤ n) :
    EFDuplicatorWins r (linearOrderBoard m) (linearOrderBoard n) := by
  have hinit : OrdGood r (Fin.elim0 : Fin 0 → Fin (m + 1)) (Fin.elim0 : Fin 0 → Fin (n + 1)) := by
    have hm' : (2 : ℤ) ^ r ≤ m := by exact_mod_cast hm
    have hn' : (2 : ℤ) ^ r ≤ n := by exact_mod_cast hn
    rintro (i | c₁) (j | c₂)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · cases c₁ <;> cases c₂ <;>
        simp only [ordCoord, GapClose, sub_self, sub_zero, zero_sub, true_or]
      · right; left; exact ⟨hm', hn'⟩
      · right; right; exact ⟨by omega, by omega⟩
  have hbf : ∀ {r' k : ℕ} {a : Fin k → Fin (m + 1)} {b : Fin k → Fin (n + 1)},
      OrdGood r' a b → EFDuplicatorWins r' (ordPebbled m a) (ordPebbled n b) := by
    intro r'
    induction r' with
    | zero => exact fun h => h.matchingPair
    | succ r' ih =>
      intro k a b h
      refine ⟨h.matchingPair, fun c => ?_, fun d => ?_⟩
      · obtain ⟨d, hd⟩ := h.forth c
        exact ⟨d, ih hd⟩
      · obtain ⟨c, hc⟩ := h.symm.forth d
        exact ⟨c, ih hc.symm⟩
  exact hbf hinit

/-! ### Explicit halving formula for the QR upper bound -/

/-- The `τ_ord`-term for constant `min`. -/
def ordMinTerm {k : ℕ} : ordLang.Term (Empty ⊕ Fin k) :=
  Term.func (l := 0) OrdConst.min Fin.elim0

/-- The `τ_ord`-term for constant `max`. -/
def ordMaxTerm {k : ℕ} : ordLang.Term (Empty ⊕ Fin k) :=
  Term.func (l := 0) OrdConst.max Fin.elim0

/-- Atomic formula asserting `t₁ < t₂` in `τ_ord`. -/
def ordLtFormula {k : ℕ} (t₁ t₂ : ordLang.Term (Empty ⊕ Fin k)) :
    ordLang.BoundedFormula Empty k :=
  BoundedFormula.rel (R := (OrdRel.lt : ordLang.Relations 2)) ![t₁, t₂]

/-- Recursive halving formula `distGeFormula d t₁ t₂` asserting `t₁ + d ≤ t₂` with quantifier rank
at most `Nat.clog 2 d`. -/
def distGeFormula : (d : ℕ) → ∀ {k : ℕ},
    ordLang.Term (Empty ⊕ Fin k) → ordLang.Term (Empty ⊕ Fin k) → ordLang.BoundedFormula Empty k
  | 0, _, t₁, t₂ => t₁.bdEqual t₂ ⊔ ordLtFormula t₁ t₂
  | 1, _, t₁, t₂ => ordLtFormula t₁ t₂
  | d + 2, k, t₁, t₂ =>
      let d₁ := (d + 2) / 2
      let d₂ := (d + 2) - d₁
      have hd₁ : d₁ < d + 2 := Nat.div_lt_self (by omega) (by omega)
      have hd₂ : d₂ < d + 2 := by omega
      (distGeFormula d₁ (t₁.liftAt 1 k) (.var (.inr (Fin.last k))) ⊓
        distGeFormula d₂ (.var (.inr (Fin.last k))) (t₂.liftAt 1 k)).ex
termination_by d => d

private theorem realize_liftAt_one_term {m k : ℕ} (t : ordLang.Term (Empty ⊕ Fin k))
    (xs : Fin k → Fin (m + 1)) (z : Fin (m + 1)) :
    @Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim (Fin.snoc xs z))
      (t.liftAt 1 k) =
    @Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim xs) t := by
  let _ := ordStructure m
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [Term.liftAt, Term.relabel, Term.realize, Sum.map_inr, Sum.elim_inr]
      have hlt : (i : ℕ) < k := i.isLt
      simp [Fin.snoc, hlt]
  | func f ts ih =>
    simp only [Term.liftAt, Term.relabel, Term.realize]
    congr 1
    funext i
    exact ih i

private theorem realize_ordLtFormula {m k : ℕ} (t₁ t₂ : ordLang.Term (Empty ⊕ Fin k))
    (xs : Fin k → Fin (m + 1)) :
    @BoundedFormula.Realize ordLang (Fin (m + 1)) (ordStructure m) Empty k
      (ordLtFormula t₁ t₂) Empty.elim xs ↔
    @Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim xs) t₁ <
      @Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim xs) t₂ := by
  let _ := ordStructure m
  change Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] 0) <
    Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] 1) ↔ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem quantifierRank_ordLtFormula {k : ℕ} (t₁ t₂ : ordLang.Term (Empty ⊕ Fin k)) :
    Cslib.Logic.FO.quantifierRank (ordLtFormula t₁ t₂) = 0 :=
  Cslib.Logic.FO.quantifierRank_rel (L := ordLang) (R := (OrdRel.lt : ordLang.Relations 2))
    ![t₁, t₂]

private theorem realize_distGeFormula :
    ∀ (d : ℕ) {m k : ℕ} (t₁ t₂ : ordLang.Term (Empty ⊕ Fin k)) (xs : Fin k → Fin (m + 1)),
      @BoundedFormula.Realize ordLang (Fin (m + 1)) (ordStructure m) Empty k
        (distGeFormula d t₁ t₂) Empty.elim xs ↔
      (@Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim xs) t₁).val + d ≤
        (@Term.realize ordLang (Fin (m + 1)) (ordStructure m) _ (Sum.elim Empty.elim xs) t₂).val
  | 0, m, k, t₁, t₂, xs => by
    let _ := ordStructure m
    simp only [distGeFormula, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      Nat.add_zero]
    rw [realize_ordLtFormula, Fin.ext_iff, Fin.lt_def]
    omega
  | 1, m, k, t₁, t₂, xs => by
    let _ := ordStructure m
    simp only [distGeFormula]
    rw [realize_ordLtFormula, Fin.lt_def]
    omega
  | d + 2, m, k, t₁, t₂, xs => by
    let _ := ordStructure m
    have hd₁ : (d + 2) / 2 < d + 2 := Nat.div_lt_self (by omega) (by omega)
    have hd₂ : (d + 2) - (d + 2) / 2 < d + 2 := by omega
    rw [distGeFormula]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    constructor
    · rintro ⟨z, hz₁, hz₂⟩
      have h1 := (realize_distGeFormula ((d + 2) / 2) _ _ (Fin.snoc xs z)).1 hz₁
      have h2 := (realize_distGeFormula ((d + 2) - (d + 2) / 2) _ _ (Fin.snoc xs z)).1 hz₂
      simp only [realize_liftAt_one_term, Term.realize, Sum.elim_inr, Fin.snoc_last] at h1 h2
      omega
    · intro hle
      let v₁ := (@Term.realize ordLang (Fin (m + 1)) (ordStructure m) _
        (Sum.elim Empty.elim xs) t₁).val
      let v₂ := (@Term.realize ordLang (Fin (m + 1)) (ordStructure m) _
        (Sum.elim Empty.elim xs) t₂).val
      have hv₂ : v₂ < m + 1 := (@Term.realize ordLang (Fin (m + 1)) (ordStructure m) _
        (Sum.elim Empty.elim xs) t₂).isLt
      let z : Fin (m + 1) := ⟨v₁ + (d + 2) / 2, by omega⟩
      refine ⟨z, ?_, ?_⟩
      · refine (realize_distGeFormula ((d + 2) / 2) _ _ (Fin.snoc xs z)).2 ?_
        simp only [realize_liftAt_one_term, Term.realize, Sum.elim_inr, Fin.snoc_last, z]
        omega
      · refine (realize_distGeFormula ((d + 2) - (d + 2) / 2) _ _ (Fin.snoc xs z)).2 ?_
        simp only [realize_liftAt_one_term, Term.realize, Sum.elim_inr, Fin.snoc_last, z]
        omega
termination_by d => d

private theorem quantifierRank_distGeFormula_le :
    ∀ (d : ℕ) {k : ℕ} (t₁ t₂ : ordLang.Term (Empty ⊕ Fin k)),
      Cslib.Logic.FO.quantifierRank (distGeFormula d t₁ t₂) ≤ Nat.clog 2 d
  | 0, _, _, _ => by
    simp only [distGeFormula, Cslib.Logic.FO.quantifierRank_sup,
      Cslib.Logic.FO.quantifierRank_bdEqual, quantifierRank_ordLtFormula,
      max_self, Nat.zero_le]
  | 1, _, _, _ => by
    simp only [distGeFormula, quantifierRank_ordLtFormula, Nat.zero_le]
  | d + 2, k, t₁, t₂ => by
    have hd₁ : (d + 2) / 2 < d + 2 := Nat.div_lt_self (by omega) (by omega)
    have hd₂ : (d + 2) - (d + 2) / 2 < d + 2 := by omega
    rw [distGeFormula]
    simp only [Cslib.Logic.FO.quantifierRank_ex, Cslib.Logic.FO.quantifierRank_inf]
    have ih₁ := quantifierRank_distGeFormula_le ((d + 2) / 2)
      (t₁.liftAt 1 k) (.var (.inr (Fin.last k)))
    have ih₂ := quantifierRank_distGeFormula_le ((d + 2) - (d + 2) / 2)
      (.var (.inr (Fin.last k))) (t₂.liftAt 1 k)
    have hclog_pos : 1 ≤ Nat.clog 2 (d + 2) := by
      have h2 : Nat.clog 2 2 = 1 := by decide
      have : Nat.clog 2 2 ≤ Nat.clog 2 (d + 2) := Nat.clog_mono_right 2 (by omega)
      omega
    have hpow : d + 2 ≤ 2 ^ Nat.clog 2 (d + 2) := Nat.le_pow_clog (by norm_num) (d + 2)
    have hhalf₁ : (d + 2) / 2 ≤ 2 ^ (Nat.clog 2 (d + 2) - 1) := by
      have : 2 * 2 ^ (Nat.clog 2 (d + 2) - 1) = 2 ^ Nat.clog 2 (d + 2) := by
        rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
      omega
    have hhalf₂ : (d + 2) - (d + 2) / 2 ≤ 2 ^ (Nat.clog 2 (d + 2) - 1) := by
      have : 2 * 2 ^ (Nat.clog 2 (d + 2) - 1) = 2 ^ Nat.clog 2 (d + 2) := by
        rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
      omega
    have h1 : Nat.clog 2 ((d + 2) / 2) ≤ Nat.clog 2 (d + 2) - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).2 hhalf₁
    have h2 : Nat.clog 2 ((d + 2) - (d + 2) / 2) ≤ Nat.clog 2 (d + 2) - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).2 hhalf₂
    omega
termination_by d => d

/-- There is a `τ_ord`-sentence of quantifier rank at most `1 + Nat.log 2 ℓ` separating
`L_{≤ ℓ}` from `L_{> ℓ}` for every `ℓ : ℕ`. -/
theorem exists_sentence_quantifierRank_le (ℓ : ℕ) :
    ∃ φ : ordLang.Sentence,
      Cslib.Logic.FO.quantifierRank φ ≤ 1 + Nat.log 2 ℓ ∧ Separates φ (LLe ℓ) (LGt ℓ) := by
  let φ : ordLang.Sentence := (distGeFormula (ℓ + 1) ordMinTerm ordMaxTerm).not
  refine ⟨φ, ?_, separates_iff.2 ⟨?_, ?_⟩⟩
  · have hclog : Nat.clog 2 (ℓ + 1) ≤ 1 + Nat.log 2 ℓ := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), add_comm 1]
      exact Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ)
    simpa only [φ, Cslib.Logic.FO.quantifierRank_not] using
      (quantifierRank_distGeFormula_le (ℓ + 1) ordMinTerm ordMaxTerm).trans hclog
  · rintro _ ⟨m, _, hm, rfl⟩
    rw [PebbledStructure.satisfies_not_iff, PebbledStructure.satisfies_iff_realize]
    change ¬ @BoundedFormula.Realize ordLang (Fin (m + 1)) (ordStructure m) Empty 0
      (distGeFormula (ℓ + 1) ordMinTerm ordMaxTerm) Empty.elim Fin.elim0
    rw [realize_distGeFormula]
    change ¬ (0 + (ℓ + 1) ≤ m)
    omega
  · rintro _ ⟨m, hm, rfl⟩ hsat
    rw [PebbledStructure.satisfies_not_iff, PebbledStructure.satisfies_iff_realize] at hsat
    apply hsat
    change @BoundedFormula.Realize ordLang (Fin (m + 1)) (ordStructure m) Empty 0
      (distGeFormula (ℓ + 1) ordMinTerm ordMaxTerm) Empty.elim Fin.elim0
    rw [realize_distGeFormula]
    change 0 + (ℓ + 1) ≤ m
    omega

/-- **Theorem `rosey-fact` (Quantifier Rank, Section 4)**: for every `ℓ ≥ 1`, the minimum
quantifier rank needed to separate `L_{≤ ℓ}` from `L_{> ℓ}` is `1 + ⌊log₂ ℓ⌋`. -/
theorem minQR_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : minQR ℓ = 1 + Nat.log 2 ℓ := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (exists_sentence_quantifierRank_le ℓ)
  · refine le_csInf ⟨1 + Nat.log 2 ℓ, exists_sentence_quantifierRank_le ℓ⟩ ?_
    rintro r ⟨φ, hqr, hsep⟩
    by_contra hlt
    have hr : r ≤ Nat.log 2 ℓ := by omega
    have hpow : 2 ^ r ≤ ℓ := (Nat.pow_le_pow_right (by norm_num) hr).trans
      (Nat.pow_log_le_self 2 (by omega))
    have hef := efDuplicatorWins_linearOrderBoard hpow (hpow.trans (Nat.le_succ ℓ))
    have hiff := hef.satisfies_iff hqr
    have hA : (linearOrderBoard ℓ).Satisfies φ := hsep.left ⟨ℓ, hℓ, le_refl ℓ, rfl⟩
    have hB : ¬ (linearOrderBoard (ℓ + 1)).Satisfies φ :=
      hsep.right ⟨ℓ + 1, Nat.lt_succ_self ℓ, rfl⟩
    exact hB (hiff.1 hA)

/-- Real-valued floor-logarithm form of Theorem `rosey-fact`: `r(ℓ) = 1 + ⌊log₂ ℓ⌋`. -/
theorem minQR_eq_floor_logb {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (minQR ℓ : ℤ) = 1 + ⌊Real.logb 2 ℓ⌋ := by
  rw [minQR_eq hℓ]
  have hlog : (Nat.log 2 ℓ : ℤ) = ⌊Real.logb 2 ℓ⌋ := by
    symm
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast, Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
        Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    · rw [Int.cast_natCast, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
      have hcast : (Nat.log 2 ℓ : ℝ) + 1 = ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast]
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ℓ
  omega

end Papers.arxiv_2407_00688
