module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.LinearOrders
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Binary Strings, Proposition 14, Permutation Partitioning, and Lemma 15

This module formalizes:
- Vocabulary `tauString = ⟨<, S; min, max⟩` and binary string structures `B_str hn w`,
- Proposition 14 (One vs. One upper and lower bounds for separating strings),
- Multi-round existential pebble sequences and the permutation isomorphism-class partitioning lemma,
- Lemma 15 (`(Nat.clog t (f n)).factorial ≥ f n` for `f n → ∞`).
-/

public section

open FirstOrder Language Structure

universe u v w

namespace Papers.lipics_mfcs_2024_34

/-! ### Vocabulary of binary strings -/

/-- Unary `S` predicate symbol token for `tauString`. -/
inductive StringSSymb : Type
  | S
  deriving DecidableEq

/-- Binary `<` relation symbol token for `tauString`. -/
inductive StringLtSymb : Type
  | lt
  deriving DecidableEq

/-- The vocabulary `τ_string = ⟨<, S; min, max⟩` of binary strings with endpoints. -/
@[expose] def tauString : Language.{0, 0} where
  Functions
    | 0 => OrdConst
    | _ + 1 => PEmpty
  Relations
    | 1 => StringSSymb
    | 2 => StringLtSymb
    | _ => PEmpty

theorem hasNoPositiveArityFunctions_tauString : HasNoPositiveArityFunctions tauString :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

instance : DecidableEq OrdConst := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by rintro ⟨⟩)

instance : Fintype OrdConst :=
  ⟨{.min, .max}, fun x => by cases x <;> simp⟩

instance : Finite tauString.Constants :=
  inferInstanceAs (Finite OrdConst)

instance : Finite (Σ l, tauString.Relations l) := by
  refine Finite.of_surjective
    (f := fun b : Bool =>
      if b then (⟨1, StringSSymb.S⟩ : Σ l, tauString.Relations l) else ⟨2, StringLtSymb.lt⟩) ?_
  rintro ⟨l, R⟩
  match l with
  | 1 => exact ⟨true, by cases R; rfl⟩
  | 2 => exact ⟨false, by cases R; rfl⟩
  | 0 | _ + 3 => exact R.elim

/-- The binary `<` relation symbol in `tauString`. -/
@[expose] def stringLtSymb : tauString.Relations 2 := StringLtSymb.lt

/-- The unary `S` predicate symbol (`wᵢ = 1`) in `tauString`. -/
@[expose] def stringSSymb : tauString.Relations 1 := StringSSymb.S

/-- Standard `tauString`-structure on `Fin n` (`n ≥ 1`) encoding `w : Fin n → Bool`. -/
@[reducible, expose] def stringStruct {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    tauString.Structure (Fin n) where
  funMap {m} f _ :=
    match m, f with
    | 0, .min => ⟨0, hn⟩
    | 0, .max => ⟨n - 1, by omega⟩
    | _ + 1, f => f.elim
  RelMap {m} R v :=
    match m, R with
    | 1, .S => w (v 0) = true
    | 2, .lt => v 0 < v 1
    | 0, R | _ + 3, R => R.elim

@[simp] theorem stringStruct_funMap_min {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    (stringStruct hn w).funMap (n := 0) .min Fin.elim0 = ⟨0, hn⟩ := rfl

@[simp] theorem stringStruct_funMap_max {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    (stringStruct hn w).funMap (n := 0) .max Fin.elim0 = ⟨n - 1, by omega⟩ := rfl

@[simp] theorem eval_stringStruct_min {n k : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k → Fin n) :
    ({ Carrier := Fin n, str := stringStruct hn w, nonempty := ⟨⟨0, hn⟩⟩,
       pebbles := gs } : PebbledStructure.{0, 0, 0} tauString k).eval (.inl .min) =
    ⟨0, hn⟩ := rfl

@[simp] theorem eval_stringStruct_max {n k : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k → Fin n) :
    ({ Carrier := Fin n, str := stringStruct hn w, nonempty := ⟨⟨0, hn⟩⟩,
       pebbles := gs } : PebbledStructure.{0, 0, 0} tauString k).eval (.inl .max) =
    ⟨n - 1, by omega⟩ := rfl

/-- The unpebbled binary string structure `B_w` of length `n ≥ 1`. -/
@[expose] def B_str {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    PebbledStructure.{0, 0, 0} tauString 0 where
  Carrier := Fin n
  str := stringStruct hn w
  nonempty := ⟨⟨0, hn⟩⟩
  pebbles := Fin.elim0

theorem B_str_inj {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : Fin n → Bool}
    (h : B_str hn w₁ = B_str hn w₂) : w₁ = w₂ := by
  funext i
  have hrel : ∀ {A B : PebbledStructure tauString 0}, A = B →
      (∀ (x : A.Carrier) (y : B.Carrier), HEq x y →
        (A.str.RelMap (n := 1) stringSSymb ![x] ↔ B.str.RelMap (n := 1) stringSSymb ![y])) := by
    rintro A _ rfl x _ rfl; exact Iff.rfl
  have hiff := hrel h i i HEq.rfl
  change (w₁ i = true) ↔ (w₂ i = true) at hiff
  cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all

/-- Set of all `n`-bit binary string structures (`n ≥ 1`). -/
def AllStrings (n : ℕ) (hn : 1 ≤ n) : Set (PebbledStructure.{0, 0, 0} tauString 0) :=
  { A | ∃ w : Fin n → Bool, A = B_str hn w }

/-- Set of all `n`-bit binary string structures different from `w`. -/
def OtherStrings {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    Set (PebbledStructure.{0, 0, 0} tauString 0) :=
  { A | ∃ w' : Fin n → Bool, w' ≠ w ∧ A = B_str hn w' }

@[simp] theorem mem_OtherStrings {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    {B : PebbledStructure.{0, 0, 0} tauString 0} :
    B ∈ OtherStrings hn w ↔ ∃ w' : Fin n → Bool, w' ≠ w ∧ B = B_str hn w' := Iff.rfl

theorem isFinOrdBoard_B_str {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    IsFinOrdBoard stringLtSymb (B_str hn w).Carrier :=
  ⟨{ size := n, coord := Equiv.refl _, lt_iff := fun _ _ => Iff.rfl }⟩

theorem boardSize_B_str {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    boardSize stringLtSymb (B_str hn w).Carrier = n := by
  have hord := isFinOrdBoard_B_str hn w
  let _inst : Fintype (B_str hn w).Carrier := Fin.fintype n
  rw [boardSize_eq_card stringLtSymb hord]
  exact Fintype.card_fin n

theorem boardPos_B_str_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (x : (B_str hn w).Carrier) :
    boardPos stringLtSymb x = (x : Fin n).val := by
  have hord := isFinOrdBoard_B_str hn w
  have hsz : boardSize stringLtSymb (B_str hn w).Carrier = n := boardSize_B_str hn w
  have hle : ∀ m : ℕ, ∀ y : (B_str hn w).Carrier, m ≤ (y : Fin n).val ↔
      m ≤ boardPos stringLtSymb y := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro y
      constructor
      · intro hm
        let y' : (B_str hn w).Carrier := (⟨(y : Fin n).val - 1, by omega⟩ : Fin n)
        have hm1 : m ≤ (y' : Fin n).val := by dsimp [y']; omega
        have hpos := (ih y').1 hm1
        have hlt_pos : boardPos stringLtSymb y' < boardPos stringLtSymb y := by
          rw [boardPos_lt_iff_relMap stringLtSymb hord]
          change (y' : Fin n).val < (y : Fin n).val
          change (y : Fin n).val - 1 < (y : Fin n).val; omega
        omega
      · intro hm
        have hm_pos : m < boardPos stringLtSymb y := by omega
        have hbd : m < boardSize stringLtSymb (B_str hn w).Carrier := by
          have := boardPos_lt_size stringLtSymb hord y
          omega
        let z : (B_str hn w).Carrier := boardAt stringLtSymb hord m hbd
        have hzpos : boardPos stringLtSymb z = m :=
          boardPos_boardAt stringLtSymb hord m hbd
        have hle_z : m ≤ (z : Fin n).val := (ih z).2 (by rw [hzpos])
        have hlt_zy : (z : Fin n).val < (y : Fin n).val := by
          change (B_str hn w).str.RelMap stringLtSymb ![z, y]
          rw [← boardPos_lt_iff_relMap stringLtSymb hord, hzpos]
          exact hm_pos
        omega
  have h1 := (hle (x : Fin n).val x).1 le_rfl
  have h2 : ¬ ((x : Fin n).val + 1 ≤ boardPos stringLtSymb x) := fun h =>
    Nat.not_succ_le_self (x : Fin n).val ((hle ((x : Fin n).val + 1) x).2 h)
  omega

@[simp] theorem boardPos_B_str_min {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    boardPos stringLtSymb ((B_str hn w).eval (.inl .min)) = 0 := by
  exact boardPos_B_str_eq hn w ⟨0, hn⟩

@[simp] theorem boardPos_B_str_max {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    boardPos stringLtSymb ((B_str hn w).eval (.inl .max)) = n - 1 := by
  exact boardPos_B_str_eq hn w ⟨n - 1, by omega⟩

theorem match_S_iff {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : Fin n → Bool} {k : ℕ}
    {as : Fin k → Fin n} {bs : Fin k → Fin n}
    (hm : ({ Carrier := Fin n, str := stringStruct hn w₁, nonempty := ⟨⟨0, hn⟩⟩,
              pebbles := as } : PebbledStructure tauString k).IsMatchingPair
           { Carrier := Fin n, str := stringStruct hn w₂, nonempty := ⟨⟨0, hn⟩⟩,
              pebbles := bs })
    (x : tauString.Constants ⊕ Fin k) :
    w₁ (({ Carrier := Fin n, str := stringStruct hn w₁, nonempty := ⟨⟨0, hn⟩⟩,
           pebbles := as } : PebbledStructure tauString k).eval x) =
    w₂ (({ Carrier := Fin n, str := stringStruct hn w₂, nonempty := ⟨⟨0, hn⟩⟩,
           pebbles := bs } : PebbledStructure tauString k).eval x) := by
  have hrel := hm.2 stringSSymb (fun _ => x)
  change (w₁ _ = true) ↔ (w₂ _ = true) at hrel
  cases hw1 : w₁ _ <;> cases hw2 : w₂ _ <;> simp_all

/-! ### Proposition 14: One vs. One Upper Bound on strings -/

/-- **Proposition 14 (One vs. One - Upper Bound)** (`paper.md:294`):
For every `n ≥ 1` and distinct `w, w' : Fin n → Bool`, there is an alternating prenex sentence
ending with `∀` separating `{B_str hn w}` from `{B_str hn w'}` using at most
`Nat.log 2 n + 6` quantifiers. -/
theorem prop14_one_vs_one_upper {n : ℕ} (hn : 1 ≤ n) {w w' : Fin n → Bool} (hne : w ≠ w') :
    ∃ (φ : tauString.Sentence) (P : List Quantifier),
      HasPrefix P φ ∧
      IsAlternatingEndingAll P ∧
      P.length ≤ Nat.log 2 n + 6 ∧
      quantifierNumber φ ≤ Nat.log 2 n + 6 ∧
      Separates φ {B_str hn w} {B_str hn w'} := by
  have hdiff : ∃ i : Fin n, w i ≠ w' i := by
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hdiff
  by_cases hi0 : i.val = 0
  · have hzero : SpoilerWinsPattern [] ({B_str hn w} : Set (PebbledStructure tauString 0))
        {B_str hn w'} := by
      refine SpoilerWinsPattern.of_no_matching [] ?_
      rintro A rfl B rfl hmatch
      have heq := match_S_iff hn hmatch (.inl .min)
      have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      subst hi_eq
      exact hi heq
    have hwin2 : SpoilerWinsPattern (altPat 2) ({B_str hn w} : Set (PebbledStructure tauString 0))
        {B_str hn w'} :=
      hzero.of_sublist (List.nil_sublist _)
    obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1
      hwin2
    refine ⟨φ, altPat 2, hpref, isAlternatingEndingAll_altPat (by norm_num),
      by simp, by rw [hpref.quantifierNumber, altPat_length]; omega, hsep⟩
  · have hipos : 1 ≤ i.val := by omega
    let move1 : ∀ A ∈ ({B_str hn w} : Set (PebbledStructure tauString 0)), A.Carrier :=
      fun _ hA => by rw [Set.mem_singleton_iff.1 hA]; exact i
    let 𝒜' := stepSpoiler ({B_str hn w} : Set (PebbledStructure tauString 0)) move1
    let ℬ' := stepDuplicator ({B_str hn w'} : Set (PebbledStructure tauString 0))
    let lo' : tauString.Constants ⊕ Fin 1 := .inl .min
    let p' : tauString.Constants ⊕ Fin 1 := .inr (Fin.last 0)
    let ℬ_rem : Set (PebbledStructure tauString 1) :=
      { Y | ∃ j : Fin n, 1 ≤ j.val ∧ j.val ≠ i.val ∧ Y = (B_str hn w').addPebble j }
    have h𝒜'_eq : ∀ X ∈ 𝒜', X = (B_str hn w).addPebble i := by
      rintro _ ⟨A, hA, rfl⟩
      rcases Set.mem_singleton_iff.1 hA with rfl
      rfl
    have hℬ_sub : ℬ_rem ⊆ ℬ' := by
      rintro _ ⟨j, _, _, rfl⟩
      exact ⟨B_str hn w', rfl, j, rfl⟩
    have hboard_eq : ∀ (u : Fin n → Bool) (x₀ : Fin n) (z : (B_str hn u).Carrier),
        @boardPos tauString stringLtSymb ((B_str hn u).addPebble x₀).Carrier
          ((B_str hn u).addPebble x₀).str z = (z : Fin n).val :=
      fun u x₀ z => boardPos_B_str_eq hn u z
    have hdiscard : SpoilerWinsPattern (altPat (qStar i.val + 2)) 𝒜' ℬ' ↔
        SpoilerWinsPattern (altPat (qStar i.val + 2)) 𝒜' ℬ_rem := by
      refine observation2_discard_right hℬ_sub ?_
      rintro X hX Y ⟨⟨B, rfl, j, rfl⟩, hnot⟩ hmatch
      have hXeq := h𝒜'_eq X hX
      subst hXeq
      have hS := match_S_iff hn hmatch p'
      change w i = w' j at hS
      by_cases hj0 : j.val = 0
      · have hminA : boardPos stringLtSymb (((B_str hn w).addPebble i).eval lo') <
            boardPos stringLtSymb (((B_str hn w).addPebble i).eval p') := by
          change boardPos stringLtSymb ((B_str hn w).eval (.inl .min)) <
            @boardPos tauString stringLtSymb ((B_str hn w).addPebble i).Carrier
              ((B_str hn w).addPebble i).str i
          rw [hboard_eq w i i, boardPos_B_str_min]
          exact hipos
        have hminB := (boardPos_lt_iff_of_match stringLtSymb hmatch (isFinOrdBoard_B_str hn w)
          (isFinOrdBoard_B_str hn w') lo' p').1 hminA
        have hminB' : (0 : ℕ) < j.val := by
          change @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
                ((B_str hn w').addPebble j).str ⟨0, hn⟩ <
              @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
                ((B_str hn w').addPebble j).str j at hminB
          rw [hboard_eq w' j ⟨0, hn⟩, hboard_eq w' j j] at hminB
          exact hminB
        omega
      · have hji : j.val ≠ i.val := by
          intro heq
          have hj_eq : j = i := Fin.ext heq
          subst hj_eq
          exact hi hS
        exact hnot ⟨j, by omega, hji, rfl⟩
    have hinst : IsExactIntervalInstance stringLtSymb i.val lo' p' 𝒜' ℬ_rem := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨A, rfl, rfl⟩; exact isFinOrdBoard_B_str hn w
      · rintro _ ⟨j, _, _, rfl⟩; exact isFinOrdBoard_B_str hn w'
      · rintro _ ⟨A, rfl, rfl⟩
        change @boardPos tauString stringLtSymb ((B_str hn w).addPebble i).Carrier
              ((B_str hn w).addPebble i).str ⟨0, hn⟩ <
            @boardPos tauString stringLtSymb ((B_str hn w).addPebble i).Carrier
              ((B_str hn w).addPebble i).str i ∧
          @boardPos tauString stringLtSymb ((B_str hn w).addPebble i).Carrier
              ((B_str hn w).addPebble i).str i -
            @boardPos tauString stringLtSymb ((B_str hn w).addPebble i).Carrier
              ((B_str hn w).addPebble i).str ⟨0, hn⟩ = i.val
        rw [hboard_eq w i ⟨0, hn⟩, hboard_eq w i i]
        exact ⟨hipos, Nat.sub_zero _⟩
      · rintro _ ⟨j, hj1, hjne, rfl⟩
        change @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
              ((B_str hn w').addPebble j).str ⟨0, hn⟩ <
            @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
              ((B_str hn w').addPebble j).str j ∧
          @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
              ((B_str hn w').addPebble j).str j -
            @boardPos tauString stringLtSymb ((B_str hn w').addPebble j).Carrier
              ((B_str hn w').addPebble j).str ⟨0, hn⟩ ≠ i.val
        rw [hboard_eq w' j ⟨0, hn⟩, hboard_eq w' j j]
        exact ⟨hj1, by simpa using hjne⟩
    have hwin_sub : SpoilerWinsPattern (altPat (qStar i.val + 2)) 𝒜' ℬ_rem :=
      interval_one_vs_all_alt stringLtSymb hipos hinst
    have hwin_rem' : SpoilerWinsPattern (altPat (qStar i.val + 2)) 𝒜' ℬ' := hdiscard.2 hwin_sub
    have hbd_q : qStar i.val ≤ Nat.log 2 i.val + 2 := by
      have h1 : qStar i.val ≤ rOrd i.val + 1 :=
        (min_le_left (qForallStar i.val) (qExistsStar i.val)).trans (qStar_le_rOrd_add_one hipos).1
      rw [theorem7_quantifier_rank hipos] at h1
      exact h1.trans (by omega)
    have hlog_le : Nat.log 2 i.val ≤ Nat.log 2 n :=
      Nat.log_mono_right (le_of_lt i.isLt)
    let m : ℕ := if Even (qStar i.val + 2) then qStar i.val + 4 else qStar i.val + 3
    have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
    have hm_bd : m ≤ Nat.log 2 n + 6 := by
      dsimp [m]; split_ifs <;> omega
    have hwin_final : SpoilerWinsPattern (altPat m) ({B_str hn w} : Set _) {B_str hn w'} := by
      dsimp [m]
      split_ifs with hev
      · have hpat4 : altPat (qStar i.val + 4) = .ex :: .all :: altPat (qStar i.val + 2) := by
          have hev4 : Even (qStar i.val + 4) := by rcases hev with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          have hodd3 : Odd (qStar i.val + 3) := by rcases hev with ⟨t, ht⟩; exact ⟨t, by omega⟩
          rw [altPat_even_cons (by omega) hev4, altPat_odd_cons (by omega) hodd3]
        rw [hpat4]
        refine spoilerWinsPattern_ex_cons move1 ?_
        exact hwin_rem'.of_sublist (List.sublist_cons_self Quantifier.all _)
      · have hodd : Odd (qStar i.val + 2) := Nat.not_even_iff_odd.1 hev
        have hev3 : Even (qStar i.val + 3) := by
          rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        have hpat3 : altPat (qStar i.val + 3) = .ex :: altPat (qStar i.val + 2) :=
          altPat_even_cons (by omega) hev3
        rw [hpat3]
        exact spoilerWinsPattern_ex_cons move1 hwin_rem'
    obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1
      hwin_final
    refine ⟨φ, altPat m, hpref, isAlternatingEndingAll_altPat hm1, ?_, ?_, hsep⟩
    · simpa [altPat_length] using hm_bd
    · rw [hpref.quantifierNumber, altPat_length]; exact hm_bd

/-! ### Multi-round existential sequences and permutation partitioning -/

/-- Place a sequence of `m` existential pebbles on a pebbled structure `A`. -/
@[expose] def PebbledStructure.addPebbleSeq {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) {m : ℕ} (f : Fin m → A.Carrier) :
    PebbledStructure.{u, v, w} L (k + m) where
  Carrier := A.Carrier
  str := A.str
  nonempty := A.nonempty
  pebbles := fun idx =>
    if h : idx.val < k then A.pebbles ⟨idx.val, h⟩
    else f ⟨idx.val - k, by omega⟩

theorem PebbledStructure.addPebbleSeq_zero {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (f : Fin 0 → A.Carrier) :
    A.addPebbleSeq f = A := by
  cases A
  simp only [addPebbleSeq]
  congr 1
  funext idx
  simp

theorem PebbledStructure.addPebbleSeq_addPebble {L : Language.{u, v}} {k m : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (f : Fin m → A.Carrier) (c : A.Carrier) :
    (A.addPebbleSeq f).addPebble c = A.addPebbleSeq (Fin.snoc f c) := by
  have hpeb : ∀ idx : Fin (k + m + 1),
      ((A.addPebbleSeq f).addPebble c).pebbles idx =
        (A.addPebbleSeq (Fin.snoc f c)).pebbles idx := by
    intro idx
    induction idx using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => A.Carrier) (fun i : Fin (k + m) =>
          if h : i.val < k then A.pebbles ⟨i.val, h⟩ else f ⟨i.val - k, by omega⟩)
          c (Fin.last (k + m)) =
        (if h : (Fin.last (k + m)).val < k then A.pebbles ⟨(Fin.last (k + m)).val, h⟩
          else (Fin.snoc f c : Fin (m + 1) → A.Carrier) ⟨(Fin.last (k + m)).val - k, by omega⟩)
      rw [Fin.snoc_last]
      split_ifs with hlt
      · exfalso; exact Nat.not_lt.2 (Nat.le_add_right k m) hlt
      · have hidx : (⟨(Fin.last (k + m)).val - k, by omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp)
        rw [hidx, Fin.snoc_last]
    | cast j =>
      change Fin.snoc (α := fun _ => A.Carrier) (fun i : Fin (k + m) =>
          if h : i.val < k then A.pebbles ⟨i.val, h⟩ else f ⟨i.val - k, by omega⟩)
          c j.castSucc =
        (if h : j.castSucc.val < k then A.pebbles ⟨j.castSucc.val, h⟩
          else (Fin.snoc f c : Fin (m + 1) → A.Carrier) ⟨j.castSucc.val - k, by omega⟩)
      rw [Fin.snoc_castSucc]
      have hjc : j.castSucc.val = j.val := rfl
      split_ifs
      · rfl
      · exfalso; omega
      · exfalso; omega
      · have hsub : (⟨j.castSucc.val - k, by omega⟩ : Fin (m + 1)) =
            (⟨j.val - k, by omega⟩ : Fin m).castSucc :=
          Fin.ext (by simp)
        rw [hsub, Fin.snoc_castSucc]
  exact congrArg (PebbledStructure.mk A.Carrier A.str A.nonempty) (funext hpeb)

/-- Lift a constant-or-pebble index across adding `m` pebbles. -/
@[expose] def liftIdxAdd {L : Language.{u, v}} {k : ℕ} (m : ℕ) :
    L.Constants ⊕ Fin k → L.Constants ⊕ Fin (k + m)
  | .inl c => .inl c
  | .inr i => .inr ⟨i.val, by omega⟩

@[simp] theorem eval_addPebbleSeq_lift {L : Language.{u, v}} {k m : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (f : Fin m → A.Carrier) (x : L.Constants ⊕ Fin k) :
    (A.addPebbleSeq f).eval (liftIdxAdd m x) = A.eval x := by
  rcases x with c | i
  · rfl
  · simp [liftIdxAdd, PebbledStructure.eval_inr, PebbledStructure.addPebbleSeq, i.isLt]

/-- Evaluate one of the `m` newly added pebbles (at offset `j : Fin m`). -/
@[expose] def newPebbleIdx {L : Language.{u, v}} (k m : ℕ) (j : Fin m) :
    L.Constants ⊕ Fin (k + m) :=
  .inr ⟨k + j.val, by omega⟩

@[simp] theorem eval_addPebbleSeq_new {L : Language.{u, v}} {k m : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (f : Fin m → A.Carrier) (j : Fin m) :
    (A.addPebbleSeq f).eval (newPebbleIdx k m j) = f j := by
  simp only [PebbledStructure.eval_inr, PebbledStructure.addPebbleSeq, newPebbleIdx]
  split_ifs with hlt
  · exfalso; omega
  · exact congrArg f (Fin.ext (by simp))

/-- `m` rounds of Duplicator's oblivious extension `stepDuplicator^[m]`. -/
def duplicatorSeq {L : Language.{u, v}} {k : ℕ} :
    ∀ (m : ℕ), Set (PebbledStructure.{u, v, w} L k) → Set (PebbledStructure.{u, v, w} L (k + m))
  | 0, ℬ => ℬ
  | m + 1, ℬ => stepDuplicator (duplicatorSeq m ℬ)

theorem mem_duplicatorSeq_iff {L : Language.{u, v}} {k m : ℕ}
    {ℬ : Set (PebbledStructure.{u, v, w} L k)} {Y : PebbledStructure.{u, v, w} L (k + m)} :
    Y ∈ duplicatorSeq m ℬ ↔ ∃ B ∈ ℬ, ∃ cs : Fin m → B.Carrier, Y = B.addPebbleSeq cs := by
  induction m with
  | zero =>
    constructor
    · intro hB; exact ⟨Y, hB, Fin.elim0, (Y.addPebbleSeq_zero Fin.elim0).symm⟩
    · rintro ⟨B, hB, cs, rfl⟩; rwa [B.addPebbleSeq_zero cs]
  | succ m ih =>
    constructor
    · rintro ⟨Y₀, hY₀, c, rfl⟩
      obtain ⟨B, hB, cs, rfl⟩ := ih.1 hY₀
      exact ⟨B, hB, Fin.snoc cs c, B.addPebbleSeq_addPebble cs c⟩
    · rintro ⟨B, hB, cs, rfl⟩
      refine ⟨B.addPebbleSeq (fun i => cs i.castSucc), ih.2 ⟨B, hB, _, rfl⟩, cs (Fin.last m), ?_⟩
      rw [B.addPebbleSeq_addPebble]
      congr 1
      funext j
      induction j using Fin.lastCases <;> simp

/-- Drop the most recently placed pebble from a `(k + 1)`-pebbled structure. -/
def PebbledStructure.dropLast {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L (k + 1)) : PebbledStructure.{u, v, w} L k where
  Carrier := A.Carrier
  str := A.str
  nonempty := A.nonempty
  pebbles := fun i => A.pebbles i.castSucc

@[simp] theorem PebbledStructure.dropLast_addPebble {L : Language.{u, v}} {k : ℕ}
    (A : PebbledStructure.{u, v, w} L k) (c : A.Carrier) :
    (A.addPebble c).dropLast = A := by
  apply congrArg (PebbledStructure.mk A.Carrier A.str A.nonempty)
  funext i
  exact PebbledStructure.pebbles_addPebble_castSucc A c i

theorem PebbledStructure.addPebbleSeq_eq_left {L : Language.{u, v}} {k m : ℕ}
    {A₁ A₂ : PebbledStructure.{u, v, w} L k}
    {g₁ : Fin m → A₁.Carrier} {g₂ : Fin m → A₂.Carrier}
    (h : A₁.addPebbleSeq g₁ = A₂.addPebbleSeq g₂) : A₁ = A₂ := by
  have h1 := congrArg (PebbledStructure.restrict (Fin.castAdd m)) h
  have hres : ∀ (A : PebbledStructure.{u, v, w} L k) (g : Fin m → A.Carrier),
      (A.addPebbleSeq g).restrict (Fin.castAdd m) = A := by
    intro A g
    apply congrArg (PebbledStructure.mk A.Carrier A.str A.nonempty)
    funext i
    change (if h : (Fin.castAdd m i).val < k then A.pebbles ⟨(Fin.castAdd m i).val, h⟩
      else g _) = A.pebbles i
    simp [i.isLt]
  rwa [hres, hres] at h1

private theorem cast_f_eq_of_peb_eq {L : Language.{u, v}} {k m : ℕ}
    {𝒜 : Set (PebbledStructure.{u, v, w} L k)}
    (f : ∀ A ∈ 𝒜, Fin m → A.Carrier)
    {A₁ A₂ : PebbledStructure.{u, v, w} L k}
    (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) (heq : A₁ = A₂)
    (hc : A₁.Carrier = A₂.Carrier) (j : Fin m) :
    cast hc (f A₁ h₁ j) = f A₂ h₂ j := by
  subst heq
  rfl

/-- Playing `m` consecutive `.ex` moves placing pebbles `(f A hA) 0, ..., (f A hA) (m - 1)`
on `𝒜`. -/
theorem spoilerWinsPattern_ex_seq {L : Language.{u, v}} {k m : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (f : ∀ A ∈ 𝒜, Fin m → A.Carrier)
    (hwin : SpoilerWinsPattern P
      { X | ∃ A, ∃ hA : A ∈ 𝒜, X = A.addPebbleSeq (f A hA) } (duplicatorSeq m ℬ)) :
    SpoilerWinsPattern (List.replicate m .ex ++ P) 𝒜 ℬ := by
  induction m generalizing P with
  | zero =>
    have hAeq : { X | ∃ A, ∃ hA : A ∈ 𝒜, X = A.addPebbleSeq (f A hA) } = 𝒜 := by
      ext X; constructor
      · rintro ⟨A, hA, rfl⟩; rwa [A.addPebbleSeq_zero]
      · intro hX; exact ⟨X, hX, (X.addPebbleSeq_zero _).symm⟩
    have hwin' : SpoilerWinsPattern P 𝒜 (duplicatorSeq 0 ℬ) := by
      rwa [← hAeq]
    simpa [duplicatorSeq] using hwin'
  | succ m ih =>
    let 𝒜_pre : Set (PebbledStructure L (k + m)) :=
      { X | ∃ A, ∃ hA : A ∈ 𝒜, X = A.addPebbleSeq (fun i => f A hA i.castSucc) }
    let moveLast : ∀ X ∈ 𝒜_pre, X.Carrier := fun X hX => by
      classical
      let A := Classical.choose hX
      let hA := Classical.choose (Classical.choose_spec hX)
      let heq := Classical.choose_spec (Classical.choose_spec hX)
      exact cast (congrArg PebbledStructure.Carrier heq.symm) (f A hA (Fin.last m))
    have hstep_sub : stepSpoiler 𝒜_pre moveLast ⊆
        { X | ∃ A, ∃ hA : A ∈ 𝒜, X = A.addPebbleSeq (f A hA) } := by
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      refine ⟨A, hA, ?_⟩
      let X₀ := A.addPebbleSeq (fun i => f A hA i.castSucc)
      have hX₀ : X₀ ∈ 𝒜_pre := ⟨A, hA, rfl⟩
      let A' := Classical.choose hX₀
      have hA' : A' ∈ 𝒜 := Classical.choose (Classical.choose_spec hX₀)
      have heq' : X₀ = A'.addPebbleSeq (fun i => f A' hA' i.castSucc) :=
        Classical.choose_spec (Classical.choose_spec hX₀)
      have hA_eq : A' = A := (PebbledStructure.addPebbleSeq_eq_left heq').symm
      have hm_eq : moveLast X₀ hX₀ = f A hA (Fin.last m) :=
        cast_f_eq_of_peb_eq f hA' hA hA_eq _ (Fin.last m)
      rw [hm_eq, PebbledStructure.addPebbleSeq_addPebble]
      congr 1
      funext j
      induction j using Fin.lastCases <;> simp
    have hwin_step : SpoilerWinsPattern (.ex :: P) 𝒜_pre (duplicatorSeq m ℬ) :=
      spoilerWinsPattern_ex_cons moveLast (hwin.mono hstep_sub Set.Subset.rfl)
    have hrep : List.replicate (m + 1) Quantifier.ex ++ P =
        List.replicate m .ex ++ (.ex :: P) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]
    exact ih (fun A hA i => f A hA i.castSucc) hwin_step

/-! ### Permutation Isomorphism-Class Partitioning Lemma & Lemma 15 -/

theorem perm_partition_strategy {n m : ℕ}
    (𝒜_sets : Finset (Fin n → Bool))
    (hcard : 𝒜_sets.card ≤ m.factorial) :
    ∃ f : (Fin n → Bool) → Equiv.Perm (Fin m),
      ∀ w₁ ∈ 𝒜_sets, ∀ w₂ ∈ 𝒜_sets, w₁ ≠ w₂ → f w₁ ≠ f w₂ := by
  obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le (α := 𝒜_sets) (β := Equiv.Perm (Fin m))
    (by simpa only [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] using hcard)
  classical
  refine ⟨fun w => if hw : w ∈ 𝒜_sets then inj ⟨w, hw⟩ else 1, fun w₁ hw₁ w₂ hw₂ hne heq => ?_⟩
  simp only [hw₁, hw₂, reduceDIte] at heq
  exact hne (congrArg Subtype.val (inj.injective heq))

/-- **Lemma 15** (`paper.md:307`): If `f n → ∞` and `t ≥ 2`, then `⌈log_t(f n)⌉! ≥ f n` for all
sufficiently large `n`. -/
lemma lemma15_clog_factorial (f : ℕ → ℕ)
    (hf : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ f n) {t : ℕ} (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ n ≥ N, f n ≤ (Nat.clog t (f n)).factorial := by
  have hfact_mul : ∀ a b : ℕ, a.factorial * a ^ b ≤ (a + b).factorial := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, pow_succ, ← mul_assoc]
      calc (a.factorial * a ^ b) * a ≤ (a + b).factorial * a := Nat.mul_le_mul_right _ ih
        _ ≤ (a + b).factorial * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (a + b + 1) * (a + b).factorial := mul_comm _ _
  have hpow_fact : ∀ d : ℕ, t ^ (2 * t ^ 2 + d) ≤ (2 * t ^ 2 + d).factorial := by
    intro d
    induction d with
    | zero =>
      have h1 : t ^ (2 * t ^ 2 + 0) = (t ^ 2) ^ (t ^ 2) := by rw [add_zero, pow_mul]
      have h2 : (t ^ 2) ^ (t ^ 2) ≤ (t ^ 2).factorial * (t ^ 2) ^ (t ^ 2) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      have h3 : (t ^ 2).factorial * (t ^ 2) ^ (t ^ 2) ≤ (t ^ 2 + t ^ 2).factorial :=
        hfact_mul (t ^ 2) (t ^ 2)
      rw [h1]
      exact h2.trans (h3.trans_eq (by congr 1; omega))
    | succ d ih =>
      have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) t
      rw [← add_assoc, Nat.pow_succ, Nat.factorial_succ, mul_comm (2 * t ^ 2 + d + 1)]
      exact (Nat.mul_le_mul_right t ih).trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨N, hN⟩ := hf (t ^ (2 * t ^ 2))
  refine ⟨N, fun n hn => ?_⟩
  have hfn_lb : t ^ (2 * t ^ 2) ≤ f n := hN n hn
  have hclog : f n ≤ t ^ Nat.clog t (f n) := Nat.le_pow_clog (by omega) (f n)
  have hpow_le : 2 * t ^ 2 ≤ Nat.clog t (f n) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < t)).1 (hfn_lb.trans hclog)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpow_le
  rw [hd]
  exact (hclog.trans (by rw [hd])).trans (hpow_fact d)

end Papers.lipics_mfcs_2024_34
