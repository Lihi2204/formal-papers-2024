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

public import Papers.lipics_mfcs_2024_34.MultiStructural
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Ordered-Interval Multi-Structural Games and CMA Strategy

This module formalizes the general ordered-interval MS game machinery reusable across both
`tauOrd` (linear orders) and `tauString` (binary strings):
- `FinLinearOrderSpec` / `IsFinOrdBoard` and proof-independent coordinate helpers,
- Irreducible base games (Section 4.2),
- Splitting rules (Claim 8) and the CMA strategy (`cmaPattern`, `qForallStar`, `qExistsStar`,
  `qStar`, Lemma 10),
- Alternating interval winning strategies (`maxAlt`, `le_maxAlt_qStar`, `alt_interval_wins`,
  `interval_smaller_vs_larger_alt`).
-/

public section

open FirstOrder Language Structure

universe u v w

namespace Papers.lipics_mfcs_2024_34

/-! ### General ordered-interval MS games (reusable for `tauOrd` and `tauString`) -/

/-- A specification witnessing that a structure's carrier is a finite linear order whose strict
order is realized by `ltR : L.Relations 2`. -/
structure FinLinearOrderSpec (L : Language.{u, v}) (ltR : L.Relations 2)
    (C : Type w) [L.Structure C] where
  /-- Cardinality of the carrier. -/
  size : ℕ
  /-- Bijection with `Fin size`. -/
  coord : C ≃ Fin size
  /-- `ltR` realizes `<` on `Fin size`. -/
  lt_iff : ∀ x y : C, RelMap ltR ![x, y] ↔ coord x < coord y

/-- Predicate that a structure carries a finite linear order realized by `ltR`. -/
@[expose] def IsFinOrdBoard {L : Language.{u, v}} (ltR : L.Relations 2)
    (C : Type w) [L.Structure C] : Prop :=
  Nonempty (FinLinearOrderSpec L ltR C)

section IntervalGames

variable {L : Language.{u, v}} (ltR : L.Relations 2)

/-- Coordinate value of an element `x : C` when `C` is a finite ordered board (or `0` otherwise).
Because `boardPos` does not take the `IsFinOrdBoard` proof as an argument, it is syntactically
invariant across pebble additions. -/
noncomputable def boardPos {C : Type w} [L.Structure C] (x : C) : ℕ :=
  let _ := Classical.propDecidable
  if h : IsFinOrdBoard ltR C then ((Classical.choice h).coord x).val else 0

/-- Size of a finite ordered board carrier (or `1` otherwise). -/
noncomputable def boardSize (C : Type w) [L.Structure C] : ℕ :=
  let _ := Classical.propDecidable
  if h : IsFinOrdBoard ltR C then (Classical.choice h).size else 1

/-- Element at coordinate `m < boardSize ltR C` given `h : IsFinOrdBoard ltR C`. -/
noncomputable def boardAt {C : Type w} [L.Structure C]
    (h : IsFinOrdBoard ltR C) (m : ℕ) (hm : m < boardSize ltR C) : C :=
  let _ := Classical.propDecidable
  (Classical.choice h).coord.symm ⟨m, by simpa [boardSize, h] using hm⟩

theorem boardPos_lt_size {C : Type w} [L.Structure C]
    (h : IsFinOrdBoard ltR C) (x : C) :
    boardPos ltR x < boardSize ltR C := by
  classical
  simp only [boardPos, boardSize, h, ↓reduceDIte]
  exact ((Classical.choice h).coord x).isLt

theorem boardSize_eq_card {C : Type w} [L.Structure C] [Fintype C]
    (h : IsFinOrdBoard ltR C) : boardSize ltR C = Fintype.card C := by
  classical
  simp only [boardSize, h, ↓reduceDIte]
  have hc := Fintype.card_congr (Classical.choice h).coord
  rw [Fintype.card_fin] at hc
  exact hc.symm

@[simp] theorem boardPos_boardAt {C : Type w} [L.Structure C]
    (h : IsFinOrdBoard ltR C) (m : ℕ) (hm : m < boardSize ltR C) :
    boardPos ltR (boardAt ltR h m hm) = m := by
  classical
  simp [boardPos, boardAt, h]

theorem boardPos_lt_iff_relMap {C : Type w} [L.Structure C]
    (h : IsFinOrdBoard ltR C) (x y : C) :
    boardPos ltR x < boardPos ltR y ↔ RelMap ltR ![x, y] := by
  classical
  simp only [boardPos, h, ↓reduceDIte]
  rw [(Classical.choice h).lt_iff, Fin.lt_def]

theorem boardPos_eq_iff {C : Type w} [L.Structure C]
    (h : IsFinOrdBoard ltR C) (x y : C) :
    boardPos ltR x = boardPos ltR y ↔ x = y := by
  classical
  simp only [boardPos, h, ↓reduceDIte]
  constructor
  · intro heq
    exact (Classical.choice h).coord.injective (Fin.ext heq)
  · rintro rfl; rfl

theorem boardPos_lt_iff_of_match {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    (hm : A.IsMatchingPair B) (hA : IsFinOrdBoard ltR A.Carrier)
    (hB : IsFinOrdBoard ltR B.Carrier) (x y : L.Constants ⊕ Fin k) :
    boardPos ltR (A.eval x) < boardPos ltR (A.eval y) ↔
    boardPos ltR (B.eval x) < boardPos ltR (B.eval y) := by
  rw [boardPos_lt_iff_relMap ltR hA, boardPos_lt_iff_relMap ltR hB]
  have h1 : ![A.eval x, A.eval y] = A.eval ∘ ![x, y] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![B.eval x, B.eval y] = B.eval ∘ ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2]
  exact hm.relMap_iff ltR ![x, y]

theorem boardPos_eq_iff_of_match {k : ℕ} {A B : PebbledStructure.{u, v, w} L k}
    (hm : A.IsMatchingPair B) (hA : IsFinOrdBoard ltR A.Carrier)
    (hB : IsFinOrdBoard ltR B.Carrier) (x y : L.Constants ⊕ Fin k) :
    boardPos ltR (A.eval x) = boardPos ltR (A.eval y) ↔
    boardPos ltR (B.eval x) = boardPos ltR (B.eval y) := by
  rw [boardPos_eq_iff ltR hA, boardPos_eq_iff ltR hB]
  exact hm.eq_iff x y

/-- Lift a constant-or-pebble index across adding a pebble. -/
@[expose] def liftIdx {k : ℕ} : L.Constants ⊕ Fin k → L.Constants ⊕ Fin (k + 1)
  | .inl c => .inl c
  | .inr i => .inr i.castSucc

@[simp] theorem eval_addPebble_liftIdx {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) (x : L.Constants ⊕ Fin k) :
    (A.addPebble a).eval (liftIdx x) = A.eval x := by
  cases x with
  | inl c => rfl
  | inr i => exact PebbledStructure.eval_addPebble_castSucc_apply A a i

theorem eval_addPebble_last {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) :
    (A.addPebble a).eval (.inr (Fin.last k)) = a :=
  PebbledStructure.eval_addPebble_last_apply A a

theorem boardPos_addPebble_eval {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) (x : L.Constants ⊕ Fin k) :
    boardPos ltR ((A.addPebble a).eval (liftIdx x)) = boardPos ltR (A.eval x) := by
  rw [eval_addPebble_liftIdx]
  rfl

theorem boardPos_addPebble_last {k : ℕ} (A : PebbledStructure.{u, v, w} L k)
    (a : A.Carrier) :
    boardPos ltR ((A.addPebble a).eval (.inr (Fin.last k))) = boardPos ltR a := by
  rw [eval_addPebble_last]
  rfl

/-- A winning strategy on `(𝒜, ℬ)` with pattern `Q :: P` whose Round-1 move lies in `[lo, hi)`
(if `Q = .ex`) or `(lo, hi)` (if `Q = .all`). -/
@[expose] def WinsIntervalStrict {k : ℕ} (Q : Quantifier) (P : List Quantifier)
    (lo hi : L.Constants ⊕ Fin k)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  match Q with
  | .ex =>
      ∃ (move : ∀ A ∈ 𝒜, A.Carrier),
        (∀ A (hA : A ∈ 𝒜),
          boardPos ltR (A.eval lo) ≤ boardPos ltR (move A hA) ∧
          boardPos ltR (move A hA) < boardPos ltR (A.eval hi)) ∧
        SpoilerWinsPattern P (stepSpoiler 𝒜 move) (stepDuplicator ℬ)
  | .all =>
      ∃ (move : ∀ B ∈ ℬ, B.Carrier),
        (∀ B (hB : B ∈ ℬ),
          boardPos ltR (B.eval lo) < boardPos ltR (move B hB) ∧
          boardPos ltR (move B hB) < boardPos ltR (B.eval hi)) ∧
        SpoilerWinsPattern P (stepDuplicator 𝒜) (stepSpoiler ℬ move)

theorem WinsIntervalStrict.toWinsPattern {k : ℕ} {Q : Quantifier} {P : List Quantifier}
    {lo hi : L.Constants ⊕ Fin k} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (h : WinsIntervalStrict ltR Q P lo hi 𝒜 ℬ) :
    SpoilerWinsPattern (Q :: P) 𝒜 ℬ := by
  cases Q with
  | ex =>
    obtain ⟨m, _, hnext⟩ := h
    exact spoilerWinsPattern_ex_cons m hnext
  | all =>
    obtain ⟨m, _, hnext⟩ := h
    exact spoilerWinsPattern_all_cons m hnext

theorem WinsIntervalStrict.of_sublist_tail {k : ℕ} {Q : Quantifier} {P₁ P₂ : List Quantifier}
    {lo hi : L.Constants ⊕ Fin k} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : P₁.Sublist P₂) (h : WinsIntervalStrict ltR Q P₁ lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR Q P₂ lo hi 𝒜 ℬ := by
  cases Q with
  | ex =>
    obtain ⟨m, hm, hnext⟩ := h
    exact ⟨m, hm, hnext.of_sublist hsub⟩
  | all =>
    obtain ⟨m, hm, hnext⟩ := h
    exact ⟨m, hm, hnext.of_sublist hsub⟩

/-- Predicate describing an interval separation instance of threshold `ℓ` on `[lo, hi]`. -/
@[expose] def IsIntervalInstance {k : ℕ} (ℓ : ℕ) (lo hi : L.Constants ⊕ Fin k)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  (∀ A ∈ 𝒜, IsFinOrdBoard ltR A.Carrier) ∧
  (∀ B ∈ ℬ, IsFinOrdBoard ltR B.Carrier) ∧
  (∀ A ∈ 𝒜,
    boardPos ltR (A.eval lo) < boardPos ltR (A.eval hi) ∧
    boardPos ltR (A.eval hi) - boardPos ltR (A.eval lo) ≤ ℓ) ∧
  (∀ B ∈ ℬ,
    boardPos ltR (B.eval lo) + ℓ < boardPos ltR (B.eval hi))

/-! #### Irreducible base games (Section 4.2, `paper.md:208-213`) -/

/-- Base case 1: `MSL_{∀, 1}(1)` is winnable with `[∀]`. -/
theorem interval_forall_1 {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR 1 lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .all [] lo hi 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAle, hBgt⟩ := hinst
  let move : ∀ B ∈ ℬ, B.Carrier := fun B hB =>
    have hlt := hBgt B hB
    have hsz := boardPos_lt_size ltR (hℬ B hB) (B.eval hi)
    boardAt ltR (hℬ B hB) (boardPos ltR (B.eval lo) + 1) (by omega)
  refine ⟨move, fun B hB => ?_, SpoilerWinsPattern.of_no_matching [] ?_⟩
  · have hlt := hBgt B hB
    simp only [move, boardPos_boardAt]
    omega
  · rintro _ ⟨A, hA, a, rfl⟩ _ ⟨B, hB, rfl⟩ hmatch
    have hBpos := hBgt B hB
    have hApos := hAle A hA
    have h1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B hB)
      (liftIdx lo) (.inr (Fin.last k))).2 (by
        simp only [boardPos_addPebble_eval, boardPos_addPebble_last, move, boardPos_boardAt]
        omega)
    have h2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B hB)
      (.inr (Fin.last k)) (liftIdx hi)).2 (by
        simp only [boardPos_addPebble_eval, boardPos_addPebble_last, move, boardPos_boardAt]
        omega)
    simp only [boardPos_addPebble_eval, boardPos_addPebble_last] at h1 h2
    omega

/-- Base case 2: `MSL_{∃, 2}(1)` is winnable with `[∃, ∀]`. -/
theorem interval_exists_2 {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR 1 lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .ex [.all] lo hi 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAle, hBgt⟩ := hinst
  let move : ∀ A ∈ 𝒜, A.Carrier := fun A _ => A.eval lo
  refine ⟨move, fun A hA => ⟨le_rfl, (hAle A hA).1⟩, ?_⟩
  refine (interval_forall_1 ltR (lo := liftIdx lo) (hi := liftIdx hi)
    ⟨?_, ?_, ?_, ?_⟩).toWinsPattern
  · rintro _ ⟨A, hA, rfl⟩; exact h𝒜 A hA
  · rintro _ ⟨B, hB, _, rfl⟩; exact hℬ B hB
  · rintro _ ⟨A, hA, rfl⟩
    simp only [boardPos_addPebble_eval]
    exact hAle A hA
  · rintro _ ⟨B, hB, _, rfl⟩
    simp only [boardPos_addPebble_eval]
    exact hBgt B hB

/-- Base case 3: `MSL_{∀, 2}(2)` is winnable with `[∀, ∀]`. -/
theorem interval_forall_2 {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR 2 lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .all [.all] lo hi 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAle, hBgt⟩ := hinst
  let move1 : ∀ B ∈ ℬ, B.Carrier := fun B hB =>
    have hlt := hBgt B hB
    have hsz := boardPos_lt_size ltR (hℬ B hB) (B.eval hi)
    boardAt ltR (hℬ B hB) (boardPos ltR (B.eval lo) + 1) (by omega)
  refine ⟨move1, fun B hB => ?_, ?_⟩
  · have hlt := hBgt B hB
    simp only [move1, boardPos_boardAt]; omega
  · let move2 : ∀ B' ∈ stepSpoiler ℬ move1, B'.Carrier := fun B' hB' => by
      classical
      have hB : ∃ (B : PebbledStructure L k) (hB : B ∈ ℬ), B' = B.addPebble (move1 B hB) := hB'
      have hord : IsFinOrdBoard ltR B'.Carrier := by
        obtain ⟨B, hBmem, rfl⟩ := hB; exact hℬ B hBmem
      have hpos : boardPos ltR (B'.eval (liftIdx lo)) + 2 <
          boardPos ltR (B'.eval (liftIdx hi)) := by
        obtain ⟨B, hBmem, rfl⟩ := hB
        simp only [boardPos_addPebble_eval]
        exact hBgt B hBmem
      have hsz := boardPos_lt_size ltR hord (B'.eval (liftIdx hi))
      exact boardAt ltR hord (boardPos ltR (B'.eval (liftIdx lo)) + 2) (by omega)
    refine spoilerWinsPattern_all_cons move2 (SpoilerWinsPattern.of_no_matching [] ?_)
    rintro _ ⟨_, ⟨A, hA, a₁, rfl⟩, a₂, rfl⟩ _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩ hmatch
    have hApos := hAle A hA
    have hBpos := hBgt B hB
    have hm2 : boardPos ltR (move2 (B.addPebble (move1 B hB)) ⟨B, hB, rfl⟩) =
        boardPos ltR (B.eval lo) + 2 := by
      simp only [move2, boardPos_boardAt, boardPos_addPebble_eval]
    have h1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B hB)
      (liftIdx (liftIdx lo)) (liftIdx (.inr (Fin.last k)))).2 (by
        simp only [boardPos_addPebble_eval, boardPos_addPebble_last, move1, boardPos_boardAt]
        omega)
    have h2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B hB)
      (liftIdx (.inr (Fin.last k))) (.inr (Fin.last (k + 1)))).2 (by
        simp only [boardPos_addPebble_eval, boardPos_addPebble_last, move1, boardPos_boardAt, hm2]
        omega)
    have h3 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B hB)
      (.inr (Fin.last (k + 1))) (liftIdx (liftIdx hi))).2 (by
        simp only [boardPos_addPebble_eval, boardPos_addPebble_last, hm2]
        omega)
    simp only [boardPos_addPebble_eval, boardPos_addPebble_last] at h1 h2 h3
    omega

/-- Base case 4: `MSL_{∀, 3}(2)` is winnable with `[∀, ∃, ∀]`. -/
theorem interval_forall_3 {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR 2 lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .all [.ex, .all] lo hi 𝒜 ℬ :=
  (interval_forall_2 ltR hinst).of_sublist_tail ltR
    (List.Sublist.cons Quantifier.ex (List.Sublist.refl [Quantifier.all]))

/-! #### Splitting Rules (Claim 8, `paper.md:221-226`) -/

/-- General `∃`-splitting rule (Claim 8 (i) & (ii)): if both `a` and `b` are winnable with
`WinsIntervalStrict .all P`, then `a + b` is winnable with `WinsIntervalStrict .ex (.all :: P)`. -/
theorem split_exists_rule {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hab : a ≤ b) (hba : b ≤ a + 1)
    {P : List Quantifier}
    (hWa : ∀ {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      IsIntervalInstance ltR a lo hi 𝒜 ℬ →
      WinsIntervalStrict ltR .all P lo hi 𝒜 ℬ)
    (hWb : ∀ {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      IsIntervalInstance ltR b lo hi 𝒜 ℬ →
      WinsIntervalStrict ltR .all P lo hi 𝒜 ℬ)
    {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR (a + b) lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .ex (.all :: P) lo hi 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAle, hBgt⟩ := hinst
  let move1 : ∀ A ∈ 𝒜, A.Carrier := fun A hA =>
    have hlt := (hAle A hA).1
    have hsz := boardPos_lt_size ltR (h𝒜 A hA) (A.eval hi)
    boardAt ltR (h𝒜 A hA)
      (boardPos ltR (A.eval lo) + (boardPos ltR (A.eval hi) - boardPos ltR (A.eval lo)) / 2)
      (by omega)
  refine ⟨move1, fun A hA => ?_, ?_⟩
  · have hlt := (hAle A hA).1
    simp only [move1, boardPos_boardAt]; omega
  · let 𝒜' := stepSpoiler 𝒜 move1
    let ℬ' := stepDuplicator ℬ
    let lo' : L.Constants ⊕ Fin (k + 1) := liftIdx lo
    let hi' : L.Constants ⊕ Fin (k + 1) := liftIdx hi
    let rIdx : L.Constants ⊕ Fin (k + 1) := .inr (Fin.last k)
    have h𝒜' : ∀ X ∈ 𝒜', IsFinOrdBoard ltR X.Carrier := by
      rintro _ ⟨A, hA, rfl⟩; exact h𝒜 A hA
    have hℬ' : ∀ Y ∈ ℬ', IsFinOrdBoard ltR Y.Carrier := by
      rintro _ ⟨B, hB, _, rfl⟩; exact hℬ B hB
    have hA'_bounds : ∀ X ∈ 𝒜',
        boardPos ltR (X.eval lo') ≤ boardPos ltR (X.eval rIdx) ∧
        boardPos ltR (X.eval rIdx) < boardPos ltR (X.eval hi') ∧
        boardPos ltR (X.eval rIdx) - boardPos ltR (X.eval lo') ≤ a ∧
        boardPos ltR (X.eval hi') - boardPos ltR (X.eval rIdx) ≤ b := by
      rintro _ ⟨A, hA, rfl⟩
      have hApos := hAle A hA
      simp only [lo', hi', rIdx, boardPos_addPebble_eval, boardPos_addPebble_last, move1,
        boardPos_boardAt]
      omega
    -- Discard boards in ℬ' where r ∉ [lo, hi)
    let ℬ_valid : Set (PebbledStructure L (k + 1)) :=
      { Y | Y ∈ ℬ' ∧
        boardPos ltR (Y.eval lo') ≤ boardPos ltR (Y.eval rIdx) ∧
        boardPos ltR (Y.eval rIdx) < boardPos ltR (Y.eval hi') }
    have hℬ_sub : ℬ_valid ⊆ ℬ' := fun _ h => h.1
    rw [observation2_discard_right hℬ_sub (fun X hX Y hY hmatch => by
      have hXb := hA'_bounds X hX
      have h1 : boardPos ltR (Y.eval lo') ≤ boardPos ltR (Y.eval rIdx) := by
        rcases eq_or_lt_of_le hXb.1 with heq | hlt
        · exact ((boardPos_eq_iff_of_match ltR hmatch (h𝒜' X hX) (hℬ' Y hY.1) lo' rIdx).1 heq).le
        · exact ((boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX) (hℬ' Y hY.1) lo' rIdx).1 hlt).le
      have h2 :=
        (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX) (hℬ' Y hY.1) rIdx hi').1 hXb.2.1
      exact hY.2 ⟨hY.1, h1, h2⟩)]
    -- Partition ℬ_valid into ℬ₁ (r - lo > a) and ℬ₂ (r - lo ≤ a ∧ hi - r > b)
    let ℬ₁ : Set (PebbledStructure L (k + 1)) :=
      { Y | Y ∈ ℬ_valid ∧ boardPos ltR (Y.eval lo') + a < boardPos ltR (Y.eval rIdx) }
    let ℬ₂ : Set (PebbledStructure L (k + 1)) :=
      { Y | Y ∈ ℬ_valid ∧ ¬ (boardPos ltR (Y.eval lo') + a < boardPos ltR (Y.eval rIdx)) }
    have hℬ_union : ℬ_valid = ℬ₁ ∪ ℬ₂ := by
      ext Y; constructor
      · intro hY
        by_cases h1 : boardPos ltR (Y.eval lo') + a < boardPos ltR (Y.eval rIdx)
        · exact Or.inl ⟨hY, h1⟩
        · exact Or.inr ⟨hY, h1⟩
      · rintro (⟨hY, _⟩ | ⟨hY, _⟩) <;> exact hY
    have hℬ_disj : Disjoint ℬ₁ ℬ₂ := by
      rw [Set.disjoint_left]; rintro Y ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
    let 𝒜'_1 : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ 𝒜' ∧ boardPos ltR (X.eval lo') < boardPos ltR (X.eval rIdx) }
    have hinst1 : IsIntervalInstance ltR a lo' rIdx 𝒜'_1 ℬ₁ :=
      ⟨fun X hX => h𝒜' X hX.1, fun Y hY => hℬ' Y hY.1.1,
       fun X hX => ⟨hX.2, (hA'_bounds X hX.1).2.2.1⟩, fun Y hY => hY.2⟩
    have hinst2 : IsIntervalInstance ltR b rIdx hi' 𝒜' ℬ₂ := by
      refine ⟨h𝒜', fun Y hY => hℬ' Y hY.1.1,
        fun X hX => ⟨(hA'_bounds X hX).2.1, (hA'_bounds X hX).2.2.2⟩, fun Y hY => ?_⟩
      obtain ⟨B, hB, _, hBeq⟩ := hY.1.1
      have hBpos := hBgt B hB
      have hYpos : boardPos ltR (Y.eval lo') + (a + b) < boardPos ltR (Y.eval hi') := by
        subst hBeq; simp only [lo', hi', boardPos_addPebble_eval]; exact hBpos
      have hYnot := hY.2
      omega
    obtain ⟨m₁, hm₁_bd, hwin₁⟩ := hWa hinst1
    obtain ⟨m₂, hm₂_bd, hwin₂⟩ := hWb hinst2
    classical
    let move2 : ∀ Y ∈ ℬ_valid, Y.Carrier := fun Y hY =>
      if h1 : Y ∈ ℬ₁ then m₁ Y h1 else m₂ Y (by
        rcases (hℬ_union ▸ hY : Y ∈ ℬ₁ ∪ ℬ₂) with h1' | h2'
        · exact absurd h1' h1
        · exact h2')
    refine spoilerWinsPattern_all_cons move2 ?_
    let ℬ₁' := stepSpoiler ℬ₁ m₁
    let ℬ₂' := stepSpoiler ℬ₂ m₂
    have hℬ'_eq : stepSpoiler ℬ_valid move2 = ℬ₁' ∪ ℬ₂' := by
      ext Z; constructor
      · rintro ⟨Y, hY, rfl⟩
        by_cases h1 : Y ∈ ℬ₁
        · exact Or.inl ⟨Y, h1, by simp [move2, h1]⟩
        · have h2 : Y ∈ ℬ₂ := (hℬ_union ▸ hY : Y ∈ ℬ₁ ∪ ℬ₂).resolve_left h1
          exact Or.inr ⟨Y, h2, by simp [move2, h1]⟩
      · rintro (⟨Y, h1, rfl⟩ | ⟨Y, h2, rfl⟩)
        · exact ⟨Y, hℬ_union ▸ Or.inl h1, by simp [move2, h1]⟩
        · have h1 : Y ∉ ℬ₁ := fun h => Set.disjoint_left.1 hℬ_disj h h2
          exact ⟨Y, hℬ_union ▸ Or.inr h2, by simp [move2, h1]⟩
    rw [hℬ'_eq]
    let lo'' : L.Constants ⊕ Fin (k + 2) := liftIdx lo'
    let hi'' : L.Constants ⊕ Fin (k + 2) := liftIdx hi'
    let r'' : L.Constants ⊕ Fin (k + 2) := liftIdx rIdx
    let b'' : L.Constants ⊕ Fin (k + 2) := .inr (Fin.last (k + 1))
    have h𝒜''_ord : ∀ Z ∈ stepDuplicator 𝒜', IsFinOrdBoard ltR Z.Carrier := by
      rintro _ ⟨X, hX, _, rfl⟩; exact h𝒜' X hX
    let 𝒜₁ : Set (PebbledStructure L (k + 2)) :=
      { Z | Z ∈ stepDuplicator 𝒜' ∧
        boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval b'') ∧
        boardPos ltR (Z.eval b'') < boardPos ltR (Z.eval r'') }
    let 𝒜₂ : Set (PebbledStructure L (k + 2)) :=
      { Z | Z ∈ stepDuplicator 𝒜' ∧
        boardPos ltR (Z.eval r'') < boardPos ltR (Z.eval b'') ∧
        boardPos ltR (Z.eval b'') < boardPos ltR (Z.eval hi'') }
    have h𝒜_sub : 𝒜₁ ∪ 𝒜₂ ⊆ stepDuplicator 𝒜' := fun _ h => by rcases h with h | h <;> exact h.1
    rw [observation2_discard_left h𝒜_sub (fun Z hZ W hW hmatch => by
      rcases hW with ⟨Y, h1, rfl⟩ | ⟨Y, h2, rfl⟩
      · have hbd := hm₁_bd Y h1
        have hlt1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ.1) (hℬ' Y h1.1.1)
          lo'' b'').2 (by
            simp only [lo'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.1)
        have hlt2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ.1) (hℬ' Y h1.1.1)
          b'' r'').2 (by
            simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.2)
        exact hZ.2 (Or.inl ⟨hZ.1, hlt1, hlt2⟩)
      · have hbd := hm₂_bd Y h2
        have hlt1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ.1) (hℬ' Y h2.1.1)
          r'' b'').2 (by
            simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.1)
        have hlt2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ.1) (hℬ' Y h2.1.1)
          b'' hi'').2 (by
            simp only [hi'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.2)
        exact hZ.2 (Or.inr ⟨hZ.1, hlt1, hlt2⟩))]
    have h𝒜₁_sub : 𝒜₁ ⊆ stepDuplicator 𝒜'_1 := by
      rintro Z ⟨⟨X, hX, c, rfl⟩, hlt1, hlt2⟩
      refine ⟨X, ⟨hX, ?_⟩, c, rfl⟩
      simp only [lo'', b'', r'', boardPos_addPebble_eval] at hlt1 hlt2
      omega
    have h𝒜₂_sub : 𝒜₂ ⊆ stepDuplicator 𝒜' := fun _ h => h.1
    obtain ⟨S₁, hS₁⟩ := hwin₁.mono h𝒜₁_sub Set.Subset.rfl
    obtain ⟨S₂, hS₂⟩ := hwin₂.mono h𝒜₂_sub Set.Subset.rfl
    have hA_disj : Disjoint 𝒜₁ 𝒜₂ := by
      rw [Set.disjoint_left]; rintro Z ⟨_, _, hlt1⟩ ⟨_, hlt2, _⟩; omega
    have hB_disj' : Disjoint ℬ₁' ℬ₂' := stepSpoiler_disjoint hℬ_disj m₁ m₂
    refine lemma5_parallel_play hA_disj hB_disj' S₁ S₂ hS₁ hS₂ ?_ ?_
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₁ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₂ hW
      have hm0 := hmatch.restrict (castAddLen (k + 2) P)
      rcases hW0 with ⟨Y, h2, hWeq⟩
      have hlt_r := (boardPos_lt_iff_of_match ltR hm0 (h𝒜''_ord _ hZ0.1)
        (by rw [hWeq]; exact hℬ' Y h2.1.1) r'' b'').2 (by
          rw [hWeq]
          simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
          exact (hm₂_bd Y h2).1)
      have hlt_l := hZ0.2.2
      omega
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₂ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₁ hW
      have hm0 := hmatch.restrict (castAddLen (k + 2) P)
      rcases hW0 with ⟨Y, h1, hWeq⟩
      have hlt_l := (boardPos_lt_iff_of_match ltR hm0 (h𝒜''_ord _ hZ0.1)
        (by rw [hWeq]; exact hℬ' Y h1.1.1) b'' r'').2 (by
          rw [hWeq]
          simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
          exact (hm₁_bd Y h1).2)
      have hlt_r := hZ0.2.1
      omega

/-- General `∀`-splitting rule (Claim 8 (iii) & (iv)): if both `a` and `b` are winnable with
`WinsIntervalStrict .ex P`, then `a + b + 1` is winnable with
`WinsIntervalStrict .all (.ex :: P)`. -/
theorem split_forall_rule {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hab : a ≤ b) (hba : b ≤ a + 1)
    {P : List Quantifier}
    (hWa : ∀ {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      IsIntervalInstance ltR a lo hi 𝒜 ℬ →
      WinsIntervalStrict ltR .ex P lo hi 𝒜 ℬ)
    (hWb : ∀ {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      IsIntervalInstance ltR b lo hi 𝒜 ℬ →
      WinsIntervalStrict ltR .ex P lo hi 𝒜 ℬ)
    {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR (a + b + 1) lo hi 𝒜 ℬ) :
    WinsIntervalStrict ltR .all (.ex :: P) lo hi 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAle, hBgt⟩ := hinst
  let move1 : ∀ B ∈ ℬ, B.Carrier := fun B hB =>
    have hlt := hBgt B hB
    have hsz := boardPos_lt_size ltR (hℬ B hB) (B.eval hi)
    boardAt ltR (hℬ B hB)
      (boardPos ltR (B.eval lo) + (boardPos ltR (B.eval hi) - boardPos ltR (B.eval lo)) / 2)
      (by omega)
  refine ⟨move1, fun B hB => ?_, ?_⟩
  · have hlt := hBgt B hB
    simp only [move1, boardPos_boardAt]; omega
  · let 𝒜' := stepDuplicator 𝒜
    let ℬ' := stepSpoiler ℬ move1
    let lo' : L.Constants ⊕ Fin (k + 1) := liftIdx lo
    let hi' : L.Constants ⊕ Fin (k + 1) := liftIdx hi
    let rIdx : L.Constants ⊕ Fin (k + 1) := .inr (Fin.last k)
    have h𝒜' : ∀ X ∈ 𝒜', IsFinOrdBoard ltR X.Carrier := by
      rintro _ ⟨A, hA, _, rfl⟩; exact h𝒜 A hA
    have hℬ' : ∀ Y ∈ ℬ', IsFinOrdBoard ltR Y.Carrier := by
      rintro _ ⟨B, hB, rfl⟩; exact hℬ B hB
    have hB'_bounds : ∀ Y ∈ ℬ',
        boardPos ltR (Y.eval lo') < boardPos ltR (Y.eval rIdx) ∧
        boardPos ltR (Y.eval rIdx) < boardPos ltR (Y.eval hi') ∧
        boardPos ltR (Y.eval lo') + a < boardPos ltR (Y.eval rIdx) ∧
        boardPos ltR (Y.eval rIdx) + b < boardPos ltR (Y.eval hi') := by
      rintro _ ⟨B, hB, rfl⟩
      have hBpos := hBgt B hB
      simp only [lo', hi', rIdx, boardPos_addPebble_eval, boardPos_addPebble_last, move1,
        boardPos_boardAt]
      omega
    -- Discard boards in 𝒜' where r ∉ (lo, hi)
    let 𝒜_valid : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ 𝒜' ∧
        boardPos ltR (X.eval lo') < boardPos ltR (X.eval rIdx) ∧
        boardPos ltR (X.eval rIdx) < boardPos ltR (X.eval hi') }
    have h𝒜_sub : 𝒜_valid ⊆ 𝒜' := fun _ h => h.1
    rw [observation2_discard_left h𝒜_sub (fun X hX Y hY hmatch => by
      have hYb := hB'_bounds Y hY
      have h1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX.1) (hℬ' Y hY) lo' rIdx).2 hYb.1
      have h2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX.1) (hℬ' Y hY) rIdx hi').2 hYb.2.1
      exact hX.2 ⟨hX.1, h1, h2⟩)]
    let 𝒜₁ : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ 𝒜_valid ∧ boardPos ltR (X.eval rIdx) - boardPos ltR (X.eval lo') ≤ a }
    let 𝒜₂ : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ 𝒜_valid ∧ ¬ (boardPos ltR (X.eval rIdx) - boardPos ltR (X.eval lo') ≤ a) }
    have h𝒜_union : 𝒜_valid = 𝒜₁ ∪ 𝒜₂ := by
      ext X; constructor
      · intro hX
        by_cases h1 : boardPos ltR (X.eval rIdx) - boardPos ltR (X.eval lo') ≤ a
        · exact Or.inl ⟨hX, h1⟩
        · exact Or.inr ⟨hX, h1⟩
      · rintro (⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
    have h𝒜_disj : Disjoint 𝒜₁ 𝒜₂ := by
      rw [Set.disjoint_left]; rintro X ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
    have hinst1 : IsIntervalInstance ltR a lo' rIdx 𝒜₁ ℬ' :=
      ⟨fun X hX => h𝒜' X hX.1.1, hℬ',
       fun X hX => ⟨hX.1.2.1, hX.2⟩, fun Y hY => (hB'_bounds Y hY).2.2.1⟩
    have hinst2 : IsIntervalInstance ltR b rIdx hi' 𝒜₂ ℬ' := by
      refine ⟨fun X hX => h𝒜' X hX.1.1, hℬ',
        fun X hX => ⟨hX.1.2.2, ?_⟩, fun Y hY => (hB'_bounds Y hY).2.2.2⟩
      obtain ⟨A, hA, _, hAeq⟩ := hX.1.1
      have hApos := (hAle A hA).2
      have hXpos : boardPos ltR (X.eval hi') - boardPos ltR (X.eval lo') ≤ a + b + 1 := by
        subst hAeq; simp only [lo', hi', boardPos_addPebble_eval]; exact hApos
      have hXnot := hX.2
      have hXlt1 := hX.1.2.1
      have hXlt2 := hX.1.2.2
      omega
    obtain ⟨m₁, hm₁_bd, hwin₁⟩ := hWa hinst1
    obtain ⟨m₂, hm₂_bd, hwin₂⟩ := hWb hinst2
    classical
    let move2 : ∀ X ∈ 𝒜_valid, X.Carrier := fun X hX =>
      if h1 : X ∈ 𝒜₁ then m₁ X h1 else m₂ X (by
        rcases (h𝒜_union ▸ hX : X ∈ 𝒜₁ ∪ 𝒜₂) with h1' | h2'
        · exact absurd h1' h1
        · exact h2')
    refine spoilerWinsPattern_ex_cons move2 ?_
    let 𝒜₁' := stepSpoiler 𝒜₁ m₁
    let 𝒜₂' := stepSpoiler 𝒜₂ m₂
    have h𝒜'_eq : stepSpoiler 𝒜_valid move2 = 𝒜₁' ∪ 𝒜₂' := by
      ext Z; constructor
      · rintro ⟨X, hX, rfl⟩
        by_cases h1 : X ∈ 𝒜₁
        · exact Or.inl ⟨X, h1, by simp [move2, h1]⟩
        · have h2 : X ∈ 𝒜₂ := (h𝒜_union ▸ hX : X ∈ 𝒜₁ ∪ 𝒜₂).resolve_left h1
          exact Or.inr ⟨X, h2, by simp [move2, h1]⟩
      · rintro (⟨X, h1, rfl⟩ | ⟨X, h2, rfl⟩)
        · exact ⟨X, h𝒜_union ▸ Or.inl h1, by simp [move2, h1]⟩
        · have h1 : X ∉ 𝒜₁ := fun h => Set.disjoint_left.1 h𝒜_disj h h2
          exact ⟨X, h𝒜_union ▸ Or.inr h2, by simp [move2, h1]⟩
    rw [h𝒜'_eq]
    let lo'' : L.Constants ⊕ Fin (k + 2) := liftIdx lo'
    let hi'' : L.Constants ⊕ Fin (k + 2) := liftIdx hi'
    let r'' : L.Constants ⊕ Fin (k + 2) := liftIdx rIdx
    let b'' : L.Constants ⊕ Fin (k + 2) := .inr (Fin.last (k + 1))
    have hℬ''_ord : ∀ W ∈ stepDuplicator ℬ', IsFinOrdBoard ltR W.Carrier := by
      rintro _ ⟨Y, hY, _, rfl⟩; exact hℬ' Y hY
    let ℬ₁ : Set (PebbledStructure L (k + 2)) :=
      { W | W ∈ stepDuplicator ℬ' ∧
        boardPos ltR (W.eval lo'') ≤ boardPos ltR (W.eval b'') ∧
        boardPos ltR (W.eval b'') < boardPos ltR (W.eval r'') }
    let ℬ₂ : Set (PebbledStructure L (k + 2)) :=
      { W | W ∈ stepDuplicator ℬ' ∧
        boardPos ltR (W.eval r'') ≤ boardPos ltR (W.eval b'') ∧
        boardPos ltR (W.eval b'') < boardPos ltR (W.eval hi'') }
    have hℬ_sub : ℬ₁ ∪ ℬ₂ ⊆ stepDuplicator ℬ' := fun _ h => by rcases h with h | h <;> exact h.1
    rw [observation2_discard_right hℬ_sub (fun Z hZ W hW hmatch => by
      rcases hZ with ⟨X, h1, rfl⟩ | ⟨X, h2, rfl⟩
      · have hbd := hm₁_bd X h1
        have hle1 : boardPos ltR (W.eval lo'') ≤ boardPos ltR (W.eval b'') := by
          rcases eq_or_lt_of_le hbd.1 with heq | hlt
          · exact ((boardPos_eq_iff_of_match ltR hmatch (h𝒜' X h1.1.1) (hℬ''_ord W hW.1)
              lo'' b'').1 (by
                simp only [lo'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
                exact heq)).le
          · exact ((boardPos_lt_iff_of_match ltR hmatch (h𝒜' X h1.1.1) (hℬ''_ord W hW.1)
              lo'' b'').1 (by
                simp only [lo'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
                exact hlt)).le
        have hlt2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X h1.1.1) (hℬ''_ord W hW.1)
          b'' r'').1 (by
            simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.2)
        exact hW.2 (Or.inl ⟨hW.1, hle1, hlt2⟩)
      · have hbd := hm₂_bd X h2
        have hle1 : boardPos ltR (W.eval r'') ≤ boardPos ltR (W.eval b'') := by
          rcases eq_or_lt_of_le hbd.1 with heq | hlt
          · exact ((boardPos_eq_iff_of_match ltR hmatch (h𝒜' X h2.1.1) (hℬ''_ord W hW.1)
              r'' b'').1 (by
                simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
                exact heq)).le
          · exact ((boardPos_lt_iff_of_match ltR hmatch (h𝒜' X h2.1.1) (hℬ''_ord W hW.1)
              r'' b'').1 (by
                simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
                exact hlt)).le
        have hlt2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X h2.1.1) (hℬ''_ord W hW.1)
          b'' hi'').1 (by
            simp only [hi'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
            exact hbd.2)
        exact hW.2 (Or.inr ⟨hW.1, hle1, hlt2⟩))]
    have hS₁' : SpoilerWinsPattern P 𝒜₁' ℬ₁ := hwin₁.mono Set.Subset.rfl (fun _ h => h.1)
    have hS₂' : SpoilerWinsPattern P 𝒜₂' ℬ₂ := hwin₂.mono Set.Subset.rfl (fun _ h => h.1)
    obtain ⟨S₁, hS₁⟩ := hS₁'
    obtain ⟨S₂, hS₂⟩ := hS₂'
    have hA_disj' : Disjoint 𝒜₁' 𝒜₂' := stepSpoiler_disjoint h𝒜_disj m₁ m₂
    have hB_disj : Disjoint ℬ₁ ℬ₂ := by
      rw [Set.disjoint_left]; rintro W ⟨_, _, hlt1⟩ ⟨_, hle2, _⟩; omega
    refine lemma5_parallel_play hA_disj' hB_disj S₁ S₂ hS₁ hS₂ ?_ ?_
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₁ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₂ hW
      have hm0 := hmatch.restrict (castAddLen (k + 1 + 1) P)
      rcases hZ0 with ⟨X, h1, hZeq⟩
      have hlt_l := (boardPos_lt_iff_of_match ltR hm0 (by rw [hZeq]; exact h𝒜' X h1.1.1)
        (hℬ''_ord _ hW0.1) b'' r'').1 (by
          rw [hZeq]
          simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
          exact (hm₁_bd X h1).2)
      have hle_r := hW0.2.1
      omega
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₂ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₁ hW
      have hm0 := hmatch.restrict (castAddLen (k + 1 + 1) P)
      rcases hZ0 with ⟨X, h2, hZeq⟩
      have hle_r : boardPos ltR ((W.restrict (castAddLen (k + 1 + 1) P)).eval r'') ≤
          boardPos ltR ((W.restrict (castAddLen (k + 1 + 1) P)).eval b'') := by
        rcases eq_or_lt_of_le (hm₂_bd X h2).1 with heq | hlt
        · exact ((boardPos_eq_iff_of_match ltR hm0 (by rw [hZeq]; exact h𝒜' X h2.1.1)
            (hℬ''_ord _ hW0.1) r'' b'').1 (by
              rw [hZeq]
              simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
              exact heq)).le
        · exact ((boardPos_lt_iff_of_match ltR hm0 (by rw [hZeq]; exact h𝒜' X h2.1.1)
            (hℬ''_ord _ hW0.1) r'' b'').1 (by
              rw [hZeq]
              simp only [r'', b'', boardPos_addPebble_eval, boardPos_addPebble_last]
              exact hlt)).le
      have hlt_l := hW0.2.2
      omega

end IntervalGames

/-! ### CMA Pattern and Lemma 10 -/

/-- Recursive CMA quantifier pattern (Section 4.2, Lemma 9). -/
@[expose] def cmaPattern : Quantifier → ℕ → List Quantifier
  | .all, 0 => [.all]
  | .ex, 0 => [.ex, .all]
  | .all, 1 => [.all]
  | .ex, 1 => [.ex, .all]
  | .all, 2 => [.all, .all]
  | .ex, 2 => [.ex, .all]
  | .ex, ℓ + 3 =>
      let m := ℓ + 3
      .ex :: cmaPattern .all ((m + 1) / 2)
  | .all, ℓ + 3 =>
      let m := ℓ + 3
      .all :: cmaPattern .ex (m / 2)
termination_by _ ℓ => ℓ

/-- Number of quantifiers used by the CMA strategy starting with `∀` (`q_∀^*(ℓ)`). -/
@[expose] def qForallStar (ℓ : ℕ) : ℕ := (cmaPattern .all ℓ).length

/-- Number of quantifiers used by the CMA strategy starting with `∃` (`q_∃^*(ℓ)`). -/
@[expose] def qExistsStar (ℓ : ℕ) : ℕ := (cmaPattern .ex ℓ).length

/-- `q^*(ℓ) = min(q_∀^*(ℓ), q_∃^*(ℓ))`. -/
@[expose] def qStar (ℓ : ℕ) : ℕ := min (qForallStar ℓ) (qExistsStar ℓ)

theorem cmaPattern_all_one : cmaPattern .all 1 = [.all] := by rw [cmaPattern]
theorem cmaPattern_ex_one : cmaPattern .ex 1 = [.ex, .all] := by rw [cmaPattern]
theorem cmaPattern_all_two : cmaPattern .all 2 = [.all, .all] := by rw [cmaPattern]
theorem cmaPattern_ex_two : cmaPattern .ex 2 = [.ex, .all] := by rw [cmaPattern]

theorem cmaPattern_ex_even {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cmaPattern .ex (2 * ℓ) = .ex :: cmaPattern .all ℓ := by
  match ℓ with
  | 0 => omega
  | 1 => rw [cmaPattern_ex_two, cmaPattern_all_one]
  | m + 2 =>
    rw [show 2 * (m + 2) = (2 * m + 1) + 3 by omega, cmaPattern]
    simp only [show (2 * m + 1 + 3 + 1) / 2 = m + 2 by omega]

theorem cmaPattern_ex_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cmaPattern .ex (2 * ℓ + 1) = .ex :: cmaPattern .all (ℓ + 1) := by
  rw [show 2 * ℓ + 1 = (2 * ℓ - 2) + 3 by omega, cmaPattern]
  simp only [show (2 * ℓ - 2 + 3 + 1) / 2 = ℓ + 1 by omega]

theorem cmaPattern_all_even {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cmaPattern .all (2 * ℓ) = .all :: cmaPattern .ex ℓ := by
  rw [show 2 * ℓ = (2 * ℓ - 3) + 3 by omega, cmaPattern]
  simp only [show (2 * ℓ - 3 + 3) / 2 = ℓ by omega]

theorem cmaPattern_all_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cmaPattern .all (2 * ℓ + 1) = .all :: cmaPattern .ex ℓ := by
  rw [show 2 * ℓ + 1 = (2 * ℓ - 2) + 3 by omega, cmaPattern]
  simp only [show (2 * ℓ - 2 + 3) / 2 = ℓ by omega]

theorem cmaPattern_head (Q : Quantifier) (ℓ : ℕ) :
    (cmaPattern Q ℓ).head? = some Q := by
  cases Q <;> match ℓ with
    | 0 => rw [cmaPattern]; rfl
    | 1 => rw [cmaPattern]; rfl
    | 2 => rw [cmaPattern]; rfl
    | m + 3 => rw [cmaPattern]; rfl

/-- **Lemma 10** (`paper.md:239`): Exact base values and recursive equations for `q_∀^*` and
`q_∃^*`. -/
theorem lemma10_cma_recurrences :
    qForallStar 1 = 1 ∧ qExistsStar 1 = 2 ∧ qForallStar 2 = 2 ∧
    (∀ ℓ, 1 ≤ ℓ → qExistsStar (2 * ℓ) = qForallStar ℓ + 1) ∧
    (∀ ℓ, 1 ≤ ℓ → qExistsStar (2 * ℓ + 1) = qForallStar (ℓ + 1) + 1) ∧
    (∀ ℓ, 2 ≤ ℓ → qForallStar (2 * ℓ) = qExistsStar ℓ + 1) ∧
    (∀ ℓ, 1 ≤ ℓ → qForallStar (2 * ℓ + 1) = qExistsStar ℓ + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [qForallStar, cmaPattern_all_one]
  · simp [qExistsStar, cmaPattern_ex_one]
  · simp [qForallStar, cmaPattern_all_two]
  · intro ℓ hℓ; simp [qExistsStar, qForallStar, cmaPattern_ex_even hℓ]
  · intro ℓ hℓ; simp [qExistsStar, qForallStar, cmaPattern_ex_odd hℓ]
  · intro ℓ hℓ; simp [qForallStar, qExistsStar, cmaPattern_all_even hℓ]
  · intro ℓ hℓ; simp [qForallStar, qExistsStar, cmaPattern_all_odd hℓ]

theorem cmaPattern_sublist_mono :
    ∀ {ℓ₁ ℓ₂ : ℕ}, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ → ∀ Q : Quantifier,
      (cmaPattern Q ℓ₁).Sublist (cmaPattern Q ℓ₂) := by
  intro ℓ₁ ℓ₂
  induction ℓ₂ using Nat.strongRecOn generalizing ℓ₁ with
  | ind ℓ₂ ih =>
    intro h1 hle Q
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact List.Sublist.refl _
    · cases Q with
      | all =>
        match ℓ₁, ℓ₂ with
        | 1, 2 =>
          rw [cmaPattern_all_one, cmaPattern_all_two]
          exact List.Sublist.cons_cons Quantifier.all (List.nil_sublist _)
        | 1, m + 3 =>
          have hstep : cmaPattern .all (m + 3) = .all :: cmaPattern .ex ((m + 3) / 2) := by
            rw [cmaPattern]
          rw [cmaPattern_all_one, hstep]
          exact List.Sublist.cons_cons Quantifier.all (List.nil_sublist _)
        | 2, m + 3 =>
          have hstep : cmaPattern .all (m + 3) = .all :: cmaPattern .ex ((m + 3) / 2) := by
            rw [cmaPattern]
          rw [cmaPattern_all_two, hstep]
          have h1e : (cmaPattern .ex 1).Sublist (cmaPattern .ex ((m + 3) / 2)) :=
            ih ((m + 3) / 2) (by omega) (by omega) (by omega) .ex
          rw [cmaPattern_ex_one] at h1e
          exact List.Sublist.cons_cons Quantifier.all
            ((List.sublist_cons_self Quantifier.ex [Quantifier.all]).trans h1e)
        | k + 3, m + 3 =>
          have h1' : cmaPattern .all (k + 3) = .all :: cmaPattern .ex ((k + 3) / 2) := by
            rw [cmaPattern]
          have h2' : cmaPattern .all (m + 3) = .all :: cmaPattern .ex ((m + 3) / 2) := by
            rw [cmaPattern]
          rw [h1', h2']
          exact List.Sublist.cons_cons Quantifier.all
            (ih ((m + 3) / 2) (by omega) (by omega) (Nat.div_le_div_right (by omega)) .ex)
      | ex =>
        match ℓ₁, ℓ₂ with
        | 1, 2 => rw [cmaPattern_ex_one, cmaPattern_ex_two]
        | 1, m + 3 =>
          have h2' : cmaPattern .ex (m + 3) = .ex :: cmaPattern .all ((m + 4) / 2) := by
            rw [cmaPattern]
          rw [cmaPattern_ex_one, h2']
          have hsub1 : (cmaPattern .all 1).Sublist (cmaPattern .all ((m + 4) / 2)) :=
            ih ((m + 4) / 2) (by omega) (by omega) (by omega) .all
          rw [cmaPattern_all_one] at hsub1
          exact List.Sublist.cons_cons Quantifier.ex hsub1
        | 2, m + 3 =>
          have h2' : cmaPattern .ex (m + 3) = .ex :: cmaPattern .all ((m + 4) / 2) := by
            rw [cmaPattern]
          rw [cmaPattern_ex_two, h2']
          have hsub1 : (cmaPattern .all 1).Sublist (cmaPattern .all ((m + 4) / 2)) :=
            ih ((m + 4) / 2) (by omega) (by omega) (by omega) .all
          rw [cmaPattern_all_one] at hsub1
          exact List.Sublist.cons_cons Quantifier.ex hsub1
        | k + 3, m + 3 =>
          have h1' : cmaPattern .ex (k + 3) = .ex :: cmaPattern .all ((k + 4) / 2) := by
            rw [cmaPattern]
          have h2' : cmaPattern .ex (m + 3) = .ex :: cmaPattern .all ((m + 4) / 2) := by
            rw [cmaPattern]
          rw [h1', h2']
          exact List.Sublist.cons_cons Quantifier.ex
            (ih ((m + 4) / 2) (by omega) (by omega) (Nat.div_le_div_right (by omega)) .all)

theorem qForallStar_mono {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    qForallStar ℓ₁ ≤ qForallStar ℓ₂ :=
  (cmaPattern_sublist_mono h1 hle .all).length_le

theorem qExistsStar_mono {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    qExistsStar ℓ₁ ≤ qExistsStar ℓ₂ :=
  (cmaPattern_sublist_mono h1 hle .ex).length_le

theorem qStar_mono {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    qStar ℓ₁ ≤ qStar ℓ₂ :=
  min_le_min (qForallStar_mono h1 hle) (qExistsStar_mono h1 hle)

/-- **Lemma 9 & Claim 8 (CMA strategy is well-specified and wins on all intervals)**
(`paper.md:221,233`): For every `ℓ ≥ 1` and `Q ∈ {∃, ∀}`, Spoiler wins every interval separation
instance of length `ℓ` with `WinsIntervalStrict` following `cmaPattern Q ℓ`. -/
theorem cma_interval_wins {L : Language.{u, v}} (ltR : L.Relations 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ (Q : Quantifier) {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
      IsIntervalInstance ltR ℓ lo hi 𝒜 ℬ →
      WinsIntervalStrict ltR Q (cmaPattern Q ℓ).tail lo hi 𝒜 ℬ := by
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro Q k lo hi 𝒜 ℬ hinst
    cases Q with
    | all =>
      match ℓ with
      | 0 => omega
      | 1 =>
        rw [cmaPattern_all_one]; exact interval_forall_1 ltR hinst
      | 2 =>
        rw [cmaPattern_all_two]; exact interval_forall_2 ltR hinst
      | m + 3 =>
        have hpat : cmaPattern .all (m + 3) = .all :: cmaPattern .ex ((m + 3) / 2) := by
          rw [cmaPattern]
        rw [hpat, List.tail_cons]
        let b := (m + 3) / 2
        let a := m + 2 - b
        have ha : 1 ≤ a := by omega
        have hb : 1 ≤ b := by omega
        have hab : a ≤ b := by omega
        have hba : b ≤ a + 1 := by omega
        have hsum : a + b + 1 = m + 3 := by omega
        have hhead : cmaPattern .ex b = .ex :: (cmaPattern .ex b).tail := by
          have := cmaPattern_head .ex b
          cases h : cmaPattern .ex b with
          | nil => rw [h] at this; simp at this
          | cons q t =>
            rw [h, List.head?_cons] at this
            injection this with hq; subst hq; rfl
        rw [hhead]
        refine split_forall_rule ltR ha hb hab hba (P := (cmaPattern .ex b).tail)
          (fun {k' lo' hi' 𝒜' ℬ'} hia => ?_)
          (fun {k' lo' hi' 𝒜' ℬ'} hib => ih b (by omega) hb .ex hib)
          (hsum.symm ▸ hinst)
        have hsub : (cmaPattern .ex a).tail.Sublist (cmaPattern .ex b).tail := by
          have hfull := cmaPattern_sublist_mono ha hab .ex
          have hha : cmaPattern .ex a = .ex :: (cmaPattern .ex a).tail := by
            have := cmaPattern_head .ex a
            cases h : cmaPattern .ex a with
            | nil => rw [h] at this; simp at this
            | cons q t =>
              rw [h, List.head?_cons] at this; injection this with hq; subst hq; rfl
          rw [hha, hhead] at hfull
          exact List.cons_sublist_cons.1 hfull
        exact (ih a (by omega) ha .ex hia).of_sublist_tail ltR hsub
    | ex =>
      match ℓ with
      | 0 => omega
      | 1 =>
        rw [cmaPattern_ex_one]; exact interval_exists_2 ltR hinst
      | 2 =>
        rw [cmaPattern_ex_two]
        have hsum : 1 + 1 = 2 := rfl
        exact split_exists_rule ltR le_rfl le_rfl le_rfl (by omega) (P := [])
          (fun h => interval_forall_1 ltR h) (fun h => interval_forall_1 ltR h) (hsum.symm ▸ hinst)
      | m + 3 =>
        have hpat : cmaPattern .ex (m + 3) = .ex :: cmaPattern .all ((m + 4) / 2) := by
          rw [cmaPattern]
        rw [hpat, List.tail_cons]
        let b := (m + 4) / 2
        let a := m + 3 - b
        have ha : 1 ≤ a := by omega
        have hb : 1 ≤ b := by omega
        have hab : a ≤ b := by omega
        have hba : b ≤ a + 1 := by omega
        have hsum : a + b = m + 3 := by omega
        have hhead : cmaPattern .all b = .all :: (cmaPattern .all b).tail := by
          have := cmaPattern_head .all b
          cases h : cmaPattern .all b with
          | nil => rw [h] at this; simp at this
          | cons q t =>
            rw [h, List.head?_cons] at this
            injection this with hq; subst hq; rfl
        rw [hhead]
        refine split_exists_rule ltR ha hb hab hba (P := (cmaPattern .all b).tail)
          (fun {k' lo' hi' 𝒜' ℬ'} hia => ?_)
          (fun {k' lo' hi' 𝒜' ℬ'} hib => ih b (by omega) hb .all hib)
          (hsum.symm ▸ hinst)
        have hsub : (cmaPattern .all a).tail.Sublist (cmaPattern .all b).tail := by
          have hfull := cmaPattern_sublist_mono ha hab .all
          have hha : cmaPattern .all a = .all :: (cmaPattern .all a).tail := by
            have := cmaPattern_head .all a
            cases h : cmaPattern .all a with
            | nil => rw [h] at this; simp at this
            | cons q t =>
              rw [h, List.head?_cons] at this; injection this with hq; subst hq; rfl
          rw [hha, hhead] at hfull
          exact List.cons_sublist_cons.1 hfull
        exact (ih a (by omega) ha .all hia).of_sublist_tail ltR hsub

/-! ### Alternating Pattern Capacities and Interval Theorem 12 -/

/-- Maximum length `ℓ` separable with the strictly alternating pattern `altPat m` ending with
`∀`: `maxAlt 1 = 1, maxAlt 2 = 2, maxAlt 3 = 5, maxAlt 4 = 10, maxAlt 5 = 21, ...`. -/
def maxAlt : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => if Even m then 2 * maxAlt (m + 1) else 2 * maxAlt (m + 1) + 1

theorem maxAlt_one : maxAlt 1 = 1 := by rw [maxAlt]
theorem maxAlt_two : maxAlt 2 = 2 := by rw [maxAlt, maxAlt_one]; simp
theorem maxAlt_three : maxAlt 3 = 5 := by rw [maxAlt, maxAlt_two]; simp

theorem maxAlt_even_succ {m : ℕ} (hm : 1 ≤ m) (he : Even (m + 1)) :
    maxAlt (m + 1) = 2 * maxAlt m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [maxAlt]
  have hk : Even k := by
    rcases he with ⟨j, hj⟩
    exact ⟨j - 1, by omega⟩
  simp [hk]

theorem maxAlt_odd_succ {m : ℕ} (hm : 1 ≤ m) (ho : Odd (m + 1)) :
    maxAlt (m + 1) = 2 * maxAlt m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [maxAlt]
  have hk : ¬ Even k := by
    rcases ho with ⟨j, hj⟩
    rintro ⟨i, hi⟩
    omega
  simp [hk]

theorem maxAlt_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ maxAlt m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp [maxAlt_one]
    · have ihk := ih hk
      rcases Nat.even_or_odd (k + 1) with he | ho
      · rw [maxAlt_even_succ hk he]; omega
      · rw [maxAlt_odd_succ hk ho]; omega

private def maxLenQ : Quantifier → ℕ → ℕ
  | _, 0 => 0
  | .all, 1 => 1
  | .ex, 1 => 0
  | .all, 2 => 2
  | .ex, 2 => 2
  | .all, m + 3 => 2 * maxLenQ .ex (m + 2) + 1
  | .ex, m + 3 => 2 * maxLenQ .all (m + 2)

private theorem maxLenQ_invariant :
    ∀ m, 1 ≤ m →
      (Even m → maxLenQ .ex m = maxAlt m ∧ maxLenQ .all m ≤ maxAlt m) ∧
      (Odd m → maxLenQ .all m = maxAlt m ∧ maxLenQ .ex m + 1 ≤ maxAlt m)
  | 0, hm => by omega
  | 1, _ => by
      refine ⟨fun he => absurd he (by decide), fun _ => ?_⟩
      rw [maxLenQ, maxLenQ, maxAlt_one]; omega
  | 2, _ => by
      refine ⟨fun _ => ?_, fun ho => absurd ho (by decide)⟩
      rw [maxLenQ, maxLenQ, maxAlt_two]; exact ⟨rfl, le_rfl⟩
  | m + 3, _ => by
      have ih := maxLenQ_invariant (m + 2) (by omega)
      rw [maxLenQ, maxLenQ]
      rcases Nat.even_or_odd (m + 3) with he | ho
      · have hodd : Odd (m + 2) := by rcases he with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
        have hih := ih.2 hodd
        have hmax : maxAlt (m + 3) = 2 * maxAlt (m + 2) := maxAlt_even_succ (by omega) he
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun ho2 => absurd ho2 (Nat.not_odd_iff_even.2 he)⟩
      · have heven : Even (m + 2) := by rcases ho with ⟨j, hj⟩; exact ⟨j, by omega⟩
        have hih := ih.1 heven
        have hmax : maxAlt (m + 3) = 2 * maxAlt (m + 2) + 1 := maxAlt_odd_succ (by omega) ho
        exact ⟨fun he2 => absurd he2 (Nat.not_even_iff_odd.2 ho), fun _ => ⟨by omega, by omega⟩⟩

private theorem maxLenQ_le_maxAlt {m : ℕ} (hm : 1 ≤ m) :
    maxLenQ .all m ≤ maxAlt m ∧ maxLenQ .ex m ≤ maxAlt m := by
  rcases Nat.even_or_odd m with he | ho
  · have h := (maxLenQ_invariant m hm).1 he; omega
  · have h := (maxLenQ_invariant m hm).2 ho; omega

private theorem maxLenQ_ge_two {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ maxLenQ .all m ∧ 2 ≤ maxLenQ .ex m := by
  induction m with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => omega
    | 1 => rw [maxLenQ, maxLenQ]; omega
    | n + 2 =>
      have ihk := ih (by omega)
      rw [maxLenQ, maxLenQ]
      omega

private theorem le_maxLenQ_of_cma :
    ∀ m ℓ, 1 ≤ ℓ →
      (qForallStar ℓ ≤ m → ℓ ≤ maxLenQ .all m) ∧
      (qExistsStar ℓ ≤ m → ℓ ≤ maxLenQ .ex m)
  | 0, ℓ, hℓ => by
      have h1 := (qForallStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.1
      have h2 := (qExistsStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.2.1
      exact ⟨fun hm => by omega, fun hm => by omega⟩
  | 1, ℓ, hℓ => by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rw [maxLenQ]
        by_contra hgt
        have h2 := (qForallStar_mono (by omega) (show 2 ≤ ℓ by omega)).trans hm
        rw [lemma10_cma_recurrences.2.2.1] at h2
        omega
      · have h2 := (qExistsStar_mono le_rfl hℓ).trans hm
        rw [lemma10_cma_recurrences.2.1] at h2
        omega
  | 2, ℓ, hℓ => by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rw [maxLenQ]
        by_contra hgt
        have h3 := (qForallStar_mono (by omega) (show 3 ≤ ℓ by omega)).trans hm
        have hq3 : qForallStar 3 = 3 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, lemma10_cma_recurrences.2.2.2.2.2.2 1 le_rfl,
            lemma10_cma_recurrences.2.1]
        omega
      · rw [maxLenQ]
        by_contra hgt
        have h3 := (qExistsStar_mono (by omega) (show 3 ≤ ℓ by omega)).trans hm
        have hq3 : qExistsStar 3 = 3 := by
          rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, lemma10_cma_recurrences.2.2.2.2.1 1 le_rfl,
            lemma10_cma_recurrences.2.2.1]
        omega
  | k + 3, ℓ, hℓ => by
      have hge := maxLenQ_ge_two (m := k + 3) (by omega)
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · by_cases h2 : ℓ ≤ 2
        · omega
        · rcases Nat.even_or_odd ℓ with ⟨t, ht⟩ | ⟨t, ht⟩
          · have ht2 : 2 ≤ t := by omega
            have hq : qForallStar ℓ = qExistsStar t + 1 := by
              rw [show ℓ = 2 * t by omega, lemma10_cma_recurrences.2.2.2.2.2.1 t ht2]
            have hih := (le_maxLenQ_of_cma (k + 2) t (by omega)).2 (by omega)
            rw [maxLenQ]; omega
          · have ht1 : 1 ≤ t := by omega
            have hq : qForallStar ℓ = qExistsStar t + 1 := by
              rw [show ℓ = 2 * t + 1 by omega, lemma10_cma_recurrences.2.2.2.2.2.2 t ht1]
            have hih := (le_maxLenQ_of_cma (k + 2) t ht1).2 (by omega)
            rw [maxLenQ]; omega
      · by_cases h2 : ℓ ≤ 2
        · omega
        · rcases Nat.even_or_odd ℓ with ⟨t, ht⟩ | ⟨t, ht⟩
          · have ht1 : 1 ≤ t := by omega
            have hq : qExistsStar ℓ = qForallStar t + 1 := by
              rw [show ℓ = 2 * t by omega, lemma10_cma_recurrences.2.2.2.1 t ht1]
            have hih := (le_maxLenQ_of_cma (k + 2) t ht1).1 (by omega)
            rw [maxLenQ]; omega
          · have ht1 : 1 ≤ t := by omega
            have hq : qExistsStar ℓ = qForallStar (t + 1) + 1 := by
              rw [show ℓ = 2 * t + 1 by omega, lemma10_cma_recurrences.2.2.2.2.1 t ht1]
            have hih := (le_maxLenQ_of_cma (k + 2) (t + 1) (by omega)).1 (by omega)
            rw [maxLenQ]; omega
termination_by m _ _ => m

theorem le_maxAlt_qStar (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ℓ ≤ maxAlt (qStar ℓ) := by
  have hfa : 1 ≤ qForallStar ℓ :=
    (qForallStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.1
  have hex : 1 ≤ qExistsStar ℓ := by
    have := (qExistsStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.2.1
    omega
  rcases le_total (qForallStar ℓ) (qExistsStar ℓ) with h | h
  · rw [qStar, min_eq_left h]
    exact ((le_maxLenQ_of_cma (qForallStar ℓ) ℓ hℓ).1 le_rfl).trans (maxLenQ_le_maxAlt hfa).1
  · rw [qStar, min_eq_right h]
    exact ((le_maxLenQ_of_cma (qExistsStar ℓ) ℓ hℓ).2 le_rfl).trans (maxLenQ_le_maxAlt hex).2

theorem qStar_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ qStar ℓ := by
  have h1 := (qForallStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.1
  have h2 := (qExistsStar_mono le_rfl hℓ).trans_eq' lemma10_cma_recurrences.2.1
  exact le_min h1 (by omega)

/-- Any `ℓ ≤ maxAlt m` (`m ≥ 1`) is winnable on any `IsIntervalInstance` using `altPat m`. -/
theorem alt_interval_wins {L : Language.{u, v}} (ltR : L.Relations 2) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ maxAlt m →
      ∀ {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
        {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
        IsIntervalInstance ltR ℓ lo hi 𝒜 ℬ →
        ∃ (q : Quantifier) (tail : List Quantifier),
          altPat m = q :: tail ∧ WinsIntervalStrict ltR q tail lo hi 𝒜 ℬ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm ℓ hℓ hmax k lo hi 𝒜 ℬ hinst
    match m with
    | 0 => omega
    | 1 =>
      rw [maxAlt_one] at hmax
      have : ℓ = 1 := by omega
      subst this
      exact ⟨.all, [], altPat_one, interval_forall_1 ltR hinst⟩
    | 2 =>
      rw [maxAlt_two] at hmax
      rcases eq_or_lt_of_le hℓ with rfl | h2
      · exact ⟨.ex, [.all], altPat_two, interval_exists_2 ltR hinst⟩
      · have : ℓ = 2 := by omega
        subst this
        exact ⟨.ex, [.all], altPat_two, split_exists_rule ltR le_rfl le_rfl le_rfl (by omega)
          (P := []) (fun h => interval_forall_1 ltR h) (fun h => interval_forall_1 ltR h) hinst⟩
    | m + 3 =>
      rcases Nat.even_or_odd (m + 3) with he | ho
      · have hpat : altPat (m + 3) = .ex :: altPat (m + 2) := altPat_even_cons (by omega) he
        have hprev : altPat (m + 2) = .all :: altPat (m + 1) :=
          altPat_odd_cons (by omega) (by rcases he with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩)
        refine ⟨.ex, altPat (m + 2), hpat, ?_⟩
        rw [hprev]
        have hstep : maxAlt (m + 3) = 2 * maxAlt (m + 2) := maxAlt_even_succ (by omega) he
        rw [hstep] at hmax
        by_cases h1 : ℓ = 1
        · subst h1
          exact (interval_exists_2 ltR hinst).of_sublist_tail ltR (by
            rw [← hprev]
            exact altPat_one ▸ altPat_sublist_of_le (by omega))
        · let b := (ℓ + 1) / 2
          let a := ℓ / 2
          have ha : 1 ≤ a := by omega
          have hb : 1 ≤ b := by omega
          have hab : a ≤ b := by omega
          have hba : b ≤ a + 1 := by omega
          have hsum : a + b = ℓ := by omega
          have hW_prev : ∀ {t : ℕ}, 1 ≤ t → t ≤ maxAlt (m + 2) →
              ∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
                {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
                IsIntervalInstance ltR t lo' hi' 𝒜' ℬ' →
                WinsIntervalStrict ltR .all (altPat (m + 1)) lo' hi' 𝒜' ℬ' := by
            intro t ht1 htmax k' lo' hi' 𝒜' ℬ' hinst'
            obtain ⟨q', tail', hpat', hwin'⟩ :=
              ih (m + 2) (by omega) (by omega) ht1 htmax hinst'
            rw [hprev] at hpat'
            injection hpat' with hq htail
            subst hq htail
            exact hwin'
          exact split_exists_rule ltR ha hb hab hba
            (hWa := hW_prev ha (by omega))
            (hWb := hW_prev hb (by omega))
            (hsum.symm ▸ hinst)
      · have hpat : altPat (m + 3) = .all :: altPat (m + 2) := altPat_odd_cons (by omega) ho
        have hprev : altPat (m + 2) = .ex :: altPat (m + 1) :=
          altPat_even_cons (by omega) (by rcases ho with ⟨j, hj⟩; exact ⟨j, by omega⟩)
        refine ⟨.all, altPat (m + 2), hpat, ?_⟩
        rw [hprev]
        have hstep : maxAlt (m + 3) = 2 * maxAlt (m + 2) + 1 := maxAlt_odd_succ (by omega) ho
        rw [hstep] at hmax
        by_cases h2 : ℓ ≤ 2
        · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
          · exact (interval_forall_1 ltR hinst).of_sublist_tail ltR (List.nil_sublist _)
          · have : ℓ = 2 := by omega
            subst this
            exact (interval_forall_2 ltR hinst).of_sublist_tail ltR (by
              have hsub := altPat_sublist_of_le (show 2 ≤ m + 2 by omega)
              rw [hprev, altPat_two] at hsub
              exact (List.cons_sublist_cons.1 hsub).trans (List.sublist_cons_self _ _))
        · let b := ℓ / 2
          let a := ℓ - 1 - b
          have ha : 1 ≤ a := by omega
          have hb : 1 ≤ b := by omega
          have hab : a ≤ b := by omega
          have hba : b ≤ a + 1 := by omega
          have hsum : a + b + 1 = ℓ := by omega
          have hW_prev : ∀ {t : ℕ}, 1 ≤ t → t ≤ maxAlt (m + 2) →
              ∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
                {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
                IsIntervalInstance ltR t lo' hi' 𝒜' ℬ' →
                WinsIntervalStrict ltR .ex (altPat (m + 1)) lo' hi' 𝒜' ℬ' := by
            intro t ht1 htmax k' lo' hi' 𝒜' ℬ' hinst'
            obtain ⟨q', tail', hpat', hwin'⟩ :=
              ih (m + 2) (by omega) (by omega) ht1 htmax hinst'
            rw [hprev] at hpat'
            injection hpat' with hq htail
            subst hq htail
            exact hwin'
          exact split_forall_rule ltR ha hb hab hba
            (hWa := hW_prev ha (by omega))
            (hWb := hW_prev hb (by omega))
            (hsum.symm ▸ hinst)

/-- **Claim 8 (Splitting Rules)** (`paper.md:221-226`): explicit summary of rules (i)–(iv). -/
theorem claim8_splitting_rules {L : Language.{u, v}} (ltR : L.Relations 2)
    {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      (∀ P : List Quantifier,
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR ℓ lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .all P lo' hi' 𝒜' ℬ') →
        IsIntervalInstance ltR (2 * ℓ) lo hi 𝒜 ℬ →
        WinsIntervalStrict ltR .ex (.all :: P) lo hi 𝒜 ℬ) ∧
      (∀ P : List Quantifier,
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR ℓ lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .all P lo' hi' 𝒜' ℬ') →
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR (ℓ + 1) lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .all P lo' hi' 𝒜' ℬ') →
        IsIntervalInstance ltR (2 * ℓ + 1) lo hi 𝒜 ℬ →
        WinsIntervalStrict ltR .ex (.all :: P) lo hi 𝒜 ℬ) ∧
      (2 ≤ ℓ → ∀ P : List Quantifier,
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR (ℓ - 1) lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .ex P lo' hi' 𝒜' ℬ') →
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR ℓ lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .ex P lo' hi' 𝒜' ℬ') →
        IsIntervalInstance ltR (2 * ℓ) lo hi 𝒜 ℬ →
        WinsIntervalStrict ltR .all (.ex :: P) lo hi 𝒜 ℬ) ∧
      (∀ P : List Quantifier,
        (∀ {k' : ℕ} {lo' hi' : L.Constants ⊕ Fin k'}
          {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
          IsIntervalInstance ltR ℓ lo' hi' 𝒜' ℬ' →
          WinsIntervalStrict ltR .ex P lo' hi' 𝒜' ℬ') →
        IsIntervalInstance ltR (2 * ℓ + 1) lo hi 𝒜 ℬ →
        WinsIntervalStrict ltR .all (.ex :: P) lo hi 𝒜 ℬ)) := by
  intro ℓ hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hW hinst
    exact split_exists_rule ltR hℓ hℓ le_rfl (by omega) hW hW (by simpa only [two_mul] using hinst)
  · intro P hW1 hW2 hinst
    exact split_exists_rule ltR hℓ (by omega) (by omega) le_rfl hW1 hW2
      (by simpa only [two_mul, add_assoc] using hinst)
  · intro hℓ2 P hW1 hW2 hinst
    refine split_forall_rule ltR (by omega) hℓ (by omega) (by omega) hW1 hW2 ?_
    rw [show ℓ - 1 + ℓ + 1 = 2 * ℓ by omega]
    exact hinst
  · intro P hW hinst
    exact split_forall_rule ltR hℓ hℓ le_rfl (by omega) hW hW (by simpa only [two_mul] using hinst)

/-- Any `ℓ ≤ maxAlt m` (`m ≥ 1`) is separable on any `IsIntervalInstance` using `altPat m`. -/
theorem interval_smaller_vs_larger_alt {L : Language.{u, v}} (ltR : L.Relations 2)
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hmax : ℓ ≤ maxAlt m)
    {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsIntervalInstance ltR ℓ lo hi 𝒜 ℬ) :
    SpoilerWinsPattern (altPat m) 𝒜 ℬ := by
  obtain ⟨q, tail, hpat, hwin⟩ := alt_interval_wins ltR m hm hℓ hmax hinst
  rw [hpat]
  exact hwin.toWinsPattern ltR

end Papers.lipics_mfcs_2024_34
