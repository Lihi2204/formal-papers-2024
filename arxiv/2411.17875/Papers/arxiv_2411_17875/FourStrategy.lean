module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Pudwell, "On an Erdős-Szekeres Game",
   arXiv:2411.17875, https://arxiv.org/abs/2411.17875, DOI:
   https://doi.org/10.46298/dmtcs.14855. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17875.SmallBoardStrategies

/-!
# Winning Strategy and Move-Count Analysis when `b = 4`

Formalizes Player 1's winning strategy in the `(a, 4)` Erdős–Szekeres game for `a ≥ 4` (Section
5, lines 293–534) and move-count analysis (Section 7.3, Table 1 `\label{T:range}`,
lines 1496–1520) from Lara Pudwell, *On an Erdős-Szekeres Game* (`arXiv:2411.17875`, DMTCS 27:1,
2026), under standard Lean axioms (`b4Board`, `InB4Invariant`, `b4Response`, `permStrategyB4`).

## Formalization Notes

- Section 7.3, Table 1 (`\label{T:range}`, line 1511) lists `"2a - 3 or 2a - 1"` moves for `b = 4`.
  Because Player 2 makes the final losing permutation move after `fullBoard a 4` is reached, those
  count board-shading moves (`b4StrategyBoardTrace_moves_eq`), whereas `gameEndTurn` is always even
  (`gameEndTurn_permStrategyB4_even_and_ne_odd`) and `2a - 2` or `2a` against non-suicidal play.
-/

public section

open Function

namespace Papers.arxiv_2411_17875

/-! ### 1. Three-row board representation (`b = 4`) -/

/-- Antitonicity and upper-bound proof for `![r1, r2, r3]` on `[1, a - 1] × [1, 3]`. -/
theorem isBoundedRowLengths_b4 {a r1 r2 r3 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1)
    (h3 : r3 ≤ r2) : IsBoundedRowLengths a 3 ![r1, r2, r3] :=
  ⟨fun i ↦ by fin_cases i <;> dsimp <;> omega,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega⟩

/-- Board state for `b = 4` (`3 × (a - 1)` grid) with row-elimination counts `r1, r2, r3`. -/
def b4Board (a r1 r2 r3 : ℕ) (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) : BoardState a 4 :=
  ofRowLengths a 3 ![r1, r2, r3] (isBoundedRowLengths_b4 h1 h2 h3)

@[simp] theorem b4Board_eq_iff {a r1 r2 r3 s1 s2 s3 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1}
    {h3 : r3 ≤ r2} {g1 : s1 ≤ a - 1} {g2 : s2 ≤ s1} {g3 : s3 ≤ s2} :
    b4Board a r1 r2 r3 h1 h2 h3 = b4Board a s1 s2 s3 g1 g2 g3 ↔ r1 = s1 ∧ r2 = s2 ∧ r3 = s3 := by
  rw [b4Board, b4Board, ofRowLengths_eq_iff]
  exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
    fun ⟨e1, e2, e3⟩ ↦ by ext i; fin_cases i <;> simp [e1, e2, e3]⟩

@[simp] theorem b4Board_zero (a : ℕ) :
    b4Board a 0 0 0 (Nat.zero_le _) le_rfl le_rfl = emptyBoard a 4 :=
  (ofRowLengths_eq_iff.mpr (by ext i; fin_cases i <;> rfl)).trans (ofRowLengths_zero_eq_empty a 3)

@[simp] theorem b4Board_full (a : ℕ) :
    b4Board a (a - 1) (a - 1) (a - 1) le_rfl le_rfl le_rfl = fullBoard a 4 :=
  (ofRowLengths_eq_iff.mpr (by ext i; fin_cases i <;> rfl)).trans
    (ofRowLengths_const_eq_fullBoard a 3)

/-- Extracting the three row-elimination counts from `b4Board a r1 r2 r3`. -/
theorem rowElimCount_b4Board {a r1 r2 r3 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) :
    rowElimCount (b4Board a r1 r2 r3 h1 h2 h3).1 1 = r1 ∧
      rowElimCount (b4Board a r1 r2 r3 h1 h2 h3).1 2 = r2 ∧
      rowElimCount (b4Board a r1 r2 r3 h1 h2 h3).1 3 = r3 := by
  obtain ⟨w, _, hcnt, heq⟩ := eq_ofRowLengths a 3 (b4Board a r1 r2 r3 h1 h2 h3)
  obtain rfl : ![r1, r2, r3] = w := ofRowLengths_eq_iff.mp heq
  exact ⟨(hcnt 0).symm, (hcnt 1).symm, (hcnt 2).symm⟩

/-- Legal-move characterization on a nonempty `b = 4` board (`1 ≤ r1`). -/
theorem isBoardLegalMove_b4Board_iff {a r1 r2 r3 : ℕ} (hr1 : 1 ≤ r1)
    (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (p : ℕ × ℕ) :
    IsBoardLegalMove a 4 (b4Board a r1 r2 r3 h1 h2 h3).1 p ↔
      (p.2 = 1 ∧ p.1 = r1 + 1 ∧ r1 + 1 ≤ a - 1) ∨
      (p.2 = 2 ∧ p.1 ≤ a - 1 ∧ r2 < p.1 ∧ ((p.1 = r2 + 1 ∧ 1 ≤ r2) ∨ p.1 ≤ r1)) ∨
      (p.2 = 3 ∧ p.1 ≤ a - 1 ∧ r3 < p.1 ∧ ((p.1 = r3 + 1 ∧ 1 ≤ r3) ∨ p.1 ≤ r2)) := by
  rcases p with ⟨c, r⟩; dsimp only
  have hiff := fun j : Fin 3 ↦ isBoardLegalMove_ofRowLengths_iff (show 0 < 3 by omega)
    ![r1, r2, r3] (isBoundedRowLengths_b4 h1 h2 h3) (by simpa using hr1) c j
  refine ⟨fun hm ↦ ?_, ?_⟩
  · obtain ⟨_, _, hr_lo, hr_hi⟩ := mem_boardGrid.mp hm.1
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
    · have hm' := (hiff 0).mp hm; dsimp at hm'
      exact hm'.2.2.2.elim (fun ⟨rfl, _⟩ ↦ .inl ⟨rfl, rfl, hm'.2.1⟩) (fun ⟨hj, _⟩ ↦ by omega)
    · have hm' := (hiff 1).mp hm; dsimp at hm'
      exact .inr (.inl ⟨rfl, hm'.2.1, hm'.2.2.1, hm'.2.2.2.imp id fun ⟨_, h⟩ ↦ h⟩)
    · have hm' := (hiff 2).mp hm; dsimp at hm'
      exact .inr (.inr ⟨rfl, hm'.2.1, hm'.2.2.1, hm'.2.2.2.imp id fun ⟨_, h⟩ ↦ h⟩)
  · rintro (⟨rfl, rfl, hle⟩ | ⟨rfl, hca, hlt, hadj⟩ | ⟨rfl, hca, hlt, hadj⟩)
    exacts [(hiff 0).mpr ⟨by omega, hle, by dsimp; omega, .inl ⟨rfl, hr1⟩⟩,
      (hiff 1).mpr ⟨by omega, hca, hlt, hadj.imp id fun h ↦ ⟨le_rfl, h⟩⟩,
      (hiff 2).mpr ⟨by omega, hca, hlt, hadj.imp id fun h ↦ ⟨by decide, by simpa using h⟩⟩]

/-- Closed-form row update for `elimCell` on `b4Board`. -/
theorem elimCell_b4Board {a r1 r2 r3 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2)
    (p : ℕ × ℕ) (hp : p ∈ boardGrid a 4) :
    elimCell (b4Board a r1 r2 r3 h1 h2 h3) p hp =
      b4Board a (max r1 p.1) (if 2 ≤ p.2 then max r2 p.1 else r2)
        (if 3 ≤ p.2 then max r3 p.1 else r3)
        (max_le h1 (mem_boardGrid.mp hp).2.1) (by split_ifs <;> omega)
        (by split_ifs <;> omega) := by
  obtain ⟨_, heq⟩ := elimCell_ofRowLengths ![r1, r2, r3] (isBoundedRowLengths_b4 h1 h2 h3) p hp
  refine heq.trans (ofRowLengths_eq_iff.mpr (funext fun i ↦ ?_))
  obtain ⟨_, _, hp2_lo, _⟩ := mem_boardGrid.mp hp; fin_cases i <;> dsimp; exact ite_eq_left hp2_lo

private lemma b4Board_step {a r1 r2 r3 s1 s2 s3 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1}
    {h3 : r3 ≤ r2} {g1 : s1 ≤ a - 1} {g2 : s2 ≤ s1} {g3 : s3 ≤ s2} {p : ℕ × ℕ}
    (hm : IsBoardLegalMove a 4 (b4Board a r1 r2 r3 h1 h2 h3).1 p) (hs1 : max r1 p.1 = s1)
    (hs2 : (if 2 ≤ p.2 then max r2 p.1 else r2) = s2)
    (hs3 : (if 3 ≤ p.2 then max r3 p.1 else r3) = s3) :
    elimCell (b4Board a r1 r2 r3 h1 h2 h3) p hm.1 = b4Board a s1 s2 s3 g1 g2 g3 :=
  (elimCell_b4Board h1 h2 h3 p hm.1).trans (b4Board_eq_iff.mpr ⟨hs1, hs2, hs3⟩)

/-! ### 2. Midgame and endgame invariant (`b = 4`) -/

/-- First midgame board class for `b = 4`: row lengths `(k, k, k - 2)` with `2 ≤ k ≤ a - 2`. -/
def IsB4Case1 (a k : ℕ) (S : BoardState a 4) : Prop :=
  2 ≤ k ∧ ∃ _ : k ≤ a - 2, S = b4Board a k k (k - 2) (by omega) le_rfl (by omega)

/-- Second midgame board class for `b = 4`: row lengths `(k, k - 1, k - 1)` with `2 ≤ k ≤ a - 2`. -/
def IsB4Case2 (a k : ℕ) (S : BoardState a 4) : Prop :=
  2 ≤ k ∧ ∃ _ : k ≤ a - 2, S = b4Board a k (k - 1) (k - 1) (by omega) (by omega) le_rfl

/-- Penultimate endgame board `(a - 1, a - 2, a - 3)` for `b = 4` (`a ≥ 4`). -/
def IsB4Penultimate (a : ℕ) (S : BoardState a 4) : Prop :=
  4 ≤ a ∧ S = b4Board a (a - 1) (a - 2) (a - 3) (by omega) (by omega) (by omega)

/-- Combined non-terminal class-`P` invariant maintained by Player 1 in the `(a, 4)`-game. -/
def InB4Invariant (a : ℕ) (S : BoardState a 4) : Prop :=
  (∃ k, IsB4Case1 a k S ∨ IsB4Case2 a k S) ∨ IsB4Penultimate a S

/-- Computable Player 1 response cell for row-elimination counts `(r1, r2, r3)` and move `m2`. -/
def b4Response (a r1 r2 r3 : ℕ) (m2 : ℕ × ℕ) : ℕ × ℕ :=
  if r1 = a - 1 ∧ r2 = a - 2 ∧ r3 = a - 3 then (a - 1, 3)
  else if r1 = a - 2 ∧ r2 = a - 2 ∧ r3 = a - 4 then
    if m2 = (a - 1, 1) then (a - 3, 3) else if m2 = (a - 3, 3) then (a - 1, 1) else (a - 1, 3)
  else if r1 = a - 2 ∧ r2 = a - 3 ∧ r3 = a - 3 then
    if m2 = (a - 1, 1) then (a - 2, 2) else if m2 = (a - 2, 2) then (a - 1, 1) else (a - 1, 3)
  else if r2 = r1 ∧ r3 = r1 - 2 then
    if m2 = (r1 + 1, 1) then (r1, 3) else if m2 = (r1 + 1, 2) then (r1 - 1, 3)
    else if m2 = (r1 - 1, 3) then (r1 + 1, 2) else (r1 + 1, 1)
  else if r2 = r1 - 1 ∧ r3 = r1 - 1 then
    if m2 = (r1 + 1, 1) then (r1, 3) else if m2 = (r1, 2) then (r1 + 1, 2) else (r1 + 1, 1)
  else (1, 1)

private lemma case1_legal_moves {a k : ℕ} (hk2 : 2 ≤ k) (hka : k ≤ a - 2) {m2 : ℕ × ℕ}
    (hm2 : IsBoardLegalMove a 4 (b4Board a k k (k - 2) (by omega) le_rfl (by omega)).1 m2) :
    m2 = (k + 1, 1) ∨ m2 = (k + 1, 2) ∨ m2 = (k - 1, 3) ∨ m2 = (k, 3) := by
  rw [isBoardLegalMove_b4Board_iff (by omega)] at hm2; rcases m2 with ⟨c, r⟩; dsimp at hm2
  rcases hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  exacts [.inl rfl, .inr (.inl (Prod.ext (by omega) rfl)),
    (by omega : c = k - 1 ∨ c = k).elim (fun h ↦ .inr (.inr (.inl (Prod.ext h rfl))))
      (fun h ↦ .inr (.inr (.inr (Prod.ext h rfl))))]

private lemma case2_legal_moves {a k : ℕ} (hk2 : 2 ≤ k) (hka : k ≤ a - 2) {m2 : ℕ × ℕ}
    (hm2 : IsBoardLegalMove a 4 (b4Board a k (k - 1) (k - 1) (by omega) (by omega) le_rfl).1 m2) :
    m2 = (k + 1, 1) ∨ m2 = (k, 2) ∨ m2 = (k, 3) := by
  rw [isBoardLegalMove_b4Board_iff (by omega)] at hm2; rcases m2 with ⟨c, r⟩; dsimp at hm2
  rcases hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  exacts [.inl rfl, .inr (.inl (Prod.ext (by omega) rfl)), .inr (.inr (Prod.ext (by omega) rfl))]

private lemma penultimate_legal_moves {a : ℕ} (ha : 4 ≤ a) {m2 : ℕ × ℕ}
    (hm2 : IsBoardLegalMove a 4
      (b4Board a (a - 1) (a - 2) (a - 3) (by omega) (by omega) (by omega)).1 m2) :
    m2 = (a - 1, 2) ∨ m2 = (a - 2, 3) := by
  rw [isBoardLegalMove_b4Board_iff (by omega)] at hm2; rcases m2 with ⟨c, r⟩; dsimp at hm2
  rcases hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  exacts [by omega, .inl (Prod.ext (by omega) rfl), .inr (Prod.ext (by omega) rfl)]

private lemma elimCell_congr {a b : ℕ} {S₁ S₂ : BoardState a b} {p₁ p₂ : ℕ × ℕ}
    {h₁ : p₁ ∈ boardGrid a b} {h₂ : p₂ ∈ boardGrid a b} (hS : S₁ = S₂) (hp : p₁ = p₂) :
    elimCell S₁ p₁ h₁ = elimCell S₂ p₂ h₂ := by subst hS hp; rfl

private def b4TwoStepCond (a r1 r2 r3 u1 u2 u3 : ℕ) (m2 p1' : ℕ × ℕ) : Prop :=
  let t1 := max r1 m2.1; let t2 := if 2 ≤ m2.2 then max r2 m2.1 else r2
  let t3 := if 3 ≤ m2.2 then max r3 m2.1 else r3
  ((p1'.2 = 1 ∧ p1'.1 = t1 + 1 ∧ t1 + 1 ≤ a - 1) ∨
   (p1'.2 = 2 ∧ p1'.1 ≤ a - 1 ∧ t2 < p1'.1 ∧ ((p1'.1 = t2 + 1 ∧ 1 ≤ t2) ∨ p1'.1 ≤ t1)) ∨
   (p1'.2 = 3 ∧ p1'.1 ≤ a - 1 ∧ t3 < p1'.1 ∧ ((p1'.1 = t3 + 1 ∧ 1 ≤ t3) ∨ p1'.1 ≤ t2))) ∧
  max t1 p1'.1 = u1 ∧ (if 2 ≤ p1'.2 then max t2 p1'.1 else t2) = u2 ∧
  (if 3 ≤ p1'.2 then max t3 p1'.1 else t3) = u3

private lemma step2 {a r1 r2 r3 : ℕ} (_ha : 4 ≤ a) (u1 u2 u3 : ℕ) (p1' : ℕ × ℕ)
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {m2 p1 : ℕ × ℕ}
    (hm2 : IsBoardLegalMove a 4 (b4Board a r1 r2 r3 h1 h2 h3).1 m2) (hp1_eq : p1 = p1')
    (hr1 : 1 ≤ r1 := by omega) (hu1 : u1 ≤ a - 1 := by omega)
    (hu2 : u2 ≤ u1 := by omega) (hu3 : u3 ≤ u2 := by omega)
    (hcond : b4TwoStepCond a r1 r2 r3 u1 u2 u3 m2 p1' := by unfold b4TwoStepCond; dsimp; omega) :
    ∃ hp1 : IsBoardLegalMove a 4 (elimCell (b4Board a r1 r2 r3 h1 h2 h3) m2 hm2.1).1 p1,
      elimCell (elimCell (b4Board a r1 r2 r3 h1 h2 h3) m2 hm2.1) p1 hp1.1 =
        b4Board a u1 u2 u3 hu1 hu2 hu3 := by
  subst hp1_eq; have hT := elimCell_b4Board h1 h2 h3 m2 hm2.1
  have hp1_leg : IsBoardLegalMove a 4 (elimCell (b4Board a r1 r2 r3 h1 h2 h3) m2 hm2.1).1 p1 := by
    rw [hT, isBoardLegalMove_b4Board_iff (le_trans hr1 (le_max_left _ _))]; exact hcond.1
  exact ⟨hp1_leg, (Subtype.ext (by simp [coe_elimCell, hT])).trans
    (b4Board_step (g1 := hu1) (g2 := hu2) (g3 := hu3) (hT ▸ hp1_leg)
      hcond.2.1 hcond.2.2.1 hcond.2.2.2)⟩

private lemma b4Step {a r1 r2 r3 : ℕ} (u1 u2 u3 : ℕ) (p1' : ℕ × ℕ)
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {m2 : ℕ × ℕ}
    (hm2 : IsBoardLegalMove a 4 (b4Board a r1 r2 r3 h1 h2 h3).1 m2)
    (hresp : b4Response a r1 r2 r3 m2 = p1') (ha : 4 ≤ a := by omega) (hr1 : 1 ≤ r1 := by omega)
    (hu1 : u1 ≤ a - 1 := by omega) (hu2 : u2 ≤ u1 := by omega) (hu3 : u3 ≤ u2 := by omega)
    (hcond : b4TwoStepCond a r1 r2 r3 u1 u2 u3 m2 p1' := by unfold b4TwoStepCond; dsimp; omega) :
    let B := b4Board a r1 r2 r3 h1 h2 h3
    let p1 := b4Response a (rowElimCount B.1 1) (rowElimCount B.1 2) (rowElimCount B.1 3) m2
    ∃ hp1 : IsBoardLegalMove a 4 (elimCell B m2 hm2.1).1 p1,
      elimCell (elimCell B m2 hm2.1) p1 hp1.1 = b4Board a u1 u2 u3 hu1 hu2 hu3 := by
  obtain ⟨c1, c2, c3⟩ := rowElimCount_b4Board h1 h2 h3
  exact step2 ha u1 u2 u3 p1' hm2 (by rw [c1, c2, c3, hresp]) hr1 hu1 hu2 hu3 hcond

private lemma midgame_round_outcome {a k : ℕ} (ha : 4 ≤ a) {S : BoardState a 4}
    (hcase : IsB4Case1 a k S ∨ IsB4Case2 a k S) {m2 : ℕ × ℕ} (hm2 : IsBoardLegalMove a 4 S.1 m2) :
    let p1 := b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2
    ∃ hp1 : IsBoardLegalMove a 4 (elimCell S m2 hm2.1).1 p1,
      let U := elimCell (elimCell S m2 hm2.1) p1 hp1.1
      if k < a - 2 then IsB4Case1 a (k + 1) U ∨ IsB4Case2 a (k + 1) U
      else if m2.1 + m2.2 = a then IsB4Penultimate a U else U = fullBoard a 4 := by
  intro p1; rcases hcase with ⟨hk2, hka, rfl⟩ | ⟨hk2, hka, rfl⟩
  · have hcases := case1_legal_moves hk2 hka hm2; by_cases hlt : k < a - 2
    · simp only [ite_eq_left hlt]
      have hr : b4Response a k k (k - 2) m2 = if m2 = (k + 1, 1) then (k, 3)
          else if m2 = (k + 1, 2) then (k - 1, 3) else if m2 = (k - 1, 3) then (k + 1, 2)
          else (k + 1, 1) := by
        unfold b4Response; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
      rcases hcases with rfl | rfl | rfl | rfl
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) k k (k, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inr ⟨by omega, by omega, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) (k + 1) (k + 1 - 2) (k - 1, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inl ⟨by omega, by omega, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) (k + 1) (k + 1 - 2) (k + 1, 2) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inl ⟨by omega, by omega, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) k k (k + 1, 1) hm2
          (hr.trans (by simp [show k ≠ k - 1 by omega]))
        exact ⟨hp1, .inr ⟨by omega, by omega, hU⟩⟩
    · obtain rfl : k = a - 2 := by omega
      have hr : b4Response a (a - 2) (a - 2) (a - 2 - 2) m2 = if m2 = (a - 1, 1) then (a - 3, 3)
          else if m2 = (a - 3, 3) then (a - 1, 1) else (a - 1, 3) := by
        unfold b4Response; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, by omega⟩]
      have hc' : m2 = (a - 1, 1) ∨ m2 = (a - 1, 2) ∨ m2 = (a - 3, 3) ∨ m2 = (a - 2, 3) := by
        rcases hcases with rfl | rfl | rfl | rfl <;> simp <;> omega
      simp only [ite_eq_right hlt]; rcases hc' with rfl | rfl | rfl | rfl
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 2) (a - 3) (a - 3, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_left (by omega)]; exact ⟨ha, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 1) (a - 1) (a - 1, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_right (by omega)]; exact hU.trans (b4Board_full a)⟩
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 2) (a - 3) (a - 1, 1) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_left (by omega)]; exact ⟨ha, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 1) (a - 1) (a - 1, 3) hm2
          (hr.trans (by simp [show a - 2 ≠ a - 3 by omega]))
        exact ⟨hp1, by dsimp only; rw [ite_eq_right (by omega)]; exact hU.trans (b4Board_full a)⟩
  · have hcases := case2_legal_moves hk2 hka hm2; by_cases hlt : k < a - 2
    · simp only [ite_eq_left hlt]
      have hr : b4Response a k (k - 1) (k - 1) m2 = if m2 = (k + 1, 1) then (k, 3)
          else if m2 = (k, 2) then (k + 1, 2) else (k + 1, 1) := by
        unfold b4Response; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) k k (k, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inr ⟨by omega, by omega, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) (k + 1) (k + 1 - 2) (k + 1, 2) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inl ⟨by omega, by omega, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (k + 1) k k (k + 1, 1) hm2 (hr.trans (by simp))
        exact ⟨hp1, .inr ⟨by omega, by omega, hU⟩⟩
    · obtain rfl : k = a - 2 := by omega
      have hr : b4Response a (a - 2) (a - 2 - 1) (a - 2 - 1) m2 = if m2 = (a - 1, 1) then (a - 2, 2)
          else if m2 = (a - 2, 2) then (a - 1, 1) else (a - 1, 3) := by
        unfold b4Response
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega, by omega⟩]
      have hc' : m2 = (a - 1, 1) ∨ m2 = (a - 2, 2) ∨ m2 = (a - 2, 3) := by
        rcases hcases with rfl | rfl | rfl <;> simp; omega
      simp only [ite_eq_right hlt]; rcases hc' with rfl | rfl | rfl
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 2) (a - 3) (a - 2, 2) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_left (by omega)]; exact ⟨ha, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 2) (a - 3) (a - 1, 1) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_left (by omega)]; exact ⟨ha, hU⟩⟩
      · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 1) (a - 1) (a - 1, 3) hm2 (hr.trans (by simp))
        exact ⟨hp1, by dsimp only; rw [ite_eq_right (by omega)]; exact hU.trans (b4Board_full a)⟩

private lemma penultimate_round_outcome {a : ℕ} {S : BoardState a 4} (hpen : IsB4Penultimate a S)
    {m2 : ℕ × ℕ} (hm2 : IsBoardLegalMove a 4 S.1 m2) :
    let p1 := b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2
    ∃ hp1 : IsBoardLegalMove a 4 (elimCell S m2 hm2.1).1 p1,
      elimCell (elimCell S m2 hm2.1) p1 hp1.1 = fullBoard a 4 := by
  obtain ⟨ha, rfl⟩ := hpen; intro p1; rcases penultimate_legal_moves ha hm2 with rfl | rfl <;>
  · obtain ⟨hp1, hU⟩ := b4Step (a - 1) (a - 1) (a - 1) (a - 1, 3) hm2
      (by unfold b4Response; exact ite_eq_left ⟨rfl, rfl, rfl⟩)
    exact ⟨hp1, hU.trans (b4Board_full a)⟩

private lemma ite_prop_or {c P Q : Prop} [Decidable c] (h : if c then P else Q) : P ∨ Q := by
  by_cases hc : c; exacts [.inl ((ite_eq_left hc).mp h), .inr ((ite_eq_right hc).mp h)]

/-- Unified step theorem for `InB4Invariant`: for `a ≥ 4`, from any `S` in `InB4Invariant a` and
legal move `m2`, `b4Response` is legal and reaches `InB4Invariant` or `fullBoard`. -/
theorem inB4Invariant_step {a : ℕ} (ha : 4 ≤ a) {S : BoardState a 4} (hS : InB4Invariant a S)
    {m2 : ℕ × ℕ} (hm2 : IsBoardLegalMove a 4 S.1 m2) :
    let T := elimCell S m2 hm2.1
    let p1 := b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2
    ∃ hp1 : IsBoardLegalMove a 4 T.1 p1,
      InB4Invariant a (elimCell T p1 hp1.1) ∨ elimCell T p1 hp1.1 = fullBoard a 4 := by
  rcases hS with ⟨k, hcase⟩ | hpen
  · obtain ⟨hp1, hU⟩ := midgame_round_outcome ha hcase hm2; refine ⟨hp1, ?_⟩; dsimp only at hU
    by_cases hlt : k < a - 2
    · rw [ite_eq_left hlt] at hU; exact .inl (.inl ⟨k + 1, hU⟩)
    · rw [ite_eq_right hlt] at hU; exact (ite_prop_or hU).imp .inr id
  · obtain ⟨hp1, hU⟩ := penultimate_round_outcome hpen hm2; exact ⟨hp1, .inr hU⟩

/-- Every board state in `InB4Invariant a` (`a ≥ 4`) is a `P`-position of `boardDigraph a 4`. -/
theorem isPPosition_of_inB4Invariant {a : ℕ} (ha : 4 ≤ a) {S : BoardState a 4}
    (hS : InB4Invariant a S) :
    (boardDigraph a 4).IsPPosition (boardDigraph_wellFounded_flip a 4) S := by
  induction S using (boardDigraph_wellFounded_flip a 4).transGen.induction with
  | h S ih =>
    rw [Digraph.isPPosition_iff_forall_isNPosition]; rintro T ⟨m2, hm2, rfl⟩
    obtain ⟨hp1, hnext⟩ := inB4Invariant_step ha hS hm2
    have hadj2 : (boardDigraph a 4).Adj (elimCell S m2 hm2.1)
        (elimCell (elimCell S m2 hm2.1) _ hp1.1) := ⟨_, hp1, rfl⟩
    exact ⟨_, hadj2, hnext.elim
      (ih _ (Relation.TransGen.tail (Relation.TransGen.single hadj2) ⟨m2, hm2, rfl⟩))
      fun hfull ↦ hfull ▸ isPPosition_fullBoard a 4⟩

/-- Opening sequence for `b = 4` (`a ≥ 4`): `(1, 1)` reaches `(1, 0, 0)`, and against either legal
reply `(2, 1)` or `(1, 2)`, Player 1's response `(2, 2)` reaches `IsB4Case1 a 2`. -/
theorem b4_opening_step {a : ℕ} (ha : 4 ≤ a) :
    ∃ hm1 : IsBoardLegalMove a 4 (emptyBoard a 4).1 (1, 1),
      let S1 := elimCell (emptyBoard a 4) (1, 1) hm1.1
      S1 = b4Board a 1 0 0 (by omega) (by omega) le_rfl ∧
        ∀ {m2 : ℕ × ℕ} (hm2 : IsBoardLegalMove a 4 S1.1 m2),
          (m2 = (2, 1) ∨ m2 = (1, 2)) ∧
            ∃ hp1 : IsBoardLegalMove a 4 (elimCell S1 m2 hm2.1).1 (2, 2),
              IsB4Case1 a 2 (elimCell (elimCell S1 m2 hm2.1) (2, 2) hp1.1) := by
  have hm1 : IsBoardLegalMove a 4 (emptyBoard a 4).1 (1, 1) := by
    rw [coe_emptyBoard, isBoardLegalMove_empty]
    exact ⟨mem_boardGrid.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩, rfl⟩
  set S1 := elimCell (emptyBoard a 4) (1, 1) hm1.1
  have hm1_0 : IsBoardLegalMove a 4 (b4Board a 0 0 0 (Nat.zero_le _) le_rfl le_rfl).1 (1, 1) := by
    simpa only [b4Board_zero] using hm1
  have hS1 : S1 = b4Board a 1 0 0 (by omega) (by omega) le_rfl :=
    (elimCell_congr (b4Board_zero a).symm rfl).trans (b4Board_step hm1_0 (by omega) rfl rfl)
  refine ⟨hm1, hS1, fun {m2} hm2 ↦ ?_⟩
  have hm2' : IsBoardLegalMove a 4 (b4Board a 1 0 0 (by omega) (by omega) le_rfl).1 m2 := hS1 ▸ hm2
  have hm2_cases : m2 = (2, 1) ∨ m2 = (1, 2) := by
    rw [isBoardLegalMove_b4Board_iff le_rfl] at hm2'; rcases m2 with ⟨c, r⟩; dsimp at hm2'
    rcases hm2' with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
    exacts [.inl rfl, .inr (Prod.ext (by omega) rfl), by omega]
  refine ⟨hm2_cases, ?_⟩; rcases hm2_cases with rfl | rfl <;>
  · obtain ⟨hp22, hU⟩ := step2 ha 2 2 0 (2, 2) hm2' rfl
    have hp22' : IsBoardLegalMove a 4 (elimCell S1 _ hm2.1).1 (2, 2) := by
      rwa [elimCell_congr hS1 rfl (h₂ := hm2'.1)]
    exact ⟨hp22', le_rfl, by omega,
      (elimCell_congr (elimCell_congr hS1 rfl (h₂ := hm2'.1)) rfl (h₂ := hp22.1)).trans hU⟩

/-- Player 1 has a winning strategy in the misère `(a, 4)` Erdős–Szekeres game for `a ≥ 4`. -/
theorem playerOneWinsMisere_four {a : ℕ} (ha : 4 ≤ a) : PlayerOneWinsMisere a 4 := by
  rw [playerOneWinsMisere_iff_board_isNPosition (by omega) (by omega)]
  obtain ⟨hm1, _, hstep⟩ := b4_opening_step ha
  refine ⟨elimCell (emptyBoard a 4) (1, 1) hm1.1, ⟨(1, 1), hm1, rfl⟩, ?_⟩
  rw [Digraph.isPPosition_iff_forall_isNPosition]; rintro T ⟨m2, hm2, rfl⟩
  obtain ⟨_, hp22, hcase1⟩ := hstep hm2
  exact ⟨_, ⟨(2, 2), hp22, rfl⟩, isPPosition_of_inB4Invariant ha (.inl ⟨2, .inl hcase1⟩)⟩

/-- Player 1 has a winning strategy in the misère `(4, b)` Erdős–Szekeres game for `b ≥ 4`. -/
theorem playerOneWinsMisere_four_left {b : ℕ} (hb : 4 ≤ b) : PlayerOneWinsMisere 4 b :=
  (playerOneWinsMisere_comm (by omega) (by omega)).mpr (playerOneWinsMisere_four hb)

/-! ### 3. Board and permutation move-count analysis (`b = 4`) -/

private lemma not_inv_full {a : ℕ} (ha : 4 ≤ a) : ¬ InB4Invariant a (fullBoard a 4) := by
  rw [← b4Board_full a]; rintro (⟨k, ⟨_, hka, h⟩ | ⟨_, hka, h⟩⟩ | ⟨_, h⟩) <;>
    obtain ⟨_, _, h3⟩ := b4Board_eq_iff.mp h <;> omega

private lemma case_congr_k {a k₁ k₂ : ℕ} {S : BoardState a 4} (hk : k₁ = k₂)
    (h : IsB4Case1 a k₁ S ∨ IsB4Case2 a k₁ S) : IsB4Case1 a k₂ S ∨ IsB4Case2 a k₂ S := hk ▸ h

private lemma row1_succ_legal_of_case {a k : ℕ} {S : BoardState a 4}
    (h : IsB4Case1 a k S ∨ IsB4Case2 a k S) : IsBoardLegalMove a 4 S.1 (k + 1, 1) := by
  rcases h with ⟨hk2, hka, rfl⟩ | ⟨hk2, hka, rfl⟩ <;>
    exact (isBoardLegalMove_b4Board_iff (by omega) _ _ _ _).mpr (.inl ⟨rfl, rfl, by omega⟩)

private lemma legal_a2_3_of_endgame {a : ℕ} (ha : 4 ≤ a) {S : BoardState a 4}
    (h : IsB4Case1 a (a - 2) S ∨ IsB4Case2 a (a - 2) S) : IsBoardLegalMove a 4 S.1 (a - 2, 3) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> refine (isBoardLegalMove_b4Board_iff
    (by omega) _ _ _ _).mpr (.inr (.inr ⟨rfl, by omega, by omega, ?_⟩))
  exacts [.inr le_rfl, .inl ⟨by omega, by omega⟩]

/-- Post-opening board trace from `S` to `fullBoard a 4` under `b4Response`. -/
inductive IsB4StrategyTail (a : ℕ) : BoardState a 4 → List (BoardState a 4) → Prop
  | done : IsB4StrategyTail a (fullBoard a 4) [fullBoard a 4]
  | round {S : BoardState a 4} {m2 : ℕ × ℕ} (hS : InB4Invariant a S)
      (hm2 : IsBoardLegalMove a 4 S.1 m2)
      (hp1 : IsBoardLegalMove a 4 (elimCell S m2 hm2.1).1
        (b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2))
      {rest : List (BoardState a 4)}
      (hrest : IsB4StrategyTail a (elimCell (elimCell S m2 hm2.1) _ hp1.1) rest) :
      IsB4StrategyTail a S (S :: elimCell S m2 hm2.1 :: rest)

private lemma IsB4StrategyTail.of_eq_full {a : ℕ} {S : BoardState a 4} (h : S = fullBoard a 4) :
    IsB4StrategyTail a S [fullBoard a 4] := h.symm ▸ IsB4StrategyTail.done

/-- Complete board-game trace from `emptyBoard a 4` to `fullBoard a 4` following `(1, 1)`,
`(2, 2)`, and `b4Response` on Player 1's turns. -/
def IsB4StrategyBoardTrace (a : ℕ) (L : List (BoardState a 4)) : Prop :=
  ∃ hm1 : IsBoardLegalMove a 4 (emptyBoard a 4).1 (1, 1),
    let S1 := elimCell (emptyBoard a 4) (1, 1) hm1.1
    ∃ (m2 : ℕ × ℕ) (hm2 : IsBoardLegalMove a 4 S1.1 m2)
      (hp1 : IsBoardLegalMove a 4 (elimCell S1 m2 hm2.1).1 (2, 2)) (rest : List (BoardState a 4)),
      IsB4StrategyTail a (elimCell (elimCell S1 m2 hm2.1) (2, 2) hp1.1) rest ∧
        L = emptyBoard a 4 :: S1 :: elimCell S1 m2 hm2.1 :: rest

private lemma tail_pen_len {a : ℕ} (ha : 4 ≤ a) {S : BoardState a 4} {L : List (BoardState a 4)}
    (hpen : IsB4Penultimate a S) (htail : IsB4StrategyTail a S L) : L.length = 3 := by
  cases htail with
  | done => exact absurd (.inr hpen) (not_inv_full ha)
  | @round _ m2 _ hm2 _ _ hrest =>
    obtain ⟨_, hfull⟩ := penultimate_round_outcome hpen hm2; rw [hfull] at hrest
    cases hrest with | done => rfl | round hS' => exact absurd hS' (not_inv_full ha)

private lemma tail_mid_len {a : ℕ} (ha : 4 ≤ a) :
    ∀ (d : ℕ) (_hd : d ≤ a - 4) {S : BoardState a 4} {rest : List (BoardState a 4)},
      (IsB4Case1 a (a - 2 - d) S ∨ IsB4Case2 a (a - 2 - d) S) → IsB4StrategyTail a S rest →
      rest.length = 2 * d + 3 ∨ rest.length = 2 * d + 5
  | 0, _, _, _, hcase, htail => by
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at hcase ⊢
    cases htail with
    | done => exact absurd (.inl ⟨a - 2, hcase⟩) (not_inv_full ha)
    | @round _ m2 _ hm2 _ _ hrest =>
      obtain ⟨_, hU⟩ := midgame_round_outcome ha hcase hm2; dsimp only at hU
      rw [ite_eq_right (by omega)] at hU; by_cases hsum : m2.1 + m2.2 = a
      · rw [ite_eq_left hsum] at hU; exact .inr (by simp [tail_pen_len ha hU hrest])
      · rw [ite_eq_right hsum] at hU; rw [hU] at hrest
        cases hrest with | done => exact .inl rfl | round hS' => exact absurd hS' (not_inv_full ha)
  | d + 1, hd, _, _, hcase, htail => by
    cases htail with
    | done => exact absurd (.inl ⟨_, hcase⟩) (not_inv_full ha)
    | @round _ m2 _ hm2 _ _ hrest =>
      obtain ⟨_, hU⟩ := midgame_round_outcome ha hcase hm2
      dsimp only at hU; rw [ite_eq_left (by omega)] at hU
      rcases tail_mid_len ha d (by omega) (case_congr_k (by omega) hU) hrest with h1 | h2
      exacts [.inl (by simp [h1]; omega), .inr (by simp [h2]; omega)]

/-- Every complete board-game trace under Player 1's `b = 4` strategy (`a ≥ 4`) makes either
`2a - 3` or `2a - 1` board-shading moves (`L.length - 1`). -/
theorem b4StrategyBoardTrace_moves_eq {a : ℕ} (ha : 4 ≤ a) {L : List (BoardState a 4)}
    (hL : IsB4StrategyBoardTrace a L) : L.length - 1 = 2 * a - 3 ∨ L.length - 1 = 2 * a - 1 := by
  obtain ⟨_, _, hm2, _, rest, htail, rfl⟩ := hL
  obtain ⟨_, _, hcase1⟩ := (b4_opening_step ha).2.2 hm2
  rcases tail_mid_len ha (a - 4) le_rfl (case_congr_k (by omega) (.inl hcase1)) htail with h1 | h2
  exacts [.inl (by simp [h1]; omega), .inr (by simp [h2]; omega)]

private lemma exists_tail {a : ℕ} (ha : 4 ≤ a) (long : Bool) :
    ∀ (d : ℕ) (_hd : d ≤ a - 4) {S : BoardState a 4},
      (IsB4Case1 a (a - 2 - d) S ∨ IsB4Case2 a (a - 2 - d) S) →
      ∃ rest, IsB4StrategyTail a S rest ∧ rest.length = if long then 2 * d + 5 else 2 * d + 3
  | 0, _, S, hcase => by
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at hcase ⊢
    cases long with
    | false =>
      have hm2 := legal_a2_3_of_endgame ha hcase
      obtain ⟨hp1, hfull⟩ := midgame_round_outcome ha hcase hm2
      dsimp only at hfull; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hfull
      exact ⟨_, .round (.inl ⟨a - 2, hcase⟩) hm2 hp1 (.of_eq_full hfull), rfl⟩
    | true =>
      have hm2 : IsBoardLegalMove a 4 S.1 (a - 1, 1) :=
        (Prod.ext (by omega) rfl : (a - 2 + 1, 1) = (a - 1, 1)) ▸ row1_succ_legal_of_case hcase
      obtain ⟨hp1, hpen⟩ := midgame_round_outcome ha hcase hm2
      dsimp only at hpen; rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hpen
      have hm2_p : IsBoardLegalMove a 4 (elimCell (elimCell S (a - 1, 1) hm2.1) _ hp1.1).1
          (a - 1, 2) := (hpen.2 ▸ isBoardLegalMove_b4Board_iff (by omega) _ _ _ _).mpr
        (.inr (.inl ⟨rfl, le_rfl, by omega, .inr le_rfl⟩))
      obtain ⟨hp1_p, hfull⟩ := penultimate_round_outcome hpen hm2_p
      exact ⟨_, .round (.inl ⟨a - 2, hcase⟩) hm2 hp1
        (.round (.inr hpen) hm2_p hp1_p (.of_eq_full hfull)), rfl⟩
  | d + 1, hd, _, hcase => by
    have hm2 := row1_succ_legal_of_case hcase
    obtain ⟨hp1, hU⟩ := midgame_round_outcome ha hcase hm2
    dsimp only at hU; rw [ite_eq_left (by omega)] at hU
    obtain ⟨rest', htail', hlen'⟩ := exists_tail ha long d (by omega) (case_congr_k (by omega) hU)
    exact ⟨_, .round (.inl ⟨_, hcase⟩) hm2 hp1 htail', by simp [hlen']; split_ifs <;> omega⟩

private lemma exists_trace_bool {a : ℕ} (ha : 4 ≤ a) (long : Bool) :
    ∃ L, IsB4StrategyBoardTrace a L ∧ L.length - 1 = if long then 2 * a - 1 else 2 * a - 3 := by
  obtain ⟨hm1, hS1, hstep⟩ := b4_opening_step ha
  have hm2 : IsBoardLegalMove a 4 (elimCell (emptyBoard a 4) (1, 1) hm1.1).1 (2, 1) := by
    rw [hS1, isBoardLegalMove_b4Board_iff le_rfl]; exact .inl ⟨rfl, rfl, by omega⟩
  obtain ⟨_, hp22, hcase1⟩ := hstep hm2
  obtain ⟨rest, htail, hlen⟩ := exists_tail ha long (a - 4) le_rfl
    (case_congr_k (by omega) (.inl hcase1))
  exact ⟨_, ⟨hm1, (2, 1), hm2, hp22, rest, htail, rfl⟩, by simp [hlen]; split_ifs <;> omega⟩

/-- Existence of a complete `b = 4` strategy board trace of length `2a - 3` (`a ≥ 4`). -/
theorem exists_b4StrategyBoardTrace_short {a : ℕ} (ha : 4 ≤ a) :
    ∃ L, IsB4StrategyBoardTrace a L ∧ L.length - 1 = 2 * a - 3 := exists_trace_bool ha false

/-- Existence of a complete `b = 4` strategy board trace of length `2a - 1` (`a ≥ 4`). -/
theorem exists_b4StrategyBoardTrace_long {a : ℕ} (ha : 4 ≤ a) :
    ∃ L, IsB4StrategyBoardTrace a L ∧ L.length - 1 = 2 * a - 1 := exists_trace_bool ha true

/-! ### 4. Explicit permutation strategy and `gameEndTurn` move-count theorems -/

/-- Computable choice of `v : Fin (n + 1)` realizing Seidenberg pair `target` at `Fin.last n`. -/
def pickMoveForCell {n : ℕ} (π : Equiv.Perm (Fin n)) (target : ℕ × ℕ) : Fin (n + 1) :=
  let cand := (Finset.univ : Finset (Fin (n + 1))).filter
    fun v ↦ seidenbergPair (extendPerm π v) (Fin.last n) = target
  if h : cand.Nonempty then cand.min' h else 0

private lemma pickMove_ok {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    {π : Equiv.Perm (Fin n)} (hav : ¬ HasForbiddenMonotone a b π) {target : ℕ × ℕ}
    (hm : IsBoardLegalMove a b (seidenbergElimSet π) target) :
    let v := pickMoveForCell π target
    seidenbergPair (extendPerm π v) (Fin.last n) = target ∧
      ¬ HasForbiddenMonotone a b (extendPerm π v) ∧
      seidenbergElimSet (extendPerm π v) = seidenbergElimSet π ∪ rectTo target := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1), seidenbergPair (extendPerm π w) (Fin.last n) = target := by
    cases n with
    | zero =>
      rw [seidenbergElimSet_zero, isBoardLegalMove_empty] at hm
      exact ⟨0, (seidenbergPair_extendPerm_zero π 0).trans hm.2.symm⟩
    | succ n' =>
      have hne : (seidenbergElimSet π).Nonempty :=
        ⟨seidenbergPair π ⟨0, Nat.zero_lt_succ n'⟩, seidenbergShadedSet_subset_seidenbergElimSet π
          (mem_seidenbergShadedSet.mpr ⟨⟨0, Nat.zero_lt_succ n'⟩, rfl⟩)⟩
      exact (prop_legal_moves_quadrant (Nat.zero_lt_succ n') π target).mpr
        ((isBoardLegalMove_of_nonempty hne).mp hm).2
  set cand := (Finset.univ : Finset (Fin (n + 1))).filter
    fun v ↦ seidenbergPair (extendPerm π v) (Fin.last n) = target
  have hcand : cand.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hpair : seidenbergPair (extendPerm π (pickMoveForCell π target)) (Fin.last n) = target := by
    rw [show pickMoveForCell π target = cand.min' hcand from dite_eq_left hcand]
    exact (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).2
  obtain ⟨_, hta, _, htb⟩ := mem_boardGrid.mp hm.1; refine ⟨hpair, ?_, ?_⟩
  · rw [hasForbiddenMonotone_extendPerm_iff ha hb,
      show incEndLen _ _ = target.1 from congrArg Prod.fst hpair,
      show decEndLen _ _ = target.2 from congrArg Prod.snd hpair]
    simp only [hav, false_or, not_or]; omega
  · rw [seidenbergElimSet_extendPerm]; exact congrArg (seidenbergElimSet π ∪ rectTo ·) hpair

private def prevElimSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin n ↦ i.val + 1 < n).biUnion fun i ↦
    Finset.Icc 1 (incEndLen π i) ×ˢ Finset.Icc 1 (decEndLen π i)

private lemma prevElimSet_extendPerm {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) :
    prevElimSet (extendPerm π₀ v) = seidenbergElimSet π₀ := by
  ext p; simp only [prevElimSet, seidenbergElimSet_def, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj, hp⟩ ↦ ?_, fun ⟨i, hp⟩ ↦ ⟨i.castSucc, Nat.succ_lt_succ i.isLt,
    by simpa only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc] using hp⟩⟩
  rcases Fin.eq_castSucc_of_ne_last
    (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega) : j < Fin.last m)) with ⟨i, rfl⟩
  exact ⟨i, by simpa only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc] using hp⟩

/-- Explicit computable winning strategy for Player 1 in the misère `(a, 4)` permutation game. -/
def permStrategyB4 (a : ℕ) : PermStrategy := fun n π ↦
  if h0 : n = 0 then 0 else if n ≤ 2 then pickMoveForCell π (2, 2) else
    let s := prevElimSet π
    let m2 := seidenbergPair π ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩
    pickMoveForCell π (b4Response a (rowElimCount s 1) (rowElimCount s 2) (rowElimCount s 3) m2)

private abbrev b4EndTurn (a : ℕ) (ha : 4 ≤ a) (τ : PermStrategy) : ℕ :=
  gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ

private def TraceAtBoard (a : ℕ) (σ τ : PermStrategy) (t : ℕ) (S : BoardState a 4) : Prop :=
  ¬ HasForbiddenMonotone a 4 (playTrace σ τ t).2 ∧ seidenbergElimSet (playTrace σ τ t).2 = S.1

private lemma traceAtBoard_of_permPos_eq {a t n : ℕ} {σ τ : PermStrategy} {S : BoardState a 4}
    {π : Equiv.Perm (Fin n)} (hpt : playTrace σ τ t = ⟨n, π⟩)
    (hav : ¬ HasForbiddenMonotone a 4 π) (hset : seidenbergElimSet π = S.1) :
    TraceAtBoard a σ τ t S := by unfold TraceAtBoard; rw [hpt]; exact ⟨hav, hset⟩

private lemma not_forb_of_permPos_eq {a t n : ℕ} {σ τ : PermStrategy} {π : Equiv.Perm (Fin n)}
    (hpt : playTrace σ τ t = ⟨n, π⟩) (hav : ¬ HasForbiddenMonotone a 4 (playTrace σ τ t).2) :
    ¬ HasForbiddenMonotone a 4 π := by rw [hpt] at hav; exact hav

private lemma playTrace_even_of_permPos_eq {σ τ : PermStrategy} {t n : ℕ} {π : Equiv.Perm (Fin n)}
    (ht : Even t) (hpt : playTrace σ τ t = ⟨n, π⟩) :
    playTrace σ τ (t + 1) = ⟨n + 1, extendPerm π (σ n π)⟩ := by rw [playTrace_succ_of_even ht, hpt]

private lemma odd_move_board_legal {a n : ℕ} (ha : 4 ≤ a) (hn : 0 < n) {π : Equiv.Perm (Fin n)}
    {S : BoardState a 4} (hS : seidenbergElimSet π = S.1)
    {v : Fin (n + 1)} (hav' : ¬ HasForbiddenMonotone a 4 (extendPerm π v)) :
    let m2 := seidenbergPair (extendPerm π v) (Fin.last n)
    ∃ hm2 : IsBoardLegalMove a 4 S.1 m2,
      seidenbergElimSet (extendPerm π v) = (elimCell S m2 hm2.1).1 := by
  intro m2
  have hav_iff := (hasForbiddenMonotone_extendPerm_iff (by omega) (by omega) π v).not.mp hav'
  push Not at hav_iff
  have hgrid : m2 ∈ boardGrid a 4 := mem_boardGrid.mpr
    ⟨one_le_incEndLen _ _, by dsimp [m2]; omega, one_le_decEndLen _ _, by dsimp [m2]; omega⟩
  have hne : S.1.Nonempty := hS ▸ ⟨seidenbergPair π ⟨0, hn⟩,
    seidenbergShadedSet_subset_seidenbergElimSet π (mem_seidenbergShadedSet.mpr ⟨⟨0, hn⟩, rfl⟩)⟩
  have hm2 : IsBoardLegalMove a 4 S.1 m2 := (isBoardLegalMove_of_nonempty hne).mpr
    ⟨hgrid, hS ▸ (prop_legal_moves_quadrant hn π m2).mp ⟨v, rfl⟩⟩
  exact ⟨hm2, by rw [seidenbergElimSet_extendPerm, hS]; rfl⟩

private lemma b4_trace_opening {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy) :
    (∃ hm1 : IsBoardLegalMove a 4 (emptyBoard a 4).1 (1, 1),
      elimCell (emptyBoard a 4) (1, 1) hm1.1 = b4Board a 1 0 0 (by omega) (by omega) le_rfl ∧
      TraceAtBoard a (permStrategyB4 a) τ 1 (elimCell (emptyBoard a 4) (1, 1) hm1.1)) ∧
    (¬ HasForbiddenMonotone a 4 (playTrace (permStrategyB4 a) τ 2).2 →
      ∃ S, IsB4Case1 a 2 S ∧ TraceAtBoard a (permStrategyB4 a) τ 3 S) := by
  obtain ⟨hm1, hS1, hstep⟩ := b4_opening_step ha
  have hpt1 : playTrace (permStrategyB4 a) τ 1 = ⟨1, extendPerm 1 0⟩ :=
    (playTrace_even_of_permPos_eq Even.zero ((playTrace_zero _ _).trans initPermPos_def)).trans
      (by dsimp [permStrategyB4])
  have hpair0 := seidenbergPair_extendPerm_zero (1 : Equiv.Perm (Fin 0)) 0
  have hq1 : ¬ HasForbiddenMonotone a 4 (extendPerm (1 : Equiv.Perm (Fin 0)) 0) := by
    rw [hasForbiddenMonotone_extendPerm_iff (by omega) (by omega),
      show incEndLen _ _ = 1 from congrArg Prod.fst hpair0,
      show decEndLen _ _ = 1 from congrArg Prod.snd hpair0]
    simp only [not_hasForbiddenMonotone_zero, false_or, not_or]; omega
  have hb1 : seidenbergElimSet (extendPerm (1 : Equiv.Perm (Fin 0)) 0) =
      (elimCell (emptyBoard a 4) (1, 1) hm1.1).1 := by
    rw [seidenbergElimSet_extendPerm, seidenbergElimSet_zero]
    exact (congrArg (∅ ∪ rectTo ·) hpair0).trans (by simp)
  have htr1 := traceAtBoard_of_permPos_eq hpt1 hq1 hb1; refine ⟨⟨hm1, hS1, htr1⟩, fun hav2 ↦ ?_⟩
  set p1 := playTrace (permStrategyB4 a) τ 1; have hp1_len : p1.1 = 1 := fst_playTrace _ _ 1
  have hpt2 := playTrace_succ_of_odd (σ := permStrategyB4 a) (τ := τ) (t := 1) ⟨0, rfl⟩
  have hav2' := not_forb_of_permPos_eq hpt2 hav2
  obtain ⟨hm2, hset2⟩ := odd_move_board_legal ha (by omega : 0 < p1.1) htr1.2 hav2'
  obtain ⟨_, hp22, hcase1⟩ := hstep hm2
  have hσ2 : permStrategyB4 a (p1.1 + 1) (extendPerm p1.2 (τ p1.1 p1.2)) =
      pickMoveForCell (extendPerm p1.2 (τ p1.1 p1.2)) (2, 2) := by
    unfold permStrategyB4; rw [dite_eq_right (Nat.succ_ne_zero _), ite_eq_left (by omega)]
  obtain ⟨_, hq3, hb3⟩ := pickMove_ok (by omega) (by omega) hav2' (hset2.symm ▸ hp22)
  have hpt3 := playTrace_even_of_permPos_eq ⟨1, rfl⟩ hpt2; rw [hσ2] at hpt3
  exact ⟨_, hcase1, traceAtBoard_of_permPos_eq hpt3 hq3 (hb3.trans (by rw [coe_elimCell, ← hset2]))⟩

private lemma b4_trace_round {a t : ℕ} (ha : 4 ≤ a) {τ : PermStrategy} (ht_odd : Odd t)
    (ht3 : 3 ≤ t) {S : BoardState a 4} (hB : TraceAtBoard a (permStrategyB4 a) τ t S)
    (hav1 : ¬ HasForbiddenMonotone a 4 (playTrace (permStrategyB4 a) τ (t + 1)).2) :
    let p := playTrace (permStrategyB4 a) τ t
    let m2 := seidenbergPair (extendPerm p.2 (τ p.1 p.2)) (Fin.last p.1)
    ∃ hm2 : IsBoardLegalMove a 4 S.1 m2,
      ∀ hp1 : IsBoardLegalMove a 4 (elimCell S m2 hm2.1).1
          (b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2),
        TraceAtBoard a (permStrategyB4 a) τ (t + 2) (elimCell (elimCell S m2 hm2.1) _ hp1.1) := by
  set p := playTrace (permStrategyB4 a) τ t; have hp_len : p.1 = t := fst_playTrace _ _ t
  have hpt1 := playTrace_succ_of_odd (σ := permStrategyB4 a) (τ := τ) ht_odd
  have hav1' := not_forb_of_permPos_eq hpt1 hav1
  obtain ⟨hm2, hset1⟩ := odd_move_board_legal ha (by omega : 0 < p.1) hB.2 hav1'
  refine ⟨hm2, fun hp1 ↦ ?_⟩; set π1 := extendPerm p.2 (τ p.1 p.2)
  have hprev : prevElimSet π1 = S.1 := (prevElimSet_extendPerm _ _).trans hB.2
  have hσ : permStrategyB4 a (p.1 + 1) π1 = pickMoveForCell π1
      (b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3)
        (seidenbergPair π1 (Fin.last p.1))) := by
    unfold permStrategyB4; rw [dite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega), hprev]
    rfl
  obtain ⟨_, hq2, hb2⟩ := pickMove_ok (by omega) (by omega) hav1' (hset1.symm ▸ hp1)
  have hpt2 := playTrace_even_of_permPos_eq (let ⟨r, hr⟩ := ht_odd; ⟨r + 1, by omega⟩) hpt1
  rw [hσ] at hpt2
  exact traceAtBoard_of_permPos_eq hpt2 hq2 (hb2.trans (by rw [coe_elimCell, ← hset1]))

private lemma forb_succ_of_full {a t : ℕ} (ha : 4 ≤ a) {σ τ : PermStrategy} (ht_odd : Odd t)
    (hB : TraceAtBoard a σ τ t (fullBoard a 4)) :
    HasForbiddenMonotone a 4 (playTrace σ τ (t + 1)).2 := by
  by_contra hav1; let p : AvoidsPerm a 4 := ⟨playTrace σ τ t, hB.1⟩
  have hbadj := (perm_board_bisimulation (by omega) (by omega) p).1
    ⟨playTrace σ τ (t + 1), hav1⟩ ⟨_, playTrace_succ_of_odd ht_odd⟩
  have hp_full : avoidsPermToBoard (by omega) (by omega) p = fullBoard a 4 := Subtype.ext hB.2
  exact isSink_fullBoard a 4 _ (hp_full ▸ hbadj)

private lemma b4_trace_midgame {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy) :
    ∀ (m : ℕ) (_hm : m ≤ a - 4), 2 * m + 2 < b4EndTurn a ha τ →
      ∃ S, (IsB4Case1 a (m + 2) S ∨ IsB4Case2 a (m + 2) S) ∧
        TraceAtBoard a (permStrategyB4 a) τ (2 * m + 3) S
  | 0, _, hlt =>
    ((b4_trace_opening ha τ).2 (not_hasForbiddenMonotone_of_lt_gameEndTurn
      (by omega) (by omega) hlt)).imp fun _ ⟨h1, htr⟩ ↦ ⟨.inl h1, htr⟩
  | m + 1, hm, hlt => by
    obtain ⟨S, hcase, htr⟩ := b4_trace_midgame ha τ m (by omega) (by omega)
    obtain ⟨hm2, hround⟩ := b4_trace_round ha ⟨m + 1, by omega⟩ (by omega) htr
      (not_hasForbiddenMonotone_of_lt_gameEndTurn (by omega) (by omega)
        (show 2 * m + 4 < b4EndTurn a ha τ by omega))
    obtain ⟨hp1, hU⟩ := midgame_round_outcome ha hcase hm2
    dsimp only at hU; rw [ite_eq_left (by omega)] at hU; exact ⟨_, hU, hround hp1⟩

private lemma b4_trace_at_endgame {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy)
    (hlt : 2 * a - 4 < b4EndTurn a ha τ) :
    ∃ S, (IsB4Case1 a (a - 2) S ∨ IsB4Case2 a (a - 2) S) ∧
      TraceAtBoard a (permStrategyB4 a) τ (2 * a - 5) S ∧
      let p := playTrace (permStrategyB4 a) τ (2 * a - 5)
      let m2 := seidenbergPair (extendPerm p.2 (τ p.1 p.2)) (Fin.last p.1)
      ∃ (hm2 : IsBoardLegalMove a 4 S.1 m2) (hp1 : IsBoardLegalMove a 4 (elimCell S m2 hm2.1).1
          (b4Response a (rowElimCount S.1 1) (rowElimCount S.1 2) (rowElimCount S.1 3) m2)),
        let U := elimCell (elimCell S m2 hm2.1) _ hp1.1
        TraceAtBoard a (permStrategyB4 a) τ (2 * a - 3) U ∧
          (if m2.1 + m2.2 = a then IsB4Penultimate a U else U = fullBoard a 4) := by
  obtain ⟨S, hcase, htr⟩ := b4_trace_midgame ha τ (a - 4) le_rfl (by omega)
  rw [show 2 * (a - 4) + 3 = 2 * a - 5 by omega] at htr
  have hcase' := case_congr_k (show a - 4 + 2 = a - 2 by omega) hcase
  obtain ⟨hm2, hround⟩ := b4_trace_round ha ⟨a - 3, by omega⟩ (by omega) htr
    (not_hasForbiddenMonotone_of_lt_gameEndTurn (by omega) (by omega)
      (show 2 * a - 5 + 1 < b4EndTurn a ha τ by omega))
  obtain ⟨hp1, hU⟩ := midgame_round_outcome ha hcase' hm2
  dsimp only at hU; rw [ite_eq_right (by omega)] at hU
  exact ⟨S, hcase', htr, hm2, hp1, (show 2 * a - 5 + 2 = 2 * a - 3 by omega) ▸ hround hp1, hU⟩

private lemma b4_trace_endgame {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy) :
    (2 * a - 4 < b4EndTurn a ha τ → ∃ U, (IsB4Penultimate a U ∨ U = fullBoard a 4) ∧
      TraceAtBoard a (permStrategyB4 a) τ (2 * a - 3) U) ∧
    (2 * a - 2 < b4EndTurn a ha τ →
      TraceAtBoard a (permStrategyB4 a) τ (2 * a - 1) (fullBoard a 4) ∧
        b4EndTurn a ha τ ≤ 2 * a) := by
  have h1 (hlt : 2 * a - 4 < b4EndTurn a ha τ) : ∃ U, (IsB4Penultimate a U ∨ U = fullBoard a 4) ∧
      TraceAtBoard a (permStrategyB4 a) τ (2 * a - 3) U :=
    let ⟨_, _, _, _, _, htrU, hU⟩ := b4_trace_at_endgame ha τ hlt; ⟨_, ite_prop_or hU, htrU⟩
  refine ⟨h1, fun hlt2 ↦ ?_⟩; obtain ⟨U, hU, htrU⟩ := h1 (by omega)
  have hav2 := not_hasForbiddenMonotone_of_lt_gameEndTurn (by omega) (by omega)
    (show 2 * a - 3 + 1 < b4EndTurn a ha τ by omega)
  have hpen : IsB4Penultimate a U := hU.resolve_right fun hfull ↦
    hav2 (forb_succ_of_full ha ⟨a - 2, by omega⟩ (hfull ▸ htrU))
  obtain ⟨hm2, hround⟩ := b4_trace_round ha ⟨a - 2, by omega⟩ (by omega) htrU hav2
  obtain ⟨hp1, hfull⟩ := penultimate_round_outcome hpen hm2
  have htr_end : TraceAtBoard a (permStrategyB4 a) τ (2 * a - 1) (fullBoard a 4) :=
    (show 2 * a - 3 + 2 = 2 * a - 1 by omega) ▸ hfull ▸ hround hp1
  have hforb := forb_succ_of_full ha ⟨a - 1, by omega⟩ htr_end
  rw [show 2 * a - 1 + 1 = 2 * a by omega] at hforb
  exact ⟨htr_end, gameEndTurn_le_of_hasForbiddenMonotone (by omega) (by omega) hforb⟩

/-- `permStrategyB4 a` (`a ≥ 4`) forces the `(a, 4)`-game to end in at most `2a` moves. -/
theorem gameEndTurn_permStrategyB4_le {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy) :
    gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ ≤ 2 * a := by
  by_cases h : 2 * a - 2 < b4EndTurn a ha τ
  exacts [((b4_trace_endgame ha τ).2 h).2, by change b4EndTurn a ha τ ≤ 2 * a; omega]

/-- Under `permStrategyB4 a` (`a ≥ 4`), `gameEndTurn` is even and never `2a - 3` or `2a - 1`. -/
theorem gameEndTurn_permStrategyB4_even_and_ne_odd {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy) :
    Even (gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ) ∧
      gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ ≠ 2 * a - 3 ∧
      gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ ≠ 2 * a - 1 := by
  change Even (b4EndTurn a ha τ) ∧ b4EndTurn a ha τ ≠ 2 * a - 3 ∧ b4EndTurn a ha τ ≠ 2 * a - 1
  have hle : b4EndTurn a ha τ ≤ 2 * a := gameEndTurn_permStrategyB4_le ha τ
  have hforb : HasForbiddenMonotone a 4 (playTrace (permStrategyB4 a) τ (b4EndTurn a ha τ)).2 :=
    hasForbiddenMonotone_gameEndTurn (by omega) (by omega) _ τ
  have hev : Even (b4EndTurn a ha τ) := by
    by_contra hnotEven; obtain ⟨r, hTr⟩ := Nat.not_even_iff_odd.mp hnotEven
    rcases (by omega : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r ≤ a - 3) ∨ r = a - 2 ∨ r = a - 1) with
      rfl | rfl | ⟨hr2, hra⟩ | rfl | rfl
    · exact (b4_trace_opening ha τ).1.2.2.1 ((show b4EndTurn a ha τ = 1 by omega) ▸ hforb)
    · obtain ⟨_, _, htr3⟩ := (b4_trace_opening ha τ).2
        (not_hasForbiddenMonotone_of_lt_gameEndTurn (by omega) (by omega)
          (show 2 < b4EndTurn a ha τ by omega))
      exact htr3.1 ((show b4EndTurn a ha τ = 3 by omega) ▸ hforb)
    · obtain ⟨_, _, htr⟩ := b4_trace_midgame ha τ (r - 1) (by omega) (by omega)
      exact htr.1 ((show b4EndTurn a ha τ = 2 * (r - 1) + 3 by omega) ▸ hforb)
    · obtain ⟨_, _, htr⟩ := (b4_trace_endgame ha τ).1 (by omega)
      exact htr.1 ((show b4EndTurn a ha τ = 2 * a - 3 by omega) ▸ hforb)
    · have htr := ((b4_trace_endgame ha τ).2 (by omega)).1
      exact htr.1 ((show b4EndTurn a ha τ = 2 * a - 1 by omega) ▸ hforb)
  exact ⟨hev, fun h1 ↦ (Nat.not_even_iff_odd.mpr ⟨a - 2, by omega⟩) (h1 ▸ hev),
    fun h2 ↦ (Nat.not_even_iff_odd.mpr ⟨a - 1, by omega⟩) (h2 ▸ hev)⟩

/-- `permStrategyB4 a` is a winning misère strategy for Player 1 in the `(a, 4)`-game (`a ≥ 4`). -/
theorem isWinningMisereStrategyP1_permStrategyB4 {a : ℕ} (ha : 4 ≤ a) :
    IsWinningMisereStrategyP1 a 4 (permStrategyB4 a) :=
  (isWinningMisereStrategyP1_iff_gameEndTurn (by omega) (by omega) (permStrategyB4 a)).mpr
    fun τ ↦ (gameEndTurn_permStrategyB4_even_and_ne_odd ha τ).1

/-- When Player 2 avoids premature losing moves, `permStrategyB4 a` (`a ≥ 4`) ends the game in
`2a - 2` or `2a` permutation moves. -/
theorem gameEndTurn_permStrategyB4_eq_of_avoids {a : ℕ} (ha : 4 ≤ a) (τ : PermStrategy)
    (hτ : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), ¬ HasForbiddenMonotone a 4 π →
      seidenbergElimSet π ≠ boardGrid a 4 → ¬ HasForbiddenMonotone a 4 (extendPerm π (τ n π))) :
    gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ = 2 * a - 2 ∨
      gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ = 2 * a := by
  change b4EndTurn a ha τ = 2 * a - 2 ∨ b4EndTurn a ha τ = 2 * a
  have hle : b4EndTurn a ha τ ≤ 2 * a := gameEndTurn_permStrategyB4_le ha τ
  have hev : Even (b4EndTurn a ha τ) := (gameEndTurn_permStrategyB4_even_and_ne_odd ha τ).1
  have h1 : 1 ≤ b4EndTurn a ha τ := one_le_gameEndTurn (by omega) (by omega) _ τ
  have hge : 2 * a - 2 ≤ b4EndTurn a ha τ := by
    by_contra hlt; obtain ⟨k, hTk⟩ := hev; set r := k - 1
    have hT_eq : b4EndTurn a ha τ = 2 * r + 1 + 1 := by omega
    have htr_r : ∃ S, S ≠ fullBoard a 4 ∧ TraceAtBoard a (permStrategyB4 a) τ (2 * r + 1) S := by
      by_cases hr0 : r = 0
      · obtain ⟨_, hS1, htr1⟩ := (b4_trace_opening ha τ).1
        refine ⟨_, fun hf ↦ ?_, by simpa [hr0] using htr1⟩
        have := b4Board_eq_iff.mp (hS1.symm.trans (hf.trans (b4Board_full a).symm)); omega
      · obtain ⟨S, hcase, htr⟩ := b4_trace_midgame ha τ (r - 1) (by omega) (by omega)
        exact ⟨S, fun hf ↦ not_inv_full ha (hf ▸ .inl ⟨_, hcase⟩),
          (show 2 * (r - 1) + 3 = 2 * r + 1 by omega) ▸ htr⟩
    obtain ⟨S, hne, htr⟩ := htr_r
    have hpt := playTrace_succ_of_odd (σ := permStrategyB4 a) (τ := τ) (t := 2 * r + 1) ⟨r, rfl⟩
    have hf : HasForbiddenMonotone a 4 (playTrace (permStrategyB4 a) τ (b4EndTurn a ha τ)).2 :=
      hasForbiddenMonotone_gameEndTurn (by omega) (by omega) _ τ
    rw [hT_eq, hpt] at hf; exact hτ _ _ htr.1 (htr.2 ▸ fun heq ↦ hne (Subtype.ext heq)) hf
  obtain ⟨k, hTk⟩ := hev; omega

private lemma exists_legalMove_of_ne_fullBoard {a : ℕ} (_ha : 4 ≤ a) (B : BoardState a 4)
    (hne : B ≠ fullBoard a 4) : ∃ q ∈ boardGrid a 4, IsBoardLegalMove a 4 B.1 q := by
  have hdiff : (boardGrid a 4 \ B.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hne (Subtype.ext (Finset.Subset.antisymm B.2.1 (Finset.sdiff_eq_empty_iff_subset.mp hemp)))
  obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image _ (fun p ↦ p.1 + p.2) hdiff
  obtain ⟨hq_grid, hq_not⟩ := Finset.mem_sdiff.mp hq_mem
  obtain ⟨hc1, hca, hr1, hr3⟩ := mem_boardGrid.mp hq_grid; by_cases h11 : q = (1, 1)
  · subst h11; have hemp : B.1 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
      hq_not (B.2.2 x hx (by obtain ⟨x1, _, x2, _⟩ := mem_boardGrid.mp (B.2.1 hx)
                             exact mem_rectTo.mpr ⟨le_rfl, x1, le_rfl, x2⟩))
    exact ⟨(1, 1), hq_grid, by rw [hemp, isBoardLegalMove_empty]; exact ⟨hq_grid, rfl⟩⟩
  · have hadj : (q.1 - 1, q.2) ∈ B.1 ∨ (q.1, q.2 - 1) ∈ B.1 := by
      by_cases hc2 : 2 ≤ q.1
      · refine .inl (by_contra fun hn ↦ ?_)
        have := hq_min (q.1 - 1, q.2) (Finset.mem_sdiff.mpr
          ⟨mem_boardGrid.mpr ⟨by omega, by omega, hr1, hr3⟩, hn⟩)
        change q.1 + q.2 ≤ (q.1 - 1) + q.2 at this; omega
      · have hr2 : 2 ≤ q.2 := by
          rcases q with ⟨c, r⟩; simp only [Prod.mk.injEq] at h11; dsimp at hc1 hr1 hc2 ⊢; omega
        refine .inr (by_contra fun hn ↦ ?_)
        have := hq_min (q.1, q.2 - 1) (Finset.mem_sdiff.mpr
          ⟨mem_boardGrid.mpr ⟨hc1, hca, by omega, by omega⟩, hn⟩)
        change q.1 + q.2 ≤ q.1 + (q.2 - 1) at this; omega
    exact ⟨q, hq_grid, (isBoardLegalMove_of_nonempty
      (hadj.elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩))).mpr ⟨hq_grid, hc1, hr1, hq_not, hadj⟩⟩

private def pickAnyLegalOrTarget (a : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (preferred : ℕ × ℕ) : Fin (n + 1) :=
  if IsBoardLegalMove a 4 (seidenbergElimSet π) preferred then pickMoveForCell π preferred else
    let safe := (Finset.univ : Finset (Fin (n + 1))).filter
      fun v ↦ seidenbergPair (extendPerm π v) (Fin.last n) ∈ boardGrid a 4
    if h : safe.Nonempty then safe.min' h else 0

private lemma pickAnyLegalOrTarget_avoids {a n : ℕ} (ha : 4 ≤ a) {π : Equiv.Perm (Fin n)}
    (preferred : ℕ × ℕ) (hav : ¬ HasForbiddenMonotone a 4 π)
    (hne : seidenbergElimSet π ≠ boardGrid a 4) :
    ¬ HasForbiddenMonotone a 4 (extendPerm π (pickAnyLegalOrTarget a π preferred)) := by
  unfold pickAnyLegalOrTarget; by_cases hm : IsBoardLegalMove a 4 (seidenbergElimSet π) preferred
  · rw [ite_eq_left hm]; exact (pickMove_ok (by omega) (by omega) hav hm).2.1
  · rw [ite_eq_right hm]
    obtain ⟨q, hqg, hql⟩ := exists_legalMove_of_ne_fullBoard ha
      (avoidsPermToBoard (by omega) (by omega) ⟨⟨n, π⟩, hav⟩) fun hf ↦ hne (congrArg Subtype.val hf)
    have hv₀ := (pickMove_ok (a := a) (b := 4) (by omega) (by omega) hav hql).1
    set safe := (Finset.univ : Finset (Fin (n + 1))).filter
      fun v ↦ seidenbergPair (extendPerm π v) (Fin.last n) ∈ boardGrid a 4
    have hsafe : safe.Nonempty :=
      ⟨pickMoveForCell π q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀.symm ▸ hqg⟩⟩
    rw [dite_eq_left hsafe]
    obtain ⟨_, h1, _, h2⟩ := mem_boardGrid.mp (Finset.mem_filter.mp (Finset.min'_mem safe hsafe)).2
    simp only [fst_seidenbergPair, snd_seidenbergPair] at h1 h2
    rw [hasForbiddenMonotone_extendPerm_iff (by omega) (by omega)]
    simp only [hav, false_or, not_or]; omega

private def permStrategyP2Bool (a : ℕ) (long : Bool) : PermStrategy := fun _ π ↦
  pickAnyLegalOrTarget a π (if long then (a - 1, 1) else (a - 2, 3))

private lemma gameEndTurn_p2Bool {a : ℕ} (ha : 4 ≤ a) (long : Bool) :
    b4EndTurn a ha (permStrategyP2Bool a long) = if long then 2 * a else 2 * a - 2 := by
  set τ := permStrategyP2Bool a long
  have hτ_av : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), ¬ HasForbiddenMonotone a 4 π →
      seidenbergElimSet π ≠ boardGrid a 4 → ¬ HasForbiddenMonotone a 4 (extendPerm π (τ n π)) :=
    fun _ _ hav hne ↦ pickAnyLegalOrTarget_avoids ha _ hav hne
  have hor : b4EndTurn a ha τ = 2 * a - 2 ∨ b4EndTurn a ha τ = 2 * a :=
    gameEndTurn_permStrategyB4_eq_of_avoids ha τ hτ_av
  obtain ⟨S, hcase, htr0, hm2_r, hp1_r, htr_3, hU⟩ := b4_trace_at_endgame ha τ (by omega)
  set p := playTrace (permStrategyB4 a) τ (2 * a - 5)
  let tgt : ℕ × ℕ := if long then (a - 1, 1) else (a - 2, 3)
  have hm2_t : IsBoardLegalMove a 4 S.1 tgt := by
    cases long <;> dsimp [tgt]
    exacts [legal_a2_3_of_endgame ha hcase,
      (Prod.ext (by omega) rfl : (a - 2 + 1, 1) = (a - 1, 1)) ▸ row1_succ_legal_of_case hcase]
  have hτ_eq : τ p.1 p.2 = pickMoveForCell p.2 tgt := ite_eq_left (htr0.2.symm ▸ hm2_t)
  have hpair : seidenbergPair (extendPerm p.2 (τ p.1 p.2)) (Fin.last p.1) = tgt := by
    rw [hτ_eq]; exact (pickMove_ok (by omega) (by omega) htr0.1 (htr0.2.symm ▸ hm2_t)).1
  cases long with
  | false =>
    rw [ite_eq_right (by rw [hpair]; simp [tgt]; omega)] at hU
    have hforb := forb_succ_of_full ha ⟨a - 2, by omega⟩ (hU ▸ htr_3)
    rw [show 2 * a - 3 + 1 = 2 * a - 2 by omega] at hforb
    have hle : b4EndTurn a ha τ ≤ 2 * a - 2 :=
      gameEndTurn_le_of_hasForbiddenMonotone (by omega) (by omega) hforb
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    rw [ite_eq_left (by rw [hpair]; simp [tgt]; omega)] at hU
    have hne_full : elimCell (elimCell S _ hm2_r.1) _ hp1_r.1 ≠ fullBoard a 4 :=
      fun hf ↦ not_inv_full ha (hf ▸ .inr hU)
    have hpt := playTrace_succ_of_odd (σ := permStrategyB4 a) (τ := τ)
      (t := 2 * a - 3) ⟨a - 2, by omega⟩
    have hav_next := hτ_av _ _ htr_3.1 (htr_3.2 ▸ fun heq ↦ hne_full (Subtype.ext heq))
    have hne_2 : b4EndTurn a ha τ ≠ 2 * a - 2 := fun hT2 ↦ by
      have hf : HasForbiddenMonotone a 4 (playTrace (permStrategyB4 a) τ (b4EndTurn a ha τ)).2 :=
        hasForbiddenMonotone_gameEndTurn (by omega) (by omega) _ τ
      rw [hT2.trans (by omega : 2 * a - 2 = 2 * a - 3 + 1), hpt] at hf; exact hav_next hf
    simp only [↓reduceIte]; omega

/-- Existence of a Player 2 strategy against which `permStrategyB4 a` ends in `2a - 2` moves. -/
theorem exists_permStrategy_gameEndTurn_b4_short {a : ℕ} (ha : 4 ≤ a) :
    ∃ τ : PermStrategy, gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ = 2 * a - 2 :=
  ⟨permStrategyP2Bool a false, gameEndTurn_p2Bool ha false⟩

/-- Existence of a Player 2 strategy against which `permStrategyB4 a` ends in `2a` moves. -/
theorem exists_permStrategy_gameEndTurn_b4_long {a : ℕ} (ha : 4 ≤ a) :
    ∃ τ : PermStrategy, gameEndTurn a 4 (by omega) (by omega) (permStrategyB4 a) τ = 2 * a :=
  ⟨permStrategyP2Bool a true, gameEndTurn_p2Bool ha true⟩

end Papers.arxiv_2411_17875
