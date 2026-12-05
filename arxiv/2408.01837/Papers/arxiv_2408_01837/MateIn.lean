module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.SetTheory.Game.Birthday
public import PaperLib.SetTheory.Game.Impartial
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2408_01837.Penult

import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Rayleigh

/-!
# Abbreviated Dots & Boxes, Transfinite Mate-in-$\alpha$, and Partizan Penults

Formalization of Section 5 ("Further adventures") of Alexeev–Ellis–Richter–Thanatipanonda
(`arXiv:2408.01837v1`):
1. **Abbreviated Dots & Boxes (`D&B`)**: `DbEdge`, `IsDbWin`, `dbDigraph`, box-degree criterion
   `isPenult_dbDigraph_iff_boxCount`, and all `5` $3 \times 3$ (`4..8` tokens) and `7` $4 \times 4$
   (`8..14` tokens) penults from Figure 10.
2. **Transfinite Mate-in-$\alpha$**: `IsMateIn` on `Ordinal.{u}`, uniqueness, isomorphism
   invariance, `isMateIn_one_iff_isPenult`, `IsMateIn.isPPosition`, and
   `isMateIn_nat_iff_remoteness_eq_two_mul`.
3. **Concrete Mate-in-$n$ & birthday examples**: `subtractDigraph`, `wythoffDigraph`, `nimDigraph`,
   and `birthdayThreePenult` (`{{∅, {∅}}}` with formal birthday `3`, Grundy `0`, and mate-in-`1`).
4. **Partizan penults**: universe-polymorphic `IsLeftPenult`, `IsRightPenult`, `IsPartizanPenult`
   on `SetTheory.PGame.{u}`, `isPartizanPenult_of_isLeftPenult_impartial`, and
   `isPartizanPenult_birthdayThreePenult`.

## Main declarations

- `Papers.arxiv_2408_01837.DbEdge`, `Papers.arxiv_2408_01837.IsDbWin`,
  `Papers.arxiv_2408_01837.dbDigraph`,
  `Papers.arxiv_2408_01837.exists_isPenult_dbDigraph_three`,
  `Papers.arxiv_2408_01837.exists_isPenult_dbDigraph_four`
- `Papers.arxiv_2408_01837.IsMateIn`, `Papers.arxiv_2408_01837.isMateIn_one_iff_isPenult`,
  `Papers.arxiv_2408_01837.IsMateIn.isPPosition`,
  `Papers.arxiv_2408_01837.isMateIn_nat_iff_remoteness_eq_two_mul`
- `Papers.arxiv_2408_01837.isMateIn_subtract_four_mul`,
  `Papers.arxiv_2408_01837.isMateIn_wythoff`,
  `Papers.arxiv_2408_01837.isMateIn_nim_of_nimSum_eq_zero`
- `Papers.arxiv_2408_01837.birthdayThreePenult`, `Papers.arxiv_2408_01837.IsLeftPenult`,
  `Papers.arxiv_2408_01837.IsRightPenult`, `Papers.arxiv_2408_01837.IsPartizanPenult`,
  `Papers.arxiv_2408_01837.isPartizanPenult_of_isLeftPenult_impartial`

## Source correspondence & errata

- `main.tex` (`arXiv:2408.01837v1`): Section 1 (line 88) and
  Section 5 (`\label{section - further adventures}`, lines 776–1001).
- Errata: None.
-/

public section

namespace Papers.arxiv_2408_01837

open Function Relation

/-! ### 1. Abbreviated Dots & Boxes (`D&B`) -/

section DotsAndBoxes

/-- Grid edges of an `m × n` dot board for abbreviated **Dots and Boxes** (`D&B`): `Sum.inl (i, j)`
is horizontal segment `(i, j)--(i + 1, j)` and `Sum.inr (i, j)` is vertical segment
`(i, j)--(i, j + 1)`. -/
abbrev DbEdge (m n : ℕ) : Type := (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))

/-- Horizontal edge `(i, j)--(i + 1, j)` on an `m × n` dot grid. -/
def dbH {m n : ℕ} (i : Fin (m - 1)) (j : Fin n) : DbEdge m n := .inl (i, j)

/-- Vertical edge `(i, j)--(i, j + 1)` on an `m × n` dot grid. -/
def dbV {m n : ℕ} (i : Fin m) (j : Fin (n - 1)) : DbEdge m n := .inr (i, j)

/-- The four boundary edges surrounding unit box `b = (i, j) : Fin (m - 1) × Fin (n - 1)`. -/
def dbBoxEdges {m n : ℕ} (b : Fin (m - 1) × Fin (n - 1)) : Finset (DbEdge m n) :=
  {dbH b.1 ⟨b.2.1, by omega⟩, dbH b.1 ⟨b.2.1 + 1, by omega⟩,
   dbV ⟨b.1.1, by omega⟩ b.2, dbV ⟨b.1.1 + 1, by omega⟩ b.2}

/-- Number of occupied boundary edges of unit box `b` in configuration `S`. -/
def dbBoxCount {m n : ℕ} (S : Finset (DbEdge m n)) (b : Fin (m - 1) × Fin (n - 1)) : ℕ :=
  ((dbBoxEdges b).filter (· ∈ S)).card

/-- Winning predicate for abbreviated **Dots and Boxes** (`D&B`): some unit box has all four of its
surrounding edges occupied in `S`. -/
def IsDbWin (m n : ℕ) (S : Finset (DbEdge m n)) : Prop :=
  ∃ b : Fin (m - 1) × Fin (n - 1),
    dbH b.1 ⟨b.2.1, by omega⟩ ∈ S ∧ dbH b.1 ⟨b.2.1 + 1, by omega⟩ ∈ S ∧
      dbV ⟨b.1.1, by omega⟩ b.2 ∈ S ∧ dbV ⟨b.1.1 + 1, by omega⟩ b.2 ∈ S

/-- Characterization of `IsDbWin` via `dbBoxEdges` subset inclusion. -/
theorem isDbWin_iff_exists_boxEdges_subset {m n : ℕ} {S : Finset (DbEdge m n)} :
    IsDbWin m n S ↔ ∃ b : Fin (m - 1) × Fin (n - 1), dbBoxEdges b ⊆ S := by
  exact exists_congr fun b ↦ by simp [dbBoxEdges, Finset.insert_subset_iff]

/-- Every unit box has `4` distinct boundary edges. -/
theorem card_dbBoxEdges {m n : ℕ} (b : Fin (m - 1) × Fin (n - 1)) : (dbBoxEdges b).card = 4 := by
  simp only [dbBoxEdges, dbH, dbV]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

/-- Whenever `2 ≤ m` and `2 ≤ n`, the completely filled edge board wins `D&B`. -/
theorem isDbWin_univ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsDbWin m n Finset.univ := by
  exact isDbWin_iff_exists_boxEdges_subset.mpr
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.subset_univ _⟩

/-- Impartial positional game digraph of abbreviated **Dots and Boxes** (`D&B`). -/
def dbDigraph (m n : ℕ) : Digraph (Finset (DbEdge m n)) := positionalDigraph (IsDbWin m n)

private lemma dbBoxEdges_subset_iff_count_eq_four {m n : ℕ} {S : Finset (DbEdge m n)}
    {b : Fin (m - 1) × Fin (n - 1)} : dbBoxEdges b ⊆ S ↔ dbBoxCount S b = 4 := by
  rw [dbBoxCount, ← card_dbBoxEdges b]
  refine ⟨fun h ↦ by rw [Finset.filter_true_of_mem fun e he ↦ h he], fun h ↦ ?_⟩
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ S) (dbBoxEdges b)) h.ge
  exact fun e he ↦ (Finset.mem_filter.mp (heq ▸ he)).2

private lemma dbBoxCount_eq_inter {m n : ℕ} (S : Finset (DbEdge m n))
    (b : Fin (m - 1) × Fin (n - 1)) : dbBoxCount S b = (S ∩ dbBoxEdges b).card :=
  congrArg Finset.card (by ext; simp [and_comm])

private lemma dbBoxCount_insert {m n : ℕ} (S : Finset (DbEdge m n)) {e : DbEdge m n} (he : e ∉ S)
    (b : Fin (m - 1) × Fin (n - 1)) :
    dbBoxCount (insert e S) b = dbBoxCount S b + if e ∈ dbBoxEdges b then 1 else 0 := by
  simp only [dbBoxCount_eq_inter]; split_ifs with heb
  · rw [Finset.insert_inter_of_mem heb, Finset.card_insert_of_notMem (by simp [he])]
  · rw [Finset.insert_inter_of_notMem heb, Nat.add_zero]

private lemma card_sdiff_dbBoxEdges {m n : ℕ} (S : Finset (DbEdge m n))
    (b : Fin (m - 1) × Fin (n - 1)) : (dbBoxEdges b \ S).card + dbBoxCount S b = 4 := by
  rw [dbBoxCount_eq_inter, Finset.inter_comm, Finset.card_sdiff_add_card_inter, card_dbBoxEdges]

/-- **Filled-Up Characterization of `D&B` Penults**: for `2 ≤ m` and `2 ≤ n`, `S` is a penult of
`dbDigraph m n` iff every unit box has at most `2` occupied edges and every unoccupied edge belongs
to some unit box that already has `2` occupied edges. -/
theorem isPenult_dbDigraph_iff_boxCount {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {S : Finset (DbEdge m n)} :
    IsPenult (dbDigraph m n) S ↔
      (∀ b : Fin (m - 1) × Fin (n - 1), dbBoxCount S b ≤ 2) ∧
        ∀ e ∉ S, ∃ b : Fin (m - 1) × Fin (n - 1), e ∈ dbBoxEdges b ∧ dbBoxCount S b = 2 := by
  rw [dbDigraph, isPenult_positionalDigraph_iff_of_univ (isDbWin_univ hm hn)]
  simp only [isDbWin_iff_exists_boxEdges_subset, dbBoxEdges_subset_iff_count_eq_four, not_exists]
  refine ⟨fun ⟨hnW, hstep⟩ ↦ ?_, fun ⟨hle2, hex⟩ ↦ ?_⟩
  · have hle2 : ∀ b, dbBoxCount S b ≤ 2 := fun b ↦ by
      by_contra hgt; have hsd := card_sdiff_dbBoxEdges S b
      have hc3 : dbBoxCount S b = 3 := by have := hnW b; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (dbBoxEdges b \ S).card = 1)
      obtain ⟨hxb, hxS⟩ := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
      exact (hstep x hxS).1 b (by rw [dbBoxCount_insert S hxS b, ite_eq_left hxb, hc3])
    refine ⟨hle2, fun e he ↦ ?_⟩
    obtain ⟨-, y, hy, b, hb4⟩ := hstep e he
    rw [dbBoxCount_insert (insert e S) hy b, dbBoxCount_insert S he b] at hb4
    have := hle2 b; refine ⟨b, ?_, ?_⟩ <;> split_ifs at hb4 with heb hyb
    · exact heb
    all_goals omega
  · refine ⟨fun b ↦ by have := hle2 b; omega, fun e he ↦ ⟨fun b ↦ ?_, ?_⟩⟩
    · rw [dbBoxCount_insert S he b]; have := hle2 b; split_ifs <;> omega
    · obtain ⟨b, heb, hcb⟩ := hex e he; have hsd := card_sdiff_dbBoxEdges S b
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨heb, he⟩)]; omega :
          ((dbBoxEdges b \ S).erase e).card = 1)
      obtain ⟨hye, hyf⟩ := Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)
      obtain ⟨hyb, hyS⟩ := Finset.mem_sdiff.mp hyf
      have hy_ins : y ∉ insert e S := by simp [hye, hyS]
      exact ⟨y, hy_ins, b, by rw [dbBoxCount_insert (insert e S) hy_ins b, dbBoxCount_insert S he b,
        ite_eq_left heb, ite_eq_left hyb, hcb]⟩

private lemma mk_dbPenult {m n k : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {S : Finset (DbEdge m n)}
    (hc : S.card = k)
    (hp : (∀ b, dbBoxCount S b ≤ 2) ∧ ∀ e ∉ S, ∃ b, e ∈ dbBoxEdges b ∧ dbBoxCount S b = 2) :
    S.card = k ∧ IsPenult (dbDigraph m n) S :=
  ⟨hc, (isPenult_dbDigraph_iff_boxCount hm hn).mpr hp⟩

/-- $3 \times 3$ `D&B` penult with `4` tokens (`fig:d&b 3x3`, top row, 1st). -/
def db3x3Ex4 : Finset (DbEdge 3 3) := {dbH 0 1, dbH 1 1, dbV 1 0, dbV 1 1}
/-- $3 \times 3$ `D&B` penult with `5` tokens (`fig:d&b 3x3`, top row, 2nd). -/
def db3x3Ex5 : Finset (DbEdge 3 3) := {dbH 0 1, dbH 1 1, dbV 1 0, dbH 1 2, dbH 0 2}
/-- $3 \times 3$ `D&B` penult with `6` tokens (`fig:d&b 3x3`, top row, 3rd). -/
def db3x3Ex6 : Finset (DbEdge 3 3) := {dbH 0 1, dbH 1 1, dbH 0 0, dbH 1 0, dbH 1 2, dbH 0 2}
/-- $3 \times 3$ `D&B` penult with `7` tokens (`fig:d&b 3x3`, top row, 4th). -/
def db3x3Ex7 : Finset (DbEdge 3 3) :=
  {dbH 0 1, dbV 2 0, dbV 2 1, dbH 0 0, dbH 1 0, dbH 1 2, dbH 0 2}
/-- $3 \times 3$ `D&B` penult with `8` tokens (`fig:d&b 3x3`, top row, 5th). -/
def db3x3Ex8 : Finset (DbEdge 3 3) :=
  {dbV 0 0, dbV 0 1, dbV 2 0, dbV 2 1, dbH 0 0, dbH 1 0, dbH 1 2, dbH 0 2}

/-- Token count `4` and penult verification for `db3x3Ex4`. -/
theorem isPenult_db3x3Ex4 : db3x3Ex4.card = 4 ∧ IsPenult (dbDigraph 3 3) db3x3Ex4 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `5` and penult verification for `db3x3Ex5`. -/
theorem isPenult_db3x3Ex5 : db3x3Ex5.card = 5 ∧ IsPenult (dbDigraph 3 3) db3x3Ex5 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `6` and penult verification for `db3x3Ex6`. -/
theorem isPenult_db3x3Ex6 : db3x3Ex6.card = 6 ∧ IsPenult (dbDigraph 3 3) db3x3Ex6 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `7` and penult verification for `db3x3Ex7`. -/
theorem isPenult_db3x3Ex7 : db3x3Ex7.card = 7 ∧ IsPenult (dbDigraph 3 3) db3x3Ex7 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `8` and penult verification for `db3x3Ex8`. -/
theorem isPenult_db3x3Ex8 : db3x3Ex8.card = 8 ∧ IsPenult (dbDigraph 3 3) db3x3Ex8 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)

/-- A penult for `D&B` on a $3 \times 3$ dot grid exists for every token count `k ∈ [4, 8]`. -/
theorem exists_isPenult_dbDigraph_three {k : ℕ} (hk1 : 4 ≤ k) (hk2 : k ≤ 8) :
    ∃ S : Finset (DbEdge 3 3), S.card = k ∧ IsPenult (dbDigraph 3 3) S := by
  interval_cases k
  exacts [⟨_, isPenult_db3x3Ex4⟩, ⟨_, isPenult_db3x3Ex5⟩, ⟨_, isPenult_db3x3Ex6⟩,
    ⟨_, isPenult_db3x3Ex7⟩, ⟨_, isPenult_db3x3Ex8⟩]

/-- $4 \times 4$ `D&B` penult with `8` tokens (`fig:d&b 3x3`, bottom row, 1st). -/
def db4x4Ex8 : Finset (DbEdge 4 4) :=
  {dbH 0 1, dbV 1 0, dbV 2 0, dbH 2 1, dbH 0 2, dbV 1 2, dbV 2 2, dbH 2 2}
/-- $4 \times 4$ `D&B` penult with `9` tokens (`fig:d&b 3x3`, bottom row, 2nd). -/
def db4x4Ex9 : Finset (DbEdge 4 4) :=
  {dbH 0 1, dbV 1 0, dbV 2 0, dbH 2 1, dbH 0 2, dbV 1 2, dbV 2 2, dbV 3 2, dbV 3 1}
/-- $4 \times 4$ `D&B` penult with `10` tokens (`fig:d&b 3x3`, bottom row, 3rd). -/
def db4x4Ex10 : Finset (DbEdge 4 4) :=
  {dbH 0 1, dbV 1 0, dbV 2 0, dbV 3 0, dbV 2 1, dbH 0 2, dbV 1 2, dbV 2 2, dbV 3 2, dbV 3 1}
/-- $4 \times 4$ `D&B` penult with `11` tokens (`fig:d&b 3x3`, bottom row, 4th). -/
def db4x4Ex11 : Finset (DbEdge 4 4) :=
  {dbV 1 1, dbV 0 0, dbV 1 0, dbV 2 0, dbV 3 0, dbV 2 1, dbH 0 2, dbV 1 2, dbV 2 2, dbV 3 2,
   dbV 3 1}
/-- $4 \times 4$ `D&B` penult with `12` tokens (`fig:d&b 3x3`, bottom row, 5th). -/
def db4x4Ex12 : Finset (DbEdge 4 4) :=
  {dbV 1 1, dbV 0 0, dbV 1 0, dbV 2 0, dbV 3 0, dbV 2 1, dbV 0 2, dbV 0 1, dbV 1 2, dbV 2 2,
   dbV 3 2, dbV 3 1}
/-- $4 \times 4$ `D&B` penult with `13` tokens (`fig:d&b 3x3`, bottom row, 6th). -/
def db4x4Ex13 : Finset (DbEdge 4 4) :=
  {dbV 1 1, dbV 0 0, dbH 0 0, dbH 1 0, dbH 2 0, dbV 3 0, dbV 2 1, dbV 0 2, dbV 0 1, dbV 1 2,
   dbV 2 2, dbV 3 2, dbV 3 1}
/-- $4 \times 4$ `D&B` penult with `14` tokens (`fig:d&b 3x3`, bottom row, 7th). -/
def db4x4Ex14 : Finset (DbEdge 4 4) :=
  {dbV 1 1, dbV 0 0, dbH 0 0, dbH 1 0, dbH 2 0, dbV 3 0, dbV 2 1, dbV 0 2, dbV 0 1, dbH 0 3,
   dbH 1 3, dbH 2 3, dbV 3 2, dbV 3 1}

/-- Token count `8` and penult verification for `db4x4Ex8`. -/
theorem isPenult_db4x4Ex8 : db4x4Ex8.card = 8 ∧ IsPenult (dbDigraph 4 4) db4x4Ex8 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `9` and penult verification for `db4x4Ex9`. -/
theorem isPenult_db4x4Ex9 : db4x4Ex9.card = 9 ∧ IsPenult (dbDigraph 4 4) db4x4Ex9 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `10` and penult verification for `db4x4Ex10`. -/
theorem isPenult_db4x4Ex10 : db4x4Ex10.card = 10 ∧ IsPenult (dbDigraph 4 4) db4x4Ex10 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `11` and penult verification for `db4x4Ex11`. -/
theorem isPenult_db4x4Ex11 : db4x4Ex11.card = 11 ∧ IsPenult (dbDigraph 4 4) db4x4Ex11 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `12` and penult verification for `db4x4Ex12`. -/
theorem isPenult_db4x4Ex12 : db4x4Ex12.card = 12 ∧ IsPenult (dbDigraph 4 4) db4x4Ex12 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `13` and penult verification for `db4x4Ex13`. -/
theorem isPenult_db4x4Ex13 : db4x4Ex13.card = 13 ∧ IsPenult (dbDigraph 4 4) db4x4Ex13 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)
/-- Token count `14` and penult verification for `db4x4Ex14`. -/
theorem isPenult_db4x4Ex14 : db4x4Ex14.card = 14 ∧ IsPenult (dbDigraph 4 4) db4x4Ex14 := by
  exact mk_dbPenult (by omega) (by omega) (by decide) (by decide)

/-- A penult for `D&B` on a $4 \times 4$ dot grid exists for every token count `k ∈ [8, 14]`. -/
theorem exists_isPenult_dbDigraph_four {k : ℕ} (hk1 : 8 ≤ k) (hk2 : k ≤ 14) :
    ∃ S : Finset (DbEdge 4 4), S.card = k ∧ IsPenult (dbDigraph 4 4) S := by
  interval_cases k
  exacts [⟨_, isPenult_db4x4Ex8⟩, ⟨_, isPenult_db4x4Ex9⟩, ⟨_, isPenult_db4x4Ex10⟩,
    ⟨_, isPenult_db4x4Ex11⟩, ⟨_, isPenult_db4x4Ex12⟩, ⟨_, isPenult_db4x4Ex13⟩,
    ⟨_, isPenult_db4x4Ex14⟩]

end DotsAndBoxes

/-! ### 2. Transfinite Mate-in-$\alpha$ -/

section MateIn
universe u
variable {V : Type*}

/-- Transfinite **mate-in-`α`** classification of losing positions in an impartial normal-play game
digraph `G`: `s` is mate-in-`0` iff `G.IsSink s`, and for `0 < α`, `s` is mate-in-`α` iff every
option of `s` has an option that is mate-in-`γ` for some `γ < α` while `s` is not mate-in-`β` for
any `β < α`. -/
def IsMateIn (G : Digraph V) : Ordinal.{u} → V → Prop :=
  WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) fun α ih s ↦
    (α = 0 ∧ G.IsSink s) ∨ (0 < α ∧
      (∀ t : V, G.Adj s t → ∃ u : V, G.Adj t u ∧ ∃ (γ : Ordinal.{u}) (hγ : γ < α), ih γ hγ u) ∧
      ∀ (β : Ordinal.{u}) (hβ : β < α), ¬ ih β hβ s)

private lemma isMateIn_step (G : Digraph V) (α : Ordinal.{u}) (s : V) :
    IsMateIn G α s ↔ (α = 0 ∧ G.IsSink s) ∨ (0 < α ∧
      (∀ t : V, G.Adj s t → ∃ u : V, G.Adj t u ∧ ∃ γ < α, IsMateIn G γ u) ∧
        ∀ β < α, ¬ IsMateIn G β s) := by
  conv_lhs => rw [IsMateIn, WellFounded.fix_eq]
  simp only [exists_prop]; exact .rfl

/-- A position is mate-in-`0` if and only if it is terminal (`G.IsSink s`). -/
@[simp, grind =] theorem isMateIn_zero_iff {G : Digraph V} {s : V} :
    IsMateIn G (0 : Ordinal.{u}) s ↔ G.IsSink s := by rw [isMateIn_step]; simp

/-- For `0 < α`, `s` is mate-in-`α` iff every option has an option that is mate-in-`γ` (`γ < α`)
and `s` is not mate-in-`β` for any `β < α`. -/
theorem isMateIn_pos_iff {G : Digraph V} {α : Ordinal.{u}} (hα : 0 < α) {s : V} :
    IsMateIn G α s ↔
      (∀ t : V, G.Adj s t → ∃ u : V, G.Adj t u ∧ ∃ γ < α, IsMateIn G γ u) ∧
        ∀ β < α, ¬ IsMateIn G β s := by rw [isMateIn_step]; simp [hα, hα.ne']

/-- Uniform recursive characterization of `IsMateIn G α s` valid for all ordinals `α`. -/
theorem isMateIn_iff {G : Digraph V} {α : Ordinal.{u}} {s : V} :
    IsMateIn G α s ↔
      (∀ t : V, G.Adj s t → ∃ u : V, G.Adj t u ∧ ∃ γ < α, IsMateIn G γ u) ∧
        ∀ β < α, ¬ IsMateIn G β s := by
  rcases eq_zero_or_pos α with rfl | hα
  · rw [isMateIn_zero_iff, Digraph.isSink_iff]; simp
  · exact isMateIn_pos_iff hα

/-- The mate-in ordinal of a position is unique whenever it exists. -/
theorem IsMateIn.unique {G : Digraph V} {α β : Ordinal.{u}} {s : V}
    (hα : IsMateIn G α s) (hβ : IsMateIn G β s) : α = β := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact ((isMateIn_iff.mp hβ).2 α hlt hα).elim
  · rfl
  · exact ((isMateIn_iff.mp hα).2 β hgt hβ).elim

/-- Digraph isomorphisms preserve and reflect `IsMateIn` at every ordinal `α`. -/
theorem isMateIn_iso_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {α : Ordinal.{u}} {s : V} : IsMateIn H α (φ s) ↔ IsMateIn G α s := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦
    ∀ v : V, IsMateIn H x (φ v) ↔ IsMateIn G x v) α (fun x ih v ↦ ?_) s
  rw [isMateIn_iff, isMateIn_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t hvt ↦ ?_, fun β hβ hG ↦ h2 β hβ ((ih β hβ v).mpr hG)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun t' hvt' ↦ ?_, fun β hβ hH ↦ h2 β hβ ((ih β hβ v).mp hH)⟩⟩
  · obtain ⟨u', htu', γ, hγ, hu'⟩ := h1 (φ t) (φ.map_rel_iff.mpr hvt)
    obtain ⟨u, rfl⟩ := φ.surjective u'
    exact ⟨u, φ.map_rel_iff.mp htu', γ, hγ, (ih γ hγ u).mp hu'⟩
  · obtain ⟨t, rfl⟩ := φ.surjective t'
    obtain ⟨u, htu, γ, hγ, hu⟩ := h1 t (φ.map_rel_iff.mp hvt')
    exact ⟨φ u, φ.map_rel_iff.mpr htu, γ, hγ, (ih γ hγ u).mpr hu⟩

/-- Penults are precisely those positions that are mate-in-`1`. -/
theorem isMateIn_one_iff_isPenult {G : Digraph V} {s : V} :
    IsMateIn G (1 : Ordinal.{u}) s ↔ IsPenult G s := by
  rw [isMateIn_pos_iff zero_lt_one, isPenult_iff, and_comm]
  refine and_congr ⟨fun h hs ↦ h 0 zero_lt_one (isMateIn_zero_iff.mpr hs),
    fun hns β hβ ↦ by rwa [Order.lt_one_iff.mp hβ, isMateIn_zero_iff]⟩
      (forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_)
  rw [isUlt_iff_exists_adj_isSink]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun ⟨γ, hγ, hu⟩ ↦ by rwa [Order.lt_one_iff.mp hγ, isMateIn_zero_iff] at hu,
      fun hu ↦ ⟨0, zero_lt_one, isMateIn_zero_iff.mpr hu⟩⟩

/-- Successor-ordinal characterization of `IsMateIn G (α + 1) s`. -/
theorem isMateIn_add_one_iff {G : Digraph V} {α : Ordinal.{u}} {s : V} :
    IsMateIn G (α + 1) s ↔
      (∀ t : V, G.Adj s t → ∃ u : V, G.Adj t u ∧ ∃ γ ≤ α, IsMateIn G γ u) ∧
        ∃ t₀ : V, G.Adj s t₀ ∧ ∀ u : V, G.Adj t₀ u → ∀ γ < α, ¬ IsMateIn G γ u := by
  rw [isMateIn_iff]; simp only [Order.lt_add_one_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, t₀, hst₀, ht₀⟩ ↦ ⟨h1, fun β hβα hβs ↦ ?_⟩⟩
  · by_contra! hall; exact h2 α le_rfl (isMateIn_iff.mpr ⟨hall, fun β hβ ↦ h2 β hβ.le⟩)
  · obtain ⟨u, ht₀u, γ, hγβ, hγu⟩ := (isMateIn_iff.mp hβs).1 t₀ hst₀
    exact ht₀ u ht₀u γ (hγβ.trans_le hβα) hγu

/-- Every mate-in-`α` position in a well-founded impartial game digraph is a P-position. -/
theorem IsMateIn.isPPosition {G : Digraph V} (hwf : WellFounded (flip G.Adj)) {α : Ordinal.{u}}
    {s : V} (hs : IsMateIn G α s) : G.IsPPosition hwf s := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦
    ∀ v : V, IsMateIn G x v → G.IsPPosition hwf v) α (fun x ih v hv ↦ ?_) s hs
  refine Digraph.isPPosition_iff_forall_isNPosition.mpr fun t hvt ↦ ?_
  obtain ⟨u, htu, γ, hγ, hu⟩ := (isMateIn_iff.mp hv).1 t hvt
  exact Digraph.isNPosition_iff.mpr ⟨u, htu, ih γ hγ u hu⟩

/-- In a well-founded out-locally finite impartial game digraph, `s` is mate-in-`k` (`k : ℕ`) iff
`G.remoteness hwf hfin s = 2 * k`. -/
theorem isMateIn_nat_iff_remoteness_eq_two_mul {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (k : ℕ) (s : V) :
    IsMateIn G (k : Ordinal.{u}) s ↔ G.remoteness hwf hfin s = 2 * k := by
  refine Nat.strongRecOn k (fun n ih v ↦ ?_) s
  cases n with
  | zero => simp [isMateIn_zero_iff, Digraph.remoteness_eq_zero_iff_isSink]
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, isMateIn_add_one_iff]
    have hoddOf (hvP : G.IsPPosition hwf v) : ∀ t, G.Adj v t → Odd (G.remoteness hwf hfin t) :=
      fun t hvt ↦ Digraph.isNPosition_iff_odd_remoteness.mp
        (Digraph.isPPosition_iff_forall_isNPosition.mp hvP t hvt)
    refine ⟨fun ⟨h1, t₀, hvt₀, ht₀⟩ ↦ ?_, fun hrem ↦ ?_⟩
    · have hvP := IsMateIn.isPPosition hwf
        ((isMateIn_add_one_iff (α := (m : Ordinal.{u}))).mpr ⟨h1, t₀, hvt₀, ht₀⟩)
      obtain ⟨u₀, ht₀u₀, ⟨j₀, hj₀_eq⟩, hu₀_opt⟩ := Digraph.exists_adj_even_remoteness_add_one
        (hfin := hfin) (Digraph.isPPosition_iff_forall_isNPosition.mp hvP t₀ hvt₀)
      have hj₀_ge : m ≤ j₀ := by_contra fun hlt ↦ ht₀ u₀ ht₀u₀ j₀
        (Nat.cast_lt.mpr (Nat.lt_of_not_le hlt))
        ((ih j₀ (Nat.lt_succ_of_lt (Nat.lt_of_not_le hlt)) u₀).mpr (by omega))
      have hlo := Digraph.succ_remoteness_le_of_isPPosition (hfin := hfin) hvP hvt₀
      obtain ⟨t₁, hvt₁, ht₁_eq⟩ := Digraph.exists_adj_remoteness_add_one_of_forall_odd
        (hwf := hwf) (hfin := hfin) (fun hs ↦ hs t₀ hvt₀) (hoddOf hvP)
      obtain ⟨u₁, ht₁u₁, γ, hγ, hu₁⟩ := h1 t₁ hvt₁
      obtain ⟨j₁, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγ
      have hj₁_le : j₁ ≤ m := Nat.cast_le.mp hγ
      have hu₁_rem := (ih j₁ (Nat.lt_succ_of_le hj₁_le) u₁).mp hu₁
      have := Digraph.remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) ht₁u₁
        ⟨j₁, by omega⟩
      omega
    · have hv_ns : ¬ G.IsSink v := fun hs ↦ by
        have := Digraph.remoteness_eq_zero_of_isSink (hwf := hwf) (hfin := hfin) hs; omega
      have hvP := (Digraph.isPPosition_iff_even_remoteness (hwf := hwf) (hfin := hfin) (s := v)).mpr
        ⟨m + 1, by omega⟩
      refine ⟨fun t hvt ↦ ?_, ?_⟩
      · have ht_le := Digraph.succ_remoteness_le_of_isPPosition (hfin := hfin) hvP hvt
        obtain ⟨u, htu, ⟨j, hj_eq⟩, hu_opt⟩ := Digraph.exists_adj_even_remoteness_add_one
          (hfin := hfin) (Digraph.isPPosition_iff_forall_isNPosition.mp hvP t hvt)
        have hj_le : j ≤ m := by omega
        exact ⟨u, htu, j, Nat.cast_le.mpr hj_le, (ih j (Nat.lt_succ_of_le hj_le) u).mpr (by omega)⟩
      · obtain ⟨t₀, hvt₀, ht₀_eq⟩ := Digraph.exists_adj_remoteness_add_one_of_forall_odd
          (hwf := hwf) (hfin := hfin) hv_ns (hoddOf hvP)
        refine ⟨t₀, hvt₀, fun u ht₀u γ hγ hγu ↦ ?_⟩
        obtain ⟨j, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγ.le
        have hj_lt : j < m := Nat.cast_lt.mp hγ
        have hu_rem := (ih j (Nat.lt_succ_of_lt hj_lt) u).mp hγu
        have := Digraph.remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) ht₀u
          ⟨j, by omega⟩
        omega

end MateIn

/-! ### 3. Concrete Mate-in-$n$ Examples: Subtract $\{1,2,3\}$, Wythoff's Game, and Nim -/

section Subtract123
universe u

/-- Impartial game digraph of $\textsc{subtract}\{1,2,3\}$ on `ℕ`. -/
def subtractDigraph : Digraph ℕ where
  Adj a b := b + 1 = a ∨ b + 2 = a ∨ b + 3 = a

/-- Adjacency characterization for `subtractDigraph`. -/
@[simp, grind =] theorem subtractDigraph_adj_iff {a b : ℕ} :
    subtractDigraph.Adj a b ↔ b + 1 = a ∨ b + 2 = a ∨ b + 3 = a := by rfl

/-- Reverse adjacency in `subtractDigraph` is well-founded. -/
theorem wellFounded_flip_subtractDigraph : WellFounded (flip subtractDigraph.Adj) := by
  exact Digraph.wellFounded_flip_of_measure (f := id) fun {_ _} h ↦ by
    rcases subtractDigraph_adj_iff.mp h <;> dsimp <;> omega

/-- A position `a` in $\textsc{subtract}\{1,2,3\}$ is a P-position iff `4 ∣ a`. -/
theorem isPPosition_subtractDigraph_iff (a : ℕ) :
    subtractDigraph.IsPPosition wellFounded_flip_subtractDigraph a ↔ 4 ∣ a := by
  refine Nat.strongRecOn a fun k ih ↦ ?_
  rw [Digraph.isPPosition_iff]
  refine ⟨fun h ↦ by_contra fun hndvd ↦ h (k - k % 4) (by rw [subtractDigraph_adj_iff]; omega)
    ((ih (k - k % 4) (by omega)).mpr ⟨k / 4, by omega⟩), fun ⟨q, hq⟩ b hadj hbP ↦ ?_⟩
  subst hq
  obtain ⟨r, rfl⟩ := (ih b (by rcases subtractDigraph_adj_iff.mp hadj <;> omega)).mp hbP
  rcases subtractDigraph_adj_iff.mp hadj <;> omega

/-- In $\textsc{subtract}\{1,2,3\}$, position `4 * n` is mate-in-`n`. -/
theorem isMateIn_subtract_four_mul (n : ℕ) :
    IsMateIn subtractDigraph (n : Ordinal.{u}) (4 * n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, isMateIn_zero_iff, Digraph.isSink_iff]
    intro b hb; rcases subtractDigraph_adj_iff.mp hb <;> omega
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, isMateIn_add_one_iff]
    refine ⟨fun t ht ↦ ⟨4 * m, by rw [subtractDigraph_adj_iff] at ht ⊢; omega, m, le_rfl, ih⟩,
      4 * m + 3, by rw [subtractDigraph_adj_iff]; omega, fun u hu γ hγ hγu ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (isPPosition_subtractDigraph_iff u).mp
      (IsMateIn.isPPosition wellFounded_flip_subtractDigraph hγu)
    obtain rfl : q = m := by rw [subtractDigraph_adj_iff] at hu; omega
    exact hγ.ne (IsMateIn.unique hγu ih)

end Subtract123

section Wythoff
universe u

/-- Impartial game digraph of **Wythoff's game** on `ℕ × ℕ`. -/
def wythoffDigraph : Digraph (ℕ × ℕ) where
  Adj p q := (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
    (∃ d : ℕ, 0 < d ∧ q.1 + d = p.1 ∧ q.2 + d = p.2)

/-- Adjacency characterization for `wythoffDigraph`. -/
@[simp, grind =] theorem wythoffDigraph_adj_iff {p q : ℕ × ℕ} :
    wythoffDigraph.Adj p q ↔ (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
      (∃ d : ℕ, 0 < d ∧ q.1 + d = p.1 ∧ q.2 + d = p.2) := by rfl

/-- Reverse adjacency in `wythoffDigraph` is well-founded. -/
theorem wellFounded_flip_wythoffDigraph : WellFounded (flip wythoffDigraph.Adj) := by
  exact Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) fun {_ _} h ↦ by
    rcases wythoffDigraph_adj_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega

/-- Pile-swapping automorphism `(a, b) ↦ (b, a)` of `wythoffDigraph`. -/
def wythoffSwapIso : wythoffDigraph.Iso wythoffDigraph where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := by simp [wythoffDigraph_adj_iff]; tauto

/-- Lower Beatty coordinate `⌊k φ⌋` of the `k`-th Wythoff P-position. -/
noncomputable def wythoffLower (k : ℕ) : ℕ := ⌊(k : ℝ) * Real.goldenRatio⌋₊

/-- Upper Beatty coordinate `⌊k φ⌋ + k` of the `k`-th Wythoff P-position. -/
noncomputable def wythoffUpper (k : ℕ) : ℕ := wythoffLower k + k

@[simp, grind =] theorem wythoffLower_zero : wythoffLower 0 = 0 := by simp [wythoffLower]
@[simp, grind =] theorem wythoffUpper_zero : wythoffUpper 0 = 0 := by simp [wythoffUpper]

private lemma wythoffLower_succ_pos (k : ℕ) : wythoffLower k < wythoffLower (k + 1) := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hfl : (wythoffLower k : ℝ) ≤ (k : ℝ) * Real.goldenRatio :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le)
  exact (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)

/-- `wythoffLower` is strictly increasing. -/
theorem wythoffLower_strictMono : StrictMono wythoffLower := by
  exact strictMono_nat_of_lt_succ wythoffLower_succ_pos

/-- `wythoffUpper` is strictly increasing. -/
theorem wythoffUpper_strictMono : StrictMono wythoffUpper := by
  exact strictMono_nat_of_lt_succ fun k ↦ by
    have := wythoffLower_succ_pos k; dsimp [wythoffUpper]; omega

private lemma holderConjugate_goldenRatio :
    Real.goldenRatio.HolderConjugate (Real.goldenRatio + 1) := by
  rw [Real.holderConjugate_iff]; refine ⟨Real.one_lt_goldenRatio, ?_⟩
  set φ := Real.goldenRatio
  have h1 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have h2 : φ + 1 ≠ 0 := (add_pos Real.goldenRatio_pos zero_lt_one).ne'
  rw [inv_add_inv h1 h2, div_eq_one_iff_eq (mul_ne_zero h1 h2)]
  calc φ + (φ + 1) = (φ + 1) + φ := add_comm _ _
    _ = φ ^ 2 + φ := by rw [Real.goldenRatio_sq]
    _ = φ * (φ + 1) := by rw [sq, mul_add, mul_one]

private lemma coe_wythoffLower_eq_beattySeq (k : ℕ) :
    (wythoffLower k : ℤ) = beattySeq Real.goldenRatio k := by
  rw [wythoffLower, Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k)
    Real.goldenRatio_pos.le)]; rfl

private lemma coe_wythoffUpper_eq_beattySeq (k : ℕ) :
    (wythoffUpper k : ℤ) = beattySeq (Real.goldenRatio + 1) k := by
  rw [wythoffUpper, Nat.cast_add, coe_wythoffLower_eq_beattySeq]
  change ⌊(k : ℝ) * Real.goldenRatio⌋ + (k : ℤ) = ⌊(k : ℝ) * (Real.goldenRatio + 1)⌋
  rw [mul_add, mul_one, ← Int.floor_add_intCast]; rfl

open scoped symmDiff in
/-- **Beatty Partition for Wythoff's Game**: every positive natural number appears either as
`wythoffLower k` (`k > 0`) or as `wythoffUpper k` (`k > 0`), and never as both. -/
theorem wythoff_beatty_partition (n : ℕ) (hn : 0 < n) :
    ((∃ k > 0, wythoffLower k = n) ∧ ∀ j > 0, wythoffUpper j ≠ n) ∨
      ((∃ k > 0, wythoffUpper k = n) ∧ ∀ j > 0, wythoffLower j ≠ n) := by
  have hmem : (n : ℤ) ∈ {m : ℤ | 0 < m} := Set.mem_ofPred_eq.mpr (by exact_mod_cast hn)
  rw [← Real.goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos holderConjugate_goldenRatio,
    Set.mem_symmDiff] at hmem
  have hiff (r : ℝ) (f : ℕ → ℕ) (hf : ∀ k : ℕ, (f k : ℤ) = beattySeq r k) :
      (n : ℤ) ∈ {beattySeq r k | k > 0} ↔ ∃ k > 0, f k = n :=
    ⟨fun ⟨k, hk, hkn⟩ ↦ by
      lift k to ℕ using hk.le
      exact ⟨k, by exact_mod_cast hk, by exact_mod_cast (hf k).trans hkn⟩,
     fun ⟨k, hk, hkn⟩ ↦ ⟨k, by exact_mod_cast hk, hkn ▸ (hf k).symm⟩⟩
  rw [hiff _ _ coe_wythoffLower_eq_beattySeq, hiff _ _ coe_wythoffUpper_eq_beattySeq,
    not_exists, not_exists] at hmem
  exact hmem.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h1, fun j hj hjeq ↦ h2 j ⟨hj, hjeq⟩⟩)
    (fun ⟨h1, h2⟩ ↦ .inr ⟨h1, fun j hj hjeq ↦ h2 j ⟨hj, hjeq⟩⟩)

private lemma wythoffLower_eq_wythoffUpper_iff {i j : ℕ} :
    wythoffLower i = wythoffUpper j ↔ i = 0 ∧ j = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hi0, hj0⟩ ↦ by subst hi0 hj0; simp⟩
  rcases eq_zero_or_pos i with rfl | hi
  · refine ⟨rfl, by_contra fun hj ↦ ?_⟩
    have := wythoffUpper_strictMono (Nat.pos_of_ne_zero hj)
    rw [wythoffLower_zero] at h; rw [wythoffUpper_zero] at this; omega
  · have hli_pos : 0 < wythoffLower i := by
      have := wythoffLower_strictMono hi; rwa [wythoffLower_zero] at this
    rcases eq_zero_or_pos j with rfl | hj
    · rw [wythoffUpper_zero] at h; omega
    · rcases wythoff_beatty_partition (wythoffLower i) hli_pos with ⟨-, hnoU⟩ | ⟨-, hnoL⟩
      · exact (hnoU j hj h.symm).elim
      · exact (hnoL i hi rfl).elim

private def IsWythoffPair (p : ℕ × ℕ) : Prop :=
  ∃ k : ℕ, p = (wythoffLower k, wythoffUpper k) ∨ p = (wythoffUpper k, wythoffLower k)

private lemma not_isWythoffPair_of_adj {k : ℕ} {q : ℕ × ℕ}
    (hq : wythoffDigraph.Adj (wythoffLower k, wythoffUpper k) q) : ¬ IsWythoffPair q := by
  rintro ⟨j, hj | hj⟩ <;> rw [hj] at hq
  · rcases wythoffDigraph_adj_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · exact h1.ne (congrArg wythoffLower (wythoffUpper_strictMono.injective h2))
    · exact h2.ne (congrArg wythoffUpper (wythoffLower_strictMono.injective h1))
    · obtain rfl : j = k := by simp only [wythoffUpper] at h2; omega
      omega
  · rcases wythoffDigraph_adj_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := wythoffLower_eq_wythoffUpper_iff.mp h2; simp at h1
    · obtain ⟨rfl, rfl⟩ := wythoffLower_eq_wythoffUpper_iff.mp h1.symm; simp at h2
    · simp only [wythoffUpper] at h1 h2; obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
      omega

private lemma exists_adj_wythoffPair_of_not_isWythoffPair {p : ℕ × ℕ} (hp : ¬ IsWythoffPair p) :
    ∃ (j : ℕ) (u : ℕ × ℕ), wythoffDigraph.Adj p u ∧
      (u = (wythoffLower j, wythoffUpper j) ∨ u = (wythoffUpper j, wythoffLower j)) ∧
      wythoffLower j ≤ min p.1 p.2 := by
  wlog hle : p.1 ≤ p.2 generalizing p
  · have hp' : ¬ IsWythoffPair p.swap := fun ⟨j, hj⟩ ↦ hp ⟨j, hj.elim
      (fun h ↦ .inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      (fun h ↦ .inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))⟩
    obtain ⟨j, u, hadj, hu, hmin⟩ := this hp' (Nat.le_of_not_le hle)
    exact ⟨j, u.swap, wythoffSwapIso.map_rel_iff.mp hadj,
      hu.elim (fun h ↦ .inr (by rw [h]; rfl)) (fun h ↦ .inl (by rw [h]; rfl)),
      by simpa [min_comm] using hmin⟩
  rw [min_eq_left hle]; set d := p.2 - p.1
  rcases lt_trichotomy (wythoffLower d) p.1 with hlt | heq | hgt
  · exact ⟨d, (wythoffLower d, wythoffUpper d), wythoffDigraph_adj_iff.mpr (.inr (.inr
      ⟨p.1 - wythoffLower d, by omega, by omega, by dsimp [wythoffUpper]; omega⟩)), .inl rfl,
      hlt.le⟩
  · exact (hp ⟨d, .inl (Prod.ext heq.symm (by dsimp [wythoffUpper]; omega))⟩).elim
  · rcases eq_zero_or_pos p.1 with hp10 | hp1_pos
    · have hp2_pos : 0 < p.2 := by_contra fun h0 ↦ hp ⟨0, .inl (Prod.ext
        (by rw [wythoffLower_zero]; omega) (by rw [wythoffUpper_zero]; omega))⟩
      exact ⟨0, (0, 0), wythoffDigraph_adj_iff.mpr (.inr (.inl ⟨hp10.symm, hp2_pos⟩)),
        .inl (by simp), by simp⟩
    · rcases wythoff_beatty_partition p.1 hp1_pos with ⟨⟨i, _, hi⟩, _⟩ | ⟨⟨i, _, hi⟩, _⟩
      · have hid : i < d := wythoffLower_strictMono.lt_iff_lt.mp (hi ▸ hgt)
        exact ⟨i, (wythoffLower i, wythoffUpper i), wythoffDigraph_adj_iff.mpr
          (.inr (.inl ⟨hi, by dsimp [wythoffUpper]; omega⟩)), .inl rfl, hi.le⟩
      · exact ⟨i, (wythoffUpper i, wythoffLower i), wythoffDigraph_adj_iff.mpr
          (.inr (.inl ⟨hi, by dsimp [wythoffUpper] at hi; omega⟩)), .inr rfl,
          by dsimp [wythoffUpper] at hi; omega⟩

/-- **Wythoff's Theorem**: `p` is a P-position of `wythoffDigraph` iff `p = (⌊k φ⌋, ⌊k φ⌋ + k)`
or `(⌊k φ⌋ + k, ⌊k φ⌋)` for some `k : ℕ`. -/
theorem isPPosition_wythoffDigraph_iff (p : ℕ × ℕ) :
    wythoffDigraph.IsPPosition wellFounded_flip_wythoffDigraph p ↔
      ∃ k : ℕ, p = (wythoffLower k, wythoffUpper k) ∨ p = (wythoffUpper k, wythoffLower k) := by
  induction p using wellFounded_flip_wythoffDigraph.induction with
  | h p ih =>
    by_cases hp : IsWythoffPair p
    · refine iff_of_true (Digraph.isPPosition_iff.mpr fun q hpq hPq ↦ ?_) hp
      have hnq : ¬ IsWythoffPair q := by
        rcases hp with ⟨k, rfl | rfl⟩
        · exact not_isWythoffPair_of_adj hpq
        · exact fun ⟨j, hj⟩ ↦ not_isWythoffPair_of_adj (wythoffSwapIso.map_rel_iff.mpr hpq)
            ⟨j, hj.elim (fun h ↦ .inr (by rw [h]; rfl)) (fun h ↦ .inl (by rw [h]; rfl))⟩
      exact hnq ((ih q hpq).mp hPq)
    · obtain ⟨j, u, hpu, hu, -⟩ := exists_adj_wythoffPair_of_not_isWythoffPair hp
      exact iff_of_false (fun hPp ↦ Digraph.isPPosition_iff.mp hPp u hpu ((ih u hpu).mpr ⟨j, hu⟩))
        hp

/-- From `(wythoffLower m, wythoffUpper (m + 1))`, `(wythoffLower m, wythoffUpper m)` is the unique
P-position option (`main.tex` line 981). -/
theorem wythoff_unique_winning_response (m : ℕ) (u : ℕ × ℕ) :
    (wythoffDigraph.Adj (wythoffLower m, wythoffUpper (m + 1)) u ∧
      wythoffDigraph.IsPPosition wellFounded_flip_wythoffDigraph u) ↔
        u = (wythoffLower m, wythoffUpper m) := by
  refine ⟨fun ⟨hadj, huP⟩ ↦ ?_, fun h ↦ h ▸ ⟨wythoffDigraph_adj_iff.mpr
    (.inr (.inl ⟨rfl, wythoffUpper_strictMono (Nat.lt_succ_self m)⟩)),
    (isPPosition_wythoffDigraph_iff _).mpr ⟨m, .inl rfl⟩⟩⟩
  obtain ⟨j, rfl | rfl⟩ := (isPPosition_wythoffDigraph_iff u).mp huP
  · rcases wythoffDigraph_adj_iff.mp hadj with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨d, hd, h1, h2⟩
    · exact ((wythoffUpper_strictMono (Nat.lt_succ_of_le
        (wythoffLower_strictMono.lt_iff_lt.mp h1).le)).ne h2).elim
    · rw [wythoffLower_strictMono.injective h1]
    · have := wythoffLower_strictMono.lt_iff_lt.mp (by omega : wythoffLower j < wythoffLower m)
      have := wythoffLower_succ_pos m; dsimp [wythoffUpper] at h2; omega
  · rcases wythoffDigraph_adj_iff.mp hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨d, hd, h1, h2⟩
    · have ⟨_, hm⟩ := wythoffLower_eq_wythoffUpper_iff.mp h2; omega
    · obtain ⟨rfl, rfl⟩ := wythoffLower_eq_wythoffUpper_iff.mp h1.symm; simp
    · have := wythoffLower_succ_pos m; dsimp [wythoffUpper] at h1 h2; omega

/-- In **Wythoff's game**, `(wythoffLower k, wythoffUpper k)` is mate-in-`k`. -/
theorem isMateIn_wythoff (k : ℕ) :
    IsMateIn wythoffDigraph (k : Ordinal.{u}) (wythoffLower k, wythoffUpper k) := by
  refine Nat.strongRecOn k fun n ih ↦ ?_
  cases n with
  | zero =>
    rw [Nat.cast_zero, wythoffLower_zero, wythoffUpper_zero, isMateIn_zero_iff, Digraph.isSink_iff]
    intro q hq; rcases wythoffDigraph_adj_iff.mp hq with ⟨_, -⟩ | ⟨-, _⟩ | ⟨_, _, _, -⟩ <;> omega
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, isMateIn_add_one_iff]
    refine ⟨fun t ht ↦ ?_, (wythoffLower m, wythoffUpper (m + 1)),
      wythoffDigraph_adj_iff.mpr (.inl ⟨wythoffLower_strictMono (Nat.lt_succ_self m), rfl⟩),
      fun u hu γ hγ hγu ↦ ?_⟩
    · obtain ⟨j, u, htu, hu, hmin⟩ :=
        exists_adj_wythoffPair_of_not_isWythoffPair (not_isWythoffPair_of_adj ht)
      have hj_lt : j < m + 1 := by
        by_contra hge
        have ht1_le : t.1 ≤ wythoffLower (m + 1) := by
          rcases wythoffDigraph_adj_iff.mp ht with ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, _, _, -⟩ <;> omega
        obtain rfl : j = m + 1 := le_antisymm (wythoffLower_strictMono.le_iff_le.mp
          (hmin.trans ((min_le_left _ _).trans ht1_le))) (by omega)
        have ht1_eq : t.1 = wythoffLower (m + 1) :=
          le_antisymm ht1_le (hmin.trans (min_le_left _ _))
        have ht2_lt : t.2 < wythoffUpper (m + 1) := by
          rcases wythoffDigraph_adj_iff.mp ht with ⟨_, -⟩ | ⟨-, _⟩ | ⟨_, _, _, -⟩ <;> omega
        have htu_le : max u.1 u.2 ≤ max t.1 t.2 := by
          rcases wythoffDigraph_adj_iff.mp htu with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega
        rcases hu with rfl | rfl <;> dsimp [wythoffUpper] at ht2_lt htu_le <;> omega
      have hMateU : IsMateIn wythoffDigraph (j : Ordinal.{u}) u := hu.elim
        (fun h ↦ h ▸ ih j hj_lt) fun h ↦ h ▸ (isMateIn_iso_iff wythoffSwapIso
          (s := (wythoffLower j, wythoffUpper j))).mpr (ih j hj_lt)
      exact ⟨u, htu, j, Nat.cast_le.mpr (Nat.le_of_lt_succ hj_lt), hMateU⟩
    · obtain rfl := (wythoff_unique_winning_response m u).mp
        ⟨hu, IsMateIn.isPPosition wellFounded_flip_wythoffDigraph hγu⟩
      exact hγ.ne (IsMateIn.unique hγu (ih m (Nat.lt_succ_self m)))

end Wythoff

section Nim
universe u

/-- Impartial game digraph of **Nim** on finite pile lists `List ℕ`. -/
def nimDigraph : Digraph (List ℕ) where
  Adj a b := ∃ (i : Fin a.length) (v : ℕ), v < a[i] ∧ b = a.set i v

/-- Adjacency characterization for `nimDigraph`. -/
@[simp, grind =] theorem nimDigraph_adj_iff {a b : List ℕ} :
    nimDigraph.Adj a b ↔ ∃ (i : Fin a.length) (v : ℕ), v < a[i] ∧ b = a.set i v := by rfl

/-- Bitwise XOR sum (`nim-sum`) of a list of Nim pile sizes. -/
def nimSum (a : List ℕ) : ℕ := a.foldr (· ^^^ ·) 0

@[simp, grind =] theorem nimSum_nil : nimSum [] = 0 := by rfl
@[simp, grind =] theorem nimSum_cons (x : ℕ) (xs : List ℕ) :
    nimSum (x :: xs) = x ^^^ nimSum xs := by rfl

private lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b :=
  Nat.eq_of_testBit_eq fun k ↦ by
    have hk := congrArg (fun n ↦ n.testBit k) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hk
    revert hk; cases a.testBit k <;> cases b.testBit k <;> decide

private lemma xor_comm (a b : ℕ) : a ^^^ b = b ^^^ a :=
  Nat.eq_of_testBit_eq fun k ↦ by
    simp only [Nat.testBit_xor]; cases a.testBit k <;> cases b.testBit k <;> rfl

private lemma xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b :=
  Nat.eq_of_testBit_eq fun k ↦ by
    simp only [Nat.testBit_xor]; cases a.testBit k <;> cases b.testBit k <;> rfl

private lemma xor_cancel_mid (a b : ℕ) : (a ^^^ b) ^^^ a = b :=
  Nat.eq_of_testBit_eq fun k ↦ by
    simp only [Nat.testBit_xor]; cases a.testBit k <;> cases b.testBit k <;> rfl

/-- Updating pile `i` of `a` to `v` changes `nimSum a` by XORing with `a[i] ^^^ v`. -/
theorem nimSum_set (a : List ℕ) (i : Fin a.length) (v : ℕ) :
    nimSum (a.set i v) = nimSum a ^^^ a[i] ^^^ v := by
  induction a with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.set_cons_zero, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
        nimSum_cons]
      exact Nat.eq_of_testBit_eq fun k ↦ by
        simp only [Nat.testBit_xor]
        cases x.testBit k <;> cases (nimSum xs).testBit k <;> cases v.testBit k <;> rfl
    | succ j =>
      simp only [List.set_cons_succ, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        nimSum_cons, ih j]
      exact Nat.eq_of_testBit_eq fun k ↦ by
        simp only [Nat.testBit_xor]
        cases x.testBit k <;> cases (nimSum xs).testBit k <;> cases xs[j.1].testBit k <;>
          cases v.testBit k <;> rfl

private lemma sum_set_add (a : List ℕ) (i : Fin a.length) (v : ℕ) (hv : v ≤ a[i]) :
    (a.set i v).sum + (a[i] - v) = a.sum := by
  induction a with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.set_cons_zero, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
        List.sum_cons] at hv ⊢; omega
    | succ j =>
      simp only [List.set_cons_succ, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.sum_cons] at hv ⊢
      have := ih j hv; simp only [Fin.getElem_fin] at this; omega

/-- Reverse adjacency in `nimDigraph` is well-founded. -/
theorem wellFounded_flip_nimDigraph : WellFounded (flip nimDigraph.Adj) := by
  exact Digraph.wellFounded_flip_of_measure (f := List.sum) fun {a _} ⟨i, v, hv, hset⟩ ↦ by
    subst hset; have := sum_set_add a i v hv.le; omega

/-- Parity of `nimSum a` matches the parity of `a.sum`. -/
theorem even_nimSum_iff (a : List ℕ) : Even (nimSum a) ↔ Even a.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [Nat.even_xor, Nat.even_add, ih]

private lemma exists_getElem_testBit_of_nimSum {a : List ℕ} {d : ℕ}
    (hd : (nimSum a).testBit d = true) : ∃ i : Fin a.length, a[i].testBit d = true := by
  induction a with
  | nil => simp at hd
  | cons x xs ih =>
    rw [nimSum_cons, Nat.testBit_xor] at hd
    cases hx : x.testBit d
    · rw [hx] at hd; obtain ⟨j, hj⟩ := ih (by simpa using hd); exact ⟨j.succ, hj⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, hx⟩

private lemma exists_adj_nimSum_eq_zero {b : List ℕ} (hb : nimSum b ≠ 0) :
    ∃ c : List ℕ, nimDigraph.Adj b c ∧ nimSum c = 0 := by
  obtain ⟨d, hd, hd_hi⟩ := Nat.exists_most_significant_bit hb
  obtain ⟨i, hi⟩ := exists_getElem_testBit_of_nimSum hd
  refine ⟨b.set i (b[i] ^^^ nimSum b), nimDigraph_adj_iff.mpr ⟨i, b[i] ^^^ nimSum b, ?_, rfl⟩, ?_⟩
  · refine Nat.lt_of_testBit d (by rw [Nat.testBit_xor, hi, hd]; rfl) hi fun j hj ↦ ?_
    rw [Nat.testBit_xor, hd_hi j hj]; cases b[i].testBit j <;> rfl
  · rw [nimSum_set]; exact Nat.eq_of_testBit_eq fun k ↦ by
      simp only [Nat.testBit_xor, Nat.zero_testBit]
      cases (nimSum b).testBit k <;> cases b[i].testBit k <;> rfl

/-- **Bouton's Characterization on `nimDigraph`**: `a` is a P-position iff `nimSum a = 0`. -/
theorem isPPosition_nimDigraph_iff (a : List ℕ) :
    nimDigraph.IsPPosition wellFounded_flip_nimDigraph a ↔ nimSum a = 0 := by
  induction a using wellFounded_flip_nimDigraph.induction with
  | h a ih =>
    by_cases ha : nimSum a = 0
    · refine iff_of_true (Digraph.isPPosition_iff.mpr fun b hab hPb ↦ ?_) ha
      obtain ⟨i, v, hv, rfl⟩ := nimDigraph_adj_iff.mp hab
      have h0 := (ih _ hab).mp hPb; rw [nimSum_set, ha, Nat.zero_xor] at h0
      exact hv.ne (eq_of_xor_eq_zero h0).symm
    · obtain ⟨c, hac, hc0⟩ := exists_adj_nimSum_eq_zero ha
      exact iff_of_false (fun hPa ↦ Digraph.isPPosition_iff.mp hPa c hac ((ih c hac).mpr hc0)) ha

private lemma lowest_bit_sub_one_props {d x : ℕ} (hlo : ∀ r < d, x.testBit r = false)
    (hd : x.testBit d = true) :
    0 < x ∧ (x - 1).testBit d = false ∧ x ^^^ (x - 1) = 2 ^ (d + 1) - 1 := by
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd, ?_⟩
  induction d generalizing x with
  | zero =>
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd
    have hodd : Odd x := Nat.odd_iff.mpr (by rw [Nat.testBit_zero] at hd; simpa using hd)
    have hev : Even (x - 1) := by obtain ⟨q, rfl⟩ := hodd; exact ⟨q, by omega⟩
    have h1 : (x - 1) ^^^ 1 = x := by rw [Nat.xor_one_of_even hev]; omega
    exact ⟨by obtain ⟨q, hq⟩ := hev; rw [hq, ← two_mul, Nat.testBit_zero]; simp,
      (congrArg (· ^^^ (x - 1)) h1.symm).trans (xor_cancel_mid _ _)⟩
  | succ k ih =>
    have hx0 : x.testBit 0 = false := hlo 0 (Nat.zero_lt_succ k)
    have hev : Even x := Nat.even_iff.mpr (by_contra fun h1 ↦ by
      have hm : x % 2 = 1 := by omega
      rw [Nat.testBit_zero, hm] at hx0; simp at hx0)
    let y := x / 2
    have hxy : x = Nat.bit false y := by
      rw [Nat.bit_false]; obtain ⟨q, rfl⟩ := hev; dsimp [y]; omega
    have hy_lo : ∀ r < k, y.testBit r = false := fun r hr ↦ by
      have h := hlo (r + 1) (Nat.succ_lt_succ hr); rwa [hxy, Nat.testBit_bit_succ] at h
    have hy_d : y.testBit k = true := by rwa [hxy, Nat.testBit_bit_succ] at hd
    obtain ⟨hy_sub_d, hy_xor⟩ := ih hy_lo hy_d
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun hy0 ↦ by simp [hy0] at hy_d
    have hx_sub : x - 1 = Nat.bit true (y - 1) := by
      rw [hxy, Nat.bit_false, Nat.bit_true]; dsimp only; omega
    refine ⟨by rw [hx_sub, Nat.testBit_bit_succ]; exact hy_sub_d, ?_⟩
    rw [hx_sub, hxy, Nat.xor_bit, hy_xor]
    change Nat.bit true (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1
    rw [Nat.bit_true, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) from pow_succ' 2 (k + 1)]; dsimp only
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega

/-- Every losing (**Nim**-sum `0`) position of **Nim** with `2 * n` total tokens is mate-in-`n`
(`main.tex` line 982). -/
theorem isMateIn_nim_of_nimSum_eq_zero {a : List ℕ} {n : ℕ} (hnim : nimSum a = 0)
    (hsum : a.sum = 2 * n) : IsMateIn nimDigraph (n : Ordinal.{u}) a := by
  refine Nat.strongRecOn n (fun k ih xs hxs_nim hxs_sum ↦ ?_) a hnim hsum
  cases k with
  | zero =>
    rw [Nat.cast_zero, isMateIn_zero_iff, Digraph.isSink_iff]
    rintro b ⟨i, v, hv, -⟩
    simp only [Fin.getElem_fin] at hv; have := List.le_sum_of_mem (List.getElem_mem i.2); omega
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, isMateIn_add_one_iff]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · obtain ⟨i, v, hv, hset⟩ := nimDigraph_adj_iff.mp ht
      have ht_nim : nimSum t ≠ 0 := by
        rw [hset, nimSum_set, hxs_nim, Nat.zero_xor]
        exact fun h0 ↦ hv.ne (eq_of_xor_eq_zero h0).symm
      obtain ⟨u, htu, hu_nim⟩ := exists_adj_nimSum_eq_zero ht_nim
      have ht_sum : t.sum < xs.sum := by subst hset; have := sum_set_add xs i v hv.le; omega
      have hu_sum : u.sum < t.sum := by
        obtain ⟨j, w, hw, rfl⟩ := nimDigraph_adj_iff.mp htu; have := sum_set_add t j w hw.le; omega
      obtain ⟨r, hr⟩ := (even_nimSum_iff u).mp (hu_nim ▸ Even.zero)
      exact ⟨u, htu, r, Nat.cast_le.mpr (by omega),
        ih r (Nat.lt_succ_of_le (by omega)) u hu_nim (by omega)⟩
    · classical
      have hex_bit : ∃ d : ℕ, ∃ i : Fin xs.length, xs[i].testBit d = true := by
        have ⟨i, hi⟩ : ∃ i : Fin xs.length, 0 < xs[i] := by_contra fun h ↦ by
          have h0 : xs.sum = 0 := List.sum_eq_zero_iff.mpr fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
            exact Nat.eq_zero_of_not_pos fun hp ↦ h ⟨⟨i, hi⟩, hp⟩
          omega
        obtain ⟨d, hd, -⟩ := Nat.exists_most_significant_bit hi.ne'; exact ⟨d, i, hd⟩
      let d₀ := Nat.find hex_bit
      obtain ⟨i₀, hi₀_d⟩ : ∃ i : Fin xs.length, xs[i].testBit d₀ = true := Nat.find_spec hex_bit
      have hlo_all : ∀ (j : Fin xs.length), ∀ r < d₀, xs[j].testBit r = false := fun j r hr ↦
        by_contra fun htr ↦ Nat.find_min hex_bit hr ⟨j, Bool.eq_true_of_not_eq_false htr⟩
      obtain ⟨hi₀_pos, hi₀_sub_d, hi₀_xor⟩ := lowest_bit_sub_one_props (hlo_all i₀) hi₀_d
      let t₀ := xs.set i₀ (xs[i₀] - 1)
      have ht₀_nim : nimSum t₀ = 2 ^ (d₀ + 1) - 1 := by
        rw [nimSum_set, hxs_nim, Nat.zero_xor, hi₀_xor]
      have ht₀_sum : t₀.sum = 2 * m + 1 := by
        have h1 := sum_set_add xs i₀ (xs[i₀] - 1) (Nat.sub_le _ _)
        simp only [t₀, Fin.getElem_fin] at h1 hi₀_pos ⊢; omega
      refine ⟨t₀, nimDigraph_adj_iff.mpr ⟨i₀, xs[i₀] - 1, by omega, rfl⟩, fun u ht₀u γ hγ hγu ↦ ?_⟩
      have hu_nim : nimSum u = 0 :=
        (isPPosition_nimDigraph_iff u).mp (IsMateIn.isPPosition wellFounded_flip_nimDigraph hγu)
      obtain ⟨j, v, hv_lt, hset_u⟩ := nimDigraph_adj_iff.mp ht₀u
      have hv_eq : v = t₀[j] ^^^ (2 ^ (d₀ + 1) - 1) := by
        have h0 := hu_nim; rw [hset_u, nimSum_set, ht₀_nim] at h0
        exact (eq_of_xor_eq_zero h0).symm.trans (xor_comm _ _)
      have hmask_d : (2 ^ (d₀ + 1) - 1).testBit d₀ = true := by
        rw [← hi₀_xor, Nat.testBit_xor, hi₀_d, hi₀_sub_d]; rfl
      have hmask_hi : ∀ r > d₀, (2 ^ (d₀ + 1) - 1).testBit r = false := fun r hr ↦
        Nat.testBit_eq_false_of_lt ((Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one).trans_le
          (Nat.pow_le_pow_right (by omega) hr))
      have htj_d : t₀[j].testBit d₀ = true := by_contra fun hfalse ↦ by
        have hf := Bool.eq_false_iff.mpr hfalse
        have : t₀[j] < v := Nat.lt_of_testBit d₀ hf
          (by rw [hv_eq, Nat.testBit_xor, hf, hmask_d]; rfl) fun r hr ↦ by
            rw [hv_eq, Nat.testBit_xor, hmask_hi r hr]; cases t₀[j].testBit r <;> rfl
        omega
      let j' : Fin xs.length := ⟨j.1, by simpa [t₀] using j.2⟩
      have hj_ne : j' ≠ i₀ := fun heq ↦ by
        have hji : j.1 = i₀.1 := congrArg Fin.val heq
        have hget : t₀[j] = xs[i₀] - 1 := by simp [t₀, hji]
        rw [hget, hi₀_sub_d] at htj_d; exact Bool.false_ne_true htj_d
      have htj_eq : t₀[j] = xs[j'] := by
        simp [t₀, j', List.getElem_set_ne fun h ↦ hj_ne (Fin.ext h.symm)]
      obtain ⟨hxsj_pos, -, hxsj_xor⟩ := lowest_bit_sub_one_props (hlo_all j') (htj_eq ▸ htj_d)
      have hv_forced : v = t₀[j] - 1 := by rw [hv_eq, htj_eq, ← hxsj_xor, xor_cancel_left]
      have hu_sum : u.sum = 2 * m := by
        subst hset_u; have := sum_set_add t₀ j v hv_lt.le; have : 0 < t₀[j] := htj_eq ▸ hxsj_pos
        omega
      exact hγ.ne (IsMateIn.unique hγu (ih m (Nat.lt_succ_self m) u hu_nim hu_sum))

end Nim

/-! ### 4. Partizan Penults and the Formal-Birthday-3 Penult $\{\{\emptyset, \{\emptyset\}\}\}$ -/

section PartizanAndBirthday
universe u

/-- A pre-game `x = {L | R}` is a **left-penult** (`main.tex` line 992) if `R` is nonempty and
every Right option `{A | B}` of `x` admits a terminal (`0`-like) Left option in `A`. -/
def IsLeftPenult (x : SetTheory.PGame.{u}) : Prop :=
  Nonempty x.RightMoves ∧ ∀ j : x.RightMoves, ∃ i : (x.moveRight j).LeftMoves,
    IsEmpty ((x.moveRight j).moveLeft i).LeftMoves ∧
      IsEmpty ((x.moveRight j).moveLeft i).RightMoves

/-- A pre-game `x = {L | R}` is a **right-penult** (`main.tex` line 993) if `L` is nonempty and
every Left option `{A | B}` of `x` admits a terminal (`0`-like) Right option in `B`. -/
def IsRightPenult (x : SetTheory.PGame.{u}) : Prop :=
  Nonempty x.LeftMoves ∧ ∀ i : x.LeftMoves, ∃ j : (x.moveLeft i).RightMoves,
    IsEmpty ((x.moveLeft i).moveRight j).LeftMoves ∧
      IsEmpty ((x.moveLeft i).moveRight j).RightMoves

/-- A partizan pre-game `x` is a **penult** (`main.tex` line 994) if it is both a left-penult and a
right-penult. -/
def IsPartizanPenult (x : SetTheory.PGame.{u}) : Prop := IsLeftPenult x ∧ IsRightPenult x

/-- Negation swaps left-penults and right-penults: `IsLeftPenult (-x) ↔ IsRightPenult x`. -/
@[simp, grind =] theorem isLeftPenult_neg_iff {x : SetTheory.PGame.{u}} :
    IsLeftPenult (-x) ↔ IsRightPenult x := by
  dsimp only [IsLeftPenult, IsRightPenult]
  refine and_congr x.toRightMovesNeg.nonempty_congr ?_
  rw [SetTheory.PGame.forall_rightMoves_neg]
  refine forall_congr' fun i ↦ ?_
  rw [SetTheory.PGame.moveRight_neg, SetTheory.PGame.exists_leftMoves_neg]
  refine exists_congr fun j ↦ ?_
  rw [SetTheory.PGame.moveLeft_neg]
  exact (and_congr SetTheory.PGame.toLeftMovesNeg.isEmpty_congr
    SetTheory.PGame.toRightMovesNeg.isEmpty_congr).trans and_comm

/-- Negation swaps right-penults and left-penults: `IsRightPenult (-x) ↔ IsLeftPenult x`. -/
@[simp, grind =] theorem isRightPenult_neg_iff {x : SetTheory.PGame.{u}} :
    IsRightPenult (-x) ↔ IsLeftPenult x := by rw [← isLeftPenult_neg_iff, neg_neg]

/-- Negation preserves partizan penults. -/
@[simp, grind =] theorem isPartizanPenult_neg_iff {x : SetTheory.PGame.{u}} :
    IsPartizanPenult (-x) ↔ IsPartizanPenult x := by
  dsimp only [IsPartizanPenult]; rw [isLeftPenult_neg_iff, isRightPenult_neg_iff, and_comm]

/-- Structural relabellings preserve and reflect `IsLeftPenult`. -/
theorem isLeftPenult_relabelling_iff {x y : SetTheory.PGame.{u}}
    (r : SetTheory.PGame.Relabelling x y) : IsLeftPenult x ↔ IsLeftPenult y := by
  dsimp only [IsLeftPenult]
  refine and_congr r.equivRight.nonempty_congr ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨i, _, _⟩ := h (r.equivRight.symm j)
    let r₁ := r.moveRight j; let r₂ := r₁.moveLeft i
    exact ⟨r₁.equivLeft i, r₂.equivLeft.symm.isEmpty, r₂.equivRight.symm.isEmpty⟩
  · obtain ⟨i, _, _⟩ := h (r.equivRight j)
    let r₁ := r.moveRightSymm j; let r₂ := r₁.moveLeftSymm i
    exact ⟨r₁.equivLeft.symm i, r₂.equivLeft.isEmpty, r₂.equivRight.isEmpty⟩

/-- For any pre-game `x` structurally symmetric under negation (`Relabelling (-x) x`), every
left-penult is a partizan penult. -/
theorem isPartizanPenult_of_isLeftPenult_impartial {x : SetTheory.PGame.{u}}
    (r : SetTheory.PGame.Relabelling (-x) x) (hL : IsLeftPenult x) : IsPartizanPenult x := by
  exact ⟨hL, isLeftPenult_neg_iff.mp ((isLeftPenult_relabelling_iff r).mpr hL)⟩

/-- Every left-penult satisfies `0 ≤ x` (Left wins playing second). -/
theorem IsLeftPenult.zero_le {x : SetTheory.PGame.{u}} (hx : IsLeftPenult x) : 0 ≤ x := by
  rw [SetTheory.PGame.zero_le_iff]; intro j; obtain ⟨i, _, hR⟩ := hx.2 j
  exact SetTheory.PGame.lf_of_le_moveLeft (i := i)
    (SetTheory.PGame.zero_le_iff.mpr fun k ↦ (hR.false k).elim)

/-- Every partizan penult is Conway-equivalent to `0` (a second-player win). -/
theorem IsPartizanPenult.equiv_zero {x : SetTheory.PGame.{u}} (hx : IsPartizanPenult x) :
    x.Equiv 0 := by
  exact ⟨by simpa using SetTheory.PGame.neg_le_neg_iff.mpr (isLeftPenult_neg_iff.mpr hx.2).zero_le,
    hx.1.zero_le⟩

/-- The impartial ult `{0, * | 0, *}` representing `{∅, {∅}}` in `SetTheory.PGame.{0}`. -/
def birthdayTwoUlt : SetTheory.PGame.{0} :=
  SetTheory.PGame.mk Bool Bool (Bool.rec 0 SetTheory.PGame.star) (Bool.rec 0 SetTheory.PGame.star)

/-- The impartial penult `{{0, * | 0, *} | {0, * | 0, *}}` representing `{{∅, {∅}}}` in
`SetTheory.PGame.{0}` (`main.tex` line 985). -/
def birthdayThreePenult : SetTheory.PGame.{0} :=
  SetTheory.PGame.mk PUnit PUnit (fun _ ↦ birthdayTwoUlt) (fun _ ↦ birthdayTwoUlt)

/-- `birthdayTwoUlt` is impartial. -/
instance instIsImpartialBirthdayTwoUlt : birthdayTwoUlt.IsImpartial := by
  exact @SetTheory.PGame.IsImpartial.of_symm Bool _ fun b ↦ by
    cases b <;> dsimp only <;> infer_instance

/-- `birthdayThreePenult` is impartial. -/
instance instIsImpartialBirthdayThreePenult : birthdayThreePenult.IsImpartial := by
  exact SetTheory.PGame.IsImpartial.of_symm _

/-- `birthdayTwoUlt` has formal birthday `2`. -/
theorem birthday_birthdayTwoUlt : birthdayTwoUlt.birthday = 2 := by
  have h12 : (1 : Ordinal.{0}) < 2 := by
    rw [← one_add_one_eq_two]; exact Order.lt_add_one_iff.mpr le_rfl
  have h02 : (0 : Ordinal.{0}) < 2 := zero_lt_one.trans h12
  refine le_antisymm (SetTheory.PGame.birthday_le_iff.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩) ?_
  · dsimp only [birthdayTwoUlt, SetTheory.PGame.leftMoves_mk] at b
    cases b <;> simp [birthdayTwoUlt, h02, h12]
  · dsimp only [birthdayTwoUlt, SetTheory.PGame.rightMoves_mk] at b
    cases b <;> simp [birthdayTwoUlt, h02, h12]
  · have hlt := SetTheory.PGame.birthday_moveLeft_lt birthdayTwoUlt true
    rw [(by simp [birthdayTwoUlt] : (birthdayTwoUlt.moveLeft true).birthday = 1)] at hlt
    have hle := Order.add_one_le_iff.mpr hlt; rwa [one_add_one_eq_two] at hle

/-- `birthdayThreePenult` (`{{∅, {∅}}}`) has formal birthday `3` (`main.tex` line 985). -/
theorem birthday_birthdayThreePenult : birthdayThreePenult.birthday = 3 := by
  have h21 : (2 : Ordinal.{0}) + 1 = 3 := by exact_mod_cast (rfl : 2 + 1 = 3)
  have h23 : (2 : Ordinal.{0}) < 3 := h21 ▸ Order.lt_add_one_iff.mpr le_rfl
  refine le_antisymm (SetTheory.PGame.birthday_le_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩) ?_
  · change birthdayTwoUlt.birthday < 3; rwa [birthday_birthdayTwoUlt]
  · change birthdayTwoUlt.birthday < 3; rwa [birthday_birthdayTwoUlt]
  · have hlt := SetTheory.PGame.birthday_moveLeft_lt birthdayThreePenult PUnit.unit
    change birthdayTwoUlt.birthday < _ at hlt; rw [birthday_birthdayTwoUlt] at hlt
    exact h21 ▸ Order.add_one_le_iff.mpr hlt

/-- `birthdayTwoUlt` has Grundy value `2`. -/
theorem grundy_birthdayTwoUlt : birthdayTwoUlt.grundy = 2 := by
  refine SetTheory.PGame.grundy_eq_iff.mpr ⟨fun b ↦ ?_, fun o ho ↦ ?_⟩
  · dsimp only [birthdayTwoUlt, SetTheory.PGame.leftMoves_mk] at b
    cases b <;> simp [birthdayTwoUlt]
  · obtain ⟨n, rfl⟩ := Ordinal.eq_natCast_of_le_natCast
      (by simpa using ho.le : o ≤ ((2 : ℕ) : Ordinal.{0}))
    have hn : n < 2 := Nat.cast_lt.mp (by rwa [Nat.cast_ofNat] : (n : Ordinal.{0}) < ((2 : ℕ) : _))
    interval_cases n <;> [exact ⟨false, by simp [birthdayTwoUlt]⟩;
      exact ⟨true, by simp [birthdayTwoUlt]⟩]

/-- `birthdayThreePenult` has Grundy value (`nim`-value) `0` (`main.tex` line 985). -/
theorem grundy_birthdayThreePenult : birthdayThreePenult.grundy = 0 := by
  refine SetTheory.PGame.grundy_eq_iff.mpr ⟨fun _ ↦ ?_, fun _ hb ↦ (hb.not_ge zero_le).elim⟩
  change birthdayTwoUlt.grundy ≠ 0; rw [grundy_birthdayTwoUlt]; exact two_ne_zero

/-- `birthdayThreePenult` is a partizan penult (`IsPartizanPenult`). -/
theorem isPartizanPenult_birthdayThreePenult : IsPartizanPenult birthdayThreePenult := by
  have h2 : -birthdayTwoUlt = birthdayTwoUlt := by
    simp only [birthdayTwoUlt, SetTheory.PGame.neg_mk]; congr <;> funext b <;> cases b <;> simp
  have hr : SetTheory.PGame.Relabelling (-birthdayThreePenult) birthdayThreePenult := by
    rw [show -birthdayThreePenult = birthdayThreePenult by simp [birthdayThreePenult, h2]]
    exact SetTheory.PGame.Relabelling.refl _
  exact isPartizanPenult_of_isLeftPenult_impartial hr
    ⟨⟨PUnit.unit⟩, fun _ ↦ ⟨false, inferInstanceAs (IsEmpty PEmpty),
      inferInstanceAs (IsEmpty PEmpty)⟩⟩

/-- Game digraph of `SetTheory.PGame.{u}` under immediate options (`Adj x y ↔ IsOption y x`). -/
def pgameOptionDigraph : Digraph SetTheory.PGame.{u} where
  Adj x y := SetTheory.PGame.IsOption y x

/-- `birthdayThreePenult` is mate-in-`1` (a penult) in `pgameOptionDigraph`, separating mate-in-`1`
from formal birthday `3` (`main.tex` line 985). -/
theorem isMateIn_one_pgameOptionDigraph_birthdayThreePenult :
    IsMateIn pgameOptionDigraph (1 : Ordinal.{0}) birthdayThreePenult := by
  rw [isMateIn_one_iff_isPenult, isPenult_iff]
  refine ⟨fun hs ↦ hs birthdayTwoUlt (.inl ⟨PUnit.unit, rfl⟩), fun t ht ↦ ?_⟩
  obtain rfl : t = birthdayTwoUlt := by rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  refine isUlt_iff_exists_adj_isSink.mpr ⟨0, .inl ⟨false, rfl⟩, ?_⟩
  rintro u (⟨i, _⟩ | ⟨j, _⟩) <;> [exact isEmptyElim i; exact isEmptyElim j]

end PartizanAndBirthday

end Papers.arxiv_2408_01837
