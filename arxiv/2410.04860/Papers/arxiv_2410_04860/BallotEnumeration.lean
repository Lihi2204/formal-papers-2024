module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2410_04860.MotzkinCatalan

/-!
# Ballotlike Paths and General Two-Row Set-Valued Tableaux

This module formalizes the ballotlike path enumeration and general two-row set-valued tableau
bijection of `arXiv:2410.04860`:
1. Ballotlike paths `BallotlikePath n i` from $(0, 0)$ to $(n, i)$ with neither umber steps at
   height $0$ nor denim steps before the first down step, together with their decomposition into
   down-step-free paths (`ballotENoDown n i`, $e_{n,i}$) and paths with at least one down step
   (`ballotFWithDown n i`, $f_{n,i}$).
2. Binomial closed form for $e_{n,i}$, last-step recurrences for $f_{n,i}$, closed forms
   `ballotFWithDown_eq_genBinom` and `ballotFWithDown_eq_natIntBinom`, and total ballotlike path
   counts `card_ballotlikePath_eq_genBinom` and `card_ballotlikePath_eq_natIntBinom`.
3. General two-row bijection `betaBallotEquiv` and disjoint-union equivalence
   `twoRowBallotSigmaEquiv` enumerating $\bigsqcup_{2b + k - i = n} \mathrm{SYT}^{+k}(b, b - i)$,
   the $(n, i) = (4, 2)$ specialization of size $6$, and the column-sum identities
   $\sum_{i=0}^n e_{n,i} = 2^{n-1}$ and $\sum_{i=0}^n f_{n,i} = \binom{2n-2}{n-1} - 2^{n-2}$.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
`\label{BallotThm}` and `\label{Thm13}`, lines 484–592).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open TauCeti

/-! ### Ballotlike paths and decomposition into $e_{n,i}$ and $f_{n,i}$ -/

/-- A ballotlike lattice path from $(0, 0)$ to $(n, i)$ staying weakly above the $x$-axis and
having neither umber horizontal steps at height $0$ nor denim horizontal steps before the first
down step. -/
@[ext]
structure BallotlikePath (n i : ℕ) where
  /-- Underlying list of $n$ bicolored steps. -/
  toList : List BicoloredStep
  /-- The path has length $n$. -/
  length_eq : toList.length = n
  /-- Every prefix has nonnegative height. -/
  nonneg : IsNonnegPath toList
  /-- The path terminates at height $i$. -/
  end_height : prefixHeight toList n = i
  /-- No umber horizontal steps occur at height $0$. -/
  no_umber_zero : NoUmberAtZero toList
  /-- No denim horizontal steps occur before the first down step. -/
  no_denim_before_down : NoDenimBeforeFirstDown toList

instance instCoeBallotlikePath (n i : ℕ) : CoeOut (BallotlikePath n i) (List BicoloredStep) :=
  ⟨BallotlikePath.toList⟩

instance instDecidableEqBallotlikePath (n i : ℕ) : DecidableEq (BallotlikePath n i) :=
  fun P Q ↦ decidable_of_iff (P.toList = Q.toList) BallotlikePath.ext_iff.symm

instance instFintypeBallotlikePath (n i : ℕ) : Fintype (BallotlikePath n i) :=
  @Fintype.ofEquiv _ _
    (fintypeOfListSubtype n fun w ↦
      IsNonnegPath w ∧ prefixHeight w n = i ∧ NoUmberAtZero w ∧ NoDenimBeforeFirstDown w)
    ⟨fun w ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2⟩,
     fun P ↦
       ⟨P.toList, P.length_eq, P.nonneg, P.end_height, P.no_umber_zero, P.no_denim_before_down⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Cast a ballotlike path along an equality of lengths. -/
def BallotlikePath.castLen {m n i : ℕ} (h : m = n) (P : BallotlikePath m i) :
    BallotlikePath n i :=
  ⟨P.toList, h ▸ P.length_eq, P.nonneg, by subst h; exact P.end_height, P.no_umber_zero,
    P.no_denim_before_down⟩

@[simp] theorem BallotlikePath.toList_castLen {m n i : ℕ} (h : m = n) (P : BallotlikePath m i) :
    (P.castLen h).toList = P.toList := by rfl

/-- Canonical equivalence between birestricted Motzkin paths `Motz12Path n` and ballotlike paths
ending at height $0$. -/
def motz12EquivBallotZero (n : ℕ) : Motz12Path n ≃ BallotlikePath n 0 where
  toFun P := ⟨P.toList, P.length_eq, P.nonneg, by simpa using P.end_zero, P.no_umber_zero,
    P.no_denim_before_down⟩
  invFun Q := ⟨Q.toList, Q.length_eq, Q.nonneg, by simpa using Q.end_height, Q.no_umber_zero,
    Q.no_denim_before_down⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For every `P : BallotlikePath n i`, `upCount P - downCount P = i`. -/
theorem BallotlikePath.upCount_sub_downCount {n i : ℕ} (P : BallotlikePath n i) :
    (upCount P.toList : ℤ) - (downCount P.toList : ℤ) = i := by
  have h := P.end_height; rwa [prefixHeight_of_length_le P.length_eq.le] at h

/-- There are no ballotlike paths from $(0, 0)$ to $(n, i)$ when $n < i$. -/
theorem isEmpty_ballotlikePath_of_lt {n i : ℕ} (h : n < i) : IsEmpty (BallotlikePath n i) :=
  ⟨fun P ↦ by
    have h1 := P.upCount_sub_downCount
    have h2 := upCount_add_downCount_add_horizCount P.toList
    rw [P.length_eq] at h2; omega⟩

@[simp] theorem card_ballotlikePath_of_lt {n i : ℕ} (h : n < i) :
    Fintype.card (BallotlikePath n i) = 0 := by
  have := isEmpty_ballotlikePath_of_lt h; exact Fintype.card_eq_zero

/-- Number $e_{n,i}$ of ballotlike paths from $(0, 0)$ to $(n, i)$ having no down steps `D`. -/
def ballotENoDown (n i : ℕ) : ℕ :=
  (Finset.univ.filter fun P : BallotlikePath n i ↦ downCount P.toList = 0).card

/-- Number $f_{n,i}$ of ballotlike paths from $(0, 0)$ to $(n, i)$ having at least one down step
`D`. -/
def ballotFWithDown (n i : ℕ) : ℕ :=
  (Finset.univ.filter fun P : BallotlikePath n i ↦ 0 < downCount P.toList).card

theorem ballotENoDown_def (n i : ℕ) :
    ballotENoDown n i =
      (Finset.univ.filter fun P : BallotlikePath n i ↦ downCount P.toList = 0).card := by rfl

theorem ballotFWithDown_def (n i : ℕ) :
    ballotFWithDown n i =
      (Finset.univ.filter fun P : BallotlikePath n i ↦ 0 < downCount P.toList).card := by rfl

/-- Partition of ballotlike paths into those without and with a down step:
$|\mathrm{Bal}^*(n, i)| = e_{n,i} + f_{n,i}$. -/
theorem card_ballotlikePath_eq_add (n i : ℕ) :
    Fintype.card (BallotlikePath n i) = ballotENoDown n i + ballotFWithDown n i := by
  have hnot : (Finset.univ.filter fun P : BallotlikePath n i ↦ ¬ downCount P.toList = 0) =
      Finset.univ.filter fun P : BallotlikePath n i ↦ 0 < downCount P.toList := by
    ext P; simp [Nat.pos_iff_ne_zero]
  rw [ballotENoDown_def, ballotFWithDown_def, ← hnot, Finset.card_filter_add_card_filter_not,
    Finset.card_univ]

theorem ballotENoDown_eq_zero_of_lt {n i : ℕ} (h : n < i) : ballotENoDown n i = 0 := by
  have hsum := card_ballotlikePath_eq_add n i; rw [card_ballotlikePath_of_lt h] at hsum; omega

theorem ballotFWithDown_eq_zero_of_lt {n i : ℕ} (h : n < i) : ballotFWithDown n i = 0 := by
  have hsum := card_ballotlikePath_eq_add n i; rw [card_ballotlikePath_of_lt h] at hsum; omega

@[simp] theorem ballotFWithDown_self (n : ℕ) : ballotFWithDown n n = 0 := by
  rw [ballotFWithDown_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hpos
  have h1 := P.upCount_sub_downCount
  have h2 := upCount_add_downCount_add_horizCount P.toList
  rw [P.length_eq] at h2; omega

theorem ballotFWithDown_zero_zero : ballotFWithDown 0 0 = 0 := ballotFWithDown_self 0

@[simp] theorem ballotENoDown_zero_zero : ballotENoDown 0 0 = 1 := by
  have : Unique (BallotlikePath 0 0) :=
    { default := ⟨[], rfl, isNonnegPath_nil, by simp, noUmberAtZero_nil,
        noDenimBeforeFirstDown_nil⟩
      uniq := fun P ↦ BallotlikePath.ext (List.eq_nil_of_length_eq_zero P.length_eq) }
  have hc : Fintype.card (BallotlikePath 0 0) = 1 := Fintype.card_unique
  have hsum := card_ballotlikePath_eq_add 0 0
  rw [hc, ballotFWithDown_zero_zero] at hsum; omega

@[simp] theorem ballotFWithDown_one_zero : ballotFWithDown 1 0 = 0 := by
  have hc : Fintype.card (BallotlikePath 1 0) = 0 := by
    rw [← Fintype.card_congr (motz12EquivBallotZero 1), card_motz12Path_one]
  have hsum := card_ballotlikePath_eq_add 1 0; omega

/-- For $n \ge 1$, there are no down-step-free ballotlike paths ending at height $0$
($e_{n,0} = 0$). -/
theorem ballotENoDown_pos_zero {n : ℕ} (hn : 1 ≤ n) : ballotENoDown n 0 = 0 := by
  rw [ballotENoDown_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hdown0
  have hup0 : upCount P.toList = 0 := by have h := P.upCount_sub_downCount; omega
  have hlen : 0 < P.toList.length := by rw [P.length_eq]; omega
  cases hs : P.toList[0]
  · have hc : 0 < P.toList.count .U := List.count_pos_iff.mpr (hs ▸ List.getElem_mem hlen)
    rw [← upCount_def] at hc; omega
  · have hc : 0 < P.toList.count .D := List.count_pos_iff.mpr (hs ▸ List.getElem_mem hlen)
    rw [← downCount_def] at hc; omega
  · have hu := noUmberAtZero_iff.mp P.no_umber_zero ⟨0, hlen⟩ hs; simp at hu
  · obtain ⟨i, hi, -⟩ := noDenimBeforeFirstDown_iff.mp P.no_denim_before_down ⟨0, hlen⟩ hs
    exact Nat.not_lt_zero i.1 hi

private lemma ballotENoDown_one_one : ballotENoDown 1 1 = 1 := by
  have : Unique (BallotlikePath 1 1) :=
    { default :=
        { toList := [.U]
          length_eq := rfl
          nonneg := isNonnegPath_iff.mpr fun j hj ↦ by
            rcases j with _ | _ | j <;> simp at hj ⊢
          end_height := by simp
          no_umber_zero := noUmberAtZero_iff.mpr fun ⟨j, hj⟩ h ↦ by
            rcases j with _ | j <;> simp at hj h
          no_denim_before_down := noDenimBeforeFirstDown_iff.mpr fun ⟨j, hj⟩ h ↦ by
            rcases j with _ | j <;> simp at hj h }
      uniq := fun P ↦ by
        rcases hp : P.toList with _ | ⟨s, _ | _⟩
        · have hl := P.length_eq; simp [hp] at hl
        · have he := P.end_height; rw [hp] at he
          cases s <;> simp at he
          exact BallotlikePath.ext hp
        · have hl := P.length_eq; simp [hp] at hl }
  have hc : Fintype.card (BallotlikePath 1 1) = 1 := Fintype.card_unique
  have hsum := card_ballotlikePath_eq_add 1 1
  rw [hc, ballotFWithDown_self 1] at hsum; omega

private lemma ballotFWithDown_two_zero : ballotFWithDown 2 0 = 1 := by
  have hc : Fintype.card (BallotlikePath 2 0) = 1 := by
    rw [← Fintype.card_congr (motz12EquivBallotZero 2), card_motz12Path 2 le_rfl, catalan_one]
  have hsum := card_ballotlikePath_eq_add 2 0
  rw [hc, ballotENoDown_pos_zero (by omega)] at hsum; omega

/-! ### Last-step decomposition and recurrences for $e_{n,i}$ and $f_{n,i}$ -/

private lemma isNonnegPath_snoc {init : List BicoloredStep} {s : BicoloredStep} :
    IsNonnegPath (init ++ [s]) ↔
      IsNonnegPath init ∧ 0 ≤ prefixHeight init init.length + stepDelta s := by
  rw [isNonnegPath_iff, isNonnegPath_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj' := h j (hj.trans (by simp))
      rwa [prefixHeight_append_of_le init [s] hj] at hj'
    · simpa [prefixHeight_append_add init [s] 1] using h (init.length + 1) (by simp)
  · rintro ⟨hinit, hend⟩ j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases le_or_gt j init.length with hjle | hjgt
    · rw [prefixHeight_append_of_le init [s] hjle]; exact hinit j hjle
    · have hjeq : j = init.length + 1 := by omega
      subst hjeq; simpa [prefixHeight_append_add init [s] 1] using hend

private lemma noUmberAtZero_snoc {init : List BicoloredStep} {s : BicoloredStep} :
    NoUmberAtZero (init ++ [s]) ↔
      NoUmberAtZero init ∧ (s = .u → 0 < prefixHeight init init.length) := by
  rw [noUmberAtZero_iff, noUmberAtZero_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun hsu ↦ ?_⟩
    · have hj' := h ⟨j.1, by simp⟩ (by simpa [List.getElem_append_left j.2] using hj)
      rwa [prefixHeight_append_of_le init [s] j.2.le] at hj'
    · have he := h ⟨init.length, by simp⟩ (by simp [hsu])
      rwa [prefixHeight_append_of_le init [s] le_rfl] at he
  · rintro ⟨hinit, hs⟩ ⟨j, hj⟩ hju
    simp only [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · rw [prefixHeight_append_of_le init [s] hjlt.le]
      exact hinit ⟨j, hjlt⟩ (by simpa [List.getElem_append_left hjlt] using hju)
    · rw [prefixHeight_append_of_le init [s] le_rfl]; exact hs (by simpa using hju)

private lemma noDenimBeforeFirstDown_snoc {init : List BicoloredStep} {s : BicoloredStep} :
    NoDenimBeforeFirstDown (init ++ [s]) ↔
      NoDenimBeforeFirstDown init ∧ (s = .d → 0 < downCount init) := by
  rw [noDenimBeforeFirstDown_iff, noDenimBeforeFirstDown_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun hsd ↦ ?_⟩
    · obtain ⟨i, hij, hiD⟩ := h ⟨j.1, by simp⟩
        (by simpa [List.getElem_append_left j.2] using hj)
      have hilt : i.1 < init.length := lt_trans hij j.2
      exact ⟨⟨i.1, hilt⟩, hij, by simpa [List.getElem_append_left hilt] using hiD⟩
    · obtain ⟨i, hi, hiD⟩ := h ⟨init.length, by simp⟩ (by simp [hsd])
      have hilt : i.1 < init.length := hi
      have hmem : BicoloredStep.D ∈ init := by
        have hg : init[i.1]'hilt = .D := by simpa [List.getElem_append_left hilt] using hiD
        exact hg ▸ List.getElem_mem hilt
      rw [downCount_def]; exact List.count_pos_iff.mpr hmem
  · rintro ⟨hinit, hs⟩ ⟨j, hj⟩ hjd
    simp only [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · obtain ⟨i, hij, hiD⟩ := hinit ⟨j, hjlt⟩
        (by simpa [List.getElem_append_left hjlt] using hjd)
      exact ⟨⟨i.1, by simp⟩, hij, by simpa [List.getElem_append_left i.2] using hiD⟩
    · have hpos : 0 < init.count .D := by rw [← downCount_def]; exact hs (by simpa using hjd)
      obtain ⟨i, hilt, hiD⟩ := List.getElem_of_mem (List.count_pos_iff.mp hpos)
      exact ⟨⟨i, by simp; omega⟩, hilt, by simpa [List.getElem_append_left hilt] using hiD⟩

private def ballotInit {m i : ℕ} (P : BallotlikePath (m + 1) i) :
    {init : List BicoloredStep //
      init.length = m ∧ IsNonnegPath init ∧ NoUmberAtZero init ∧ NoDenimBeforeFirstDown init} :=
  have hne : P.toList ≠ [] := fun h0 ↦ by have hl := P.length_eq; simp [h0] at hl
  let init := P.toList.dropLast
  let s := P.toList.getLast hne
  have hsplit : init ++ [s] = P.toList := List.dropLast_append_getLast hne
  ⟨init, by rw [List.length_dropLast, P.length_eq]; omega,
    (isNonnegPath_snoc.mp (hsplit.symm ▸ P.nonneg)).1,
    (noUmberAtZero_snoc.mp (hsplit.symm ▸ P.no_umber_zero)).1,
    (noDenimBeforeFirstDown_snoc.mp (hsplit.symm ▸ P.no_denim_before_down)).1⟩

private def ballotLast {m i : ℕ} (P : BallotlikePath (m + 1) i) : BicoloredStep :=
  P.toList.getLast (fun h0 ↦ by have hl := P.length_eq; simp [h0] at hl)

private lemma ballotInit_append_last {m i : ℕ} (P : BallotlikePath (m + 1) i) :
    (ballotInit P).1 ++ [ballotLast P] = P.toList :=
  List.dropLast_append_getLast _

private lemma ballotInit_end_height {m i : ℕ} (P : BallotlikePath (m + 1) i) :
    prefixHeight (ballotInit P).1 m + stepDelta (ballotLast P) = i := by
  have he := P.end_height
  rw [← ballotInit_append_last P, show m + 1 = (ballotInit P).1.length + 1 by
    rw [(ballotInit P).2.1], prefixHeight_append_add, (ballotInit P).2.1] at he
  simpa using he

private lemma downCount_ballotInit_add {m i : ℕ} (P : BallotlikePath (m + 1) i) :
    downCount P.toList = downCount (ballotInit P).1 + (if ballotLast P = .D then 1 else 0) := by
  rw [← ballotInit_append_last P, downCount_append, downCount_cons, downCount_nil, zero_add]

private def ballotSnoc {m i' i : ℕ} (Q : BallotlikePath m i') (s : BicoloredStep)
    (hht : (i' : ℤ) + stepDelta s = i) (hu : s = .u → 0 < (i' : ℤ))
    (hd : s = .d → 0 < downCount Q.toList) : BallotlikePath (m + 1) i where
  toList := Q.toList ++ [s]
  length_eq := by simp [Q.length_eq]
  nonneg := isNonnegPath_snoc.mpr ⟨Q.nonneg, by rw [Q.length_eq, Q.end_height]; omega⟩
  end_height := by
    rw [show m + 1 = Q.toList.length + 1 by rw [Q.length_eq], prefixHeight_append_add,
      Q.length_eq, Q.end_height]
    simpa using hht
  no_umber_zero := noUmberAtZero_snoc.mpr ⟨Q.no_umber_zero, fun hsu ↦ by
    rw [Q.length_eq, Q.end_height]; exact hu hsu⟩
  no_denim_before_down := noDenimBeforeFirstDown_snoc.mpr ⟨Q.no_denim_before_down, hd⟩

private lemma card_filter_ballotLast_eq {m i i' : ℕ} (s : BicoloredStep)
    (Pcur : BallotlikePath (m + 1) i → Prop) [DecidablePred Pcur]
    (Pprev : BallotlikePath m i' → Prop) [DecidablePred Pprev]
    (hht : (i' : ℤ) + stepDelta s = i)
    (hu : s = .u → 0 < (i' : ℤ))
    (hfwd : ∀ (P : BallotlikePath (m + 1) i), Pcur P → ∀ (hs : ballotLast P = s),
      Pprev ⟨(ballotInit P).1, (ballotInit P).2.1, (ballotInit P).2.2.1, by
        have he := ballotInit_end_height P; rw [hs] at he; omega,
        (ballotInit P).2.2.2.1, (ballotInit P).2.2.2.2⟩)
    (hbwd_d : ∀ Q : BallotlikePath m i', Pprev Q → s = .d → 0 < downCount Q.toList)
    (hbwd : ∀ (Q : BallotlikePath m i') (hQ : Pprev Q),
      Pcur (ballotSnoc Q s hht hu (hbwd_d Q hQ))) :
    ((Finset.univ.filter Pcur).filter fun P ↦ ballotLast P = s).card =
      (Finset.univ.filter Pprev).card := by
  refine Finset.card_bij
    (fun P hP ↦
      have hs : ballotLast P = s := (Finset.mem_filter.mp hP).2
      ⟨(ballotInit P).1, (ballotInit P).2.1, (ballotInit P).2.2.1, by
        have he := ballotInit_end_height P; rw [hs] at he; omega,
        (ballotInit P).2.2.2.1, (ballotInit P).2.2.2.2⟩)
    (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hfwd P (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 (Finset.mem_filter.mp hP).2⟩)
    (fun P₁ hP₁ P₂ hP₂ heq ↦ BallotlikePath.ext (by
      have h1 : (ballotInit P₁).1 = (ballotInit P₂).1 := congrArg BallotlikePath.toList heq
      rw [← ballotInit_append_last P₁, ← ballotInit_append_last P₂, h1,
        (Finset.mem_filter.mp hP₁).2, (Finset.mem_filter.mp hP₂).2]))
    fun Q hQ ↦ by
      have hQp : Pprev Q := (Finset.mem_filter.mp hQ).2
      refine ⟨ballotSnoc Q s hht hu (hbwd_d Q hQp), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd Q hQp⟩, by simp [ballotLast, ballotSnoc]⟩,
        ?_⟩
      ext1; simp [ballotInit, ballotSnoc]

private lemma sum_card_filter_ballotLast {m i : ℕ}
    (S : Finset (BallotlikePath (m + 1) i)) :
    S.card = (S.filter fun P ↦ ballotLast P = .U).card +
      (S.filter fun P ↦ ballotLast P = .D).card +
      (S.filter fun P ↦ ballotLast P = .u).card +
      (S.filter fun P ↦ ballotLast P = .d).card := by
  have hpart : S.card = ∑ s : BicoloredStep, (S.filter fun P ↦ ballotLast P = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P; simp
    · intro s₁ _ s₂ _ hne; refine Finset.disjoint_left.mpr fun P h1 h2 ↦ hne ?_
      rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2]
  rw [hpart]
  change ∑ s ∈ ({.U, .D, .u, .d} : Finset BicoloredStep), _ = _
  simp only [Finset.sum_insert (by decide : BicoloredStep.U ∉ ({.D, .u, .d} : Finset _)),
    Finset.sum_insert (by decide : BicoloredStep.D ∉ ({.u, .d} : Finset _)),
    Finset.sum_insert (by decide : BicoloredStep.u ∉ ({.d} : Finset _)), Finset.sum_singleton]
  omega

private lemma ballotENoDown_succ_pos (m : ℕ) (_hm : 1 ≤ m) {i : ℕ} (hi : 1 ≤ i) :
    ballotENoDown (m + 1) i = ballotENoDown m (i - 1) + ballotENoDown m i := by
  rw [ballotENoDown_def, sum_card_filter_ballotLast]
  have hU : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ downCount P.toList = 0).filter
      fun P ↦ ballotLast P = .U).card = ballotENoDown m (i - 1) :=
    card_filter_ballotLast_eq .U _ _ (by simp; omega) (by simp)
      (fun P hP hs ↦ by
        dsimp only; have hd := downCount_ballotInit_add P
        rw [hP, hs] at hd; simp at hd; exact hd.symm)
      (by simp) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hu : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ downCount P.toList = 0).filter
      fun P ↦ ballotLast P = .u).card = ballotENoDown m i :=
    card_filter_ballotLast_eq .u _ _ (by simp) (fun _ ↦ by omega)
      (fun P hP hs ↦ by
        dsimp only; have hd := downCount_ballotInit_add P
        rw [hP, hs] at hd; simp at hd; exact hd.symm)
      (by simp) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hD : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ downCount P.toList = 0).filter
      fun P ↦ ballotLast P = .D).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hs
    have hd0 : downCount P.toList = 0 := (Finset.mem_filter.mp hP).2
    have hd := downCount_ballotInit_add P; rw [hd0, hs] at hd; simp at hd
  have hd : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ downCount P.toList = 0).filter
      fun P ↦ ballotLast P = .d).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hs
    have hd0 : downCount P.toList = 0 := (Finset.mem_filter.mp hP).2
    have hsplit := ballotInit_append_last P
    have hpos := (noDenimBeforeFirstDown_snoc.mp (hsplit.symm ▸ P.no_denim_before_down)).2 hs
    have hd := downCount_ballotInit_add P; omega
  rw [hU, hD, hu, hd]; omega

/-- Closed form for $e_{n,i}$: for all $n \ge 1$ and $i \ge 1$,
$e_{n,i} = \binom{n - 1}{i - 1}$. -/
theorem ballotENoDown_pos_pos {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    ballotENoDown n i = (n - 1).choose (i - 1) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · rcases eq_or_lt_of_le hi with rfl | higt
      · simpa using ballotENoDown_one_one
      · rw [ballotENoDown_eq_zero_of_lt higt, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [ballotENoDown_succ_pos (m' + 1) (Nat.succ_pos _) hi]
      rcases eq_or_lt_of_le hi with rfl | higt
      · rw [Nat.sub_self, ballotENoDown_pos_zero (Nat.succ_pos _), ih (Nat.succ_pos _) le_rfl]
        simp
      · rw [ih (Nat.succ_pos _) (by omega), ih (Nat.succ_pos _) hi]
        rw [show i - 1 - 1 = i - 2 by omega, show i - 1 = (i - 2) + 1 by omega,
          Nat.add_sub_cancel, ← Nat.choose_succ_succ]
        rfl

/-- Four-term recurrence for $f_{n,i}$ when $n \ge 1$ and $i \ge 1$:
$f_{n,i} = f_{n-1,i-1} + 2 f_{n-1,i} + f_{n-1,i+1} + e_{n-1,i+1}$. -/
theorem ballotFWithDown_rec_pos {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    ballotFWithDown n i =
      ballotFWithDown (n - 1) (i - 1) + 2 * ballotFWithDown (n - 1) i +
        ballotFWithDown (n - 1) (i + 1) + ballotENoDown (n - 1) (i + 1) := by
  rcases n with _ | m; · omega
  simp only [Nat.add_sub_cancel]
  rw [ballotFWithDown_def, sum_card_filter_ballotLast]
  have hU : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .U).card = ballotFWithDown m (i - 1) :=
    card_filter_ballotLast_eq .U _ _ (by simp; omega) (by simp)
      (fun P hP hs ↦ by
        dsimp only; have hd := downCount_ballotInit_add P; rw [hs] at hd; simp at hd; omega)
      (by simp) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hu : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .u).card = ballotFWithDown m i :=
    card_filter_ballotLast_eq .u _ _ (by simp) (fun _ ↦ by omega)
      (fun P hP hs ↦ by
        dsimp only; have hd := downCount_ballotInit_add P; rw [hs] at hd; simp at hd; omega)
      (by simp) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hd : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .d).card = ballotFWithDown m i :=
    card_filter_ballotLast_eq .d _ _ (by simp) (by simp)
      (fun P hP hs ↦ by
        dsimp only; have hd' := downCount_ballotInit_add P; rw [hs] at hd'; simp at hd'; omega)
      (fun _ hQ _ ↦ hQ) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hD : ((Finset.univ.filter fun P : BallotlikePath (m + 1) i ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .D).card = ballotENoDown m (i + 1) + ballotFWithDown m (i + 1) := by
    rw [← card_ballotlikePath_eq_add]
    have huniv : Fintype.card (BallotlikePath m (i + 1)) =
        (Finset.univ.filter fun _ : BallotlikePath m (i + 1) ↦ True).card := by simp
    rw [huniv]
    exact card_filter_ballotLast_eq .D _ _ (by simp) (by simp) (fun _ _ _ ↦ trivial)
      (by simp) (fun _ _ ↦ by simp [ballotSnoc])
  rw [hU, hD, hu, hd]; omega

/-- Boundary recurrence for $f_{n,0}$ when $n \ge 1$:
$f_{n,0} = f_{n-1,0} + f_{n-1,1} + e_{n-1,1}$. -/
theorem ballotFWithDown_rec_zero {n : ℕ} (hn : 1 ≤ n) :
    ballotFWithDown n 0 =
      ballotFWithDown (n - 1) 0 + ballotFWithDown (n - 1) 1 + ballotENoDown (n - 1) 1 := by
  rcases n with _ | m; · omega
  simp only [Nat.add_sub_cancel]
  rw [ballotFWithDown_def, sum_card_filter_ballotLast]
  have hU : ((Finset.univ.filter fun P : BallotlikePath (m + 1) 0 ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .U).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ hs
    have he := ballotInit_end_height P
    have hnn := (ballotInit P).2.2.1.prefixHeight_nonneg m
    rw [hs] at he; simp at he; omega
  have hu : ((Finset.univ.filter fun P : BallotlikePath (m + 1) 0 ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .u).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ hs
    have he := ballotInit_end_height P
    have hsplit := ballotInit_append_last P
    have hpos := (noUmberAtZero_snoc.mp (hsplit.symm ▸ P.no_umber_zero)).2 hs
    rw [(ballotInit P).2.1] at hpos; rw [hs] at he; simp at he; omega
  have hd : ((Finset.univ.filter fun P : BallotlikePath (m + 1) 0 ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .d).card = ballotFWithDown m 0 :=
    card_filter_ballotLast_eq .d _ _ (by simp) (by simp)
      (fun P hP hs ↦ by
        dsimp only; have hd' := downCount_ballotInit_add P; rw [hs] at hd'; simp at hd'; omega)
      (fun _ hQ _ ↦ hQ) (fun Q hQ ↦ by simp [ballotSnoc, hQ])
  have hD : ((Finset.univ.filter fun P : BallotlikePath (m + 1) 0 ↦ 0 < downCount P.toList).filter
      fun P ↦ ballotLast P = .D).card = ballotENoDown m 1 + ballotFWithDown m 1 := by
    rw [← card_ballotlikePath_eq_add]
    have huniv : Fintype.card (BallotlikePath m 1) =
        (Finset.univ.filter fun _ : BallotlikePath m 1 ↦ True).card := by simp
    rw [huniv]
    exact card_filter_ballotLast_eq .D _ _ (by simp) (by simp) (fun _ _ _ ↦ trivial)
      (by simp) (fun _ _ ↦ by simp [ballotSnoc])
  rw [hU, hD, hu, hd]; omega

/-! ### Generalized binomial coefficients, closed forms for $f_{n,i}$, and ballot enumeration -/

/-- Generalized binomial coefficient $\binom{m}{r} \in \mathbb{Q}$ for $m, r \in \mathbb{Z}$,
vanishing when $r < 0$ and coinciding with `Ring.choose (m : ℚ) r.toNat` for $r \ge 0$. -/
noncomputable def genBinom (m r : ℤ) : ℚ :=
  if r < 0 then 0 else Ring.choose (m : ℚ) r.toNat

theorem genBinom_def (m r : ℤ) :
    genBinom m r = if r < 0 then 0 else Ring.choose (m : ℚ) r.toNat := by rfl

@[simp] theorem genBinom_of_neg {m r : ℤ} (hr : r < 0) : genBinom m r = 0 := by
  rw [genBinom_def, ite_eq_left_iff.mpr (absurd hr)]

@[simp] theorem genBinom_zero_right (m : ℤ) : genBinom m 0 = 1 := by simp [genBinom_def]

@[simp] theorem genBinom_one_right (m : ℤ) : genBinom m 1 = m := by simp [genBinom_def]

theorem genBinom_natCast_of_nonneg {m : ℕ} {r : ℤ} (hr : 0 ≤ r) :
    genBinom m r = (m.choose r.toNat : ℚ) := by
  rw [genBinom_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr), Int.cast_natCast,
    Ring.choose_natCast]

/-- Pascal's identity holds unconditionally on `genBinom m r` for all $m, r \in \mathbb{Z}$. -/
theorem genBinom_add_one (m r : ℤ) :
    genBinom (m + 1) r = genBinom m (r - 1) + genBinom m r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [genBinom_of_neg hr, genBinom_of_neg (by omega), genBinom_of_neg hr, add_zero]
  · rw [genBinom_zero_right, genBinom_of_neg (by omega : (0 : ℤ) - 1 < 0), genBinom_zero_right,
      zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    rw [genBinom_def, ite_eq_right_iff.mpr (by omega), genBinom_def,
      ite_eq_right_iff.mpr (by omega), genBinom_def, ite_eq_right_iff.mpr (by omega)]
    rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, show ((k : ℤ) + 1 - 1).toNat = k by omega,
      Int.cast_add, Int.cast_one, Ring.choose_succ_succ]

private lemma genBinom_add_two (m r : ℤ) :
    genBinom (m + 2) r = genBinom m (r - 2) + 2 * genBinom m (r - 1) + genBinom m r := by
  have h1 := genBinom_add_one (m + 1) r
  have h2 := genBinom_add_one m (r - 1)
  have h3 := genBinom_add_one m r
  rw [show m + 2 = m + 1 + 1 by omega, h1, h2, h3, show r - 1 - 1 = r - 2 by omega]; ring

/-- Standard integer binomial coefficient $\binom{m}{r} \in \mathbb{Z}$ for $m \in \mathbb{N}$ and
$r \in \mathbb{Z}$, vanishing when $r < 0$. -/
def natIntBinom (m : ℕ) (r : ℤ) : ℤ :=
  if r < 0 then 0 else (m.choose r.toNat : ℤ)

theorem natIntBinom_def (m : ℕ) (r : ℤ) :
    natIntBinom m r = if r < 0 then 0 else (m.choose r.toNat : ℤ) := by rfl

@[simp] theorem natIntBinom_of_neg {m : ℕ} {r : ℤ} (hr : r < 0) : natIntBinom m r = 0 := by
  rw [natIntBinom_def, ite_eq_left_iff.mpr (absurd hr)]

@[simp] theorem natIntBinom_zero_right (m : ℕ) : natIntBinom m 0 = 1 := by
  simp [natIntBinom_def]

@[simp] theorem cast_natIntBinom (m : ℕ) (r : ℤ) : (natIntBinom m r : ℚ) = genBinom m r := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [natIntBinom_of_neg hr, genBinom_of_neg hr]
  · rw [natIntBinom_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr),
      genBinom_natCast_of_nonneg hr, Int.cast_natCast]

private lemma genBinom_nat_sub_eq_choose (m i : ℕ) :
    genBinom (m : ℤ) ((m : ℤ) - (i : ℤ)) = (m.choose i : ℚ) := by
  rcases le_or_gt i m with him | him
  · rw [genBinom_natCast_of_nonneg (by omega), show ((m : ℤ) - (i : ℤ)).toNat = m - i by omega,
      Nat.choose_symm him]
  · rw [genBinom_of_neg (by omega), Nat.choose_eq_zero_of_lt him, Nat.cast_zero]

/-- Closed form for $f_{n,i}$ over $\mathbb{Q}$ for all $n, i \in \mathbb{N}$:
$f_{n,i} = \binom{2n - 2}{n - i - 1} - \binom{2n - 2}{n - i - 2} - \binom{n - 2}{n - i - 1}$. -/
theorem ballotFWithDown_eq_genBinom (n i : ℕ) :
    (ballotFWithDown n i : ℚ) =
      genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 1) -
        genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 2) -
        genBinom ((n : ℤ) - 2) ((n : ℤ) - i - 1) := by
  induction n generalizing i with
  | zero =>
    rcases i with _ | i
    · simp
    · rw [ballotFWithDown_eq_zero_of_lt (Nat.zero_lt_succ i),
        genBinom_of_neg (by omega), genBinom_of_neg (by omega), genBinom_of_neg (by omega)]
      simp
  | succ m ih =>
    rcases m with _ | m'
    · rcases i with _ | i
      · simp
      · have h0 : ballotFWithDown 1 (i + 1) = 0 := by
          rcases i with _ | _
          · exact ballotFWithDown_self 1
          · exact ballotFWithDown_eq_zero_of_lt (by omega)
        rw [h0, genBinom_of_neg (by omega), genBinom_of_neg (by omega), genBinom_of_neg (by omega)]
        simp
    · set n := m' + 2
      rcases i with _ | j
      · rcases m' with _ | m''
        · rw [show n = 2 from rfl, ballotFWithDown_two_zero]
          norm_num [genBinom_def, Ring.choose_natCast]
        · have hrec := ballotFWithDown_rec_zero (n := m'' + 3) (by omega)
          rw [show n = m'' + 3 from rfl]; push_cast [hrec]
          rw [ih 0, ih 1, ballotENoDown_pos_pos (by omega) le_rfl]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero]
          let M : ℤ := (m'' : ℤ)
          rw [show (2 * ((m'' + 2 : ℕ) : ℤ) - 2) = 2 * M + 2 by dsimp [M]; ring,
            show (2 * ((m'' : ℤ) + 3) - 2) = (2 * M + 2) + 2 by dsimp [M]; ring,
            show (((m'' + 2 : ℕ) : ℤ) - 1 - 1) = M by dsimp [M]; ring,
            show (((m'' + 2 : ℕ) : ℤ) - 1 - 2) = M - 1 by dsimp [M]; ring,
            show (((m'' + 2 : ℕ) : ℤ) - 1) = M + 1 by dsimp [M]; ring,
            show (((m'' + 2 : ℕ) : ℤ) - 2) = M by dsimp [M]; ring,
            show ((m'' : ℤ) + 3 - 2) = M + 1 by dsimp [M]; ring,
            show ((m'' : ℤ) + 3 - 1) = M + 2 by dsimp [M]; ring]
          have hc0 : genBinom M (M + 1) = 0 := by
            change genBinom (m'' : ℤ) ((m'' : ℤ) + 1) = 0
            rw [genBinom_natCast_of_nonneg (by omega),
              show ((m'' : ℤ) + 1).toNat = m'' + 1 by omega,
              Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), Nat.cast_zero]
          have hc1 : genBinom M M = 1 := by
            change genBinom (m'' : ℤ) (m'' : ℤ) = 1
            rw [genBinom_natCast_of_nonneg (by omega), show (m'' : ℤ).toNat = m'' by omega,
              Nat.choose_self, Nat.cast_one]
          have hc2 : genBinom (M + 1) (M + 2) = 0 := by
            rw [show M + 1 = ((m'' + 1 : ℕ) : ℤ) by dsimp [M],
              genBinom_natCast_of_nonneg (by omega),
              show (M + 2).toNat = m'' + 2 by dsimp [M]; omega,
              Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          have hsym : genBinom (2 * M + 2) (M + 2) = genBinom (2 * M + 2) M := by
            rw [show 2 * M + 2 = ((2 * m'' + 2 : ℕ) : ℤ) by dsimp [M],
              genBinom_natCast_of_nonneg (by omega), genBinom_natCast_of_nonneg (by omega),
              show (M + 2).toNat = m'' + 2 by dsimp [M]; omega,
              show M.toNat = m'' by dsimp [M],
              ← Nat.choose_symm (by omega : m'' + 2 ≤ 2 * m'' + 2),
              show 2 * m'' + 2 - (m'' + 2) = m'' by omega]
          have hp1 := genBinom_add_two (2 * M + 2) (M + 2)
          have hp2 := genBinom_add_two (2 * M + 2) (M + 1)
          rw [show M + 2 - 2 = M by ring, show M + 2 - 1 = M + 1 by ring] at hp1
          rw [show M + 1 - 2 = M - 1 by ring, show M + 1 - 1 = M by ring] at hp2
          rw [hp1, hp2, hc0, hc1, hc2, hsym]; ring
      · have hrec := ballotFWithDown_rec_pos (n := m' + 2) (i := j + 1) (by omega) (by omega)
        rw [show n = m' + 2 from rfl]; push_cast [hrec]
        rw [ih j, ih (j + 1), ih (j + 2), ballotENoDown_pos_pos (by omega) (by omega)]
        let M : ℤ := (m' : ℤ)
        let r : ℤ := (m' : ℤ) + 2 - ((j : ℤ) + 1) - 1
        have he_eq : (((m' + 1 - 1).choose (j + 1 + 1 - 1) : ℕ) : ℚ) =
            genBinom M (r - 1) := by
          change ((m'.choose (j + 1) : ℕ) : ℚ) = genBinom M (r - 1)
          rw [show r - 1 = (m' : ℤ) - ((j + 1 : ℕ) : ℤ) by dsimp [r]; ring]
          exact (genBinom_nat_sub_eq_choose m' (j + 1)).symm
        rw [he_eq,
          show (2 * ((m' + 1 : ℕ) : ℤ) - 2) = 2 * M by dsimp [M]; ring,
          show (2 * ((m' : ℤ) + 2) - 2) = 2 * M + 2 by dsimp [M]; ring,
          show (((m' + 1 : ℕ) : ℤ) - 2) = M - 1 by dsimp [M]; ring,
          show ((m' : ℤ) + 2 - 2) = M by dsimp [M]; ring,
          show (((m' + 1 : ℕ) : ℤ) - (j : ℤ) - 1) = r by dsimp [r]; ring,
          show (((m' + 1 : ℕ) : ℤ) - (j : ℤ) - 2) = r - 1 by dsimp [r]; ring,
          show (((m' + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - 1) = r - 1 by dsimp [r]; ring,
          show (((m' + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - 2) = r - 2 by dsimp [r]; ring,
          show (((m' + 1 : ℕ) : ℤ) - ((j + 2 : ℕ) : ℤ) - 1) = r - 2 by dsimp [r]; ring,
          show (((m' + 1 : ℕ) : ℤ) - ((j + 2 : ℕ) : ℤ) - 2) = r - 3 by dsimp [r]; ring,
          show ((m' : ℤ) + 2 - ((j : ℤ) + 1) - 1) = r by dsimp [r],
          show ((m' : ℤ) + 2 - ((j : ℤ) + 1) - 2) = r - 1 by dsimp [r]; ring]
        have hp2a := genBinom_add_two (2 * M) r
        have hp2b := genBinom_add_two (2 * M) (r - 1)
        have hp1a := genBinom_add_one (M - 1) r
        have hp1b := genBinom_add_one (M - 1) (r - 1)
        rw [show r - 1 - 2 = r - 3 by ring, show r - 1 - 1 = r - 2 by ring] at hp2b
        rw [show M - 1 + 1 = M by ring] at hp1a hp1b
        rw [show r - 1 - 1 = r - 2 by ring] at hp1b
        rw [hp2a, hp2b, hp1a, hp1b]; ring

/-- Integer specialization of the closed form for $f_{n,i}$ when $2 \le n$:
$f_{n,i} = \binom{2n - 2}{n - i - 1} - \binom{2n - 2}{n - i - 2} - \binom{n - 2}{n - i - 1}$. -/
theorem ballotFWithDown_eq_natIntBinom {n i : ℕ} (hn : 2 ≤ n) :
    (ballotFWithDown n i : ℤ) =
      natIntBinom (2 * n - 2) ((n : ℤ) - i - 1) -
        natIntBinom (2 * n - 2) ((n : ℤ) - i - 2) -
        natIntBinom (n - 2) ((n : ℤ) - i - 1) := by
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [cast_natIntBinom, cast_natIntBinom, cast_natIntBinom, ballotFWithDown_eq_genBinom,
    show ((2 * n - 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega,
    show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]

private lemma ballotENoDown_eq_genBinom {n i : ℕ} (hi : i ≤ n) :
    (ballotENoDown n i : ℚ) = genBinom ((n : ℤ) - 1) ((n : ℤ) - i) := by
  rcases n with _ | m
  · have hi0 : i = 0 := by omega
    subst hi0; simp
  · rcases i with _ | j
    · rw [ballotENoDown_pos_zero (Nat.succ_pos m)]
      simp only [Nat.cast_zero, sub_zero]
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
        genBinom_natCast_of_nonneg (by omega), show ((m + 1 : ℕ) : ℤ).toNat = m + 1 by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero]
    · rw [ballotENoDown_pos_pos (Nat.succ_pos m) (Nat.succ_pos j)]
      change ((m.choose j : ℕ) : ℚ) = _
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by push_cast; ring,
        genBinom_nat_sub_eq_choose]

/-- Enumeration of ballotlike paths over $\mathbb{Q}$ for all $0 \le i \le n$:
$|\mathrm{Bal}^*(n, i)| = \binom{2n - 2}{n - i - 1} - \binom{2n - 2}{n - i - 2} +
\binom{n - 2}{n - i}$. -/
theorem card_ballotlikePath_eq_genBinom {n i : ℕ} (hi : i ≤ n) :
    (Fintype.card (BallotlikePath n i) : ℚ) =
      genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 1) -
        genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 2) +
        genBinom ((n : ℤ) - 2) ((n : ℤ) - i) := by
  rw [card_ballotlikePath_eq_add, Nat.cast_add, ballotENoDown_eq_genBinom hi,
    ballotFWithDown_eq_genBinom]
  have hp := genBinom_add_one ((n : ℤ) - 2) ((n : ℤ) - i)
  rw [show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring] at hp
  rw [hp]; ring

/-- Enumeration of ballotlike paths in $\mathbb{Z}$ for all $2 \le n$ and $0 \le i \le n$:
$|\mathrm{Bal}^*(n, i)| = \binom{2n - 2}{n - i - 1} - \binom{2n - 2}{n - i - 2} +
\binom{n - 2}{n - i}$. -/
theorem card_ballotlikePath_eq_natIntBinom {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    (Fintype.card (BallotlikePath n i) : ℤ) =
      natIntBinom (2 * n - 2) ((n : ℤ) - i - 1) -
        natIntBinom (2 * n - 2) ((n : ℤ) - i - 2) +
        natIntBinom (n - 2) ((n : ℤ) - i) := by
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [cast_natIntBinom, cast_natIntBinom, cast_natIntBinom, card_ballotlikePath_eq_genBinom hi,
    show ((2 * n - 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega,
    show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]

/-! ### General two-row set-valued tableaux bijection, $(4, 2)$ example, and column sums -/

/-- Bijection between `SetValuedSYT (twoRow b (b - i) (Nat.sub_le b i)) k` and ballotlike paths
ending at $(2b - i + k, i)$ with $k$ horizontal steps, whenever $i \le b$. -/
noncomputable def betaBallotEquiv (b i k : ℕ) (hib : i ≤ b) :
    SetValuedSYT (twoRow b (b - i) (Nat.sub_le b i)) k ≃
      {P : BallotlikePath (2 * b - i + k) i // horizCount P.1 = k} :=
  have hlen : b + (b - i) + k = 2 * b - i + k := by omega
  have hht : (b : ℤ) - ((b - i : ℕ) : ℤ) = (i : ℤ) := by omega
  (twoRowBicoloredPathEquiv b (b - i) k (Nat.sub_le b i)).trans
    { toFun := fun P ↦
        ⟨⟨P.1, hlen ▸ P.2.1, P.2.2.1, by simpa [hlen, hht] using P.2.2.2.1, P.2.2.2.2.1,
            P.2.2.2.2.2.1⟩, P.2.2.2.2.2.2⟩
      invFun := fun Q ↦
        ⟨Q.1.toList, hlen.symm ▸ Q.1.length_eq, Q.1.nonneg,
          by simpa [hlen, hht] using Q.1.end_height, Q.1.no_umber_zero,
          Q.1.no_denim_before_down, Q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem horizCount_betaBallotEquiv (b i k : ℕ) (hib : i ≤ b)
    (S : SetValuedSYT (twoRow b (b - i) (Nat.sub_le b i)) k) :
    horizCount (betaBallotEquiv b i k hib S).1.toList = k :=
  (betaBallotEquiv b i k hib S).2

@[simp] theorem upCount_betaBallotEquiv (b i k : ℕ) (hib : i ≤ b)
    (S : SetValuedSYT (twoRow b (b - i) (Nat.sub_le b i)) k) :
    upCount (betaBallotEquiv b i k hib S).1.toList = b := by
  have h1 := (betaBallotEquiv b i k hib S).1.upCount_sub_downCount
  have h2 := upCount_add_downCount_add_horizCount (betaBallotEquiv b i k hib S).1.toList
  rw [(betaBallotEquiv b i k hib S).1.length_eq, horizCount_betaBallotEquiv] at h2; omega

/-- Index `(b, k)` satisfying `i ≤ b` and `2 * b + k - i = n` for the disjoint union
$\bigsqcup_{2b + k - i = n} \mathrm{SYT}^{+k}(b, b - i)$. -/
@[ext]
structure TwoRowBallotIndex (n i : ℕ) where
  /-- Length $b \ge i$ of the first row. -/
  b : ℕ
  /-- Number of extra entries $k$ in the set-valued tableau. -/
  k : ℕ
  /-- Row-length constraint `i ≤ b`. -/
  le_b : i ≤ b
  /-- Total-entry constraint `2 * b + k - i = n`. -/
  two_mul_add_sub : 2 * b + k - i = n
  deriving DecidableEq

instance TwoRowBallotIndex.instFintype (n i : ℕ) :
    Fintype (TwoRowBallotIndex n i) :=
  Fintype.ofEquiv {p : Fin (n + 1) × Fin (n + 1) // i ≤ p.1.1 ∧ 2 * p.1.1 + p.2.1 - i = n}
    ⟨fun p ↦ ⟨p.1.1.1, p.1.2.1, p.2.1, p.2.2⟩,
     fun p ↦ ⟨(⟨p.b, by have := p.le_b; have := p.two_mul_add_sub; omega⟩,
                ⟨p.k, by have := p.le_b; have := p.two_mul_add_sub; omega⟩),
              p.le_b, p.two_mul_add_sub⟩,
     fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ ↦ rfl,
     fun ⟨_, _, _, _⟩ ↦ rfl⟩

/-- Disjoint union $\bigsqcup_{2b + k - i = n} \mathrm{SYT}^{+k}(b, b - i)$ of two-row set-valued
standard Young tableaux with row-length difference $i$ and total entry count $n$. -/
abbrev TwoRowBallotFixedTotal (n i : ℕ) : Type :=
  Σ p : TwoRowBallotIndex n i, SetValuedSYT (twoRow p.b (p.b - i) (Nat.sub_le p.b i)) p.k

private lemma ballot_up_horiz_bounds {n i : ℕ} (P : BallotlikePath n i) :
    i ≤ upCount P.toList ∧ 2 * upCount P.toList + horizCount P.toList - i = n ∧
      2 * upCount P.toList - i + horizCount P.toList = n := by
  have h1 := P.upCount_sub_downCount
  have h2 := upCount_add_downCount_add_horizCount P.toList
  rw [P.length_eq] at h2; omega

/-- Bijection between `TwoRowBallotFixedTotal n i` and `BallotlikePath n i`. -/
noncomputable def twoRowBallotSigmaEquiv (n i : ℕ) :
    TwoRowBallotFixedTotal n i ≃ BallotlikePath n i where
  toFun X :=
    (betaBallotEquiv X.1.b i X.1.k X.1.le_b X.2).1.castLen
      (by have h1 := X.1.le_b; have h2 := X.1.two_mul_add_sub; omega)
  invFun P :=
    have hb := ballot_up_horiz_bounds P
    ⟨⟨upCount P.toList, horizCount P.toList, hb.1, hb.2.1⟩,
      (betaBallotEquiv (upCount P.toList) i (horizCount P.toList) hb.1).symm
        ⟨P.castLen hb.2.2.symm, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b, k, hib, hbk⟩, S⟩; dsimp only
    have hlen : 2 * b - i + k = n := by omega
    let P : BallotlikePath n i := (betaBallotEquiv b i k hib S).1.castLen hlen
    let hbP := ballot_up_horiz_bounds P
    have hgen : ∀ (b' k' : ℕ) (hib' : i ≤ b') (hbk' : 2 * b' + k' - i = n)
        (hlen' : 2 * b' - i + k' = n) (hb' : b' = b) (hk' : k' = k)
        (hkP : horizCount (P.castLen hlen'.symm).toList = k'),
        (⟨⟨b', k', hib', hbk'⟩,
          (betaBallotEquiv b' i k' hib').symm ⟨P.castLen hlen'.symm, hkP⟩⟩ :
          TwoRowBallotFixedTotal n i) = ⟨⟨b, k, hib, hbk⟩, S⟩ := by
      intro b' k' hib' hbk' hlen' hb' hk' hkP; subst b'; subst k'
      cases Subsingleton.elim hib' hib; cases Subsingleton.elim hbk' hbk; congr 1
      have hQ : (⟨P.castLen hlen'.symm, hkP⟩ :
          {Q : BallotlikePath (2 * b - i + k) i // horizCount Q.1 = k}) =
          betaBallotEquiv b i k hib S := Subtype.ext (BallotlikePath.ext rfl)
      rw [hQ, Equiv.symm_apply_apply]
    exact hgen (upCount P.toList) (horizCount P.toList) hbP.1 hbP.2.1 hbP.2.2
      (upCount_betaBallotEquiv b i k hib S) (horizCount_betaBallotEquiv b i k hib S) rfl
  right_inv P := BallotlikePath.ext (by
    have hb := ballot_up_horiz_bounds P
    let b := upCount P.toList; let k := horizCount P.toList
    let Q : {Q : BallotlikePath (2 * b - i + k) i // horizCount Q.1 = k} :=
      ⟨P.castLen hb.2.2.symm, rfl⟩
    change ((betaBallotEquiv b i k hb.1 ((betaBallotEquiv b i k hb.1).symm Q)).1.castLen _).toList =
      P.toList
    rw [BallotlikePath.toList_castLen, (betaBallotEquiv b i k hb.1).apply_symm_apply]; rfl)

/-- Enumeration of $\bigsqcup_{2b + k - i = n} \mathrm{SYT}^{+k}(b, b - i)$ over $\mathbb{Q}$ for
all $0 \le i \le n$. -/
theorem card_twoRowBallotFixedTotal_eq_genBinom {n i : ℕ} (hi : i ≤ n) :
    (Fintype.card (TwoRowBallotFixedTotal n i) : ℚ) =
      genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 1) -
        genBinom (2 * (n : ℤ) - 2) ((n : ℤ) - i - 2) +
        genBinom ((n : ℤ) - 2) ((n : ℤ) - i) := by
  rw [Fintype.card_congr (twoRowBallotSigmaEquiv n i), card_ballotlikePath_eq_genBinom hi]

/-- Enumeration of $\bigsqcup_{2b + k - i = n} \mathrm{SYT}^{+k}(b, b - i)$ in $\mathbb{Z}$ for
all $2 \le n$ and $0 \le i \le n$. -/
theorem card_twoRowBallotFixedTotal_eq_natIntBinom {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    (Fintype.card (TwoRowBallotFixedTotal n i) : ℤ) =
      natIntBinom (2 * n - 2) ((n : ℤ) - i - 1) -
        natIntBinom (2 * n - 2) ((n : ℤ) - i - 2) +
        natIntBinom (n - 2) ((n : ℤ) - i) := by
  rw [Fintype.card_congr (twoRowBallotSigmaEquiv n i), card_ballotlikePath_eq_natIntBinom hn hi]

/-- When $n = 4$ and $i = 2$, there are $6$ ballotlike paths ending at $(4, 2)$. -/
theorem card_ballotlikePath_four_two : Fintype.card (BallotlikePath 4 2) = 6 := by
  have h := card_ballotlikePath_eq_natIntBinom (n := 4) (i := 2) (by omega) (by omega)
  exact Int.ofNat.inj (h.trans (by decide))

/-- When $n = 4$ and $i = 2$, there are $6$ two-row set-valued standard Young tableaux in
$\bigsqcup_{2b + k - 2 = 4} \mathrm{SYT}^{+k}(b, b - 2)$. -/
theorem card_twoRowBallotFixedTotal_four_two : Fintype.card (TwoRowBallotFixedTotal 4 2) = 6 := by
  rw [Fintype.card_congr (twoRowBallotSigmaEquiv 4 2), card_ballotlikePath_four_two]

/-- Column-sum identity for $e_{n,i}$: for all $n \ge 1$,
$\sum_{i=0}^n e_{n,i} = 2^{n-1}$. -/
theorem sum_ballotENoDown (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (n + 1), ballotENoDown n i) = 2 ^ (n - 1) := by
  rw [Finset.sum_range_succ', ballotENoDown_pos_zero hn, add_zero]
  have hcongr : (∑ j ∈ Finset.range n, ballotENoDown n (j + 1)) =
      ∑ j ∈ Finset.range ((n - 1) + 1), (n - 1).choose j := by
    rw [show (n - 1) + 1 = n by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ballotENoDown_pos_pos hn (Nat.succ_pos j)]; rfl
  rw [hcongr, Nat.sum_range_choose]

private lemma sum_telescoping_natIntBinom (M m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (natIntBinom M (k : ℤ) - natIntBinom M ((k : ℤ) - 1))) = (M.choose m : ℤ) := by
  induction m with
  | zero => simp [natIntBinom_def]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [natIntBinom_def, ite_eq_right_iff.mpr (by omega), natIntBinom_def,
      ite_eq_right_iff.mpr (by omega), show (r : ℤ).toNat = r by omega,
      show ((r : ℤ) + 1).toNat = r + 1 by omega]
    ring

/-- Column-sum identity for $f_{n,i}$: for all $n \ge 2$,
$\sum_{i=0}^n f_{n,i} = \binom{2n - 2}{n - 1} - 2^{n - 2}$. -/
theorem sum_ballotFWithDown (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.range (n + 1), ballotFWithDown n i) =
      (2 * n - 2).choose (n - 1) - 2 ^ (n - 2) := by
  rw [Finset.sum_range_succ, ballotFWithDown_self, add_zero]
  have hint : ((∑ i ∈ Finset.range n, ballotFWithDown n i : ℕ) : ℤ) =
      ((2 * n - 2).choose (n - 1) : ℤ) - ((2 ^ (n - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_range_reflect]
    have hterm : ∀ k ∈ Finset.range n,
        (ballotFWithDown n (n - 1 - k) : ℤ) =
          (natIntBinom (2 * n - 2) (k : ℤ) - natIntBinom (2 * n - 2) ((k : ℤ) - 1)) -
            natIntBinom (n - 2) (k : ℤ) := fun k hk ↦ by
      have hklt : k < n := Finset.mem_range.mp hk
      rw [ballotFWithDown_eq_natIntBinom hn,
        show (n : ℤ) - ↑(n - 1 - k) - 1 = (k : ℤ) by omega,
        show (n : ℤ) - ↑(n - 1 - k) - 2 = (k : ℤ) - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have htele := sum_telescoping_natIntBinom (2 * n - 2) (n - 1)
    rw [show (n - 1) + 1 = n by omega] at htele
    rw [htele]
    have hpow : (∑ k ∈ Finset.range n, natIntBinom (n - 2) (k : ℤ)) = ((2 ^ (n - 2) : ℕ) : ℤ) := by
      rw [show Finset.range n = Finset.range (((n - 2) + 1) + 1) by congr 1; omega,
        Finset.sum_range_succ]
      have hlast : natIntBinom (n - 2) (((n - 2) + 1 : ℕ) : ℤ) = 0 := by
        rw [natIntBinom_def, ite_eq_right_iff.mpr (by omega),
          show (((n - 2) + 1 : ℕ) : ℤ).toNat = (n - 2) + 1 by omega,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), Nat.cast_zero]
      rw [hlast, add_zero]
      have hsumc : (∑ k ∈ Finset.range ((n - 2) + 1), natIntBinom (n - 2) (k : ℤ)) =
          ∑ k ∈ Finset.range ((n - 2) + 1), ((n - 2).choose k : ℤ) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [natIntBinom_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]
      rw [hsumc, ← Nat.cast_sum, Nat.sum_range_choose]
    rw [hpow]
  omega

end Papers.arxiv_2410_04860
