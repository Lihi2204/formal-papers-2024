module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03500.BarycentricHVector
public import Papers.arxiv_2404_03500.BonaEhrenborgPaths

import Mathlib.Tactic.FinCases

/-!
# Parallel-Segment Label Lemmas for Bóna–Ehrenborg Labeled Paths

Formalization under standard Lean axioms of the local tail-swap conditions and parallel-segment
lemmas (`main.tex` lines 555–654) from Section 3 of Lili Mu and Volkmar Welker, *Total positivity
and two inequalities by Athanasiadis and Tzanaki* (`arXiv:2404.03500v2`), together with re-exports
of `BarycentricHVector` and `BonaEhrenborgPaths`.

## Main declarations

* `Papers.«arxiv-2404.03500».CondA`, `Papers.«arxiv-2404.03500».CondB`,
  `Papers.«arxiv-2404.03500».CondC`, `Papers.«arxiv-2404.03500».HasSwapCond`
* `Papers.«arxiv-2404.03500».LabeledPath.swapTail`
* `Papers.«arxiv-2404.03500».parallel_label_lt_or_gt`
* `Papers.«arxiv-2404.03500».exists_hasSwapCond_of_tail_dir_eq`
* `Papers.«arxiv-2404.03500».exists_hasSwapCond_witness_fin_four`

## Source correspondence

* `main.tex` lines 555–631, Conditions `(A_r)`, `(B_r)`, `(C_r)` and Lemma 3.4
  (`\label{lem:parallel}`): `CondA`, `CondB`, `CondC`, `HasSwapCond`, `parallel_label_lt_or_gt`.
* `main.tex` lines 633–654, Lemma 3.5 (`\label{lem:end}`):
  `exists_hasSwapCond_of_tail_dir_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2404_03500


section ParallelLemmas

/-- Condition `(A_r)` (`main.tex` lines 560–563) in `0`-based index `r` (so `r + 1 < d`):
`a_r = a_{r+1} = b_r = b_{r+1} = N`, `u_r ≥ v_{r+1}`, and `v_r ≥ u_{r+1}`. -/
def CondA {d : ℕ} (P Q : LabeledPath d) (r : ℕ) (hr : r + 1 < d) : Prop :=
  P.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.north ∧
    P.dir ⟨r + 1, hr⟩ = StepDir.north ∧
    Q.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.north ∧
    Q.dir ⟨r + 1, hr⟩ = StepDir.north ∧
    Q.label ⟨r + 1, hr⟩ ≤ P.label ⟨r, Nat.lt_of_succ_lt hr⟩ ∧
    P.label ⟨r + 1, hr⟩ ≤ Q.label ⟨r, Nat.lt_of_succ_lt hr⟩

/-- Condition `(B_r)` (`main.tex` lines 564–567) in `0`-based index `r`:
`a_r = a_{r+1} = b_r = b_{r+1} = E`, `u_r ≥ v_{r+1}`, and `v_r ≥ u_{r+1}`. -/
def CondB {d : ℕ} (P Q : LabeledPath d) (r : ℕ) (hr : r + 1 < d) : Prop :=
  P.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.east ∧
    P.dir ⟨r + 1, hr⟩ = StepDir.east ∧
    Q.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.east ∧
    Q.dir ⟨r + 1, hr⟩ = StepDir.east ∧
    Q.label ⟨r + 1, hr⟩ ≤ P.label ⟨r, Nat.lt_of_succ_lt hr⟩ ∧
    P.label ⟨r + 1, hr⟩ ≤ Q.label ⟨r, Nat.lt_of_succ_lt hr⟩

/-- Condition `(C_r)` (`main.tex` lines 568–572) in `0`-based index `r`: both `P` and `Q` turn
the same way at step `r` (`N` then `E`, or `E` then `N`), and both `u_r + v_{r+1} ≤ r + 2` and
`v_r + u_{r+1} ≤ r + 2`. -/
def CondC {d : ℕ} (P Q : LabeledPath d) (r : ℕ) (hr : r + 1 < d) : Prop :=
  ((P.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.north ∧
      P.dir ⟨r + 1, hr⟩ = StepDir.east ∧
      Q.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.north ∧
      Q.dir ⟨r + 1, hr⟩ = StepDir.east) ∨
    (P.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.east ∧
      P.dir ⟨r + 1, hr⟩ = StepDir.north ∧
      Q.dir ⟨r, Nat.lt_of_succ_lt hr⟩ = StepDir.east ∧
      Q.dir ⟨r + 1, hr⟩ = StepDir.north)) ∧
    P.label ⟨r, Nat.lt_of_succ_lt hr⟩ + Q.label ⟨r + 1, hr⟩ ≤ r + 2 ∧
    Q.label ⟨r, Nat.lt_of_succ_lt hr⟩ + P.label ⟨r + 1, hr⟩ ≤ r + 2

/-- Disjunction `(A_r) ∨ (B_r) ∨ (C_r)` enabling a valid tail swap after step `r`. -/
def HasSwapCond {d : ℕ} (P Q : LabeledPath d) (r : ℕ) (hr : r + 1 < d) : Prop :=
  CondA P Q r hr ∨ CondB P Q r hr ∨ CondC P Q r hr

/-- Tail-swap of `P` and `Q` after `0`-based step `r` (`hr : r + 1 < d`), verified valid in
`LabeledPath d` whenever `HasSwapCond P Q r hr` holds. -/
def LabeledPath.swapTail {d : ℕ} (P Q : LabeledPath d) (r : ℕ) (hr : r + 1 < d)
    (hswap : HasSwapCond P Q r hr) : LabeledPath d :=
  let stepDir : Fin d → StepDir := fun k ↦ if k.val ≤ r then P.dir k else Q.dir k
  let stepLbl : Fin d → ℕ := fun k ↦ if k.val ≤ r then P.label k else Q.label k
  { dir := stepDir
    label := stepLbl
    pos_label := fun k ↦ by
      dsimp only [stepLbl]
      split_ifs
      · exact P.pos_label k
      · exact Q.pos_label k
    l1 := fun h0 ↦ by
      dsimp only [stepDir, stepLbl]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le r) h)]
      exact P.l1 h0
    l2 := fun k hk hdir ↦ by
      dsimp only [stepDir, stepLbl] at hdir ⊢
      by_cases hkr : k.val + 1 ≤ r
      · have hkr0 : k.val ≤ r := Nat.le_of_succ_le hkr
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkr0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkr h)] at hdir ⊢
        exact P.l2 k hk hdir
      · by_cases hkeq : k.val = r
        · have hkr0 : k.val ≤ r := hkeq.le
          have hkr1 : ¬ (⟨k.val + 1, hk⟩ : Fin d).val ≤ r := by dsimp; omega
          have hk_eq : k = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext hkeq
          have hk1_eq : (⟨k.val + 1, hk⟩ : Fin d) = ⟨r + 1, hr⟩ := Fin.ext (by simp [hkeq])
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkr0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkr1)] at hdir ⊢
          rw [hk1_eq] at hdir ⊢
          rw [hk_eq] at hdir ⊢
          rcases hswap with hA | hB | hC
          · exact hA.2.2.2.2.1
          · exact hB.2.2.2.2.1
          · rcases hC.1 with ⟨ha1, _, _, hb2⟩ | ⟨ha1, _, _, hb2⟩
            · exact absurd (ha1.symm.trans (hdir.trans hb2)) (by decide)
            · exact absurd (ha1.symm.trans (hdir.trans hb2)) (by decide)
        · have hkr0 : ¬ k.val ≤ r := by omega
          have hkr1 : ¬ (⟨k.val + 1, hk⟩ : Fin d).val ≤ r := by dsimp; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkr1)] at hdir ⊢
          exact Q.l2 k hk hdir
    l3 := fun k hk hdir ↦ by
      dsimp only [stepDir, stepLbl] at hdir ⊢
      by_cases hkr : k.val + 1 ≤ r
      · have hkr0 : k.val ≤ r := Nat.le_of_succ_le hkr
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkr0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hkr h)] at hdir ⊢
        exact P.l3 k hk hdir
      · by_cases hkeq : k.val = r
        · have hkr0 : k.val ≤ r := hkeq.le
          have hkr1 : ¬ (⟨k.val + 1, hk⟩ : Fin d).val ≤ r := by dsimp; omega
          have hk_eq : k = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext hkeq
          have hk1_eq : (⟨k.val + 1, hk⟩ : Fin d) = ⟨r + 1, hr⟩ := Fin.ext (by simp [hkeq])
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkr0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkr1)] at hdir ⊢
          rw [hk1_eq] at hdir ⊢
          rw [hk_eq] at hdir ⊢
          rcases hswap with hA | hB | hC
          · exact absurd (hA.1.trans hA.2.2.2.1.symm) hdir
          · exact absurd (hB.1.trans hB.2.2.2.1.symm) hdir
          · exact hC.2.1
        · have hkr0 : ¬ k.val ≤ r := by omega
          have hkr1 : ¬ (⟨k.val + 1, hk⟩ : Fin d).val ≤ r := by dsimp; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkr1)] at hdir ⊢
          exact Q.l3 k hk hdir }

/-- **Lemma 3.4 (`\label{lem:parallel}`, `main.tex` lines 575–631)**:
Let `P, Q : LabeledPath d` and `0 ≤ s < t < d` (`hs : s < t`, `ht : t < d`) have identical step
directions `P.dir r = Q.dir r` for `s ≤ r ≤ t`. If `P.label s < Q.label s` (when `P.dir s = east`)
or `Q.label s < P.label s` (when `P.dir s = north`), and no `r` with `s ≤ r < t` satisfies
`HasSwapCond P Q r _`, then for every `r` with `s ≤ r ≤ t`, `P.label r < Q.label r` when
`P.dir r = east` and `Q.label r < P.label r` when `P.dir r = north`. -/
theorem parallel_label_lt_or_gt {d : ℕ} (P Q : LabeledPath d) {s t : ℕ} (hs : s < t) (ht : t < d)
    (hdir : ∀ r (hr : r < d), s ≤ r → r ≤ t → P.dir ⟨r, hr⟩ = Q.dir ⟨r, hr⟩)
    (hinit :
      (P.dir ⟨s, lt_trans hs ht⟩ = StepDir.east ∧
          P.label ⟨s, lt_trans hs ht⟩ < Q.label ⟨s, lt_trans hs ht⟩) ∨
        (P.dir ⟨s, lt_trans hs ht⟩ = StepDir.north ∧
          Q.label ⟨s, lt_trans hs ht⟩ < P.label ⟨s, lt_trans hs ht⟩))
    (hno : ∀ r (hr : r + 1 < d), s ≤ r → r < t → ¬ HasSwapCond P Q r hr) :
    ∀ r (hr : r < d), s ≤ r → r ≤ t →
      (P.dir ⟨r, hr⟩ = StepDir.east → P.label ⟨r, hr⟩ < Q.label ⟨r, hr⟩) ∧
      (P.dir ⟨r, hr⟩ = StepDir.north → Q.label ⟨r, hr⟩ < P.label ⟨r, hr⟩) := by
  intro r hr hsr hrt
  have hind : ∀ k : ℕ, ∀ (hk : s + k < d), s + k ≤ t →
      (P.dir ⟨s + k, hk⟩ = StepDir.east → P.label ⟨s + k, hk⟩ < Q.label ⟨s + k, hk⟩) ∧
      (P.dir ⟨s + k, hk⟩ = StepDir.north → Q.label ⟨s + k, hk⟩ < P.label ⟨s + k, hk⟩) := by
    intro k hk hskt
    induction k with
    | zero =>
      have hk0 : (⟨s + 0, hk⟩ : Fin d) = ⟨s, lt_trans hs ht⟩ := Fin.ext (Nat.add_zero s)
      rw [hk0]
      rcases hinit with ⟨hE, hlt⟩ | ⟨hN, hlt⟩
      · exact ⟨fun _ ↦ hlt, fun hN ↦ absurd (hE.symm.trans hN) (by decide)⟩
      · exact ⟨fun hE ↦ absurd (hN.symm.trans hE) (by decide), fun _ ↦ hlt⟩
    | succ m ih =>
      have hpm_lt : s + m < d := Nat.lt_of_succ_lt hk
      have hpm_le : s + m ≤ t := Nat.le_of_succ_le hskt
      have ih' := ih hpm_lt hpm_le
      have hno' := hno (s + m) hk (Nat.le_add_right s m) (by omega)
      have hdp := hdir (s + m) hpm_lt (Nat.le_add_right s m) hpm_le
      have hdc := hdir (s + m + 1) hk (by omega) hskt
      have hidx_sm : (⟨(⟨s + m, hpm_lt⟩ : Fin d).val + 1, hk⟩ : Fin d) = ⟨s + m + 1, hk⟩ := rfl
      have hidx_succ : (⟨s + (m + 1), hk⟩ : Fin d) = ⟨s + m + 1, hk⟩ :=
        Fin.ext (Nat.add_assoc s m 1).symm
      rw [hidx_succ]
      cases hpa : P.dir ⟨s + m, hpm_lt⟩ <;> cases hca : P.dir ⟨s + m + 1, hk⟩
      · have hlt_prev := ih'.1 hpa
        have hl2p := P.l2 ⟨s + m, hpm_lt⟩ hk (hidx_sm ▸ hpa.trans hca.symm)
        have hl2q := Q.l2 ⟨s + m, hpm_lt⟩ hk
          (hidx_sm ▸ hdp.symm.trans (hpa.trans (hca.symm.trans hdc)))
        rw [hidx_sm] at hl2p hl2q
        have hnotB : ¬ CondB P Q (s + m) hk := fun h ↦ hno' (Or.inr (Or.inl h))
        dsimp [CondB] at hnotB
        have hqb : Q.dir ⟨s + m, hpm_lt⟩ = StepDir.east := hdp.symm.trans hpa
        have hqc : Q.dir ⟨s + m + 1, hk⟩ = StepDir.east := hdc.symm.trans hca
        refine ⟨fun _ ↦ ?_, (fun hN ↦ by cases hN)⟩
        by_contra hge
        have h1 : Q.label ⟨s + m + 1, hk⟩ ≤ P.label ⟨s + m, hpm_lt⟩ := by omega
        have h2 : P.label ⟨s + m + 1, hk⟩ ≤ Q.label ⟨s + m, hpm_lt⟩ := by omega
        exact hnotB ⟨hpa, hca, hqb, hqc, h1, h2⟩
      · have hlt_prev := ih'.1 hpa
        have hl3p := P.l3 ⟨s + m, hpm_lt⟩ hk (by rw [hidx_sm, hpa, hca]; decide)
        have hl3q := Q.l3 ⟨s + m, hpm_lt⟩ hk (by rw [hidx_sm, ← hdp, ← hdc, hpa, hca]; decide)
        rw [hidx_sm] at hl3p hl3q
        dsimp only at hl3p hl3q
        have hnotC : ¬ CondC P Q (s + m) hk := fun h ↦ hno' (Or.inr (Or.inr h))
        dsimp [CondC] at hnotC
        have hqb : Q.dir ⟨s + m, hpm_lt⟩ = StepDir.east := hdp.symm.trans hpa
        have hqc : Q.dir ⟨s + m + 1, hk⟩ = StepDir.north := hdc.symm.trans hca
        refine ⟨(fun hE ↦ by cases hE), fun _ ↦ ?_⟩
        by_contra hge
        have h1 : P.label ⟨s + m, hpm_lt⟩ + Q.label ⟨s + m + 1, hk⟩ ≤ s + m + 2 := by omega
        have h2 : Q.label ⟨s + m, hpm_lt⟩ + P.label ⟨s + m + 1, hk⟩ ≤ s + m + 2 := by omega
        exact hnotC ⟨Or.inr ⟨hpa, hca, hqb, hqc⟩, h1, h2⟩
      · have hlt_prev := ih'.2 hpa
        have hl3p := P.l3 ⟨s + m, hpm_lt⟩ hk (by rw [hidx_sm, hpa, hca]; decide)
        have hl3q := Q.l3 ⟨s + m, hpm_lt⟩ hk (by rw [hidx_sm, ← hdp, ← hdc, hpa, hca]; decide)
        rw [hidx_sm] at hl3p hl3q
        dsimp only at hl3p hl3q
        have hnotC : ¬ CondC P Q (s + m) hk := fun h ↦ hno' (Or.inr (Or.inr h))
        dsimp [CondC] at hnotC
        have hqb : Q.dir ⟨s + m, hpm_lt⟩ = StepDir.north := hdp.symm.trans hpa
        have hqc : Q.dir ⟨s + m + 1, hk⟩ = StepDir.east := hdc.symm.trans hca
        refine ⟨fun _ ↦ ?_, (fun hN ↦ by cases hN)⟩
        by_contra hge
        have h1 : P.label ⟨s + m, hpm_lt⟩ + Q.label ⟨s + m + 1, hk⟩ ≤ s + m + 2 := by omega
        have h2 : Q.label ⟨s + m, hpm_lt⟩ + P.label ⟨s + m + 1, hk⟩ ≤ s + m + 2 := by omega
        exact hnotC ⟨Or.inl ⟨hpa, hca, hqb, hqc⟩, h1, h2⟩
      · have hlt_prev := ih'.2 hpa
        have hl2p := P.l2 ⟨s + m, hpm_lt⟩ hk (hidx_sm ▸ hpa.trans hca.symm)
        have hl2q := Q.l2 ⟨s + m, hpm_lt⟩ hk
          (hidx_sm ▸ hdp.symm.trans (hpa.trans (hca.symm.trans hdc)))
        rw [hidx_sm] at hl2p hl2q
        have hnotA : ¬ CondA P Q (s + m) hk := fun h ↦ hno' (Or.inl h)
        dsimp [CondA] at hnotA
        have hqb : Q.dir ⟨s + m, hpm_lt⟩ = StepDir.north := hdp.symm.trans hpa
        have hqc : Q.dir ⟨s + m + 1, hk⟩ = StepDir.north := hdc.symm.trans hca
        refine ⟨(fun hE ↦ by cases hE), fun _ ↦ ?_⟩
        by_contra hge
        have h1 : Q.label ⟨s + m + 1, hk⟩ ≤ P.label ⟨s + m, hpm_lt⟩ := by omega
        have h2 : P.label ⟨s + m + 1, hk⟩ ≤ Q.label ⟨s + m, hpm_lt⟩ := by omega
        exact hnotA ⟨hpa, hca, hqb, hqc, h1, h2⟩
  have hsub_add : s + (r - s) = r := Nat.add_sub_cancel' hsr
  have hr_eq : (⟨r, hr⟩ : Fin d) = ⟨s + (r - s), by omega⟩ := Fin.ext hsub_add.symm
  rw [hr_eq]
  exact hind (r - s) (by omega) (by omega)

/-- **Lemma 3.5 (`\label{lem:end}`, `main.tex` lines 633–654)**:
If `P ∈ P(d, i, j + 1)` and `Q ∈ P(d, i + 1, j)` agree in all step directions from index `s` to
`d - 1` (`hs : s + 1 < d`), and either `P.dir s = Q.dir s = north` with `Q.label s < P.label s` or
`P.dir s = Q.dir s = east` with `P.label s < Q.label s`, then there exists `r` with `s ≤ r < d - 1`
satisfying `HasSwapCond P Q r _`. (Holds cleanly even for `s = 0` as well as `1 ≤ s < d - 1`,
corresponding to 1-based `2 ≤ s_1 < d`.) -/
theorem exists_hasSwapCond_of_tail_dir_eq {d i j s : ℕ} (hs : s + 1 < d)
    {P Q : LabeledPath d} (hP : P ∈ labeledPathSet d i (j + 1))
    (hQ : Q ∈ labeledPathSet d (i + 1) j)
    (hdir : ∀ r (hr : r < d), s ≤ r → P.dir ⟨r, hr⟩ = Q.dir ⟨r, hr⟩)
    (hinit :
      (P.dir ⟨s, Nat.lt_of_succ_lt hs⟩ = StepDir.north ∧
          Q.label ⟨s, Nat.lt_of_succ_lt hs⟩ < P.label ⟨s, Nat.lt_of_succ_lt hs⟩) ∨
        (P.dir ⟨s, Nat.lt_of_succ_lt hs⟩ = StepDir.east ∧
          P.label ⟨s, Nat.lt_of_succ_lt hs⟩ < Q.label ⟨s, Nat.lt_of_succ_lt hs⟩)) :
    ∃ r, ∃ (hr : r + 1 < d), s ≤ r ∧ HasSwapCond P Q r hr := by
  by_contra hno
  push Not at hno
  have ht : d - 1 < d := Nat.sub_lt (by omega) Nat.one_pos
  have hst : s < d - 1 := by omega
  have hpar := parallel_label_lt_or_gt P Q hst ht
    (fun r hr hsr _ ↦ hdir r hr hsr)
    (by
      rcases hinit with ⟨hN, hlt⟩ | ⟨hE, hlt⟩
      · exact Or.inr ⟨hN, hlt⟩
      · exact Or.inl ⟨hE, hlt⟩)
    (fun r hr hsr _ ↦ hno r hr hsr)
    (d - 1) ht (le_of_lt hst) le_rfl
  obtain ⟨_, hdP, hPlbl⟩ := mem_labeledPathSet_iff.mp hP
  obtain ⟨_, hdQ, hQlbl⟩ := mem_labeledPathSet_iff.mp hQ
  have hlast_dir := hdir (d - 1) ht (le_of_lt hst)
  have hPlast_le := P.label_le_dim ⟨d - 1, ht⟩
  have hQlast_pos := Q.pos_label ⟨d - 1, ht⟩
  cases hpd : P.dir ⟨d - 1, ht⟩
  · have hqd : Q.dir ⟨d - 1, ht⟩ = StepDir.east := hlast_dir.symm.trans hpd
    rw [hpd] at hPlbl
    rw [hqd] at hQlbl
    simp only [reduceCtorEq, ↓reduceIte] at hPlbl hQlbl
    have hlt := hpar.1 hpd
    omega
  · have hqd : Q.dir ⟨d - 1, ht⟩ = StepDir.north := hlast_dir.symm.trans hpd
    rw [hpd] at hPlbl
    rw [hqd] at hQlbl
    simp only [↓reduceIte] at hPlbl hQlbl
    have hlt := hpar.2 hpd
    omega

/-- Non-vacuity witness for `bonaEhrenborgSubEquiv 4 1 1` and `exists_hasSwapCond_of_tail_dir_eq` at
`d = 4, i = 1, j = 0, s = 2`: `(0, 3, 1, 2) ↦ (E,1),(E,1),(N,2),(E,2) ∈ P(4, 1, 1)` and
`(2, 1, 0, 3) ↦ (E,1),(N,1),(N,1),(E,1) ∈ P(4, 2, 0)` share tail directions `(N, E)` and trigger
`CondC` at `r = 2`. -/
theorem exists_hasSwapCond_witness_fin_four :
    ∃ (P Q : LabeledPath 4),
      P ∈ labeledPathSet 4 1 1 ∧ Q ∈ labeledPathSet 4 2 0 ∧
        (∀ r (hr : r < 4), 2 ≤ r → P.dir ⟨r, hr⟩ = Q.dir ⟨r, hr⟩) ∧
        P.dir ⟨2, by omega⟩ = StepDir.north ∧
        Q.label ⟨2, by omega⟩ < P.label ⟨2, by omega⟩ ∧
        CondC P Q 2 (by omega) := by
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0, 3, 1, 2] (by decide)
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 1, 0, 3] (by decide)
  let P : LabeledPath 4 := bonaEhrenborgFun σ₁
  let Q : LabeledPath 4 := bonaEhrenborgFun σ₂
  have hP0 : P.dir 0 = StepDir.east ∧ P.label 0 = 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [P]
      rw [bonaEhrenborgFun_dir_apply]
      rfl
    · dsimp [P]
      rw [bonaEhrenborgFun_label_apply]
      rfl
  have hP1 : P.dir 1 = StepDir.east ∧ P.label 1 = 1 := by
    have hcmp : ¬ σ₁ 1 < σ₁ 0 := by
      change ¬ (3 : Fin 4) < 0
      decide
    have hstd : prefixStandardization σ₁ 1 = 2 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (1 : Fin 4).val ∧ σ₁ ℓ < σ₁ 1) =
          {0} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₁]
      rw [hflt, Finset.card_singleton]
    dsimp [P]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  have hP2 : P.dir 2 = StepDir.north ∧ P.label 2 = 2 := by
    have hcmp : σ₁ 2 < σ₁ 1 := by
      change (1 : Fin 4) < 3
      decide
    have hstd : prefixStandardization σ₁ 2 = 2 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (2 : Fin 4).val ∧ σ₁ ℓ < σ₁ 2) =
          {0} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₁]
      rw [hflt, Finset.card_singleton]
    dsimp [P]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  have hP3 : P.dir 3 = StepDir.east ∧ P.label 3 = 2 := by
    have hcmp : ¬ σ₁ 3 < σ₁ 2 := by
      change ¬ (2 : Fin 4) < 1
      decide
    have hstd : prefixStandardization σ₁ 3 = 3 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (3 : Fin 4).val ∧ σ₁ ℓ < σ₁ 3) =
          {0, 2} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₁]
      rw [hflt]
      decide
    dsimp [P]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  have hQ0 : Q.dir 0 = StepDir.east ∧ Q.label 0 = 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [Q]
      rw [bonaEhrenborgFun_dir_apply]
      rfl
    · dsimp [Q]
      rw [bonaEhrenborgFun_label_apply]
      rfl
  have hQ1 : Q.dir 1 = StepDir.north ∧ Q.label 1 = 1 := by
    have hcmp : σ₂ 1 < σ₂ 0 := by
      change (1 : Fin 4) < 2
      decide
    have hstd : prefixStandardization σ₂ 1 = 1 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (1 : Fin 4).val ∧ σ₂ ℓ < σ₂ 1) =
          ∅ := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₂]
      rw [hflt, Finset.card_empty]
    dsimp [Q]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  have hQ2 : Q.dir 2 = StepDir.north ∧ Q.label 2 = 1 := by
    have hcmp : σ₂ 2 < σ₂ 1 := by
      change (0 : Fin 4) < 1
      decide
    have hstd : prefixStandardization σ₂ 2 = 1 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (2 : Fin 4).val ∧ σ₂ ℓ < σ₂ 2) =
          ∅ := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₂]
      rw [hflt, Finset.card_empty]
    dsimp [Q]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  have hQ3 : Q.dir 3 = StepDir.east ∧ Q.label 3 = 1 := by
    have hcmp : ¬ σ₂ 3 < σ₂ 2 := by
      change ¬ (3 : Fin 4) < 0
      decide
    have hstd : prefixStandardization σ₂ 3 = 4 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 4 ↦ ℓ.val < (3 : Fin 4).val ∧ σ₂ ℓ < σ₂ 3) =
          {0, 1, 2} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ₂]
      rw [hflt]
      decide
    dsimp [Q]
    rw [bonaEhrenborgFun_dir_apply, bonaEhrenborgFun_label_apply]
    simp [hcmp, hstd]
  refine ⟨P, Q, ?_, ?_, ?_, hP2.1, ?_, ?_⟩
  · rw [mem_labeledPathSet_iff]
    refine ⟨?_, Nat.succ_pos 3, ?_⟩
    · rw [LabeledPath.northCount_def]
      have hflt : (Finset.univ.filter fun r : Fin 4 ↦ P.dir r = StepDir.north) = {2} := by
        ext r
        fin_cases r <;> simp [hP0.1, hP1.1, hP2.1, hP3.1]
      rw [hflt, Finset.card_singleton]
    · change P.label 3 = if P.dir 3 = StepDir.north then 4 - 1 else 1 + 1
      rw [hP3.1, hP3.2]
      simp
  · rw [mem_labeledPathSet_iff]
    refine ⟨?_, Nat.succ_pos 3, ?_⟩
    · rw [LabeledPath.northCount_def]
      have hflt : (Finset.univ.filter fun r : Fin 4 ↦ Q.dir r = StepDir.north) = {1, 2} := by
        ext r
        fin_cases r <;> simp [hQ0.1, hQ1.1, hQ2.1, hQ3.1]
      rw [hflt]
      decide
    · change Q.label 3 = if Q.dir 3 = StepDir.north then 4 - 0 else 0 + 1
      rw [hQ3.1, hQ3.2]
      simp
  · intro r hr h2
    have hcases : r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hP2.1.trans hQ2.1.symm
    · exact hP3.1.trans hQ3.1.symm
  · change Q.label 2 < P.label 2
    omega
  · refine ⟨Or.inl ⟨hP2.1, hP3.1, hQ2.1, hQ3.1⟩, ?_, ?_⟩
    · change P.label 2 + Q.label 3 ≤ 4
      omega
    · change Q.label 2 + P.label 3 ≤ 4
      omega

end ParallelLemmas

end Papers.arxiv_2404_03500

