module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm LR and Optimal 1-Competitive Advice Complexity Upper Bound

Formalization of Algorithm `LR` and Theorem 3 (`main.tex:115-138`) from Csaba and Nagy-György,
*On the Advice Complexity of Online Matching on the Line* (`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.algorithmLR`: Algorithm `LR` (`main.tex:116-126`) as an
  `OnlineAdviceAlg`.
- `Papers.arxiv_2408_11161.consPerm`: lifts a matching of `Fin n` and an initial choice
  `j₀ : Fin (n + 1)` to a matching of `Fin (n + 1)`.

## Main results

- `Papers.arxiv_2408_11161.algorithmLR_bits_le`: every valid run of `LR` on `n` servers reads
  at most `n - 1` bits of advice.
- `Papers.arxiv_2408_11161.theorem_lr_optimal_and_advice`: Theorem 3 (`main.tex:128-130`):
  Algorithm `LR` reads at most `n - 1` bits of advice and outputs an optimal matching.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Deterministic extreme-server selectors -/

/-- Canonical minimizer of `s` over a nonempty subset `S ⊆ Fin n`, breaking ties by minimal
index. -/
noncomputable def minServer {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.Nonempty) : Fin n :=
  let m := S.inf' hS s
  (S.filter fun j ↦ s j = m).min' (by
    classical
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)

/-- Canonical maximizer of `s` over a nonempty subset `S ⊆ Fin n`, breaking ties by minimal
index. -/
noncomputable def maxServer {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.Nonempty) : Fin n :=
  let m := S.sup' hS s
  (S.filter fun j ↦ s j = m).min' (by
    classical
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)

/-- `minServer` belongs to `S`. -/
theorem minServer_mem {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    minServer s S hS ∈ S := by
  classical
  have hmem := Finset.min'_mem (S.filter fun j ↦ s j = S.inf' hS s) (by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).1

/-- `minServer` achieves the minimum of `s` on `S`. -/
theorem minServer_le {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty)
    {j : Fin n} (hj : j ∈ S) : s (minServer s S hS) ≤ s j := by
  classical
  have hmem := Finset.min'_mem (S.filter fun j ↦ s j = S.inf' hS s) (by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)
  have heq : s (minServer s S hS) = S.inf' hS s := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.inf'_le s hj

/-- `maxServer` belongs to `S`. -/
theorem maxServer_mem {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    maxServer s S hS ∈ S := by
  classical
  have hmem := Finset.min'_mem (S.filter fun j ↦ s j = S.sup' hS s) (by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).1

/-- `maxServer` achieves the maximum of `s` on `S`. -/
theorem le_maxServer {n : ℕ} (s : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty)
    {j : Fin n} (hj : j ∈ S) : s j ≤ s (maxServer s S hS) := by
  classical
  have hmem := Finset.min'_mem (S.filter fun j ↦ s j = S.sup' hS s) (by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS s
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩)
  have heq : s (maxServer s S hS) = S.sup' hS s := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' s hj

/-- `minServer` commutes with strictly monotone embeddings `f : Fin m → Fin n`. -/
private theorem minServer_image_strictMono {m n : ℕ} (s : Fin n → ℝ)
    (f : Fin m → Fin n) (hf : StrictMono f) (S : Finset (Fin m)) (hS : S.Nonempty) :
    minServer s (S.image f) (hS.image f) = f (minServer (s ∘ f) S hS) := by
  classical
  have hinf : (S.image f).inf' (hS.image f) s = S.inf' hS (s ∘ f) := by
    apply le_antisymm
    · obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS (s ∘ f)
      rw [hjm]
      exact Finset.inf'_le s (Finset.mem_image_of_mem f hj)
    · obtain ⟨y, hy, hym⟩ := Finset.exists_mem_eq_inf' (hS.image f) s
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rw [hym]
      exact Finset.inf'_le (s ∘ f) hj
  set A := (S.image f).filter (fun y ↦ s y = (S.image f).inf' (hS.image f) s)
  set B := S.filter (fun j ↦ (s ∘ f) j = S.inf' hS (s ∘ f))
  have hfilt : A = B.image f := by
    ext y
    simp only [A, B, Finset.mem_filter, Finset.mem_image, hinf, Function.comp_apply]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hy⟩
      exact ⟨j, ⟨hj, hy⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hy⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hy⟩
  have hne : B.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hS (s ∘ f)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  have hA_ne : A.Nonempty := hfilt ▸ hne.image f
  change A.min' _ = f (B.min' _)
  apply le_antisymm
  · apply Finset.min'_le
    exact hfilt ▸ Finset.mem_image_of_mem f (Finset.min'_mem B hne)
  · have hmem : A.min' hA_ne ∈ B.image f := hfilt ▸ Finset.min'_mem A hA_ne
    rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
    rw [← heq]
    exact hf.monotone (Finset.min'_le B j hj)

/-- `maxServer` commutes with strictly monotone embeddings `f : Fin m → Fin n`. -/
private theorem maxServer_image_strictMono {m n : ℕ} (s : Fin n → ℝ)
    (f : Fin m → Fin n) (hf : StrictMono f) (S : Finset (Fin m)) (hS : S.Nonempty) :
    maxServer s (S.image f) (hS.image f) = f (maxServer (s ∘ f) S hS) := by
  classical
  have hsup : (S.image f).sup' (hS.image f) s = S.sup' hS (s ∘ f) := by
    apply le_antisymm
    · obtain ⟨y, hy, hym⟩ := Finset.exists_mem_eq_sup' (hS.image f) s
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rw [hym]
      exact Finset.le_sup' (s ∘ f) hj
    · obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS (s ∘ f)
      rw [hjm]
      exact Finset.le_sup' s (Finset.mem_image_of_mem f hj)
  set A := (S.image f).filter (fun y ↦ s y = (S.image f).sup' (hS.image f) s)
  set B := S.filter (fun j ↦ (s ∘ f) j = S.sup' hS (s ∘ f))
  have hfilt : A = B.image f := by
    ext y
    simp only [A, B, Finset.mem_filter, Finset.mem_image, hsup, Function.comp_apply]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hy⟩
      exact ⟨j, ⟨hj, hy⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hy⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hy⟩
  have hne : B.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS (s ∘ f)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  have hA_ne : A.Nonempty := hfilt ▸ hne.image f
  change A.min' _ = f (B.min' _)
  apply le_antisymm
  · apply Finset.min'_le
    exact hfilt ▸ Finset.mem_image_of_mem f (Finset.min'_mem B hne)
  · have hmem : A.min' hA_ne ∈ B.image f := hfilt ▸ Finset.min'_mem A hA_ne
    rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
    rw [← heq]
    exact hf.monotone (Finset.min'_le B j hj)

/-! ### Definition of Algorithm LR (`main.tex:116-126`) -/

/-- Unmatched servers equal to `x`. -/
noncomputable def lrEqSet {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ) : Finset (Fin n) :=
  by classical exact U.filter fun j ↦ s j = x

/-- Unmatched servers strictly to the left of `x`. -/
noncomputable def lrLtSet {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ) : Finset (Fin n) :=
  by classical exact U.filter fun j ↦ s j < x

/-- Unmatched servers strictly to the right of `x`. -/
noncomputable def lrGtSet {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ) : Finset (Fin n) :=
  by classical exact U.filter fun j ↦ x < s j

/-- Predicate stating that `LR` reads an advice bit when serving request `x` with unmatched
server set `U`: no unmatched server equals `x`, and unmatched servers exist on both sides of `x`.
-/
def lrNeedsBit {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ) : Prop :=
  ¬ (lrEqSet s U x).Nonempty ∧ (lrLtSet s U x).Nonempty ∧ (lrGtSet s U x).Nonempty

/-- Characterization of `lrNeedsBit`. -/
theorem lrNeedsBit_iff {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)} {x : ℝ} :
    lrNeedsBit s U x ↔
      ¬ (lrEqSet s U x).Nonempty ∧ (lrLtSet s U x).Nonempty ∧ (lrGtSet s U x).Nonempty :=
  Iff.rfl

/-- Membership characterization for `lrEqSet`. -/
theorem mem_lrEqSet {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)} {x : ℝ} {j : Fin n} :
    j ∈ lrEqSet s U x ↔ j ∈ U ∧ s j = x := by
  classical
  simp [lrEqSet]

/-- Membership characterization for `lrLtSet`. -/
theorem mem_lrLtSet {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)} {x : ℝ} {j : Fin n} :
    j ∈ lrLtSet s U x ↔ j ∈ U ∧ s j < x := by
  classical
  simp [lrLtSet]

/-- Membership characterization for `lrGtSet`. -/
theorem mem_lrGtSet {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)} {x : ℝ} {j : Fin n} :
    j ∈ lrGtSet s U x ↔ j ∈ U ∧ x < s j := by
  classical
  simp [lrGtSet]

/-- When at most one server remains unmatched, `LR` never reads an advice bit. -/
theorem not_lrNeedsBit_of_card_le_one {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)}
    (hcard : U.card ≤ 1) (x : ℝ) : ¬ lrNeedsBit s U x := by
  rintro ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [mem_lrLtSet] at ha
  rw [mem_lrGtSet] at hb
  have hab : a ≠ b := fun h ↦ by
    subst h
    linarith [ha.2, hb.2]
  have hsub : ({a, b} : Finset (Fin n)) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha.1
    · exact hb.1
  have h2 : 2 ≤ U.card := by
    calc 2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
      _ ≤ U.card := Finset.card_le_card hsub
  omega

/-- Server selected by `LR` when no advice bit is needed (`main.tex:118-120`). -/
noncomputable def lrStepNoBit {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hU : U.Nonempty) : Fin n := by
  classical
  exact if heq : (lrEqSet s U x).Nonempty then
    minServer s (lrEqSet s U x) heq
  else if hlt : (lrLtSet s U x).Nonempty then
    maxServer s (lrLtSet s U x) hlt
  else
    minServer s (lrGtSet s U x) (by
      obtain ⟨j, hj⟩ := hU
      rcases lt_trichotomy (s j) x with h1 | h2 | h3
      · exact False.elim (hlt ⟨j, mem_lrLtSet.mpr ⟨hj, h1⟩⟩)
      · exact False.elim (heq ⟨j, mem_lrEqSet.mpr ⟨hj, h2⟩⟩)
      · exact ⟨j, mem_lrGtSet.mpr ⟨hj, h3⟩⟩)

/-- Server selected by `LR` after reading advice bit `b` (`false` = 0 = left, `true` = 1 = right;
`main.tex:122-125`). -/
noncomputable def lrStepWithBit {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hneed : lrNeedsBit s U x) (b : Bool) : Fin n :=
  match b with
  | false => maxServer s (lrLtSet s U x) hneed.2.1
  | true => minServer s (lrGtSet s U x) hneed.2.2

/-- `lrStepNoBit` always chooses an unmatched server in `U`. -/
theorem lrStepNoBit_mem {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hU : U.Nonempty) : lrStepNoBit s U x hU ∈ U := by
  classical
  unfold lrStepNoBit
  split_ifs with heq hlt
  · exact (mem_lrEqSet.mp (minServer_mem s _ heq)).1
  · exact (mem_lrLtSet.mp (maxServer_mem s _ hlt)).1
  · exact (mem_lrGtSet.mp (minServer_mem s _ _)).1

/-- When an unmatched server equals `x`, `lrStepNoBit` picks `minServer` of `lrEqSet`. -/
theorem lrStepNoBit_of_eq {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hU : U.Nonempty) (heq : (lrEqSet s U x).Nonempty) :
    lrStepNoBit s U x hU = minServer s (lrEqSet s U x) heq := by
  classical
  unfold lrStepNoBit
  rw [dite_eq_left heq]

/-- When no unmatched server equals `x` and some is `< x`, `lrStepNoBit` picks `maxServer` of
`lrLtSet`. -/
theorem lrStepNoBit_of_lt {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hU : U.Nonempty) (heq : ¬ (lrEqSet s U x).Nonempty) (hlt : (lrLtSet s U x).Nonempty) :
    lrStepNoBit s U x hU = maxServer s (lrLtSet s U x) hlt := by
  classical
  unfold lrStepNoBit
  rw [dite_eq_right heq, dite_eq_left hlt]

/-- When all unmatched servers are `> x`, `lrStepNoBit` picks `minServer` of `lrGtSet`. -/
theorem lrStepNoBit_of_gt {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hU : U.Nonempty) (heq : ¬ (lrEqSet s U x).Nonempty) (hlt : ¬ (lrLtSet s U x).Nonempty)
    (hgt : (lrGtSet s U x).Nonempty) :
    lrStepNoBit s U x hU = minServer s (lrGtSet s U x) hgt := by
  classical
  unfold lrStepNoBit
  rw [dite_eq_right heq, dite_eq_right hlt]

/-- `lrStepWithBit` always chooses an unmatched server in `U`. -/
theorem lrStepWithBit_mem {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hneed : lrNeedsBit s U x) (b : Bool) :
    lrStepWithBit s U x hneed b ∈ U := by
  cases b with
  | false => exact (mem_lrLtSet.mp (maxServer_mem s _ hneed.2.1)).1
  | true => exact (mem_lrGtSet.mp (minServer_mem s _ hneed.2.2)).1

/-- On bit `false` (`0`), `lrStepWithBit` picks `maxServer` of `lrLtSet`. -/
theorem lrStepWithBit_false {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hneed : lrNeedsBit s U x) :
    lrStepWithBit s U x hneed false =
      maxServer s (lrLtSet s U x) (lrNeedsBit_iff.mp hneed).2.1 := by
  rfl

/-- On bit `true` (`1`), `lrStepWithBit` picks `minServer` of `lrGtSet`. -/
theorem lrStepWithBit_true {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ)
    (hneed : lrNeedsBit s U x) :
    lrStepWithBit s U x hneed true =
      minServer s (lrGtSet s U x) (lrNeedsBit_iff.mp hneed).2.2 := by
  rfl

/-- Single-step advice reader of `LR` given the current set of unmatched servers `U`. -/
noncomputable def lrReader {n : ℕ} (s : Fin n → ℝ) (U : Finset (Fin n)) (x : ℝ) :
    List Bool → Option (Fin n) := by
  classical
  exact if hU : U.Nonempty then
    if hneed : lrNeedsBit s U x then
      fun curBits ↦ match curBits with
        | [b] => some (lrStepWithBit s U x hneed b)
        | _ => none
    else
      fun curBits ↦ match curBits with
        | [] => some (lrStepNoBit s U x hU)
        | _ => none
  else
    fun _ ↦ none

/-- Replays the unmatched server set and unread suffix of `bits` after the first `k` steps of `LR`,
returning `none` if `bits` is exhausted before a required bit is read. -/
noncomputable def lrReplayState {n : ℕ} (s : Fin n → ℝ) :
    (k : ℕ) → (Fin k → ℝ) → List Bool → Option (Finset (Fin n) × List Bool)
  | 0, _, bits => some (Finset.univ, bits)
  | k + 1, rPref, bits => by
    classical
    exact match lrReplayState s k (fun j ↦ rPref j.castSucc) bits with
    | none => none
    | some (U, rem) =>
      let x := rPref (Fin.last k)
      if hU : U.Nonempty then
        if hneed : lrNeedsBit s U x then
          match rem with
          | b :: rem' => some (U.erase (lrStepWithBit s U x hneed b), rem')
          | [] => none
        else
          some (U.erase (lrStepNoBit s U x hU), rem)
      else
        none

/-- Algorithm `LR` (`main.tex:116-126`) packaged as a deterministic `OnlineAdviceAlg`. -/
noncomputable def algorithmLR : OnlineAdviceAlg where
  step {_} i s rPref pastBits curBits :=
    match lrReplayState s i.1 (fun j ↦ rPref ⟨j.1, Nat.lt_succ_of_lt j.2⟩) pastBits with
    | none => none
    | some (U, _) => lrReader s U (rPref (Fin.last i.1)) curBits

/-! ### Commutation with strictly monotone server embeddings -/

private theorem lrEqSet_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (U : Finset (Fin m)) (x : ℝ) :
    lrEqSet s (U.image f) x = (lrEqSet (s ∘ f) U x).image f := by
  classical
  ext y
  simp only [mem_lrEqSet, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hy⟩
    exact ⟨j, ⟨hj, hy⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hy⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hy⟩

private theorem lrLtSet_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (U : Finset (Fin m)) (x : ℝ) :
    lrLtSet s (U.image f) x = (lrLtSet (s ∘ f) U x).image f := by
  classical
  ext y
  simp only [mem_lrLtSet, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hy⟩
    exact ⟨j, ⟨hj, hy⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hy⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hy⟩

private theorem lrGtSet_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (U : Finset (Fin m)) (x : ℝ) :
    lrGtSet s (U.image f) x = (lrGtSet (s ∘ f) U x).image f := by
  classical
  ext y
  simp only [mem_lrGtSet, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hy⟩
    exact ⟨j, ⟨hj, hy⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hy⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hy⟩

/-- `lrNeedsBit` commutes with server embeddings. -/
theorem lrNeedsBit_image_iff {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (U : Finset (Fin m)) (x : ℝ) :
    lrNeedsBit s (U.image f) x ↔ lrNeedsBit (s ∘ f) U x := by
  unfold lrNeedsBit
  rw [lrEqSet_image, lrLtSet_image, lrGtSet_image]
  simp

/-- `lrStepNoBit` commutes with strictly monotone server embeddings. -/
theorem lrStepNoBit_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (hf : StrictMono f) (U : Finset (Fin m)) (x : ℝ) (hU : U.Nonempty) :
    lrStepNoBit s (U.image f) x (hU.image f) = f (lrStepNoBit (s ∘ f) U x hU) := by
  classical
  unfold lrStepNoBit
  have heq_iff : (lrEqSet s (U.image f) x).Nonempty ↔ (lrEqSet (s ∘ f) U x).Nonempty := by
    rw [lrEqSet_image]; simp
  have hlt_iff : (lrLtSet s (U.image f) x).Nonempty ↔ (lrLtSet (s ∘ f) U x).Nonempty := by
    rw [lrLtSet_image]; simp
  by_cases heq : (lrEqSet (s ∘ f) U x).Nonempty
  · rw [dite_eq_left (heq_iff.mpr heq), dite_eq_left heq]
    simp only [lrEqSet_image]
    exact minServer_image_strictMono s f hf _ heq
  · rw [dite_eq_right (by rwa [heq_iff]), dite_eq_right heq]
    by_cases hlt : (lrLtSet (s ∘ f) U x).Nonempty
    · rw [dite_eq_left (hlt_iff.mpr hlt), dite_eq_left hlt]
      simp only [lrLtSet_image]
      exact maxServer_image_strictMono s f hf _ hlt
    · rw [dite_eq_right (by rwa [hlt_iff]), dite_eq_right hlt]
      simp only [lrGtSet_image]
      exact minServer_image_strictMono s f hf _ _

/-- `lrStepWithBit` commutes with strictly monotone server embeddings. -/
theorem lrStepWithBit_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (hf : StrictMono f) (U : Finset (Fin m)) (x : ℝ)
    (hneed : lrNeedsBit (s ∘ f) U x) (b : Bool) :
    lrStepWithBit s (U.image f) x ((lrNeedsBit_image_iff s f U x).mpr hneed) b =
      f (lrStepWithBit (s ∘ f) U x hneed b) := by
  cases b with
  | false =>
    unfold lrStepWithBit
    simp only [lrLtSet_image]
    exact maxServer_image_strictMono s f hf _ hneed.2.1
  | true =>
    unfold lrStepWithBit
    simp only [lrGtSet_image]
    exact minServer_image_strictMono s f hf _ hneed.2.2

private theorem lrReader_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (hf : StrictMono f) (U : Finset (Fin m)) (x : ℝ) (curBits : List Bool) :
    lrReader s (U.image f) x curBits = (lrReader (s ∘ f) U x curBits).map f := by
  classical
  unfold lrReader
  by_cases hU : U.Nonempty
  · rw [dite_eq_left (hU.image f), dite_eq_left hU]
    by_cases hneed : lrNeedsBit (s ∘ f) U x
    · rw [dite_eq_left ((lrNeedsBit_image_iff s f U x).mpr hneed), dite_eq_left hneed]
      cases curBits with
      | nil => rfl
      | cons b tl =>
        cases tl with
        | nil =>
          simp only [Option.map_some]
          exact congrArg some (lrStepWithBit_image s f hf U x hneed b)
        | cons _ _ => rfl
    · rw [dite_eq_right ((lrNeedsBit_image_iff s f U x).not.mpr hneed),
        dite_eq_right hneed]
      cases curBits with
      | nil =>
        simp only [Option.map_some]
        exact congrArg some (lrStepNoBit_image s f hf U x hU)
      | cons _ _ => rfl
  · rw [dite_eq_right (by simpa using hU), dite_eq_right hU]
    rfl

/-! ### Replay consistency and advice upper bound -/

/-- Appending unread trailing bits to a successful `lrReplayState` preserves the state and
appends the trailing bits to the remainder. -/
private theorem lrReplayState_append {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (rPref : Fin k → ℝ)
    (u v : List Bool) (U : Finset (Fin n)) (rem : List Bool)
    (h : lrReplayState s k rPref u = some (U, rem)) :
    lrReplayState s k rPref (u ++ v) = some (U, rem ++ v) := by
  induction k generalizing U rem with
  | zero =>
    simp only [lrReplayState, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by simp [h.2]⟩
  | succ k ih =>
    classical
    unfold lrReplayState at h ⊢
    cases hprev : lrReplayState s k (fun j ↦ rPref j.castSucc) u with
    | none =>
      rw [hprev] at h
      exact nomatch h
    | some p =>
      rcases p with ⟨Uprev, remPrev⟩
      rw [hprev] at h
      rw [ih (fun j ↦ rPref j.castSucc) Uprev remPrev hprev]
      dsimp only at h ⊢
      split_ifs at h ⊢ with hU hneed
      · cases remPrev with
        | nil => exact nomatch h
        | cons b tl =>
          simp only [List.cons_append, Option.some.injEq, Prod.mk.injEq] at h ⊢
          exact ⟨h.1, by simp [h.2]⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨h.1, by simp [h.2]⟩

/-- `lrReader` reads `0` bits when `¬ lrNeedsBit` and `1` bit when `lrNeedsBit`. -/
private theorem readsFrom_lrReader_iff {n : ℕ} {s : Fin n → ℝ} {U : Finset (Fin n)} {x : ℝ}
    {φ : ℕ → Bool} {pos len : ℕ} {j : Fin n} (hU : U.Nonempty) :
    ReadsFrom (lrReader s U x) φ pos len j ↔
      (∃ hneed : lrNeedsBit s U x, len = 1 ∧ j = lrStepWithBit s U x hneed (φ pos)) ∨
      (¬ lrNeedsBit s U x ∧ len = 0 ∧ j = lrStepNoBit s U x hU) := by
  classical
  constructor
  · intro hrf
    by_cases hneed : lrNeedsBit s U x
    · left
      refine ⟨hneed, ?_⟩
      have h1 : lrReader s U x (tapeSlice φ pos len) = some j := hrf.eq_some
      unfold lrReader at h1
      rw [dite_eq_left hU, dite_eq_left hneed] at h1
      cases hts : tapeSlice φ pos len with
      | nil =>
        rw [hts] at h1
        exact nomatch h1
      | cons b tl =>
        rw [hts] at h1
        cases tl with
        | nil =>
          have hlen : len = 1 := by
            have := congrArg List.length hts
            simpa using this
          subst hlen
          rw [tapeSlice_one] at hts
          have hb : φ pos = b := (List.cons.inj hts).1
          subst hb
          exact ⟨rfl, (Option.some.inj h1).symm⟩
        | cons _ _ => exact nomatch h1
    · right
      refine ⟨hneed, ?_⟩
      have h1 : lrReader s U x (tapeSlice φ pos len) = some j := hrf.eq_some
      unfold lrReader at h1
      rw [dite_eq_left hU, dite_eq_right hneed] at h1
      cases hts : tapeSlice φ pos len with
      | nil =>
        have hlen : len = 0 := by
          have := congrArg List.length hts
          simpa using this
        rw [hts] at h1
        exact ⟨hlen, (Option.some.inj h1).symm⟩
      | cons _ _ =>
        rw [hts] at h1
        exact nomatch h1
  · rintro (⟨hneed, rfl, rfl⟩ | ⟨hno, rfl, rfl⟩)
    · refine ReadsFrom.mk ?_ ?_
      · unfold lrReader
        rw [dite_eq_left hU, dite_eq_left hneed, tapeSlice_one]
      · intro len' hlt
        have h0 : len' = 0 := by omega
        subst h0
        unfold lrReader
        rw [dite_eq_left hU, dite_eq_left hneed, tapeSlice_zero]
    · refine ReadsFrom.mk ?_ (fun _ hlt ↦ by omega)
      unfold lrReader
      rw [dite_eq_left hU, dite_eq_right hno, tapeSlice_zero]

/-- Along any run of `algorithmLR`, `lrReplayState` at step `k` equals `some (U_k, [])` where
`U_k` has cardinality `n - k`. -/
private theorem algorithmLR_hasRun_replay {n : ℕ} {s r : Fin n → ℝ} {φ : ℕ → Bool}
    {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (hrun : algorithmLR.HasRun s r φ pos π) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∃ U : Finset (Fin n),
        U.card = n - k ∧
        lrReplayState s k (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos ⟨k, by omega⟩)) =
          some (U, []) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Finset.univ, by simp, ?_⟩
    have h0 : pos ⟨0, by omega⟩ = 0 := hrun.pos_zero
    rw [h0, tapeSlice_zero]
    rfl
  | succ k ih =>
    intro hkn
    obtain ⟨U, hcard, hrep⟩ := ih (by omega)
    let i : Fin n := ⟨k, by omega⟩
    have hrf := hrun.step_readsFrom i
    have hle : pos i.castSucc ≤ pos i.succ := hrun.pos_step_le i
    have hrep_i : lrReplayState s i.1 (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos i.castSucc)) =
        some (U, []) := hrep
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    have hstep_eq : algorithmLR.step i s (fun j ↦ r ⟨j.1, by omega⟩)
        (tapeSlice φ 0 (pos i.castSucc)) = lrReader s U (r i) := by
      funext curBits
      simp only [algorithmLR]
      have harg : (fun j : Fin i.1 ↦ r ⟨j.1, by omega⟩) =
          (fun j : Fin i.1 ↦ r ⟨(⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (i.1 + 1)).1, by omega⟩) :=
        rfl
      rw [← harg, hrep_i]
      rfl
    rw [hstep_eq] at hrf
    have hcases := (readsFrom_lrReader_iff hU).mp hrf
    have hts : tapeSlice φ 0 (pos i.succ) =
        tapeSlice φ 0 (pos i.castSucc) ++
        tapeSlice φ (pos i.castSucc) (pos i.succ - pos i.castSucc) := by
      have := tapeSlice_append φ 0 (pos i.castSucc) (pos i.succ - pos i.castSucc)
      simpa only [zero_add, Nat.add_sub_cancel' hle] using this.symm
    have hrep_app := lrReplayState_append s k (fun j ↦ r ⟨j.1, by omega⟩)
      (tapeSlice φ 0 (pos i.castSucc))
      (tapeSlice φ (pos i.castSucc) (pos i.succ - pos i.castSucc)) U [] hrep_i
    rw [← hts, List.nil_append] at hrep_app
    rcases hcases with ⟨hneed, hlen, hchoice⟩ | ⟨hno, hlen, hchoice⟩
    · refine ⟨U.erase (lrStepWithBit s U (r i) hneed (φ (pos i.castSucc))), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem (lrStepWithBit_mem s U (r i) hneed _)]
        omega
      · classical
        unfold lrReplayState
        have harg : (fun j : Fin k ↦ r ⟨(j.castSucc : Fin (k + 1)).1, by omega⟩) =
            (fun j : Fin k ↦ r ⟨j.1, by omega⟩) := rfl
        rw [harg]
        have hts_eq : tapeSlice φ 0 (pos ⟨k + 1, by omega⟩) = tapeSlice φ 0 (pos i.succ) := rfl
        rw [hts_eq, hrep_app]
        dsimp only
        have hr_last : r ⟨(Fin.last k).1, by omega⟩ = r i := rfl
        rw [hr_last, dite_eq_left hU, dite_eq_left hneed, hlen, tapeSlice_one]
    · refine ⟨U.erase (lrStepNoBit s U (r i) hU), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem (lrStepNoBit_mem s U (r i) hU)]
        omega
      · classical
        unfold lrReplayState
        have harg : (fun j : Fin k ↦ r ⟨(j.castSucc : Fin (k + 1)).1, by omega⟩) =
            (fun j : Fin k ↦ r ⟨j.1, by omega⟩) := rfl
        rw [harg]
        have hts_eq : tapeSlice φ 0 (pos ⟨k + 1, by omega⟩) = tapeSlice φ 0 (pos i.succ) := rfl
        rw [hts_eq, hrep_app]
        dsimp only
        have hr_last : r ⟨(Fin.last k).1, by omega⟩ = r i := rfl
        rw [hr_last, dite_eq_left hU, dite_eq_right hno, hlen, tapeSlice_zero]

/-- Every run of Algorithm `LR` on `n` servers reads at most `n - 1` bits of advice
(`main.tex:129, 133`). -/
theorem algorithmLR_bits_le {n : ℕ} {s r : Fin n → ℝ} {φ : ℕ → Bool}
    {pos : Fin (n + 1) → ℕ} {π : Equiv.Perm (Fin n)}
    (hrun : algorithmLR.HasRun s r φ pos π) :
    pos (Fin.last n) ≤ n - 1 := by
  cases n with
  | zero =>
    have : pos (Fin.last 0) = 0 := hrun.pos_zero
    omega
  | succ m =>
    have hstep : ∀ k (hk : k ≤ m), pos ⟨k, by omega⟩ ≤ k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact le_of_eq hrun.pos_zero
      | succ k ih =>
        intro hkm
        let i : Fin (m + 1) := ⟨k, by omega⟩
        obtain ⟨U, hcard, hrep⟩ := algorithmLR_hasRun_replay hrun k (by omega)
        have hU : U.Nonempty := Finset.card_pos.mp (by omega)
        have hrf := hrun.step_readsFrom i
        have hrep_i : lrReplayState s i.1 (fun j ↦ r ⟨j.1, by omega⟩)
            (tapeSlice φ 0 (pos i.castSucc)) = some (U, []) := hrep
        have hstep_eq : algorithmLR.step i s (fun j ↦ r ⟨j.1, by omega⟩)
            (tapeSlice φ 0 (pos i.castSucc)) = lrReader s U (r i) := by
          funext curBits
          simp only [algorithmLR]
          have harg : (fun j : Fin i.1 ↦ r ⟨j.1, by omega⟩) =
              (fun j : Fin i.1 ↦ r ⟨(⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (i.1 + 1)).1, by omega⟩) :=
            rfl
          rw [← harg, hrep_i]
          rfl
        rw [hstep_eq] at hrf
        have hle := hrun.pos_step_le i
        have hprev : pos i.castSucc ≤ k := ih (by omega)
        rcases (readsFrom_lrReader_iff hU).mp hrf with ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩ <;>
          (change pos i.succ ≤ k + 1; omega)
    have hm := hstep m le_rfl
    let ilast : Fin (m + 1) := Fin.last m
    obtain ⟨U, hcard, hrep⟩ := algorithmLR_hasRun_replay hrun m (by omega)
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    have hno : ¬ lrNeedsBit s U (r ilast) :=
      not_lrNeedsBit_of_card_le_one (by omega) (r ilast)
    have hrf := hrun.step_readsFrom ilast
    have hrep_last : lrReplayState s ilast.1 (fun j ↦ r ⟨j.1, by omega⟩)
        (tapeSlice φ 0 (pos ilast.castSucc)) = some (U, []) := hrep
    have hstep_eq : algorithmLR.step ilast s (fun j ↦ r ⟨j.1, by omega⟩)
        (tapeSlice φ 0 (pos ilast.castSucc)) = lrReader s U (r ilast) := by
      funext curBits
      simp only [algorithmLR]
      have harg : (fun j : Fin ilast.1 ↦ r ⟨j.1, by omega⟩) =
          (fun j : Fin ilast.1 ↦
            r ⟨(⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (ilast.1 + 1)).1, by omega⟩) :=
        rfl
      rw [← harg, hrep_last]
      rfl
    rw [hstep_eq] at hrf
    have hle := hrun.pos_step_le ilast
    rcases (readsFrom_lrReader_iff hU).mp hrf with ⟨hneed, _, _⟩ | ⟨_, hlen, _⟩
    · exact False.elim (hno hneed)
    · change pos ilast.succ ≤ m
      have : pos ilast.castSucc ≤ m := hm
      omega

/-! ### Cons-lifting lemma for `algorithmLR.HasRun` -/

/-- The image of `Finset.univ` under `j₀.succAbove` is `Finset.univ.erase j₀`. -/
theorem image_succAbove_univ {n : ℕ} (j₀ : Fin (n + 1)) :
    (Finset.univ : Finset (Fin n)).image j₀.succAbove = Finset.univ.erase j₀ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨x, rfl⟩
    exact Fin.succAbove_ne j₀ x
  · intro hne
    exact Fin.exists_succAbove_eq hne

/-- Permutation on `Fin (n + 1)` sending `0 ↦ j₀` and `i.succ ↦ j₀.succAbove (π' i)`. -/
noncomputable def consPerm {n : ℕ} (j₀ : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases j₀ (fun i ↦ j₀.succAbove (π' i))) (by
    refine Finite.injective_iff_bijective.mp ?_
    intro a b
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (fun _ ↦ rfl) (fun b' hab ↦ ?_) b
      exact False.elim ((Fin.succAbove_ne j₀ (π' b')) hab.symm)
    · refine Fin.cases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b
      · exact False.elim ((Fin.succAbove_ne j₀ (π' a')) hab)
      · exact congrArg Fin.succ (π'.injective (Fin.succAbove_right_injective hab)))

/-- `consPerm j₀ π'` sends `0` to `j₀`. -/
@[simp]
theorem consPerm_zero {n : ℕ} (j₀ : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    consPerm j₀ π' 0 = j₀ := by
  simp [consPerm]

/-- `consPerm j₀ π'` sends `i.succ` to `j₀.succAbove (π' i)`. -/
@[simp]
theorem consPerm_succ {n : ℕ} (j₀ : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) (i : Fin n) :
    consPerm j₀ π' i.succ = j₀.succAbove (π' i) := by
  simp [consPerm]

/-- Cost decomposition for `consPerm`. -/
theorem matchingCost_consPerm {n : ℕ} (s r : Fin (n + 1) → ℝ)
    (j₀ : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    matchingCost s r (consPerm j₀ π') =
      |r 0 - s j₀| + matchingCost (s ∘ j₀.succAbove) (r ∘ Fin.succ) π' := by
  rw [matchingCost_eq_sum, matchingCost_eq_sum, Fin.sum_univ_succ]
  simp only [consPerm_zero, consPerm_succ, Function.comp_apply]

/-- Restriction of a permutation `π` with `π 0 = j₀` to `Fin n`. -/
private theorem exists_consPerm_of_apply_zero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    {j₀ : Fin (n + 1)} (h0 : π 0 = j₀) :
    ∃ π' : Equiv.Perm (Fin n), π = consPerm j₀ π' := by
  have hne : ∀ i : Fin n, π i.succ ≠ j₀ := by
    intro i heq
    have := π.injective (heq.trans h0.symm)
    exact Fin.succ_ne_zero i this
  let f : Fin n → Fin n := fun i ↦ Classical.choose (Fin.exists_succAbove_eq (hne i))
  have hf_spec : ∀ i : Fin n, j₀.succAbove (f i) = π i.succ :=
    fun i ↦ Classical.choose_spec (Fin.exists_succAbove_eq (hne i))
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : π a.succ = π b.succ := by rw [← hf_spec a, ← hf_spec b, hab]
    exact Fin.succ_injective _ (π.injective h1)
  let π' : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π', Equiv.ext fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i⟩
  · rw [consPerm_zero, h0]
  · rw [consPerm_succ]
    exact (hf_spec k).symm

/-- `lrReplayState` on `Fin (n + 1)` after step 0 choosing `j₀` commutes with `j₀.succAbove`. -/
private theorem lrReplayState_cons {n : ℕ} (s : Fin (n + 1) → ℝ) (j₀ : Fin (n + 1))
    (r0 : ℝ) (pref0 : List Bool)
    (hstep0 : lrReplayState s 1 (fun _ ↦ r0) pref0 = some (Finset.univ.erase j₀, []))
    (k : ℕ) (rPref : Fin (k + 1) → ℝ) (hr0 : rPref 0 = r0) (bits : List Bool)
    (U' : Finset (Fin n)) (rem : List Bool)
    (hsub : lrReplayState (s ∘ j₀.succAbove) k (fun j ↦ rPref j.succ) bits = some (U', rem)) :
    lrReplayState s (k + 1) rPref (pref0 ++ bits) = some (U'.image j₀.succAbove, rem) := by
  induction k generalizing U' rem with
  | zero =>
    simp only [lrReplayState, Option.some.injEq, Prod.mk.injEq] at hsub
    rcases hsub with ⟨rfl, rfl⟩
    have hr_eq : rPref = fun _ ↦ r0 := by
      ext ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact hr0
    rw [hr_eq]
    have happ := lrReplayState_append s 1 (fun _ ↦ r0) pref0 bits (Finset.univ.erase j₀) [] hstep0
    rw [image_succAbove_univ]
    simpa only [List.nil_append] using happ
  | succ k ih =>
    classical
    unfold lrReplayState at hsub ⊢
    cases hprev : lrReplayState (s ∘ j₀.succAbove) k
        (fun j ↦ (fun j : Fin (k + 1) ↦ rPref j.succ) j.castSucc) bits with
    | none =>
      rw [hprev] at hsub
      exact nomatch hsub
    | some p =>
      rcases p with ⟨Uprev, remPrev⟩
      rw [hprev] at hsub
      have hrec := ih (fun j ↦ rPref j.castSucc) hr0 Uprev remPrev hprev
      rw [hrec]
      dsimp only at hsub ⊢
      have hlast : rPref (Fin.last (k + 1)) = (fun j : Fin (k + 1) ↦ rPref j.succ) (Fin.last k) :=
        rfl
      rw [hlast]
      by_cases hU : Uprev.Nonempty
      · rw [dite_eq_left (hU.image j₀.succAbove)]
        rw [dite_eq_left hU] at hsub
        by_cases hneed : lrNeedsBit (s ∘ j₀.succAbove) Uprev (rPref (Fin.last k).succ)
        · rw [dite_eq_left ((lrNeedsBit_image_iff s j₀.succAbove Uprev _).mpr hneed)]
          rw [dite_eq_left hneed] at hsub
          cases remPrev with
          | nil => exact nomatch hsub
          | cons b tl =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hsub ⊢
            rcases hsub with ⟨rfl, rfl⟩
            refine ⟨?_, rfl⟩
            rw [lrStepWithBit_image s j₀.succAbove (Fin.strictMono_succAbove j₀) Uprev _ hneed b]
            rw [Finset.image_erase (Fin.strictMono_succAbove j₀).injective]
        · rw [dite_eq_right ((lrNeedsBit_image_iff s j₀.succAbove Uprev _).not.mpr hneed)]
          rw [dite_eq_right hneed] at hsub
          simp only [Option.some.injEq, Prod.mk.injEq] at hsub ⊢
          rcases hsub with ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩
          rw [lrStepNoBit_image s j₀.succAbove (Fin.strictMono_succAbove j₀) Uprev _ hU]
          rw [Finset.image_erase (Fin.strictMono_succAbove j₀).injective]
      · rw [dite_eq_right hU] at hsub
        exact nomatch hsub

/-- Prepends a single valid step of `LR` at `r 0` onto a valid `algorithmLR.HasRun` of the
reduced `n`-server subproblem `(s ∘ j₀.succAbove, r ∘ Fin.succ)`. -/
theorem algorithmLR_hasRun_cons {n : ℕ} (s r : Fin (n + 1) → ℝ)
    (bOpt : Option Bool) (j₀ : Fin (n + 1))
    (h0 : (∃ hneed : lrNeedsBit s Finset.univ (r 0), ∃ b, bOpt = some b ∧
        j₀ = lrStepWithBit s Finset.univ (r 0) hneed b) ∨
      (¬ lrNeedsBit s Finset.univ (r 0) ∧ bOpt = none ∧
        j₀ = lrStepNoBit s Finset.univ (r 0) Finset.univ_nonempty))
    {φ' : ℕ → Bool} {pos' : Fin (n + 1) → ℕ} {π' : Equiv.Perm (Fin n)}
    (hrun' : algorithmLR.HasRun (s ∘ j₀.succAbove) (r ∘ Fin.succ) φ' pos' π') :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 2) → ℕ),
      algorithmLR.HasRun s r φ pos (consPerm j₀ π') := by
  let shift : ℕ := match bOpt with | none => 0 | some _ => 1
  let φ : ℕ → Bool := match bOpt with
    | none => φ'
    | some b => fun t ↦ match t with | 0 => b | t + 1 => φ' t
  let pos : Fin (n + 2) → ℕ := Fin.cases 0 (fun i ↦ shift + pos' i)
  have hpos0 : pos 0 = 0 := rfl
  have hpos_succ : ∀ i : Fin (n + 1), pos i.succ = shift + pos' i := fun _ ↦ rfl
  have hpref0_eq : tapeSlice φ 0 shift = match bOpt with | none => [] | some b => [b] := by
    cases bOpt with
    | none => exact tapeSlice_zero φ' 0
    | some b => exact tapeSlice_one φ 0
  have hstep0_rep : lrReplayState s 1 (fun _ ↦ r 0) (tapeSlice φ 0 shift) =
      some (Finset.univ.erase j₀, []) := by
    classical
    rcases h0 with ⟨hneed, b, rfl, rfl⟩ | ⟨hno, rfl, rfl⟩
    · unfold lrReplayState
      simp only [lrReplayState, dite_eq_left Finset.univ_nonempty, dite_eq_left hneed]
      rw [hpref0_eq]
    · unfold lrReplayState
      simp only [lrReplayState, dite_eq_left Finset.univ_nonempty, dite_eq_right hno]
      rw [hpref0_eq]
  have hslice_shift : ∀ m : ℕ, tapeSlice φ 0 (shift + m) =
      tapeSlice φ 0 shift ++ tapeSlice φ' 0 m := by
    intro m
    rw [← tapeSlice_append φ 0 shift m, zero_add]
    congr 1
    cases bOpt with
    | none => rfl
    | some b =>
      refine tapeSlice_eq_of_shift fun j _ ↦ ?_
      rw [zero_add]
      change (match 1 + j with | 0 => b | t + 1 => φ' t) = φ' j
      have : 1 + j = j + 1 := by omega
      rw [this]
  refine ⟨φ, pos, OnlineAdviceAlg.HasRun.mk hpos0 ?_ ?_⟩
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · change pos 0 ≤ pos (Fin.succ 0)
      rw [hpos0, hpos_succ]
      omega
    · change pos k.castSucc.succ ≤ pos k.succ.succ
      rw [hpos_succ, hpos_succ]
      have := hrun'.pos_step_le k
      omega
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have hpos1 : pos (Fin.succ 0) = shift := by
        rw [hpos_succ, hrun'.pos_zero, add_zero]
      change ReadsFrom (algorithmLR.step 0 s (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 (pos 0)))
        φ (pos 0) (pos (Fin.succ 0) - pos 0) (consPerm j₀ π' 0)
      rw [hpos0, hpos1, Nat.sub_zero, consPerm_zero]
      have hst : algorithmLR.step 0 s (fun j ↦ r ⟨j.1, by omega⟩) (tapeSlice φ 0 0) =
          lrReader s Finset.univ (r 0) := by
        funext curBits
        simp [algorithmLR, lrReplayState]
      rw [hst]
      rw [readsFrom_lrReader_iff Finset.univ_nonempty]
      rcases h0 with ⟨hneed, b, rfl, rfl⟩ | ⟨hno, rfl, rfl⟩
      · exact Or.inl ⟨hneed, rfl, rfl⟩
      · exact Or.inr ⟨hno, rfl, rfl⟩
    · change ReadsFrom
        (algorithmLR.step k.succ s (fun j ↦ r ⟨j.1, by omega⟩)
          (tapeSlice φ 0 (pos k.castSucc.succ)))
        φ (pos k.castSucc.succ) (pos k.succ.succ - pos k.castSucc.succ) (consPerm j₀ π' k.succ)
      rw [hpos_succ, hpos_succ, Nat.add_sub_add_left, consPerm_succ]
      obtain ⟨U', _, hrep'⟩ := algorithmLR_hasRun_replay hrun' k.1 (Nat.le_of_lt k.2)
      have hrep_lift := lrReplayState_cons s j₀ (r 0) (tapeSlice φ 0 shift) hstep0_rep k.1
        (fun j : Fin (k.1 + 1) ↦ r ⟨j.1, by omega⟩) rfl (tapeSlice φ' 0 (pos' k.castSucc))
        U' [] hrep'
      rw [← hslice_shift (pos' k.castSucc)] at hrep_lift
      have hrep_lift' : lrReplayState s k.succ.1 (fun j ↦ r ⟨j.1, by omega⟩)
          (tapeSlice φ 0 (shift + pos' k.castSucc)) = some (U'.image j₀.succAbove, []) :=
        hrep_lift
      have hst : algorithmLR.step k.succ s (fun j ↦ r ⟨j.1, by omega⟩)
          (tapeSlice φ 0 (shift + pos' k.castSucc)) =
          lrReader s (U'.image j₀.succAbove) (r k.succ) := by
        funext curBits
        simp only [algorithmLR]
        have harg : (fun j : Fin k.succ.1 ↦
            r ⟨(⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (k.succ.1 + 1)).1, by omega⟩) =
            (fun j : Fin k.succ.1 ↦ r ⟨j.1, by omega⟩) := rfl
        rw [harg, hrep_lift']
        rfl
      rw [hst]
      have hrf' := hrun'.step_readsFrom k
      have hrep'_k : lrReplayState (s ∘ j₀.succAbove) k.1
          (fun j ↦ (r ∘ Fin.succ) ⟨j.1, by omega⟩) (tapeSlice φ' 0 (pos' k.castSucc)) =
          some (U', []) := hrep'
      have hst' : algorithmLR.step k (s ∘ j₀.succAbove)
          (fun j ↦ (r ∘ Fin.succ) ⟨j.1, by omega⟩) (tapeSlice φ' 0 (pos' k.castSucc)) =
          lrReader (s ∘ j₀.succAbove) U' ((r ∘ Fin.succ) k) := by
        funext curBits
        simp only [algorithmLR]
        have harg : (fun j : Fin k.1 ↦ (r ∘ Fin.succ)
            ⟨(⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (k.1 + 1)).1, by omega⟩) =
            (fun j : Fin k.1 ↦ (r ∘ Fin.succ) ⟨j.1, by omega⟩) := rfl
        rw [harg, hrep'_k]
        rfl
      rw [hst'] at hrf'
      have hslice_eq : ∀ len, tapeSlice φ (shift + pos' k.castSucc) len =
          tapeSlice φ' (pos' k.castSucc) len := by
        intro len
        cases bOpt with
        | none =>
          change tapeSlice φ' (0 + pos' k.castSucc) len = tapeSlice φ' (pos' k.castSucc) len
          rw [zero_add]
        | some b =>
          refine tapeSlice_eq_of_shift fun j _ ↦ ?_
          change φ (1 + pos' k.castSucc + j) = φ' (pos' k.castSucc + j)
          have : 1 + pos' k.castSucc + j = (pos' k.castSucc + j) + 1 := by omega
          rw [this]
      refine ReadsFrom.mk ?_ (fun len' hlt ↦ ?_)
      · rw [lrReader_image s j₀.succAbove (Fin.strictMono_succAbove j₀) U' (r k.succ),
          hslice_eq]
        have hsome : lrReader (s ∘ j₀.succAbove) U' (r k.succ)
            (tapeSlice φ' (pos' k.castSucc) (pos' k.succ - pos' k.castSucc)) = some (π' k) :=
          hrf'.eq_some
        rw [hsome]
        rfl
      · rw [lrReader_image s j₀.succAbove (Fin.strictMono_succAbove j₀) U' (r k.succ),
          hslice_eq]
        have hnone : lrReader (s ∘ j₀.succAbove) U' (r k.succ)
            (tapeSlice φ' (pos' k.castSucc) len') = none :=
          hrf'.eq_none hlt
        rw [hnone]
        rfl

/-! ### Theorem 3 (`main.tex:128-138`) -/

/-- Swapping two requests whose matched servers have equal positions preserves optimality. -/
private theorem isOptimalMatching_swap_of_server_eq {n : ℕ} {s r : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} (hπ : IsOptimalMatching s r π) {i j : Fin n}
    (hs : s (π i) = s (π j)) :
    IsOptimalMatching s r (π * Equiv.swap i j) := by
  by_cases hij : i = j
  · subst hij
    have hsw : π * Equiv.swap i i = π := by rw [Equiv.swap_self]; exact mul_one π
    rw [hsw]
    exact hπ
  · rw [isOptimalMatching_iff]
    intro σ
    have hsub := matchingCost_swap_sub s r π hij
    rw [hs] at hsub
    have heq : matchingCost s r (π * Equiv.swap i j) = matchingCost s r π := by linarith
    rw [heq]
    exact hπ.le σ

/-- Single-step optimality of `LR` (`main.tex:135-137`): on `Fin (n + 1)` there exists a valid
first-step choice `j₀` of `LR` that extends to an optimal matching of `(s, r)`. -/
private theorem lr_first_step_optimal {n : ℕ} (s r : Fin (n + 1) → ℝ) :
    ∃ (bOpt : Option Bool) (j₀ : Fin (n + 1)),
      ((∃ hneed : lrNeedsBit s Finset.univ (r 0), ∃ b, bOpt = some b ∧
          j₀ = lrStepWithBit s Finset.univ (r 0) hneed b) ∨
        (¬ lrNeedsBit s Finset.univ (r 0) ∧ bOpt = none ∧
          j₀ = lrStepNoBit s Finset.univ (r 0) Finset.univ_nonempty)) ∧
      ∃ π : Equiv.Perm (Fin (n + 1)), IsOptimalMatching s r π ∧ π 0 = j₀ := by
  classical
  obtain ⟨π₀, hπ₀⟩ := exists_optimalMatching s r
  have hbuild_left : ∀ j₀ : Fin (n + 1), s (π₀ 0) ≤ s j₀ → s j₀ ≤ r 0 →
      ∃ π : Equiv.Perm (Fin (n + 1)), IsOptimalMatching s r π ∧ π 0 = j₀ := by
    intro j₀ h1 h2
    let i := π₀⁻¹ j₀
    have hi : π₀ i = j₀ := by simp [i]
    refine ⟨π₀ * Equiv.swap 0 i, ?_, by simp [hi]⟩
    rcases eq_or_lt_of_le h1 with heq | hlt
    · exact isOptimalMatching_swap_of_server_eq hπ₀ (by rw [hi, heq])
    · have hri : s (π₀ i) ≤ r i :=
        optimal_matching_order_right hπ₀ (by rw [hi]; exact h2) (by rw [hi]; exact hlt)
      refine proposition_switch hπ₀ (Or.inr ?_)
      exact max_le (le_min (by linarith) (by rw [hi] at hri; linarith))
        (le_min (by rw [hi]; exact h2) hri)
  have hbuild_right : ∀ j₀ : Fin (n + 1), r 0 ≤ s j₀ → s j₀ ≤ s (π₀ 0) →
      ∃ π : Equiv.Perm (Fin (n + 1)), IsOptimalMatching s r π ∧ π 0 = j₀ := by
    intro j₀ h1 h2
    let i := π₀⁻¹ j₀
    have hi : π₀ i = j₀ := by simp [i]
    refine ⟨π₀ * Equiv.swap 0 i, ?_, by simp [hi]⟩
    rcases eq_or_lt_of_le h2 with heq | hlt
    · exact isOptimalMatching_swap_of_server_eq hπ₀ (by rw [hi, heq])
    · have hri : r i ≤ s (π₀ i) :=
        optimal_matching_order_left hπ₀ (by rw [hi]; exact h1) (by rw [hi]; exact hlt)
      refine proposition_switch hπ₀ (Or.inl ?_)
      exact max_le (le_min (by linarith) (by rw [hi]; exact h1))
        (le_min (by rw [hi] at hri; linarith) hri)
  by_cases hneed : lrNeedsBit s Finset.univ (r 0)
  · have hne_eq : s (π₀ 0) ≠ r 0 := fun heq ↦
      hneed.1 ⟨π₀ 0, mem_lrEqSet.mpr ⟨Finset.mem_univ _, heq⟩⟩
    rcases lt_or_gt_of_ne hne_eq with hlt | hgt
    · let j₀ := lrStepWithBit s Finset.univ (r 0) hneed false
      have hj₀_lt : s j₀ < r 0 := (mem_lrLtSet.mp (maxServer_mem s _ hneed.2.1)).2
      have hj₀_ge : s (π₀ 0) ≤ s j₀ :=
        le_maxServer s _ hneed.2.1 (mem_lrLtSet.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact ⟨some false, j₀, Or.inl ⟨hneed, false, rfl, rfl⟩,
        hbuild_left j₀ hj₀_ge (le_of_lt hj₀_lt)⟩
    · let j₀ := lrStepWithBit s Finset.univ (r 0) hneed true
      have hj₀_gt : r 0 < s j₀ := (mem_lrGtSet.mp (minServer_mem s _ hneed.2.2)).2
      have hj₀_le : s j₀ ≤ s (π₀ 0) :=
        minServer_le s _ hneed.2.2 (mem_lrGtSet.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact ⟨some true, j₀, Or.inl ⟨hneed, true, rfl, rfl⟩,
        hbuild_right j₀ (le_of_lt hj₀_gt) hj₀_le⟩
  · let j₀ := lrStepNoBit s Finset.univ (r 0) Finset.univ_nonempty
    refine ⟨none, j₀, Or.inr ⟨hneed, rfl, rfl⟩, ?_⟩
    by_cases heq : (lrEqSet s Finset.univ (r 0)).Nonempty
    · have hj₀_eq : s j₀ = r 0 := by
        have : j₀ = minServer s (lrEqSet s Finset.univ (r 0)) heq := by
          simp [j₀, lrStepNoBit, heq]
        rw [this]
        exact (mem_lrEqSet.mp (minServer_mem s _ heq)).2
      rcases le_total (s (π₀ 0)) (r 0) with hle | hge
      · exact hbuild_left j₀ (by linarith) (le_of_eq hj₀_eq)
      · exact hbuild_right j₀ (le_of_eq hj₀_eq.symm) (by linarith)
    · by_cases hlt : (lrLtSet s Finset.univ (r 0)).Nonempty
      · have hnot_gt : ¬ (lrGtSet s Finset.univ (r 0)).Nonempty :=
          fun hgt ↦ hneed ⟨heq, hlt, hgt⟩
        have hπ₀_lt : s (π₀ 0) < r 0 := by
          rcases lt_trichotomy (s (π₀ 0)) (r 0) with h1 | h2 | h3
          · exact h1
          · exact False.elim (heq ⟨π₀ 0, mem_lrEqSet.mpr ⟨Finset.mem_univ _, h2⟩⟩)
          · exact False.elim (hnot_gt ⟨π₀ 0, mem_lrGtSet.mpr ⟨Finset.mem_univ _, h3⟩⟩)
        have hj₀_def : j₀ = maxServer s (lrLtSet s Finset.univ (r 0)) hlt := by
          simp [j₀, lrStepNoBit, heq, hlt]
        have hj₀_lt : s j₀ < r 0 := by
          rw [hj₀_def]
          exact (mem_lrLtSet.mp (maxServer_mem s _ hlt)).2
        have hj₀_ge : s (π₀ 0) ≤ s j₀ := by
          rw [hj₀_def]
          exact le_maxServer s _ hlt (mem_lrLtSet.mpr ⟨Finset.mem_univ _, hπ₀_lt⟩)
        exact hbuild_left j₀ hj₀_ge (le_of_lt hj₀_lt)
      · have hπ₀_gt : r 0 < s (π₀ 0) := by
          rcases lt_trichotomy (s (π₀ 0)) (r 0) with h1 | h2 | h3
          · exact False.elim (hlt ⟨π₀ 0, mem_lrLtSet.mpr ⟨Finset.mem_univ _, h1⟩⟩)
          · exact False.elim (heq ⟨π₀ 0, mem_lrEqSet.mpr ⟨Finset.mem_univ _, h2⟩⟩)
          · exact h3
        have hgt : (lrGtSet s Finset.univ (r 0)).Nonempty :=
          ⟨π₀ 0, mem_lrGtSet.mpr ⟨Finset.mem_univ _, hπ₀_gt⟩⟩
        have hj₀_def : j₀ = minServer s (lrGtSet s Finset.univ (r 0)) hgt := by
          simp [j₀, lrStepNoBit, heq, hlt]
        have hj₀_gt : r 0 < s j₀ := by
          rw [hj₀_def]
          exact (mem_lrGtSet.mp (minServer_mem s _ hgt)).2
        have hj₀_le : s j₀ ≤ s (π₀ 0) := by
          rw [hj₀_def]
          exact minServer_le s _ hgt (mem_lrGtSet.mpr ⟨Finset.mem_univ _, hπ₀_gt⟩)
        exact hbuild_right j₀ (le_of_lt hj₀_gt) hj₀_le

/-- Theorem 3 (`main.tex:128-130`): Algorithm `LR` reads at most `n - 1` bits of advice and
produces an optimal matching on every `n`-server instance `(s, r)`. -/
theorem theorem_lr_optimal_and_advice {n : ℕ} (s r : Fin n → ℝ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      algorithmLR.HasRun s r φ pos π ∧
      pos (Fin.last n) ≤ n - 1 ∧
      IsOptimalMatching s r π := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ false, fun _ ↦ 0, 1,
      OnlineAdviceAlg.HasRun.mk rfl (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
      by simp, isOptimalMatching_iff.mpr fun σ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨bOpt, j₀, h0, π₁, hπ₁_opt, hπ₁_zero⟩ := lr_first_step_optimal s r
    obtain ⟨π₁', hπ₁_eq⟩ := exists_consPerm_of_apply_zero hπ₁_zero
    obtain ⟨φ', pos', π', hrun', _, hπ'_opt⟩ := ih (s ∘ j₀.succAbove) (r ∘ Fin.succ)
    obtain ⟨φ, pos, hrun⟩ := algorithmLR_hasRun_cons s r bOpt j₀ h0 hrun'
    refine ⟨φ, pos, consPerm j₀ π', hrun, algorithmLR_bits_le hrun, ?_⟩
    rw [isOptimalMatching_iff]
    intro σ
    have hcost_eq : matchingCost s r (consPerm j₀ π') ≤ matchingCost s r π₁ := by
      rw [hπ₁_eq, matchingCost_consPerm, matchingCost_consPerm]
      have := hπ'_opt.le π₁'
      linarith
    exact le_trans hcost_eq (hπ₁_opt.le σ)

end Papers.arxiv_2408_11161
