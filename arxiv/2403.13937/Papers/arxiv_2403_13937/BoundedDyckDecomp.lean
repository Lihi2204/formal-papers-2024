module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "k-non-crossing trees and
   edge statistics modulo k", arXiv:2403.13937v1, https://arxiv.org/abs/2403.13937v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13937.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Bounded k-Dyck Path Decomposition and Cyclic Slot Relabeling

Bijective decomposition of `k`-Dyck paths bounded below by `-t` (for `0 ≤ t < k`) into `(t + 1)`
non-negative `k`-Dyck paths with cyclically shifted down-step landing residues, cyclic slot
relabeling on `k`-butterflies and `k`-non-crossing trees, and the concrete worked example from
Figure 7 of `arXiv:2403.13937v1`.

## Main declarations

- **One-step boundary decomposition**: `boundedDyckStepEquiv`,
  `boundedDyckStepEquiv_apply_of_all_nonneg`, `boundedDyckStepEquiv_symm_apply_empty`,
  `numDown_boundedDyckStepEquiv`, `downCountMod_boundedDyckStepEquiv`.
- **Full `(t + 1)`-tuple decomposition**: `boundedDyckEquiv`, `boundedDyckEquiv_zero_apply`,
  `boundedDyckEquiv_succ_apply_zero`, `boundedDyckEquiv_succ_apply_succ`,
  `sum_numDown_boundedDyckEquiv`, `downCountMod_boundedDyckEquiv`.
- **Cyclic slot relabeling**: `relabelButterfly`, `relabelButterfly_node`, `relabelTree`,
  `relabelTree_rootChildren`, `relabelTreeEquiv`, `numNodes_relabelTree`, `numEdges_relabelTree`,
  `edgeCountOfTypeAt_relabelTree`, `edgeCountOfType_relabelTree_sub`.
- **Figure witness**: `figBlahPath`, `figBlahLeft`, `figBlahRight`,
  `boundedDyckStepEquiv_figBlahPath`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Section 3 (`lines 570–677`)
  and Figure `\ref{blah}`: decomposition of `k`-Dyck paths bounded below by `y = -t` into
  `t + 1` non-negative `k`-Dyck paths with root edge types cycling from `r_k` down to `r_{k-t}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13937

/-! ### 1. List Prefix Heights and Residue Shift Helpers -/

private lemma kDyckHeight_take_succ (k : ℕ) (l : List KDyckStep) {i : ℕ} (hi : i < l.length) :
    kDyckHeight k (l.take (i + 1)) = kDyckHeight k (l.take i) + (l[i]).delta k := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, kDyckHeight_append,
    kDyckHeight_cons, kDyckHeight_nil, add_zero]

private lemma kDyckHeight_take_of_ge (k : ℕ) (l : List KDyckStep) {i : ℕ} (hi : l.length ≤ i) :
    kDyckHeight k (l.take i) = kDyckHeight k l := by
  rw [List.take_of_length_le hi]

private lemma list_split_at_index (l : List KDyckStep) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ [l[i]] ++ l.drop (i + 1) := by
  have h1 : l = l.take (i + 1) ++ l.drop (i + 1) := (List.take_append_drop (i + 1) l).symm
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some] at h1
  exact h1

private lemma take_append_singleton_append_of_le (pre post : List KDyckStep) (s : KDyckStep)
    {i : ℕ} (hi : i ≤ pre.length) :
    (pre ++ [s] ++ post).take i = pre.take i := by
  rw [List.append_assoc, List.take_append]
  have h0 : i - pre.length = 0 := Nat.sub_eq_zero_of_le hi
  simp [h0]

private lemma take_append_singleton_append_of_gt (pre post : List KDyckStep) (s : KDyckStep)
    {i : ℕ} (hi : pre.length < i) :
    (pre ++ [s] ++ post).take i = pre ++ [s] ++ post.take (i - (pre.length + 1)) := by
  rw [List.take_append]
  have hlen : (pre ++ [s]).length = pre.length + 1 := by simp
  rw [List.take_of_length_le (by omega : (pre ++ [s]).length ≤ i), hlen]

private lemma drop_append_singleton_append (pre post : List KDyckStep) (s : KDyckStep) :
    (pre ++ [s] ++ post).drop (pre.length + 1) = post := by
  rw [List.drop_append]
  have hlen : (pre ++ [s]).length = pre.length + 1 := by simp
  rw [List.drop_of_length_le (by omega : (pre ++ [s]).length ≤ pre.length + 1), hlen,
    Nat.sub_self, List.drop_zero, List.nil_append]

private lemma count_U_eq_of_height_eq_zero {k : ℕ} {l : List KDyckStep}
    (hh : kDyckHeight k l = 0) : l.count .U = k * l.count .D := by
  rw [kDyckHeight_eq_sub] at hh
  have hsub : (l.count .U : ℤ) = (k : ℤ) * (l.count .D : ℤ) := by omega
  exact Int.ofNat.inj (by simpa [Nat.cast_mul] using hsub)

private lemma kDyckResidue_add_one (k : ℕ) [NeZero k] (h : ℤ) :
    kDyckResidue k (h + 1) = kDyckResidue k h + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; exact Subsingleton.elim _ _
  · have hkgt : 1 < k := Nat.lt_of_le_of_ne (NeZero.pos k) (Ne.symm hk1)
    have h0 := kDyckResidue_add_one_add_fin k (h - 1) 0
    have h1 := kDyckResidue_add_one_add_fin k (h - 1) 1
    have hv0 : ((0 : Fin k).1 + 1 : ℕ) = 1 := by simp
    have hv1 : ((1 : Fin k).1 + 1 : ℕ) = 2 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt hkgt]
    rw [hv0, Nat.cast_one, sub_add_cancel, add_zero] at h0
    rw [hv1, Nat.cast_ofNat, show h - 1 + 2 = h + 1 by ring, ← h0] at h1
    exact h1

private lemma downCountModFrom_add_one (k : ℕ) [NeZero k] (h : ℤ) (l : List KDyckStep)
    (r : Fin k) :
    downCountModFrom k (h + 1) l (r + 1) = downCountModFrom k h l r := by
  induction l generalizing h with
  | nil => simp
  | cons s l ih =>
    cases s with
    | U =>
      simp only [downCountModFrom_cons_U]
      rw [show h + 1 + 1 = (h + 1) + 1 by ring, ih]
    | D =>
      simp only [downCountModFrom_cons_D, kDyckResidue_add_one, add_left_inj]
      rw [show h + 1 - k = (h - k) + 1 by ring, ih]

private lemma downCountModFrom_cons_U_zero (k : ℕ) [NeZero k] (l : List KDyckStep) (r : Fin k) :
    downCountModFrom k 0 (.U :: l) (r + 1) = downCountModFrom k 0 l r := by
  rw [downCountModFrom_cons_U, zero_add]
  exact downCountModFrom_add_one k 0 l r

/-! ### 2. Last Negative-Height Prefix Index and One-Step Decomposition -/

private def lastNegIdxAux (k : ℕ) (h : ℤ) (idx : ℕ) (best : Option ℕ) :
    List KDyckStep → Option ℕ
  | [] => if h < 0 then some idx else best
  | s :: l =>
    let best' := if h < 0 then some idx else best
    lastNegIdxAux k (h + s.delta k) (idx + 1) best' l

private def lastNegIdx (k : ℕ) (l : List KDyckStep) : Option ℕ :=
  lastNegIdxAux k 0 0 none l

private lemma lastNegIdxAux_of_all_nonneg (k : ℕ) (h : ℤ) (idx : ℕ) (best : Option ℕ)
    (l : List KDyckStep) (hall : ∀ j ≤ l.length, 0 ≤ h + kDyckHeight k (l.take j)) :
    lastNegIdxAux k h idx best l = best := by
  induction l generalizing h idx best with
  | nil =>
    have h0 : 0 ≤ h := by simpa using hall 0 le_rfl
    simp [lastNegIdxAux, not_lt.mpr h0]
  | cons s l ih =>
    have h0 : 0 ≤ h := by simpa using hall 0 (Nat.zero_le _)
    simp only [lastNegIdxAux, not_lt.mpr h0, ↓reduceIte]
    refine ih (h + s.delta k) (idx + 1) best fun j hj ↦ ?_
    have hj1 := hall (j + 1) (Nat.succ_le_succ hj)
    simp only [List.take_succ_cons, kDyckHeight_cons] at hj1
    linarith

private lemma lastNegIdxAux_eq_none_mp (k : ℕ) (h : ℤ) (idx : ℕ) (best : Option ℕ)
    (l : List KDyckStep) (heq : lastNegIdxAux k h idx best l = none) :
    best = none ∧ ∀ j ≤ l.length, 0 ≤ h + kDyckHeight k (l.take j) := by
  induction l generalizing h idx best with
  | nil =>
    simp only [lastNegIdxAux] at heq
    split_ifs at heq with hlt
    refine ⟨heq, fun j hj ↦ ?_⟩
    cases Nat.eq_zero_of_le_zero hj
    simpa using not_lt.mp hlt
  | cons s l ih =>
    simp only [lastNegIdxAux] at heq
    obtain ⟨hbest', hall⟩ := ih _ _ _ heq
    have hnotlt : ¬(h < 0) := by
      intro hlt
      simp [hlt] at hbest'
    simp only [hnotlt, ↓reduceIte] at hbest'
    refine ⟨hbest', fun j hj ↦ ?_⟩
    cases j with
    | zero => simpa using not_lt.mp hnotlt
    | succ j =>
      have hj' := hall j (Nat.le_of_succ_le_succ hj)
      simp only [List.take_succ_cons, kDyckHeight_cons]
      linarith

private lemma lastNegIdxAux_eq_some_mp (k : ℕ) (h : ℤ) (idx : ℕ) (best : Option ℕ)
    (l : List KDyckStep) (hbest : ∀ a ∈ best, a < idx) {m : ℕ}
    (heq : lastNegIdxAux k h idx best l = some m) :
    (m < idx ∧ best = some m ∧ ∀ j ≤ l.length, 0 ≤ h + kDyckHeight k (l.take j)) ∨
      ∃ j ≤ l.length, m = idx + j ∧ h + kDyckHeight k (l.take j) < 0 ∧
        ∀ j', j < j' → j' ≤ l.length → 0 ≤ h + kDyckHeight k (l.take j') := by
  induction l generalizing h idx best with
  | nil =>
    simp only [lastNegIdxAux] at heq
    split_ifs at heq with hlt
    · right
      refine ⟨0, le_rfl, by injection heq with h'; omega, by simpa using hlt, fun _ h1 h2 ↦ ?_⟩
      simp at h2; omega
    · left
      exact ⟨hbest m heq, heq, fun j hj ↦ by
        cases Nat.eq_zero_of_le_zero hj; simpa using not_lt.mp hlt⟩
  | cons s l ih =>
    simp only [lastNegIdxAux] at heq
    have hbest' : ∀ a ∈ (if h < 0 then some idx else best), a < idx + 1 := by
      intro a ha
      split_ifs at ha with hlt
      · cases ha; omega
      · exact Nat.lt_succ_of_lt (hbest a ha)
    rcases ih _ _ _ hbest' heq with ⟨hm, hb', hall⟩ | ⟨j, hjle, hm, hneg, hafter⟩
    · split_ifs at hb' with hlt
      · cases hb'
        right
        refine ⟨0, Nat.zero_le _, by omega, by simpa using hlt, fun j' hjpos hjle' ↦ ?_⟩
        cases j' with
        | zero => omega
        | succ j'' =>
          have h1 := hall j'' (Nat.le_of_succ_le_succ hjle')
          simp only [List.take_succ_cons, kDyckHeight_cons]
          linarith
      · left
        refine ⟨hbest m hb', hb', fun j hj ↦ ?_⟩
        cases j with
        | zero => simpa using not_lt.mp hlt
        | succ j'' =>
          have h1 := hall j'' (Nat.le_of_succ_le_succ hj)
          simp only [List.take_succ_cons, kDyckHeight_cons]
          linarith
    · right
      refine ⟨j + 1, Nat.succ_le_succ hjle, by omega, ?_, fun j' hjgt hjle' ↦ ?_⟩
      · simp only [List.take_succ_cons, kDyckHeight_cons]
        linarith
      · cases j' with
        | zero => omega
        | succ j'' =>
          have h1 := hafter j'' (Nat.lt_of_succ_lt_succ hjgt) (Nat.le_of_succ_le_succ hjle')
          simp only [List.take_succ_cons, kDyckHeight_cons]
          linarith

private lemma lastNegIdxAux_eq_some_of_last (k : ℕ) (h : ℤ) (idx : ℕ) (best : Option ℕ)
    (l : List KDyckStep) {i : ℕ} (hile : i ≤ l.length)
    (hneg : h + kDyckHeight k (l.take i) < 0)
    (hafter : ∀ j, i < j → j ≤ l.length → 0 ≤ h + kDyckHeight k (l.take j)) :
    lastNegIdxAux k h idx best l = some (idx + i) := by
  induction l generalizing h idx best i with
  | nil =>
    cases Nat.eq_zero_of_le_zero hile
    simp only [List.take_zero, kDyckHeight_nil, add_zero] at hneg
    simp [lastNegIdxAux, hneg]
  | cons s l ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, kDyckHeight_nil, add_zero] at hneg
      simp only [lastNegIdxAux, hneg, ↓reduceIte, add_zero]
      refine lastNegIdxAux_of_all_nonneg k (h + s.delta k) (idx + 1) (some idx) l fun j hj ↦ ?_
      have h1 := hafter (j + 1) (Nat.zero_lt_succ j) (Nat.succ_le_succ hj)
      simp only [List.take_succ_cons, kDyckHeight_cons] at h1
      linarith
    | succ i' =>
      simp only [lastNegIdxAux]
      rw [ih (h + s.delta k) (idx + 1) _ (Nat.le_of_succ_le_succ hile)
        (by simp only [List.take_succ_cons, kDyckHeight_cons] at hneg; linarith)
        (fun j hjgt hjle' ↦ by
          have h1 := hafter (j + 1) (Nat.succ_lt_succ hjgt) (Nat.succ_le_succ hjle')
          simp only [List.take_succ_cons, kDyckHeight_cons] at h1
          linarith)]
      congr 1; omega

private lemma lastNegIdx_eq_none_iff (k : ℕ) (l : List KDyckStep) :
    lastNegIdx k l = none ↔ ∀ j, 0 ≤ kDyckHeight k (l.take j) := by
  constructor
  · intro h j
    have hall := (lastNegIdxAux_eq_none_mp k 0 0 none l h).2
    by_cases hj : j ≤ l.length
    · simpa using hall j hj
    · rw [kDyckHeight_take_of_ge k l (Nat.le_of_not_ge hj)]
      simpa using hall l.length le_rfl
  · intro hall
    exact lastNegIdxAux_of_all_nonneg k 0 0 none l fun j _ ↦ by simpa using hall j

private lemma lastNegIdx_eq_some_iff (k : ℕ) (l : List KDyckStep) (m : ℕ) :
    lastNegIdx k l = some m ↔
      m ≤ l.length ∧ kDyckHeight k (l.take m) < 0 ∧
        ∀ j, m < j → j ≤ l.length → 0 ≤ kDyckHeight k (l.take j) := by
  constructor
  · intro h
    rcases lastNegIdxAux_eq_some_mp k 0 0 none l (by simp) h with ⟨hm, _, _⟩ |
      ⟨j, hjle, rfl, hneg, hafter⟩
    · omega
    · simp only [zero_add] at hneg hafter ⊢
      exact ⟨hjle, hneg, hafter⟩
  · rintro ⟨hmle, hneg, hafter⟩
    rw [lastNegIdx, lastNegIdxAux_eq_some_of_last k 0 0 none l hmle (by simpa using hneg)
      (fun j hj1 hj2 ↦ by simpa using hafter j hj1 hj2)]
    simp

private lemma lastNegIdx_props_of_height_zero {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k (t + 1))
    {m : ℕ} (hm : lastNegIdx k p.toList = some m) :
    m < p.toList.length ∧ p.toList[m]'(by
      obtain ⟨hmle, hneg, _⟩ := (lastNegIdx_eq_some_iff k p.toList m).mp hm
      refine lt_of_le_of_ne hmle fun h_eq ↦ ?_
      subst h_eq
      rw [List.take_length, p.height_eq_zero] at hneg
      exact lt_irrefl 0 hneg) = .U ∧
    kDyckHeight k (p.toList.take m) = -1 := by
  obtain ⟨hmle, hneg, hafter⟩ := (lastNegIdx_eq_some_iff k p.toList m).mp hm
  have hmlt : m < p.toList.length := by
    refine lt_of_le_of_ne hmle fun h_eq ↦ ?_
    subst h_eq
    rw [List.take_length, p.height_eq_zero] at hneg
    exact lt_irrefl 0 hneg
  have hnonneg1 : 0 ≤ kDyckHeight k (p.toList.take (m + 1)) :=
    hafter (m + 1) (Nat.lt_succ_self m) (Nat.succ_le_of_lt hmlt)
  rw [kDyckHeight_take_succ k p.toList hmlt] at hnonneg1
  have hstepU : p.toList[m] = .U := by
    cases hstep : p.toList[m] with
    | U => rfl
    | D =>
      rw [hstep, KDyckStep.delta_D] at hnonneg1
      have hk : (1 : ℤ) ≤ k := by exact_mod_cast NeZero.pos k
      omega
  rw [hstepU, KDyckStep.delta_U] at hnonneg1
  exact ⟨hmlt, hstepU, by omega⟩

private def stepFwd {k t : ℕ} [NeZero k] (p : BoundedKDyckPath k (t + 1)) :
    BoundedKDyckPath k t × BoundedKDyckPath k 0 :=
  match hm : lastNegIdx k p.toList with
  | none =>
    (BoundedKDyckPath.empty,
      { toList := p.toList
        count_U_eq := p.count_U_eq
        prefix_ge := fun i ↦ by
          simpa using (lastNegIdx_eq_none_iff k p.toList).mp hm i })
  | some m =>
    have hprops := lastNegIdx_props_of_height_zero p hm
    let pre := p.toList.take m
    let post := p.toList.drop (m + 1)
    have hsplit : p.toList = pre ++ [KDyckStep.U] ++ post := by
      have h1 := list_split_at_index p.toList hprops.1
      rw [hprops.2.1] at h1
      exact h1
    have hpre_height : kDyckHeight k (.U :: pre) = 0 := by
      rw [kDyckHeight_cons, KDyckStep.delta_U, hprops.2.2]
      ring
    have hpost_height : kDyckHeight k post = 0 := by
      have h0 := p.height_eq_zero
      rw [hsplit, kDyckHeight_append, kDyckHeight_append, kDyckHeight_cons,
        KDyckStep.delta_U, kDyckHeight_nil, add_zero, hprops.2.2] at h0
      linarith
    ({ toList := .U :: pre
       count_U_eq := count_U_eq_of_height_eq_zero hpre_height
       prefix_ge := fun i ↦ by
         cases i with
         | zero => simp
         | succ i' =>
           simp only [List.take_succ_cons, kDyckHeight_cons, KDyckStep.delta_U, pre, List.take_take]
           have hge := p.prefix_ge (min i' m)
           push_cast at hge
           linarith },
     { toList := post
       count_U_eq := count_U_eq_of_height_eq_zero hpost_height
       prefix_ge := fun i ↦ by
         rw [Nat.cast_zero, neg_zero]
         by_cases hi : i ≤ post.length
         · obtain ⟨_, _, hafter⟩ := (lastNegIdx_eq_some_iff k p.toList m).mp hm
           have hlen_pre : pre.length = m := List.length_take_of_le (Nat.le_of_lt hprops.1)
           have hgt : pre.length < m + 1 + i := by omega
           have htake : p.toList.take (m + 1 + i) = pre ++ [KDyckStep.U] ++ post.take i := by
             conv_lhs => rw [hsplit]
             rw [take_append_singleton_append_of_gt pre post .U hgt, hlen_pre,
               Nat.add_sub_cancel_left]
           have hle_len : m + 1 + i ≤ p.toList.length := by
             rw [hsplit]; simp [post] at hi ⊢; omega
           have hnonneg := hafter (m + 1 + i) (by omega) hle_len
           rw [htake, kDyckHeight_append, kDyckHeight_append, kDyckHeight_cons,
             KDyckStep.delta_U, kDyckHeight_nil, add_zero, hprops.2.2] at hnonneg
           linarith
         · rw [kDyckHeight_take_of_ge k post (Nat.le_of_not_ge hi), hpost_height] })

private lemma stepInv_cons_eq_U {k t : ℕ} (ht : t + 1 < k) (p : BoundedKDyckPath k t)
    {s : KDyckStep} {pre : List KDyckStep} (hp : p.toList = s :: pre) : s = .U := by
  cases s with
  | U => rfl
  | D =>
    have h1 := p.prefix_ge 1
    rw [hp, List.take_succ_cons, List.take_zero, kDyckHeight_cons, kDyckHeight_nil,
      KDyckStep.delta_D, add_zero] at h1
    omega

private def stepInv {k t : ℕ} (ht : t + 1 < k)
    (pair : BoundedKDyckPath k t × BoundedKDyckPath k 0) : BoundedKDyckPath k (t + 1) :=
  match hp1 : pair.1.toList with
  | [] =>
    { toList := pair.2.toList
      count_U_eq := pair.2.count_U_eq
      prefix_ge := fun i ↦ by
        have h := pair.2.prefix_ge i
        push_cast at h ⊢
        linarith }
  | s :: pre =>
    have hsU : s = .U := stepInv_cons_eq_U ht pair.1 hp1
    have hpre_height : kDyckHeight k pre = -1 := by
      have h0 := pair.1.height_eq_zero
      rw [hp1, hsU, kDyckHeight_cons, KDyckStep.delta_U] at h0
      linarith
    let l := pre ++ [KDyckStep.U] ++ pair.2.toList
    have hl_height : kDyckHeight k l = 0 := by
      simp only [l, kDyckHeight_append, kDyckHeight_cons, KDyckStep.delta_U, kDyckHeight_nil,
        add_zero, hpre_height, pair.2.height_eq_zero]
      ring
    { toList := l
      count_U_eq := count_U_eq_of_height_eq_zero hl_height
      prefix_ge := fun i ↦ by
        by_cases hi : i ≤ pre.length
        · rw [take_append_singleton_append_of_le pre pair.2.toList .U hi]
          have hge := pair.1.prefix_ge (i + 1)
          rw [hp1, hsU, List.take_succ_cons, kDyckHeight_cons, KDyckStep.delta_U] at hge
          push_cast at hge ⊢
          linarith
        · have hgt : pre.length < i := Nat.lt_of_not_ge hi
          rw [take_append_singleton_append_of_gt pre pair.2.toList .U hgt, kDyckHeight_append,
            kDyckHeight_append, kDyckHeight_cons, KDyckStep.delta_U, kDyckHeight_nil, add_zero,
            hpre_height]
          have hge2 := pair.2.prefix_ge (i - (pre.length + 1))
          push_cast at hge2 ⊢
          linarith }

private lemma stepFwd_stepInv {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (pair : BoundedKDyckPath k t × BoundedKDyckPath k 0) :
    stepFwd (stepInv ht pair) = pair := by
  rcases pair with ⟨p1, p2⟩
  dsimp only [stepInv]
  split
  next hp1 =>
    have hnone : lastNegIdx k p2.toList = none :=
      (lastNegIdx_eq_none_iff k p2.toList).mpr fun j ↦ by simpa using p2.prefix_ge j
    dsimp only [stepFwd]
    split
    next =>
      ext1
      · ext1; exact hp1.symm
      · rfl
    next hm =>
      rw [hnone] at hm; cases hm
  next s pre hp1 =>
    have hsU : s = .U := stepInv_cons_eq_U ht p1 hp1
    have hpre_height : kDyckHeight k pre = -1 := by
      have h0 := p1.height_eq_zero
      rw [hp1, hsU, kDyckHeight_cons, KDyckStep.delta_U] at h0
      linarith
    let l := pre ++ [KDyckStep.U] ++ p2.toList
    have hsome : lastNegIdx k l = some pre.length := by
      rw [lastNegIdx_eq_some_iff]
      refine ⟨by simp [l], ?_, fun j hjgt hjle ↦ ?_⟩
      · rw [take_append_singleton_append_of_le pre p2.toList .U le_rfl, List.take_length,
          hpre_height]
        norm_num
      · rw [take_append_singleton_append_of_gt pre p2.toList .U hjgt, kDyckHeight_append,
          kDyckHeight_append, kDyckHeight_cons, KDyckStep.delta_U, kDyckHeight_nil, add_zero,
          hpre_height]
        simpa using p2.prefix_ge (j - (pre.length + 1))
    dsimp only [stepFwd]
    split
    next hm =>
      rw [hsome] at hm; cases hm
    next m hm =>
      rw [hsome] at hm; injection hm with hm_eq; subst hm_eq
      ext1
      · ext1
        dsimp only
        rw [take_append_singleton_append_of_le pre p2.toList .U le_rfl, List.take_length,
          hp1, hsU]
      · ext1
        dsimp only
        exact drop_append_singleton_append pre p2.toList .U

private lemma stepInv_stepFwd {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) :
    stepInv ht (stepFwd p) = p := by
  dsimp only [stepFwd]
  split
  next =>
    simp only [stepInv, BoundedKDyckPath.toList_empty]
  next m hm =>
    have hprops := lastNegIdx_props_of_height_zero p hm
    simp only [stepInv]
    ext1
    have hsplit := list_split_at_index p.toList hprops.1
    rw [hprops.2.1] at hsplit
    exact hsplit.symm

/-- One-step boundary decomposition of `k`-Dyck paths bounded below by `-(t + 1)` into a path
bounded below by `-t` and a non-negative `k`-Dyck path, for `t + 1 < k`. -/
def boundedDyckStepEquiv {k t : ℕ} [NeZero k] (ht : t + 1 < k) :
    BoundedKDyckPath k (t + 1) ≃ BoundedKDyckPath k t × BoundedKDyckPath k 0 where
  toFun := stepFwd
  invFun := stepInv ht
  left_inv := stepInv_stepFwd ht
  right_inv := stepFwd_stepInv ht

/-- Application of `boundedDyckStepEquiv` when all prefixes of `p` have non-negative height. -/
theorem boundedDyckStepEquiv_apply_of_all_nonneg {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) (hall : ∀ i, 0 ≤ kDyckHeight k (p.toList.take i)) :
    (boundedDyckStepEquiv ht p).1 = BoundedKDyckPath.empty ∧
      (boundedDyckStepEquiv ht p).2.toList = p.toList := by
  have hnone : lastNegIdx k p.toList = none := (lastNegIdx_eq_none_iff k p.toList).mpr hall
  change (stepFwd p).1 = _ ∧ (stepFwd p).2.toList = _
  dsimp only [stepFwd]
  split
  next => exact ⟨rfl, rfl⟩
  next hm => rw [hnone] at hm; cases hm

/-- Inverse of `boundedDyckStepEquiv` on `(empty, q)`. -/
theorem boundedDyckStepEquiv_symm_apply_empty {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (q : BoundedKDyckPath k 0) :
    ((boundedDyckStepEquiv ht).symm (BoundedKDyckPath.empty, q)).toList = q.toList := by
  simp [boundedDyckStepEquiv, stepInv]

/-- The total number of down-steps is preserved by `boundedDyckStepEquiv`. -/
theorem numDown_boundedDyckStepEquiv {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) :
    (boundedDyckStepEquiv ht p).1.numDown + (boundedDyckStepEquiv ht p).2.numDown = p.numDown := by
  have hinv : stepInv ht (boundedDyckStepEquiv ht p) = p := stepInv_stepFwd ht p
  have hlen : (stepInv ht (boundedDyckStepEquiv ht p)).toList = p.toList := congrArg _ hinv
  dsimp only [stepInv] at hlen
  split at hlen
  next hp1 =>
    dsimp only at hlen
    simp [BoundedKDyckPath.numDown_def, hp1, hlen]
  next s pre hp1 =>
    dsimp only at hlen
    have hsU : s = .U := stepInv_cons_eq_U ht (boundedDyckStepEquiv ht p).1 hp1
    simp only [BoundedKDyckPath.numDown_def, hp1, hsU,
      List.count_cons_of_ne (by decide : KDyckStep.U ≠ .D)]
    rw [← hlen]
    simp [List.count_append]

/-- Down-step residue counts shift by `+1` on the first component of `boundedDyckStepEquiv`. -/
theorem downCountMod_boundedDyckStepEquiv {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) (r : Fin k) :
    p.downCountMod r =
      (boundedDyckStepEquiv ht p).1.downCountMod (r + 1) +
        (boundedDyckStepEquiv ht p).2.downCountMod r := by
  have hinv : stepInv ht (boundedDyckStepEquiv ht p) = p := stepInv_stepFwd ht p
  have hlist : (stepInv ht (boundedDyckStepEquiv ht p)).toList = p.toList := congrArg _ hinv
  dsimp only [stepInv] at hlist
  split at hlist
  next hp1 =>
    dsimp only at hlist
    simp only [BoundedKDyckPath.downCountMod_def, hp1, downCountModFrom_nil, zero_add, ← hlist]
  next s pre hp1 =>
    dsimp only at hlist
    have hsU : s = .U := stepInv_cons_eq_U ht (boundedDyckStepEquiv ht p).1 hp1
    have hpre_height : kDyckHeight k pre = -1 := by
      have h0 := (boundedDyckStepEquiv ht p).1.height_eq_zero
      rw [hp1, hsU, kDyckHeight_cons, KDyckStep.delta_U] at h0
      linarith
    simp only [BoundedKDyckPath.downCountMod_def, hp1, hsU, downCountModFrom_cons_U_zero, ← hlist]
    rw [downCountModFrom_append, downCountModFrom_append, downCountModFrom_cons_U,
      downCountModFrom_nil, add_zero, kDyckHeight_append, kDyckHeight_cons,
      KDyckStep.delta_U, kDyckHeight_nil, add_zero, hpre_height]
    ring_nf

/-! ### 3. Full `(t + 1)`-Tuple Decomposition -/

private def finSuccTupleEquiv (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv _ := Prod.ext rfl rfl
  right_inv f := Fin.cons_self_tail f

/-- Full decomposition of a `k`-Dyck path bounded below by `-t` (for `t < k`) into a `(t + 1)`-tuple
of non-negative `k`-Dyck paths. -/
def boundedDyckEquiv {k : ℕ} [NeZero k] :
    ∀ {t : ℕ} (_ : t < k), BoundedKDyckPath k t ≃ (Fin (t + 1) → BoundedKDyckPath k 0)
  | 0, _ => (Equiv.funUnique (Fin 1) (BoundedKDyckPath k 0)).symm
  | t' + 1, ht =>
    (boundedDyckStepEquiv ht).trans
      (((boundedDyckEquiv (Nat.lt_of_succ_lt ht)).prodCongr (Equiv.refl _)).trans
        ((Equiv.prodComm _ _).trans (finSuccTupleEquiv _ (t' + 1))))

/-- Evaluation of `boundedDyckEquiv` at `t = 0`. -/
@[simp] theorem boundedDyckEquiv_zero_apply {k : ℕ} [NeZero k] (ht : 0 < k)
    (p : BoundedKDyckPath k 0) (j : Fin 1) :
    boundedDyckEquiv ht p j = p := by
  simp [boundedDyckEquiv]

/-- The `0`-th component of `boundedDyckEquiv` at `t + 1` is the second component of
`boundedDyckStepEquiv`. -/
@[simp] theorem boundedDyckEquiv_succ_apply_zero {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) :
    boundedDyckEquiv ht p 0 = (boundedDyckStepEquiv ht p).2 := by
  simp [boundedDyckEquiv, finSuccTupleEquiv]

/-- The `j.succ`-th component of `boundedDyckEquiv` at `t + 1` recurses on the first component of
`boundedDyckStepEquiv`. -/
@[simp] theorem boundedDyckEquiv_succ_apply_succ {k t : ℕ} [NeZero k] (ht : t + 1 < k)
    (p : BoundedKDyckPath k (t + 1)) (j : Fin (t + 1)) :
    boundedDyckEquiv ht p j.succ =
      boundedDyckEquiv (Nat.lt_of_succ_lt ht) (boundedDyckStepEquiv ht p).1 j := by
  simp [boundedDyckEquiv, finSuccTupleEquiv]

/-- The total number of down-steps is preserved under `boundedDyckEquiv`. -/
theorem sum_numDown_boundedDyckEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) :
    ∑ j : Fin (t + 1), (boundedDyckEquiv ht p j).numDown = p.numDown := by
  induction t with
  | zero => simp
  | succ t' ih =>
    rw [Fin.sum_univ_succ]
    simp only [boundedDyckEquiv_succ_apply_zero, boundedDyckEquiv_succ_apply_succ]
    rw [ih (Nat.lt_of_succ_lt ht) (boundedDyckStepEquiv ht p).1, add_comm]
    exact numDown_boundedDyckStepEquiv ht p

/-- Down-step residue counts decompose across the `(t + 1)` components of `boundedDyckEquiv` with
cyclically shifted target residues `r + j`. -/
theorem downCountMod_boundedDyckEquiv {k t : ℕ} [NeZero k] (ht : t < k)
    (p : BoundedKDyckPath k t) (r : Fin k) :
    p.downCountMod r =
      ∑ j : Fin (t + 1),
        (boundedDyckEquiv ht p j).downCountMod (r + ⟨j.1, Nat.lt_of_lt_of_le j.isLt ht⟩) := by
  induction t generalizing r with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [boundedDyckEquiv_zero_apply]
    have h0 : (⟨(0 : Fin 1).1, Nat.lt_of_lt_of_le (0 : Fin 1).isLt ht⟩ : Fin k) = 0 := rfl
    rw [h0, add_zero]
  | succ t' ih =>
    rw [Fin.sum_univ_succ, downCountMod_boundedDyckStepEquiv ht p r, add_comm]
    simp only [boundedDyckEquiv_succ_apply_zero, boundedDyckEquiv_succ_apply_succ, Fin.val_succ]
    have h0 :
        (⟨(0 : Fin (t' + 2)).1, Nat.lt_of_lt_of_le (0 : Fin (t' + 2)).isLt ht⟩ : Fin k) = 0 := rfl
    rw [h0, add_zero, add_right_inj]
    rw [ih (Nat.lt_of_succ_lt ht) (boundedDyckStepEquiv ht p).1 (r + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext
    have h1k : 1 < k := by omega
    simp only [Fin.val_add]
    rw [Nat.mod_add_mod, Fin.val_one', Nat.mod_eq_of_lt h1k]
    ring_nf

/-! ### 4. Cyclic Slot Relabeling on `k`-Butterflies and `k`-Non-Crossing Trees -/

mutual

/-- Cyclic relabeling of child slots on a `k`-butterfly by shift `s : Fin k`, sending slot `i` to
slot `i + s`. -/
def relabelButterfly {k : ℕ} (s : Fin k) : KButterfly k → KButterfly k
  | .node children => .node fun i ↦ relabelButterflyList s (children (i + s))

/-- Auxiliary cyclic relabeling on lists of `k`-butterflies. -/
def relabelButterflyList {k : ℕ} (s : Fin k) : List (KButterfly k) → List (KButterfly k)
  | [] => []
  | b :: bs => relabelButterfly s b :: relabelButterflyList s bs

end

/-- Unfolding of `relabelButterfly` on a `KButterfly.node`. -/
@[simp] theorem relabelButterfly_node {k : ℕ} (s : Fin k)
    (children : Fin k → List (KButterfly k)) :
    relabelButterfly s (.node children) =
      .node fun i ↦ (children (i + s)).map (relabelButterfly s) := by
  have hmap : ∀ l : List (KButterfly k),
      relabelButterflyList s l = l.map (relabelButterfly s) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [relabelButterflyList, ih]
  rw [relabelButterfly]
  simp_rw [hmap]

/-- Relabeling a `k`-butterfly by `0` is the identity. -/
@[simp] theorem relabelButterfly_zero {k : ℕ} [NeZero k] (b : KButterfly k) :
    relabelButterfly 0 b = b := by
  refine KButterfly.rec
    (motive_1 := fun x ↦ relabelButterfly 0 x = x)
    (motive_2 := fun l ↦ l.map (relabelButterfly 0) = l)
    ?_ rfl (fun _ _ ihc ihcs ↦ by simp [ihc, ihcs]) b
  intro children ih
  simp only [relabelButterfly_node, add_zero]
  congr 1
  exact funext ih

/-- Composing two cyclic relabelings on a `k`-butterfly adds their shifts. -/
@[simp] theorem relabelButterfly_relabelButterfly {k : ℕ} (s₁ s₂ : Fin k) (b : KButterfly k) :
    relabelButterfly s₁ (relabelButterfly s₂ b) = relabelButterfly (s₁ + s₂) b := by
  refine KButterfly.rec
    (motive_1 := fun x ↦
      relabelButterfly s₁ (relabelButterfly s₂ x) = relabelButterfly (s₁ + s₂) x)
    (motive_2 := fun l ↦
      (l.map (relabelButterfly s₂)).map (relabelButterfly s₁) =
        l.map (relabelButterfly (s₁ + s₂)))
    ?_ rfl (fun _ _ ihc ihcs ↦ by simp [ihc, ihcs]) b
  intro children ih
  simp only [relabelButterfly_node, add_assoc]
  congr 1
  exact funext fun i ↦ ih (i + (s₁ + s₂))

/-- Relabeling a `k`-butterfly preserves its node count. -/
@[simp] theorem numNodes_relabelButterfly {k : ℕ} [NeZero k] (s : Fin k) (b : KButterfly k) :
    (relabelButterfly s b).numNodes = b.numNodes := by
  refine KButterfly.rec
    (motive_1 := fun x ↦ (relabelButterfly s x).numNodes = x.numNodes)
    (motive_2 := fun l ↦
      (l.map fun c ↦ (relabelButterfly s c).numNodes) = l.map KButterfly.numNodes)
    ?_ rfl (fun _ _ ihc ihcs ↦ by simp [ihc, ihcs]) b
  intro children ih
  simp only [relabelButterfly_node, KButterfly.numNodes_node, List.map_map, Function.comp_def]
  congr 1
  simp_rw [ih]
  exact Equiv.sum_comp (Equiv.addRight s) fun i ↦ ((children i).map KButterfly.numNodes).sum

/-- Relabeling a `k`-butterfly by `s` shifts type-`r` edge counts to type `r + s`. -/
@[simp] theorem edgeCountOfType_relabelButterfly {k : ℕ} [NeZero k] (s : Fin k) (b : KButterfly k)
    (r : Fin k) :
    (relabelButterfly s b).edgeCountOfType r = b.edgeCountOfType (r + s) := by
  refine KButterfly.rec
    (motive_1 := fun x ↦ (relabelButterfly s x).edgeCountOfType r = x.edgeCountOfType (r + s))
    (motive_2 := fun l ↦
      (l.map fun c ↦ (relabelButterfly s c).edgeCountOfType r) =
        l.map fun c ↦ c.edgeCountOfType (r + s))
    ?_ rfl (fun _ _ ihc ihcs ↦ by simp [ihc, ihcs]) b
  intro children ih
  simp only [relabelButterfly_node, KButterfly.edgeCountOfType_node, List.length_map,
    List.map_map, Function.comp_def]
  congr 1
  simp_rw [ih]
  exact Equiv.sum_comp (Equiv.addRight s) fun i ↦
    ((children i).map fun x ↦ x.edgeCountOfType (r + s)).sum

/-- Cyclic relabeling of child slots in a `k`-non-crossing tree by shift `s : Fin k`. -/
def relabelTree {k : ℕ} (s : Fin k) (t : KNoncrossingTree k) : KNoncrossingTree k where
  rootChildren := t.rootChildren.map (relabelButterfly s)

/-- Root children of a relabeled `k`-non-crossing tree. -/
@[simp] theorem relabelTree_rootChildren {k : ℕ} (s : Fin k) (t : KNoncrossingTree k) :
    (relabelTree s t).rootChildren = t.rootChildren.map (relabelButterfly s) := by
  simp [relabelTree]

/-- Relabeling a `k`-non-crossing tree by `0` is the identity. -/
@[simp] theorem relabelTree_zero {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    relabelTree 0 t = t := by
  ext1
  exact List.map_id'' relabelButterfly_zero t.rootChildren

/-- Composing two cyclic relabelings on a `k`-non-crossing tree adds their shifts. -/
@[simp] theorem relabelTree_relabelTree {k : ℕ} (s₁ s₂ : Fin k) (t : KNoncrossingTree k) :
    relabelTree s₁ (relabelTree s₂ t) = relabelTree (s₁ + s₂) t := by
  ext1
  simp [List.map_map, Function.comp_def]

/-- Cyclic slot relabeling equivalence on `k`-non-crossing trees. -/
def relabelTreeEquiv {k : ℕ} [NeZero k] (s : Fin k) :
    KNoncrossingTree k ≃ KNoncrossingTree k where
  toFun := relabelTree s
  invFun := relabelTree (-s)
  left_inv t := by simp
  right_inv t := by simp

/-- Forward action of `relabelTreeEquiv`. -/
@[simp] theorem relabelTreeEquiv_apply {k : ℕ} [NeZero k] (s : Fin k) (t : KNoncrossingTree k) :
    relabelTreeEquiv s t = relabelTree s t := by
  simp [relabelTreeEquiv]

/-- Inverse action of `relabelTreeEquiv`. -/
@[simp] theorem relabelTreeEquiv_symm_apply {k : ℕ} [NeZero k] (s : Fin k)
    (t : KNoncrossingTree k) :
    (relabelTreeEquiv s).symm t = relabelTree (-s) t := by
  simp [relabelTreeEquiv]

/-- Cyclic slot relabeling preserves the number of nodes in a `k`-non-crossing tree. -/
@[simp] theorem numNodes_relabelTree {k : ℕ} [NeZero k] (s : Fin k) (t : KNoncrossingTree k) :
    (relabelTree s t).numNodes = t.numNodes := by
  simp [KNoncrossingTree.numNodes_def, List.map_map, Function.comp_def]

/-- Cyclic slot relabeling preserves the number of edges in a `k`-non-crossing tree. -/
@[simp] theorem numEdges_relabelTree {k : ℕ} [NeZero k] (s : Fin k) (t : KNoncrossingTree k) :
    (relabelTree s t).numEdges = t.numEdges := by
  simp [KNoncrossingTree.numEdges_def, List.map_map, Function.comp_def]

/-- Relabeling by `s` with root slot `rootSlot - s` shifts type-`r` edge counts to `r + s`. -/
theorem edgeCountOfTypeAt_relabelTree {k : ℕ} [NeZero k] (s rootSlot r : Fin k)
    (t : KNoncrossingTree k) :
    (relabelTree s t).edgeCountOfTypeAt (rootSlot - s) r =
      t.edgeCountOfTypeAt rootSlot (r + s) := by
  have heq : (r = rootSlot - s) ↔ (r + s = rootSlot) := eq_sub_iff_add_eq
  simp only [KNoncrossingTree.edgeCountOfTypeAt_def, relabelTree_rootChildren, List.length_map,
    List.map_map, Function.comp_def, edgeCountOfType_relabelButterfly, heq]

/-- Specialization of `edgeCountOfTypeAt_relabelTree` at canonical root slot `k - 1`. -/
theorem edgeCountOfType_relabelTree_sub {k : ℕ} [NeZero k] (s : Fin k) (t : KNoncrossingTree k)
    (r : Fin k) :
    (relabelTree s t).edgeCountOfTypeAt (⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ - s) r =
      t.edgeCountOfType (r + s) :=
  edgeCountOfTypeAt_relabelTree s ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ r t

/-! ### 5. Concrete Figure `\ref{blah}` Witness (`main.tex:614–677`) -/

private def figBlahSteps : List KDyckStep :=
  [.U, .U, .U, .D, .U, .D, .U, .D, .U, .U, .D, .U, .U, .U, .U, .D, .U, .D, .U, .U, .D]

private def figBlahLeftSteps : List KDyckStep :=
  [.U, .U, .U, .U, .D, .U, .D, .U, .D, .U, .U, .D]

private def figBlahRightSteps : List KDyckStep :=
  [.U, .U, .U, .D, .U, .D, .U, .U, .D]

/-- Concrete `21`-step `2`-Dyck path bounded below by `-1` with `7` down-steps that decomposes into
`figBlahLeft` and `figBlahRight`. -/
def figBlahPath : BoundedKDyckPath 2 1 where
  toList := figBlahSteps
  count_U_eq := by decide
  prefix_ge i := by
    by_cases hi : i ≤ figBlahSteps.length
    · revert i; decide
    · rw [kDyckHeight_take_of_ge 2 figBlahSteps (Nat.le_of_not_ge hi)]
      decide

/-- Explicit step sequence of `figBlahPath`. -/
theorem figBlahPath_toList :
    figBlahPath.toList =
      [.U, .U, .U, .D, .U, .D, .U, .D, .U, .U, .D, .U, .U, .U, .U, .D, .U, .D, .U, .U, .D] := by
  simp [figBlahPath, figBlahSteps]

/-- Concrete `12`-step first non-negative `2`-Dyck component of `figBlahPath` under
`boundedDyckStepEquiv`. -/
def figBlahLeft : BoundedKDyckPath 2 0 where
  toList := figBlahLeftSteps
  count_U_eq := by decide
  prefix_ge i := by
    by_cases hi : i ≤ figBlahLeftSteps.length
    · revert i; decide
    · rw [kDyckHeight_take_of_ge 2 figBlahLeftSteps (Nat.le_of_not_ge hi)]
      decide

/-- Explicit step sequence of `figBlahLeft`. -/
theorem figBlahLeft_toList :
    figBlahLeft.toList = [.U, .U, .U, .U, .D, .U, .D, .U, .D, .U, .U, .D] := by
  simp [figBlahLeft, figBlahLeftSteps]

/-- Concrete `9`-step second non-negative `2`-Dyck component of `figBlahPath` under
`boundedDyckStepEquiv`. -/
def figBlahRight : BoundedKDyckPath 2 0 where
  toList := figBlahRightSteps
  count_U_eq := by decide
  prefix_ge i := by
    by_cases hi : i ≤ figBlahRightSteps.length
    · revert i; decide
    · rw [kDyckHeight_take_of_ge 2 figBlahRightSteps (Nat.le_of_not_ge hi)]
      decide

/-- Explicit step sequence of `figBlahRight`. -/
theorem figBlahRight_toList :
    figBlahRight.toList = [.U, .U, .U, .D, .U, .D, .U, .U, .D] := by
  simp [figBlahRight, figBlahRightSteps]

/-- Verification that `boundedDyckStepEquiv` decomposes `figBlahPath` into
`(figBlahLeft, figBlahRight)`. -/
theorem boundedDyckStepEquiv_figBlahPath :
    boundedDyckStepEquiv (k := 2) (t := 0) (by decide) figBlahPath =
      (figBlahLeft, figBlahRight) := by
  ext1 <;> ext1 <;> rfl

end Papers.arxiv_2403_13937
