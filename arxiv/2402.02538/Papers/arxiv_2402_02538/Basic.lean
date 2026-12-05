module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Vacillating Parking Functions: Operational Process, Subsets, and Initial Values

This module formalizes the operational semantics of the `k`-vacillating parking process on
zero-indexed preference tuples `x : Fin n → Fin n` (where car `c : Fin n` represents `1`-indexed
car `c.1 + 1` and spot `s : Fin n` represents `1`-indexed spot `s.1 + 1`), together with the
associated vacillating parking function finsets, last-spot decomposition subsets, monotonic
subsets, boundary embedding lemmas on `Fin (m + 1)`, partition identities, initial values, and
concrete examples.

Under the `k`-vacillating parking rule, cars `0, 1, …, n - 1` enter sequentially; a car preferring
`p` inspects `p`, then `p - k` (if in bounds), and finally `p + k` (if in bounds), parking in the
first unoccupied candidate spot or leaving unparked if none is available.

## Main declarations

* `Papers.arxiv_2402_02538.vacillatingCandidates`, `Papers.arxiv_2402_02538.vacillatingStep`,
  `Papers.arxiv_2402_02538.vacillatingRun`, `Papers.arxiv_2402_02538.vacillatingOutcome`,
  `Papers.arxiv_2402_02538.bijective_of_vacillatingOutcome_eq_some`:
  candidate spot lists, single-car placement, multi-car execution, and full parking outcome maps.
* `Papers.arxiv_2402_02538.IsKVacillatingParkingFunction`,
  `Papers.arxiv_2402_02538.kVacillatingParkingFunctions`,
  `Papers.arxiv_2402_02538.IsVacillatingParkingFunction`,
  `Papers.arxiv_2402_02538.vacillatingParkingFunctions`:
  decidable predicates and finsets `\mathrm{VPF}_n(k)` and `\mathrm{VPF}_n = \mathrm{VPF}_n(1)`.
* `Papers.arxiv_2402_02538.vacillatingSpotLast`, `Papers.arxiv_2402_02538.vacillatingPrefLast`,
  `Papers.arxiv_2402_02538.vacillatingPrefPenult`:
  last-spot subsets `\mathrm{VPF}_{n, i}`, `\mathrm{VPF}_{n, (i)}`, and `\mathrm{VPF}_{n, [i]}`.
* `Papers.arxiv_2402_02538.nonDecreasingVacillating`,
  `Papers.arxiv_2402_02538.nonIncreasingVacillating`:
  monotonic subsets `\mathrm{VPF}_n^\uparrow` and `\mathrm{VPF}_n^\downarrow`.
* `Papers.arxiv_2402_02538.vacillatingStep_castSucc_of_eq_some`,
  `Papers.arxiv_2402_02538.vacillatingRun_castSucc_of_eq_some`,
  `Papers.arxiv_2402_02538.vacillatingStep_of_last_mem`,
  `Papers.arxiv_2402_02538.vacillatingRun_of_last_mem`,
  `Papers.arxiv_2402_02538.vacillatingRun_of_notMem_last`:
  operational boundary embedding and pullback lemmas between `Fin m` and `Fin (m + 1)` for `k = 1`.
* `Papers.arxiv_2402_02538.card_vacillatingParkingFunctions_eq_sum`,
  `Papers.arxiv_2402_02538.card_vacillatingSpotLast_eq_add`,
  `Papers.arxiv_2402_02538.exists_perm_not_isVacillatingParkingFunction`:
  partition equations for `|\mathrm{VPF}_n|`, initial values, and non-permutation-invariance.

## Source correspondence

* `arXiv:2402.02538v1`, Section 1 (classical parking function examples, `k`-vacillating parking
  rule, `\mathrm{VPF}_n(k)`, `\mathrm{VPF}_n`, and `\label{fig:ps example}` examples).
* `arXiv:2402.02538v1`, Section 2 (`\label{mp 1}`, `\label{thm:multirecurrence}`, `\label{V1}`,
  `\label{V2}`, `\mathrm{VPF}_{n, i}`, `\mathrm{VPF}_{n, (i)}`, `\mathrm{VPF}_{n, [i]}`, and
  initial conditions).
* `arXiv:2402.02538v1`, Section 3 (`\label{mmp1}`, `\label{cardinality}`, `\label{non-increasing}`
  definitions of `\mathrm{VPF}_n^\uparrow`, `\mathrm{VPF}_n^\downarrow`, and initial values).
* `arXiv:2402.02538v1`, Section 4 (`|\mathrm{VPF}_0| = 1`).
* `arXiv:2402.02538v1`, Section 5 (`\label{sec:future}` non-permutation-invariance remark).
-/

public section

namespace Papers.arxiv_2402_02538

open Combinatorics (parkingFunctions mem_parkingFunctions isParkingFunction_iff)

/-! ### Operational `k`-vacillating parking process -/

/-- Ordered list of in-bounds candidate spots `[p, p - k, p + k]` inspected by a car with
preferred spot `p : Fin n` under the `k`-vacillating parking rule. -/
def vacillatingCandidates {n : ℕ} (k : ℕ) (p : Fin n) : List (Fin n) :=
  p :: ((if k ≤ p.1 then [⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩] else []) ++
    (if h : p.1 + k < n then [⟨p.1 + k, h⟩] else []))

theorem vacillatingCandidates_def {n : ℕ} (k : ℕ) (p : Fin n) :
    vacillatingCandidates k p =
      p :: ((if k ≤ p.1 then [⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩] else []) ++
        (if h : p.1 + k < n then [⟨p.1 + k, h⟩] else [])) := by rfl

@[simp]
theorem vacillatingCandidates_ne_nil {n : ℕ} (k : ℕ) (p : Fin n) :
    vacillatingCandidates k p ≠ [] := by simp [vacillatingCandidates_def]

/-- Candidate list when neither `p - k` nor `p + k` lies in `{0, …, n - 1}`. -/
theorem vacillatingCandidates_of_lt_of_ge {n k : ℕ} {p : Fin n}
    (hlt : p.1 < k) (hge : n ≤ p.1 + k) : vacillatingCandidates k p = [p] := by
  simp [vacillatingCandidates_def, Nat.not_le_of_gt hlt, Nat.not_lt_of_ge hge]

/-- Candidate list when `p - k` is out of bounds and `p + k < n`. -/
theorem vacillatingCandidates_of_lt_of_lt {n k : ℕ} {p : Fin n}
    (hlt : p.1 < k) (hadd : p.1 + k < n) : vacillatingCandidates k p = [p, ⟨p.1 + k, hadd⟩] := by
  simp [vacillatingCandidates_def, Nat.not_le_of_gt hlt, hadd]

/-- Candidate list when `k ≤ p` and `p + k` is out of bounds. -/
theorem vacillatingCandidates_of_le_of_ge {n k : ℕ} {p : Fin n}
    (hle : k ≤ p.1) (hge : n ≤ p.1 + k) :
    vacillatingCandidates k p = [p, ⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩] := by
  simp [vacillatingCandidates_def, hle, Nat.not_lt_of_ge hge]

/-- Candidate list when both `p - k` and `p + k` lie in `{0, …, n - 1}`. -/
theorem vacillatingCandidates_of_le_of_lt {n k : ℕ} {p : Fin n}
    (hle : k ≤ p.1) (hadd : p.1 + k < n) :
    vacillatingCandidates k p =
      [p, ⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩, ⟨p.1 + k, hadd⟩] := by
  simp [vacillatingCandidates_def, hle, hadd]

@[simp, grind =]
theorem mem_vacillatingCandidates {n k : ℕ} {p s : Fin n} :
    s ∈ vacillatingCandidates k p ↔ s = p ∨ s.1 + k = p.1 ∨ s.1 = p.1 + k := by
  rw [vacillatingCandidates_def, List.mem_cons, List.mem_append]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hsub | hadd)
    · exact Or.inl rfl
    · split_ifs at hsub with hle
      · exact Or.inr (Or.inl (by simp [List.mem_singleton.mp hsub]; omega))
      · cases hsub
    · split_ifs at hadd with hlt
      · exact Or.inr (Or.inr (by simp [List.mem_singleton.mp hadd]))
      · cases hadd
  · rintro (rfl | hsub | hadd)
    · exact Or.inl rfl
    · have hle : k ≤ p.1 := by omega
      exact Or.inr (Or.inl (by simp only [hle, ↓reduceIte, List.mem_singleton, Fin.ext_iff]; omega))
    · exact Or.inr (Or.inr (by simp [hadd ▸ s.2, Fin.ext_iff, hadd]))

/-- Every candidate spot for `p` under the `k`-vacillating rule is congruent to `p` modulo `k`. -/
theorem mod_eq_of_mem_vacillatingCandidates {n k : ℕ} {p s : Fin n}
    (hs : s ∈ vacillatingCandidates k p) : s.1 % k = p.1 % k := by
  rcases mem_vacillatingCandidates.mp hs with rfl | hsub | hadd
  · rfl
  · rw [← hsub, Nat.add_mod_right]
  · rw [hadd, Nat.add_mod_right]

/-- Under the `1`-vacillating rule, every candidate spot differs from `p` by at most `1`. -/
theorem bounds_of_mem_vacillatingCandidates_one {n : ℕ} {p s : Fin n}
    (hs : s ∈ vacillatingCandidates 1 p) : p.1 ≤ s.1 + 1 ∧ s.1 ≤ p.1 + 1 := by
  rcases mem_vacillatingCandidates.mp hs with rfl | hsub | hadd <;> omega

/-- Single-car placement under the `k`-vacillating parking rule given occupied spots `occ`: a car
preferring `p` parks in the first unoccupied spot of `vacillatingCandidates k p`, if any. -/
def vacillatingStep {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (p : Fin n) : Option (Fin n) :=
  (vacillatingCandidates k p).find? (· ∉ occ)

theorem vacillatingStep_def {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (p : Fin n) :
    vacillatingStep k occ p = (vacillatingCandidates k p).find? (· ∉ occ) := by rfl

/-- Any spot returned by `vacillatingStep k occ p` belongs to `vacillatingCandidates k p`. -/
theorem vacillatingStep_mem_candidates {n k : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    (h : vacillatingStep k occ p = some s) : s ∈ vacillatingCandidates k p :=
  List.mem_of_find?_eq_some h

/-- Any spot returned by `vacillatingStep k occ p` is unoccupied in `occ`. -/
theorem vacillatingStep_notMem_occ {n k : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    (h : vacillatingStep k occ p = some s) : s ∉ occ := by
  simpa using List.find?_some h

/-- Any spot taken in a single `k`-vacillating step preserves the residue class modulo `k`. -/
theorem mod_eq_of_vacillatingStep_eq_some {n k : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    (h : vacillatingStep k occ p = some s) : s.1 % k = p.1 % k :=
  mod_eq_of_mem_vacillatingCandidates (vacillatingStep_mem_candidates h)

/-- Any spot taken in a single `1`-vacillating step lies within distance `1` of the preference. -/
theorem bounds_of_vacillatingStep_one_eq_some {n : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    (h : vacillatingStep 1 occ p = some s) : p.1 ≤ s.1 + 1 ∧ s.1 ≤ p.1 + 1 :=
  bounds_of_mem_vacillatingCandidates_one (vacillatingStep_mem_candidates h)

@[simp, grind =]
theorem vacillatingStep_of_notMem {n : ℕ} (k : ℕ) {occ : Finset (Fin n)} {p : Fin n}
    (hp : p ∉ occ) : vacillatingStep k occ p = some p := by
  simp [vacillatingStep_def, vacillatingCandidates_def, hp]

@[simp, grind =]
theorem vacillatingStep_of_mem_of_sub_notMem {n : ℕ} (k : ℕ) {occ : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ occ) (hle : k ≤ p.1)
    (hsub : (⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩ : Fin n) ∉ occ) :
    vacillatingStep k occ p = some ⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩ := by
  simp [vacillatingStep_def, vacillatingCandidates_def, hp, hle, hsub]

@[simp, grind =]
theorem vacillatingStep_of_mem_of_lt_of_add_notMem {n : ℕ} (k : ℕ) {occ : Finset (Fin n)}
    {p : Fin n} (hp : p ∈ occ) (hlt : p.1 < k) (hadd : p.1 + k < n)
    (hnot : (⟨p.1 + k, hadd⟩ : Fin n) ∉ occ) :
    vacillatingStep k occ p = some ⟨p.1 + k, hadd⟩ := by
  simp [vacillatingStep_def, vacillatingCandidates_def, hp, Nat.not_le_of_gt hlt, hadd, hnot]

@[simp, grind =]
theorem vacillatingStep_of_mem_of_sub_mem_of_add_notMem {n : ℕ} (k : ℕ) {occ : Finset (Fin n)}
    {p : Fin n} (hp : p ∈ occ) (hle : k ≤ p.1)
    (hsub : (⟨p.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩ : Fin n) ∈ occ)
    (hadd : p.1 + k < n) (hnot : (⟨p.1 + k, hadd⟩ : Fin n) ∉ occ) :
    vacillatingStep k occ p = some ⟨p.1 + k, hadd⟩ := by
  simp [vacillatingStep_def, vacillatingCandidates_def, hp, hle, hsub, hadd, hnot]

@[simp, grind =]
theorem vacillatingStep_eq_none_iff {n k : ℕ} {occ : Finset (Fin n)} {p : Fin n} :
    vacillatingStep k occ p = none ↔ ∀ s ∈ vacillatingCandidates k p, s ∈ occ := by
  simp [vacillatingStep_def, List.find?_eq_none]

/-- Sequential multi-car execution of the `k`-vacillating parking rule starting from occupied spots
`occ` on preference list `ps`, returning the list of spots taken in order. -/
def vacillatingRun {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) : List (Fin n) → Option (List (Fin n))
  | [] => some []
  | p :: ps =>
    match vacillatingStep k occ p with
    | none => none
    | some s => (vacillatingRun k (insert s occ) ps).map (s :: ·)

theorem vacillatingRun_def {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (ps : List (Fin n)) :
    vacillatingRun k occ ps = match ps with
      | [] => some []
      | p :: ps' => match vacillatingStep k occ p with
        | none => none
        | some s => (vacillatingRun k (insert s occ) ps').map (s :: ·) := by cases ps <;> rfl

@[simp, grind =]
theorem vacillatingRun_nil {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) :
    vacillatingRun k occ [] = some [] := by rfl

@[simp, grind =]
theorem vacillatingRun_cons {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (p : Fin n) (ps : List (Fin n)) :
    vacillatingRun k occ (p :: ps) = match vacillatingStep k occ p with
      | none => none
      | some s => (vacillatingRun k (insert s occ) ps).map (s :: ·) := by rfl

@[grind =]
theorem vacillatingRun_cons_eq_some_iff {n k : ℕ} {occ : Finset (Fin n)} {p : Fin n}
    {ps ss : List (Fin n)} :
    vacillatingRun k occ (p :: ps) = some ss ↔ ∃ s ss',
      vacillatingStep k occ p = some s ∧ vacillatingRun k (insert s occ) ps = some ss' ∧
        ss = s :: ss' := by
  rw [vacillatingRun_cons]; cases vacillatingStep k occ p <;> simp [eq_comm]

@[grind =]
theorem vacillatingRun_cons_cons_eq_some_iff {n k : ℕ} {occ : Finset (Fin n)} {p s : Fin n}
    {ps ss : List (Fin n)} :
    vacillatingRun k occ (p :: ps) = some (s :: ss) ↔
      vacillatingStep k occ p = some s ∧ vacillatingRun k (insert s occ) ps = some ss := by
  rw [vacillatingRun_cons_eq_some_iff]
  refine ⟨fun ⟨_, _, hstep, hrun, hcons⟩ ↦ ?_, fun ⟨hstep, hrun⟩ ↦ ⟨s, ss, hstep, hrun, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons.symm; exact ⟨hstep, hrun⟩

/-- A successful `vacillatingRun` assigns one spot per car, preserving list length. -/
theorem vacillatingRun_length {n k : ℕ} {occ : Finset (Fin n)} {ps ss : List (Fin n)}
    (h : vacillatingRun k occ ps = some ss) : ss.length = ps.length := by
  induction ps generalizing occ ss with
  | nil => simp only [vacillatingRun_nil, Option.some.injEq] at h; simp [← h]
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp h with ⟨s, ss', _, hrun, rfl⟩; simp [ih hrun]

/-- No spot taken during `vacillatingRun k occ ps` belongs to the initially occupied set `occ`. -/
theorem vacillatingRun_disjoint_occ {n k : ℕ} {occ : Finset (Fin n)} {ps ss : List (Fin n)}
    (h : vacillatingRun k occ ps = some ss) : Disjoint ss.toFinset occ := by
  induction ps generalizing occ ss with
  | nil => simp only [vacillatingRun_nil, Option.some.injEq] at h; simp [← h]
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp h with ⟨s, ss', hstep, hrun, rfl⟩
    rw [List.toFinset_cons, Finset.disjoint_insert_left]
    exact ⟨vacillatingStep_notMem_occ hstep, (ih hrun).mono_right (Finset.subset_insert s occ)⟩

/-- Membership form of `Papers.arxiv_2402_02538.vacillatingRun_disjoint_occ`. -/
theorem notMem_occ_of_mem_vacillatingRun {n k : ℕ} {occ : Finset (Fin n)} {ps ss : List (Fin n)}
    (h : vacillatingRun k occ ps = some ss) {s : Fin n} (hs : s ∈ ss) : s ∉ occ :=
  Finset.disjoint_left.mp (vacillatingRun_disjoint_occ h) (List.mem_toFinset.mpr hs)

/-- Spots assigned to distinct cars in a successful `vacillatingRun` are pairwise distinct. -/
theorem vacillatingRun_nodup {n k : ℕ} {occ : Finset (Fin n)} {ps ss : List (Fin n)}
    (h : vacillatingRun k occ ps = some ss) : ss.Nodup := by
  induction ps generalizing occ ss with
  | nil => simp only [vacillatingRun_nil, Option.some.injEq] at h; simp [← h]
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp h with ⟨s, ss', _, hrun, rfl⟩
    exact List.nodup_cons.mpr
      ⟨fun hmem ↦ notMem_occ_of_mem_vacillatingRun hrun hmem (Finset.mem_insert_self s occ),
        ih hrun⟩

/-- Each spot assigned by `vacillatingRun` is a candidate for the corresponding preference. -/
theorem getElem_mem_vacillatingCandidates_of_vacillatingRun {n k : ℕ} {occ : Finset (Fin n)}
    {ps ss : List (Fin n)} (h : vacillatingRun k occ ps = some ss) (i : ℕ) (hi : i < ps.length) :
    ss[i]'((vacillatingRun_length h).symm ▸ hi) ∈ vacillatingCandidates k ps[i] := by
  induction ps generalizing occ ss i with
  | nil => cases hi
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp h with ⟨s, ss', hstep, hrun, rfl⟩
    cases i with
    | zero => exact vacillatingStep_mem_candidates hstep
    | succ j => exact ih hrun j (Nat.lt_of_succ_lt_succ hi)

/-- Compositional law for `vacillatingRun` on a concatenated preference list `ps₁ ++ ps₂`. -/
theorem vacillatingRun_append {n : ℕ} (k : ℕ) (occ : Finset (Fin n)) (ps₁ ps₂ : List (Fin n)) :
    vacillatingRun k occ (ps₁ ++ ps₂) = match vacillatingRun k occ ps₁ with
      | none => none
      | some ss₁ => (vacillatingRun k (occ ∪ ss₁.toFinset) ps₂).map (ss₁ ++ ·) := by
  induction ps₁ generalizing occ with
  | nil => simp
  | cons p ps₁ ih =>
    simp only [List.cons_append, vacillatingRun_cons]
    cases vacillatingStep k occ p with
    | none => rfl
    | some s =>
      dsimp only; rw [ih (insert s occ)]
      cases vacillatingRun k (insert s occ) ps₁ with
      | none => rfl
      | some ss₁ =>
        have hunion : insert s occ ∪ ss₁.toFinset = occ ∪ (s :: ss₁).toFinset := by ext; simp
        simp [hunion, Option.map_map, Function.comp_def]

@[grind =]
theorem vacillatingRun_append_eq_some_iff {n k : ℕ} {occ : Finset (Fin n)}
    {ps₁ ps₂ ss : List (Fin n)} :
    vacillatingRun k occ (ps₁ ++ ps₂) = some ss ↔ ∃ ss₁ ss₂,
      vacillatingRun k occ ps₁ = some ss₁ ∧
        vacillatingRun k (occ ∪ ss₁.toFinset) ps₂ = some ss₂ ∧ ss = ss₁ ++ ss₂ := by
  rw [vacillatingRun_append]; cases vacillatingRun k occ ps₁ <;> simp [eq_comm]

/-- Full parking outcome of `x : Fin n → Fin n` under the `k`-vacillating rule: `some f` when all
`n` cars park with car `c` taking spot `f c`, and `none` otherwise. -/
def vacillatingOutcome {n : ℕ} (k : ℕ) (x : Fin n → Fin n) : Option (Fin n → Fin n) :=
  match h : vacillatingRun k ∅ (List.ofFn x) with
  | none => none
  | some ss => some fun c ↦ ss[c.1]'(by have := vacillatingRun_length h; simp [this])

theorem vacillatingOutcome_def {n : ℕ} (k : ℕ) (x : Fin n → Fin n) :
    vacillatingOutcome k x = match h : vacillatingRun k ∅ (List.ofFn x) with
      | none => none
      | some ss => some fun c ↦ ss[c.1]'(by have := vacillatingRun_length h; simp [this]) := by rfl

private theorem ofFn_getElem_eq {n : ℕ} {ss : List (Fin n)} (hlen : ss.length = n) :
    (List.ofFn fun c : Fin n ↦ ss[c.1]'(hlen.symm ▸ c.2)) = ss :=
  List.ext_getElem (List.length_ofFn.trans hlen.symm) fun _ _ _ ↦ by simp

@[simp, grind =]
theorem vacillatingOutcome_eq_some_iff {n k : ℕ} {x f : Fin n → Fin n} :
    vacillatingOutcome k x = some f ↔ vacillatingRun k ∅ (List.ofFn x) = some (List.ofFn f) := by
  rw [vacillatingOutcome_def]
  split
  · rename_i hrun; simp [hrun]
  · rename_i ss hrun
    simp only [Option.some.injEq]
    have hlen : ss.length = n := (vacillatingRun_length hrun).trans List.length_ofFn
    refine ⟨?_, fun hss ↦ by obtain ⟨rfl⟩ := Option.some.inj (hrun.symm.trans hss); funext c; simp⟩
    rintro rfl
    exact hrun.trans (congrArg some (ofFn_getElem_eq hlen).symm)

@[simp, grind =]
theorem vacillatingOutcome_eq_none_iff {n k : ℕ} {x : Fin n → Fin n} :
    vacillatingOutcome k x = none ↔ vacillatingRun k ∅ (List.ofFn x) = none := by
  rw [vacillatingOutcome_def]; split <;> simp_all

@[simp, grind =]
theorem isSome_vacillatingOutcome {n : ℕ} (k : ℕ) (x : Fin n → Fin n) :
    (vacillatingOutcome k x).isSome = (vacillatingRun k ∅ (List.ofFn x)).isSome := by
  rw [vacillatingOutcome_def]; split <;> simp_all

/-- Explicit outcome map extracted from `vacillatingRun k ∅ (List.ofFn x) = some ss`. -/
theorem exists_vacillatingOutcome_of_vacillatingRun {n k : ℕ} {x : Fin n → Fin n}
    {ss : List (Fin n)} (h : vacillatingRun k ∅ (List.ofFn x) = some ss) :
    ∃ f : Fin n → Fin n, vacillatingOutcome k x = some f ∧
      ∀ c : Fin n, f c = ss[c.1]'(by have := vacillatingRun_length h; simp [this]) := by
  have hlen : ss.length = n := (vacillatingRun_length h).trans List.length_ofFn
  refine ⟨fun c ↦ ss[c.1]'(hlen.symm ▸ c.2), ?_, fun _ ↦ rfl⟩
  rw [vacillatingOutcome_eq_some_iff, h, ofFn_getElem_eq hlen]

/-- Whenever all `n` cars park under the `k`-vacillating rule, the resulting car-to-spot map `f`
is a bijection on `Fin n`. -/
theorem bijective_of_vacillatingOutcome_eq_some {n k : ℕ} {x f : Fin n → Fin n}
    (hf : vacillatingOutcome k x = some f) : Function.Bijective f :=
  Finite.injective_iff_bijective.mp
    (List.nodup_ofFn.mp (vacillatingRun_nodup (vacillatingOutcome_eq_some_iff.mp hf)))

/-- Under a successful `k`-vacillating outcome `f`, every car `c` parks in a candidate spot of its
preference `x c`. -/
theorem apply_mem_vacillatingCandidates_of_vacillatingOutcome {n k : ℕ} {x f : Fin n → Fin n}
    (hf : vacillatingOutcome k x = some f) (c : Fin n) :
    f c ∈ vacillatingCandidates k (x c) := by
  simpa using getElem_mem_vacillatingCandidates_of_vacillatingRun
    (vacillatingOutcome_eq_some_iff.mp hf) c.1 (by simp)

/-! ### Parking function predicates, finsets, and subsets -/

/-- A preference vector `x : Fin n → Fin n` is a `k`-vacillating parking function if all `n` cars
successfully park under the `k`-vacillating parking rule. -/
def IsKVacillatingParkingFunction {n : ℕ} (k : ℕ) (x : Fin n → Fin n) : Prop :=
  (vacillatingOutcome k x).isSome

theorem isKVacillatingParkingFunction_def {n : ℕ} (k : ℕ) (x : Fin n → Fin n) :
    IsKVacillatingParkingFunction k x = ((vacillatingOutcome k x).isSome = true) := by rfl

/-- Decidability instance for `Papers.arxiv_2402_02538.IsKVacillatingParkingFunction`. -/
instance instDecidableIsKVacillatingParkingFunction {n : ℕ} (k : ℕ) (x : Fin n → Fin n) :
    Decidable (IsKVacillatingParkingFunction k x) :=
  decidable_of_iff ((vacillatingOutcome k x).isSome = true)
    (by rw [isKVacillatingParkingFunction_def])

theorem isKVacillatingParkingFunction_iff {n k : ℕ} {x : Fin n → Fin n} :
    IsKVacillatingParkingFunction k x ↔ ∃ f : Fin n → Fin n, vacillatingOutcome k x = some f := by
  rw [isKVacillatingParkingFunction_def, Option.isSome_iff_exists]

theorem isKVacillatingParkingFunction_iff_exists_vacillatingRun {n k : ℕ} {x : Fin n → Fin n} :
    IsKVacillatingParkingFunction k x ↔
      ∃ ss : List (Fin n), vacillatingRun k ∅ (List.ofFn x) = some ss := by
  rw [isKVacillatingParkingFunction_def, isSome_vacillatingOutcome, Option.isSome_iff_exists]

/-- The finset `\mathrm{VPF}_n(k)` of `k`-vacillating parking functions of length `n`. -/
def kVacillatingParkingFunctions (n k : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (IsKVacillatingParkingFunction k)

theorem kVacillatingParkingFunctions_def (n k : ℕ) :
    kVacillatingParkingFunctions n k = Finset.univ.filter (IsKVacillatingParkingFunction k) := by
  rfl

@[simp, grind =]
theorem mem_kVacillatingParkingFunctions {n k : ℕ} {x : Fin n → Fin n} :
    x ∈ kVacillatingParkingFunctions n k ↔ IsKVacillatingParkingFunction k x := by
  simp [kVacillatingParkingFunctions_def]

/-- A preference vector `x : Fin n → Fin n` is a vacillating parking function (`k = 1`). -/
def IsVacillatingParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  IsKVacillatingParkingFunction 1 x

theorem isVacillatingParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsVacillatingParkingFunction x = IsKVacillatingParkingFunction 1 x := by rfl

/-- Decidability instance for `Papers.arxiv_2402_02538.IsVacillatingParkingFunction`. -/
instance instDecidableIsVacillatingParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsVacillatingParkingFunction x) :=
  decidable_of_iff (IsKVacillatingParkingFunction 1 x) (by rw [isVacillatingParkingFunction_def])

theorem isVacillatingParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsVacillatingParkingFunction x ↔ ∃ f : Fin n → Fin n, vacillatingOutcome 1 x = some f := by
  rw [isVacillatingParkingFunction_def, isKVacillatingParkingFunction_iff]

theorem isVacillatingParkingFunction_iff_exists_vacillatingRun {n : ℕ} {x : Fin n → Fin n} :
    IsVacillatingParkingFunction x ↔
      ∃ ss : List (Fin n), vacillatingRun 1 ∅ (List.ofFn x) = some ss := by
  rw [isVacillatingParkingFunction_def, isKVacillatingParkingFunction_iff_exists_vacillatingRun]

/-- The finset `\mathrm{VPF}_n = \mathrm{VPF}_n(1)` of vacillating parking functions. -/
def vacillatingParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  kVacillatingParkingFunctions n 1

theorem vacillatingParkingFunctions_def (n : ℕ) :
    vacillatingParkingFunctions n = kVacillatingParkingFunctions n 1 := by rfl

/-- Specializing `\mathrm{VPF}_n(k)` at `k = 1` recovers `\mathrm{VPF}_n`. -/
theorem kVacillatingParkingFunctions_one (n : ℕ) :
    kVacillatingParkingFunctions n 1 = vacillatingParkingFunctions n := by rfl

@[simp, grind =]
theorem mem_vacillatingParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ vacillatingParkingFunctions n ↔ IsVacillatingParkingFunction x := by
  simp [vacillatingParkingFunctions_def, isVacillatingParkingFunction_def]

/-- The empty preference tuple is the unique `k`-vacillating parking function of length `0`. -/
@[simp, grind =]
theorem card_kVacillatingParkingFunctions_zero (k : ℕ) :
    (kVacillatingParkingFunctions 0 k).card = 1 := by
  have heq : kVacillatingParkingFunctions 0 k = Finset.univ := by
    ext x; simp only [mem_kVacillatingParkingFunctions, Finset.mem_univ, iff_true,
      isKVacillatingParkingFunction_iff_exists_vacillatingRun]; exact ⟨[], by simp⟩
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.pow_zero]

/-- Base enumeration `|\mathrm{VPF}_0| = 1`. -/
@[simp, grind =]
theorem card_vacillatingParkingFunctions_zero : (vacillatingParkingFunctions 0).card = 1 := by
  rw [vacillatingParkingFunctions_def, card_kVacillatingParkingFunctions_zero]

/-- The subset `\mathrm{VPF}_{n, i}` of vacillating parking functions of length `n` in which the
`1`-indexed car `i` parks in the last spot `n`. -/
def vacillatingSpotLast (n i : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
    (List.finRange n).any fun c ↦ decide (c.1 + 1 = i ∧ (f c).1 + 1 = n)

theorem vacillatingSpotLast_def (n i : ℕ) :
    vacillatingSpotLast n i = Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
      (List.finRange n).any fun c ↦ decide (c.1 + 1 = i ∧ (f c).1 + 1 = n) := by rfl

@[simp, grind =]
theorem mem_vacillatingSpotLast {n i : ℕ} {x : Fin n → Fin n} :
    x ∈ vacillatingSpotLast n i ↔ ∃ (f : Fin n → Fin n) (c : Fin n),
      vacillatingOutcome 1 x = some f ∧ c.1 + 1 = i ∧ (f c).1 + 1 = n := by
  simp [vacillatingSpotLast_def, Option.any_eq_true]

@[simp, grind =]
theorem vacillatingSpotLast_eq_empty_of_zero (n : ℕ) : vacillatingSpotLast n 0 = ∅ := by
  ext x; simp

/-- When `n < i`, no car has `1`-indexed label `i`, so `\mathrm{VPF}_{n, i} = \emptyset`. -/
theorem vacillatingSpotLast_eq_empty_of_gt {n i : ℕ} (h : n < i) : vacillatingSpotLast n i = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases mem_vacillatingSpotLast.mp hx with ⟨_, c, _, rfl, _⟩; omega

/-- The subset `\mathrm{VPF}_{n, (i)}` of vacillating parking functions of length `n` in which the
`1`-indexed car `i` prefers spot `n` and parks in spot `n`. -/
def vacillatingPrefLast (n i : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
    (List.finRange n).any fun c ↦ decide (c.1 + 1 = i ∧ (x c).1 + 1 = n ∧ (f c).1 + 1 = n)

theorem vacillatingPrefLast_def (n i : ℕ) :
    vacillatingPrefLast n i = Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
      (List.finRange n).any fun c ↦
        decide (c.1 + 1 = i ∧ (x c).1 + 1 = n ∧ (f c).1 + 1 = n) := by rfl

@[simp, grind =]
theorem mem_vacillatingPrefLast {n i : ℕ} {x : Fin n → Fin n} :
    x ∈ vacillatingPrefLast n i ↔ ∃ (f : Fin n → Fin n) (c : Fin n),
      vacillatingOutcome 1 x = some f ∧ c.1 + 1 = i ∧ (x c).1 + 1 = n ∧ (f c).1 + 1 = n := by
  simp [vacillatingPrefLast_def, Option.any_eq_true]

@[simp, grind =]
theorem vacillatingPrefLast_eq_empty_of_zero (n : ℕ) : vacillatingPrefLast n 0 = ∅ := by
  ext x; simp

/-- When `n < i`, `\mathrm{VPF}_{n, (i)} = \emptyset`. -/
theorem vacillatingPrefLast_eq_empty_of_gt {n i : ℕ} (h : n < i) : vacillatingPrefLast n i = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases mem_vacillatingPrefLast.mp hx with ⟨_, c, _, rfl, _, _⟩; omega

/-- The subset `\mathrm{VPF}_{n, [i]}` of vacillating parking functions of length `n` in which the
`1`-indexed car `i` prefers spot `n - 1` and parks in spot `n`. -/
def vacillatingPrefPenult (n i : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
    (List.finRange n).any fun c ↦ decide (c.1 + 1 = i ∧ (x c).1 + 2 = n ∧ (f c).1 + 1 = n)

theorem vacillatingPrefPenult_def (n i : ℕ) :
    vacillatingPrefPenult n i = Finset.univ.filter fun x ↦ (vacillatingOutcome 1 x).any fun f ↦
      (List.finRange n).any fun c ↦
        decide (c.1 + 1 = i ∧ (x c).1 + 2 = n ∧ (f c).1 + 1 = n) := by rfl

@[simp, grind =]
theorem mem_vacillatingPrefPenult {n i : ℕ} {x : Fin n → Fin n} :
    x ∈ vacillatingPrefPenult n i ↔ ∃ (f : Fin n → Fin n) (c : Fin n),
      vacillatingOutcome 1 x = some f ∧ c.1 + 1 = i ∧ (x c).1 + 2 = n ∧ (f c).1 + 1 = n := by
  simp [vacillatingPrefPenult_def, Option.any_eq_true]

@[simp, grind =]
theorem vacillatingPrefPenult_eq_empty_of_zero (n : ℕ) : vacillatingPrefPenult n 0 = ∅ := by
  ext x; simp

/-- When `n < i`, `\mathrm{VPF}_{n, [i]} = \emptyset`. -/
theorem vacillatingPrefPenult_eq_empty_of_gt {n i : ℕ} (h : n < i) :
    vacillatingPrefPenult n i = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases mem_vacillatingPrefPenult.mp hx with ⟨_, c, _, rfl, _, _⟩; omega

/-- The finset `\mathrm{VPF}_n^\uparrow` of non-decreasing vacillating parking functions of length
`n`. -/
def nonDecreasingVacillating (n : ℕ) : Finset (Fin n → Fin n) :=
  (vacillatingParkingFunctions n).filter Monotone

theorem nonDecreasingVacillating_def (n : ℕ) :
    nonDecreasingVacillating n = (vacillatingParkingFunctions n).filter Monotone := by rfl

@[simp, grind =]
theorem mem_nonDecreasingVacillating {n : ℕ} {x : Fin n → Fin n} :
    x ∈ nonDecreasingVacillating n ↔ IsVacillatingParkingFunction x ∧ Monotone x := by
  simp [nonDecreasingVacillating_def]

/-- Base enumeration `|\mathrm{VPF}_0^\uparrow| = 1`. -/
@[simp, grind =]
theorem card_nonDecreasingVacillating_zero : (nonDecreasingVacillating 0).card = 1 := by
  have heq : nonDecreasingVacillating 0 = vacillatingParkingFunctions 0 := by ext x; simp [Monotone]
  rw [heq, card_vacillatingParkingFunctions_zero]

/-- The finset `\mathrm{VPF}_n^\downarrow` of non-increasing vacillating parking functions of
length `n`. -/
def nonIncreasingVacillating (n : ℕ) : Finset (Fin n → Fin n) :=
  (vacillatingParkingFunctions n).filter Antitone

theorem nonIncreasingVacillating_def (n : ℕ) :
    nonIncreasingVacillating n = (vacillatingParkingFunctions n).filter Antitone := by rfl

@[simp, grind =]
theorem mem_nonIncreasingVacillating {n : ℕ} {x : Fin n → Fin n} :
    x ∈ nonIncreasingVacillating n ↔ IsVacillatingParkingFunction x ∧ Antitone x := by
  simp [nonIncreasingVacillating_def]

/-- Base enumeration `|\mathrm{VPF}_0^\downarrow| = 1`. -/
@[simp, grind =]
theorem card_nonIncreasingVacillating_zero : (nonIncreasingVacillating 0).card = 1 := by
  have heq : nonIncreasingVacillating 0 = vacillatingParkingFunctions 0 := by ext x; simp [Antitone]
  rw [heq, card_vacillatingParkingFunctions_zero]

/-! ### Boundary embedding lemmas on `Fin (m + 1)` for `k = 1` -/

private theorem vacillatingCandidates_castSucc_split {m : ℕ} (p : Fin m) :
    vacillatingCandidates 1 p.castSucc = (vacillatingCandidates 1 p).map Fin.castSucc ++
      if p.1 + 1 = m then [Fin.last m] else [] := by
  by_cases h1 : 1 ≤ p.1 <;> by_cases h2 : p.1 + 1 < m
  · rw [vacillatingCandidates_of_le_of_lt (p := p.castSucc) h1 (Nat.lt_succ_of_lt h2),
      vacillatingCandidates_of_le_of_lt h1 h2]; simp [Nat.ne_of_lt h2]
  · have heq : p.1 + 1 = m := by omega
    rw [vacillatingCandidates_of_le_of_lt (p := p.castSucc) h1 (by simp [Fin.val_castSucc]),
      vacillatingCandidates_of_le_of_ge h1 (by omega)]; simp [heq, Fin.ext_iff]
  · have hlt : p.1 < 1 := Nat.lt_of_not_ge h1
    rw [vacillatingCandidates_of_lt_of_lt (p := p.castSucc) hlt (Nat.lt_succ_of_lt h2),
      vacillatingCandidates_of_lt_of_lt hlt h2]; simp [Nat.ne_of_lt h2]
  · have hlt : p.1 < 1 := Nat.lt_of_not_ge h1
    have heq : p.1 + 1 = m := by omega
    rw [vacillatingCandidates_of_lt_of_lt (p := p.castSucc) hlt (by simp [Fin.val_castSucc]),
      vacillatingCandidates_of_lt_of_ge hlt (by omega)]; simp [heq, Fin.ext_iff]

private theorem find_map_castSucc_eq {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ) (p : Fin m) :
    ((vacillatingCandidates 1 p).map Fin.castSucc).find? (· ∉ occ') =
      (vacillatingStep 1 occ p).map Fin.castSucc := by
  have hpred : ((fun x ↦ decide (x ∉ occ')) ∘ Fin.castSucc) = fun u : Fin m ↦ decide (u ∉ occ) := by
    funext u; have hu : u.castSucc ∈ occ' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
    simp [hu]
  rw [vacillatingStep_def, List.find?_map, hpred]

private theorem filter_castSucc_insert {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ) (s : Fin m) :
    (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ insert s.castSucc occ') = insert s occ := by
  ext u; have hu : u.castSucc ∈ occ' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
  simp [hu]

/-- If a `1`-vacillating step succeeds in `Fin m`, lifting via `Fin.castSucc` yields the lifted
spot in `Fin (m + 1)` under any `occ'` pulling back to `occ`. -/
theorem vacillatingStep_castSucc_of_eq_some {m : ℕ} {occ : Finset (Fin m)}
    {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ)
    {p s : Fin m} (hstep : vacillatingStep 1 occ p = some s) :
    vacillatingStep 1 occ' p.castSucc = some s.castSucc := by
  rw [vacillatingStep_def, vacillatingCandidates_castSucc_split, List.find?_append,
    find_map_castSucc_eq hocc, hstep]; rfl

/-- Multi-car lifting: any successful `1`-vacillating run in `Fin m` lifts via `Fin.castSucc` to
`Fin (m + 1)` whenever `occ'` pulls back to `occ`. -/
theorem vacillatingRun_castSucc_of_eq_some {m : ℕ} {occ : Finset (Fin m)}
    {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ)
    {ps ss : List (Fin m)} (hrun : vacillatingRun 1 occ ps = some ss) :
    vacillatingRun 1 occ' (ps.map Fin.castSucc) = some (ss.map Fin.castSucc) := by
  induction ps generalizing occ occ' ss with
  | nil => simp only [vacillatingRun_nil, Option.some.injEq] at hrun; simp [← hrun]
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s, ss', hstep, htail, rfl⟩
    rw [List.map_cons, List.map_cons, vacillatingRun_cons_cons_eq_some_iff]
    exact ⟨vacillatingStep_castSucc_of_eq_some hocc hstep,
      ih (filter_castSucc_insert hocc s) htail⟩

/-- When `Fin.last m ∈ occ'`, the `1`-vacillating step for `p.castSucc` in `Fin (m + 1)` agrees
with the lifted step in `Fin m`. -/
theorem vacillatingStep_of_last_mem {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ occ')
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ) (p : Fin m) :
    vacillatingStep 1 occ' p.castSucc = (vacillatingStep 1 occ p).map Fin.castSucc := by
  rw [vacillatingStep_def, vacillatingCandidates_castSucc_split, List.find?_append,
    find_map_castSucc_eq hocc]
  have htail : (if p.1 + 1 = m then [Fin.last m] else []).find? (· ∉ occ') = none := by
    split_ifs <;> simp [hlast]
  rw [htail, Option.or_none]

/-- Once `Fin.last m ∈ occ'`, running `ps.map Fin.castSucc` in `Fin (m + 1)` coincides with
lifting the run on `Fin m`. -/
theorem vacillatingRun_of_last_mem {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∈ occ')
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ) (ps : List (Fin m)) :
    vacillatingRun 1 occ' (ps.map Fin.castSucc) =
      (vacillatingRun 1 occ ps).map (List.map Fin.castSucc) := by
  induction ps generalizing occ occ' with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, vacillatingRun_cons, vacillatingStep_of_last_mem hlast hocc p]
    cases vacillatingStep 1 occ p with
    | none => rfl
    | some s =>
      dsimp only [Option.map_some]
      rw [ih (Finset.mem_insert_of_mem hlast) (filter_castSucc_insert hocc s)]
      simp [Option.map_map, Function.comp_def]

/-- Single-step pullback: if `p.castSucc` parks in `s' ≠ Fin.last m`, then `s'` lifts a spot
`s : Fin m` chosen by `vacillatingStep 1 occ p`. -/
theorem vacillatingStep_of_ne_last {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ) {p : Fin m}
    {s' : Fin (m + 1)} (hstep : vacillatingStep 1 occ' p.castSucc = some s')
    (hne : s' ≠ Fin.last m) :
    ∃ s : Fin m, s' = s.castSucc ∧ vacillatingStep 1 occ p = some s := by
  cases h : vacillatingStep 1 occ p with
  | some s =>
    have heq := (vacillatingStep_castSucc_of_eq_some hocc h).symm.trans hstep
    exact ⟨s, (Option.some.inj heq).symm, rfl⟩
  | none =>
    rw [vacillatingStep_def, vacillatingCandidates_castSucc_split, List.find?_append,
      find_map_castSucc_eq hocc, h, Option.map_none, Option.none_or] at hstep
    have hmem := List.mem_of_find?_eq_some hstep
    split_ifs at hmem
    · exact absurd (List.mem_singleton.mp hmem) hne
    · cases hmem

/-- Multi-car pullback: if `ps.map Fin.castSucc` succeeds in `Fin (m + 1)` without occupying
`Fin.last m`, then its outcome lifts a successful `Fin m` run. -/
theorem vacillatingRun_of_notMem_last {m : ℕ} {occ : Finset (Fin m)} {occ' : Finset (Fin (m + 1))}
    (hocc : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ)
    {ps : List (Fin m)} {ss' : List (Fin (m + 1))}
    (hrun : vacillatingRun 1 occ' (ps.map Fin.castSucc) = some ss') (hnot : Fin.last m ∉ ss') :
    ∃ ss : List (Fin m), ss' = ss.map Fin.castSucc ∧ vacillatingRun 1 occ ps = some ss := by
  induction ps generalizing occ occ' ss' with
  | nil =>
    simp only [List.map_nil, vacillatingRun_nil, Option.some.injEq] at hrun
    exact ⟨[], hrun.symm, rfl⟩
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp (by simpa using hrun) with
      ⟨s', ss₁', hstep, htail, rfl⟩
    rw [List.mem_cons, not_or] at hnot
    rcases vacillatingStep_of_ne_last hocc hstep (Ne.symm hnot.1) with ⟨s, rfl, hs⟩
    rcases ih (filter_castSucc_insert hocc s) htail hnot.2 with ⟨ss₁, rfl, hss₁⟩
    exact ⟨s :: ss₁, rfl, vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hs, hss₁⟩⟩

/-! ### Partition identities `(V1)`, `(V2)`, initial values, and concrete examples -/

/-- Distinct car indices yield disjoint last-spot subsets `\mathrm{VPF}_{n, i}`. -/
theorem disjoint_vacillatingSpotLast {n i j : ℕ} (hij : i ≠ j) :
    Disjoint (vacillatingSpotLast n i) (vacillatingSpotLast n j) := by
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
  rcases mem_vacillatingSpotLast.mp hxi with ⟨f₁, c₁, hf₁, hc₁, hlast₁⟩
  rcases mem_vacillatingSpotLast.mp hxj with ⟨f₂, c₂, hf₂, hc₂, hlast₂⟩
  obtain ⟨rfl⟩ := Option.some.inj (hf₁.symm.trans hf₂)
  have hfc : f₁ c₁ = f₁ c₂ := by ext; omega
  have hceq : c₁ = c₂ := (bijective_of_vacillatingOutcome_eq_some hf₁).1 hfc
  omega

/-- For `n ≥ 1`, `\mathrm{VPF}_n` is the union of `\mathrm{VPF}_{n, i}` over `1 ≤ i ≤ n`. -/
theorem biUnion_vacillatingSpotLast {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).biUnion (vacillatingSpotLast n) = vacillatingParkingFunctions n := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_vacillatingSpotLast,
    mem_vacillatingParkingFunctions, isVacillatingParkingFunction_iff]
  refine ⟨fun ⟨_, _, f, _, hf, _, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (bijective_of_vacillatingOutcome_eq_some hf).2 ⟨n - 1, by omega⟩
  have hlast : (f c).1 + 1 = n := by have := congrArg Fin.val hc; dsimp at this; omega
  exact ⟨c.1 + 1, ⟨Nat.succ_pos _, c.2⟩, f, c, hf, rfl, hlast⟩

/-- Partition identity decomposing `|\mathrm{VPF}_n|` according to which car occupies spot `n`. -/
theorem card_vacillatingParkingFunctions_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (vacillatingParkingFunctions n).card =
      ∑ i ∈ Finset.Icc 1 n, (vacillatingSpotLast n i).card := by
  rw [← biUnion_vacillatingSpotLast hn, Finset.card_biUnion]
  exact fun _ _ _ _ hij ↦ disjoint_vacillatingSpotLast hij

/-- A car occupying spot `n` cannot simultaneously prefer spot `n` and spot `n - 1`. -/
theorem disjoint_vacillatingPrefLast_vacillatingPrefPenult (n i : ℕ) :
    Disjoint (vacillatingPrefLast n i) (vacillatingPrefPenult n i) := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ ?_
  rcases mem_vacillatingPrefLast.mp h₁ with ⟨_, c₁, _, hc₁, hx₁, _⟩
  rcases mem_vacillatingPrefPenult.mp h₂ with ⟨_, c₂, _, hc₂, hx₂, _⟩
  have hceq : c₁ = c₂ := by ext; omega
  subst hceq; omega

/-- Spot `n` is occupied under `k = 1` only by a car preferring spot `n` or spot `n - 1`. -/
theorem vacillatingSpotLast_eq_union (n i : ℕ) :
    vacillatingSpotLast n i = vacillatingPrefLast n i ∪ vacillatingPrefPenult n i := by
  ext x; simp only [Finset.mem_union, mem_vacillatingSpotLast, mem_vacillatingPrefLast,
    mem_vacillatingPrefPenult]
  refine ⟨?_, fun h ↦ by rcases h with ⟨f, c, hf, hc, _, hl⟩ | ⟨f, c, hf, hc, _, hl⟩ <;>
    exact ⟨f, c, hf, hc, hl⟩⟩
  rintro ⟨f, c, hf, hc, hlast⟩
  have hb := bounds_of_mem_vacillatingCandidates_one
    (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c)
  have hxc := (x c).2
  have hcases : (x c).1 + 1 = n ∨ (x c).1 + 2 = n := by omega
  exact hcases.elim (fun h₁ ↦ Or.inl ⟨f, c, hf, hc, h₁, hlast⟩)
    (fun h₂ ↦ Or.inr ⟨f, c, hf, hc, h₂, hlast⟩)

/-- Decomposition `|\mathrm{VPF}_{n, i}| = |\mathrm{VPF}_{n, (i)}| + |\mathrm{VPF}_{n, [i]}|`. -/
theorem card_vacillatingSpotLast_eq_add (n i : ℕ) :
    (vacillatingSpotLast n i).card =
      (vacillatingPrefLast n i).card + (vacillatingPrefPenult n i).card := by
  rw [vacillatingSpotLast_eq_union,
    Finset.card_union_of_disjoint (disjoint_vacillatingPrefLast_vacillatingPrefPenult n i)]

/-- Initial value `|\mathrm{VPF}_{1, (1)}| = 1`. -/
theorem card_vacillatingPrefLast_one_one : (vacillatingPrefLast 1 1).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_{2, (1)}| = 2`. -/
theorem card_vacillatingPrefLast_two_one : (vacillatingPrefLast 2 1).card = 2 := by decide

/-- Initial value `|\mathrm{VPF}_{2, (2)}| = 1`. -/
theorem card_vacillatingPrefLast_two_two : (vacillatingPrefLast 2 2).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_{3, (1)}| = 7`. -/
theorem card_vacillatingPrefLast_three_one : (vacillatingPrefLast 3 1).card = 7 := by decide

/-- Initial value `|\mathrm{VPF}_{3, (2)}| = 5`. -/
theorem card_vacillatingPrefLast_three_two : (vacillatingPrefLast 3 2).card = 5 := by decide

/-- Initial value `|\mathrm{VPF}_{3, (3)}| = 4`. -/
theorem card_vacillatingPrefLast_three_three : (vacillatingPrefLast 3 3).card = 4 := by decide

/-- Initial value `|\mathrm{VPF}_{1, [1]}| = 0`. -/
theorem card_vacillatingPrefPenult_one_one : (vacillatingPrefPenult 1 1).card = 0 := by decide

/-- Initial value `|\mathrm{VPF}_{2, [1]}| = 0`. -/
theorem card_vacillatingPrefPenult_two_one : (vacillatingPrefPenult 2 1).card = 0 := by decide

/-- Initial value `|\mathrm{VPF}_{2, [2]}| = 1`. -/
theorem card_vacillatingPrefPenult_two_two : (vacillatingPrefPenult 2 2).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_{3, [1]}| = 0`. -/
theorem card_vacillatingPrefPenult_three_one : (vacillatingPrefPenult 3 1).card = 0 := by decide

/-- Initial value `|\mathrm{VPF}_{3, [2]}| = 0`. -/
theorem card_vacillatingPrefPenult_three_two : (vacillatingPrefPenult 3 2).card = 0 := by decide

/-- Initial value `|\mathrm{VPF}_{3, [3]}| = 4`. -/
theorem card_vacillatingPrefPenult_three_three : (vacillatingPrefPenult 3 3).card = 4 := by decide

/-- Initial value `|\mathrm{VPF}_1| = 1`. -/
theorem card_vacillatingParkingFunctions_one : (vacillatingParkingFunctions 1).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_2| = 4`. -/
theorem card_vacillatingParkingFunctions_two : (vacillatingParkingFunctions 2).card = 4 := by decide

/-- Initial value `|\mathrm{VPF}_3| = 20`. -/
theorem card_vacillatingParkingFunctions_three : (vacillatingParkingFunctions 3).card = 20 := by
  decide

/-- Initial value `|\mathrm{VPF}_1^\uparrow| = 1`. -/
theorem card_nonDecreasingVacillating_one : (nonDecreasingVacillating 1).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_2^\uparrow| = 3`. -/
theorem card_nonDecreasingVacillating_two : (nonDecreasingVacillating 2).card = 3 := by decide

/-- Initial value `|\mathrm{VPF}_1^\downarrow| = 1`. -/
theorem card_nonIncreasingVacillating_one : (nonIncreasingVacillating 1).card = 1 := by decide

/-- Initial value `|\mathrm{VPF}_2^\downarrow| = 3`. -/
theorem card_nonIncreasingVacillating_two : (nonIncreasingVacillating 2).card = 3 := by decide

/-- Initial value `|\mathrm{VPF}_3^\downarrow| = 6`. -/
theorem card_nonIncreasingVacillating_three : (nonIncreasingVacillating 3).card = 6 := by decide

/-- Example (`1`-indexed `(3, 2, 4, 1, 1) ∈ \mathrm{PF}_5`): `![2, 1, 3, 0, 0]` is a classical
parking function of length `5`. -/
theorem example_mem_parkingFunctions_five :
    (![2, 1, 3, 0, 0] : Fin 5 → Fin 5) ∈ parkingFunctions 5 := by
  rw [mem_parkingFunctions, isParkingFunction_iff]
  intro j; fin_cases j <;> decide

/-- Example (`1`-indexed `(3, 2, 4, 4, 4) ∉ \mathrm{PF}_5`): `![2, 1, 3, 3, 3]` is not a classical
parking function of length `5`. -/
theorem example_notMem_parkingFunctions_five :
    (![2, 1, 3, 3, 3] : Fin 5 → Fin 5) ∉ parkingFunctions 5 := by
  rw [mem_parkingFunctions, isParkingFunction_iff]
  push Not; refine ⟨2, ?_⟩; decide

/-- Example (`1`-indexed `(4, 1, 1, 4) ∈ \mathrm{VPF}_4(2)`): `![3, 0, 0, 3]` is a `2`-vacillating
parking function of length `4`. -/
theorem example_mem_kVacillatingParkingFunctions_four_two :
    (![3, 0, 0, 3] : Fin 4 → Fin 4) ∈ kVacillatingParkingFunctions 4 2 := by
  rw [mem_kVacillatingParkingFunctions]; decide

/-- Under the `2`-vacillating parking rule, preference tuple `![3, 0, 0, 3]` (`1`-indexed
`(4, 1, 1, 4)`) assigns cars `0, 1, 2, 3` to spots `![3, 0, 2, 1]` (`1`-indexed `(4, 1, 3, 2)`). -/
theorem example_vacillatingOutcome_four_two :
    vacillatingOutcome 2 (![3, 0, 0, 3] : Fin 4 → Fin 4) = some ![3, 0, 2, 1] := by
  rw [vacillatingOutcome_eq_some_iff]; decide

/-- Example (`1`-indexed `(4, 1, 1, 1) ∉ \mathrm{VPF}_4(2)`): `![3, 0, 0, 0]` is not a
`2`-vacillating parking function of length `4`. -/
theorem example_notMem_kVacillatingParkingFunctions_four_two :
    (![3, 0, 0, 0] : Fin 4 → Fin 4) ∉ kVacillatingParkingFunctions 4 2 := by
  rw [mem_kVacillatingParkingFunctions]; decide

/-- Example (`1`-indexed `(1, 1, 2) ∈ \mathrm{VPF}_3`): `![0, 0, 1]` is a vacillating parking
function of length `3`. -/
theorem example_mem_vacillatingParkingFunctions_three :
    (![0, 0, 1] : Fin 3 → Fin 3) ∈ vacillatingParkingFunctions 3 := by
  rw [mem_vacillatingParkingFunctions]; decide

/-- Example (`1`-indexed `(2, 1, 1) ∉ \mathrm{VPF}_3`): `![1, 0, 0]` is not a vacillating parking
function of length `3`. -/
theorem example_notMem_vacillatingParkingFunctions_three :
    (![1, 0, 0] : Fin 3 → Fin 3) ∉ vacillatingParkingFunctions 3 := by
  rw [mem_vacillatingParkingFunctions]; decide

/-- Vacillating parking functions are not permutation invariant: `![0, 0, 1] ∈ \mathrm{VPF}_3`,
whereas permuting coordinates by `Equiv.swap 0 2` yields `![1, 0, 0] ∉ \mathrm{VPF}_3`. -/
theorem exists_perm_not_isVacillatingParkingFunction :
    ∃ (x : Fin 3 → Fin 3) (σ : Equiv.Perm (Fin 3)),
      IsVacillatingParkingFunction x ∧ ¬ IsVacillatingParkingFunction (x ∘ σ) := by
  refine ⟨![0, 0, 1], Equiv.swap 0 2,
    mem_vacillatingParkingFunctions.mp example_mem_vacillatingParkingFunctions_three, ?_⟩
  have hcomp : ((![0, 0, 1] : Fin 3 → Fin 3) ∘ Equiv.swap 0 2) = ![1, 0, 0] := by decide
  rw [hcomp]
  exact fun h ↦
    example_notMem_vacillatingParkingFunctions_three (mem_vacillatingParkingFunctions.mpr h)

end Papers.arxiv_2402_02538
