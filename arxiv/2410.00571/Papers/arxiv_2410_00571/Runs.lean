module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Maximal Run-Length Encoding, Unified Run Counts, and Multi-State Trial Spaces

This module formalizes the combinatorial run-counting semantics and the canonical independent
multi-state probability framework for unified $(k_1, k_2, \ldots, k_m)$-runs.

## Main declarations

* `Papers.«arxiv-2410.00571».runBlocks`, `Papers.«arxiv-2410.00571».eq_runBlocks_of_isChain_pos`,
  `Papers.«arxiv-2410.00571».runBlocks_append_of_ne`: maximal monochromatic run-length encoding
  and its uniqueness and concatenation laws.
* `Papers.«arxiv-2410.00571».generalRunWordCount`,
  `Papers.«arxiv-2410.00571».unifiedRunWordCount`, `Papers.«arxiv-2410.00571».rightEndGeneralRun`,
  `Papers.«arxiv-2410.00571».rightEndUnifiedRun`: word-level run counts and right-end predicates
  with `atLeast`, `exact`, `atMost`, and `unboundedLast` cases.
* `Papers.«arxiv-2410.00571».mul_generalRunWordCount_le_length`,
  `Papers.«arxiv-2410.00571».generalRunWordCount_eq_unified_of_length_le`,
  `Papers.«arxiv-2410.00571».unifiedRunWordCount_eq_sum_indicator`: block-window disjointness
  bounds, truncation stability, and equivalence with boundary-guarded position indicators.
* `Papers.«arxiv-2410.00571».paperLiteralBlockProd`,
  `Papers.«arxiv-2410.00571».paperLiteralBlockProd_counterexample`: evaluation of the literal
  polynomial product formula and a two-state counterexample witness.
* `Papers.«arxiv-2410.00571».multiStatePMF`, `Papers.«arxiv-2410.00571».multiStateSingleMeasure`,
  `Papers.«arxiv-2410.00571».multiStateIIDMeasure`,
  `Papers.«arxiv-2410.00571».measureReal_prefixWord_eq_prod`,
  `Papers.«arxiv-2410.00571».measureReal_prefixWord_pred`: canonical infinite IID multi-state
  probability space on `ℕ → Fin m` and cylinder factorization over arbitrary probability spaces.
* `Papers.«arxiv-2410.00571».generalRunRV`, `Papers.«arxiv-2410.00571».unifiedRunRV`,
  `Papers.«arxiv-2410.00571».generalRunPMF`, `Papers.«arxiv-2410.00571».unifiedRunPMF`,
  `Papers.«arxiv-2410.00571».wordPGF`, `Papers.«arxiv-2410.00571».generalRunPGF`,
  `Papers.«arxiv-2410.00571».unifiedRunPGF`, `Papers.«arxiv-2410.00571».unifiedRunMoment`,
  `Papers.«arxiv-2410.00571».generalRunDoubleGFSeries`,
  `Papers.«arxiv-2410.00571».unifiedRunDoubleGFSeries`,
  `Papers.«arxiv-2410.00571».generalRunDoubleGF`, `Papers.«arxiv-2410.00571».unifiedRunDoubleGF`,
  `Papers.«arxiv-2410.00571».rightEndGeneralGFSeries`,
  `Papers.«arxiv-2410.00571».rightEndGeneralCompGFSeries`,
  `Papers.«arxiv-2410.00571».rightEndGeneralGF`, `Papers.«arxiv-2410.00571».rightEndUnifiedGF`,
  `Papers.«arxiv-2410.00571».rightEndGeneralCompGF`,
  `Papers.«arxiv-2410.00571».rightEndUnifiedCompGF`: run random variables, PMFs, PGFs, moments,
  formal/analytic generating functions, and word-series bridges.

## Source correspondence

* Section 1 (`\label{11:sec1}` of `arXiv:2410.00571v1`): `runBlocks`, `unifiedRunWordCount`,
  `atLeastRunWordCount`, `exactRunWordCount`, `atMostRunWordCount`, `unboundedLastRunWordCount`,
  `unifiedRunIndicatorAt`, `unifiedRunWordCount_eq_sum_indicator`.
* Section 2 (`\label{11:sec2}`, Eq. `\label{11:dgf}` of `arXiv:2410.00571v1`): `multiStatePMF`,
  `multiStateSingleMeasure`, `multiStateIIDMeasure`, `prob_nonneg_of_iid`,
  `sum_prob_eq_one_of_iid`, `prob_le_one_of_iid`, `generalRunRV`, `unifiedRunRV`, `generalRunPMF`,
  `unifiedRunPMF`, `generalRunPGF`, `unifiedRunPGF`, `unifiedRunMoment`,
  `generalRunDoubleGFSeries`, `unifiedRunDoubleGFSeries`, `generalRunDoubleGF`,
  `unifiedRunDoubleGF`, `rightEndGeneralGFSeries`, `rightEndGeneralCompGFSeries`,
  `rightEndGeneralGF`, `rightEndUnifiedGF`, `rightEndGeneralCompGF`, `rightEndUnifiedCompGF`.
-/

public section

namespace Papers.arxiv_2410_00571

open MeasureTheory ProbabilityTheory

/-! ### Part 1: Maximal Monochromatic Run-Length Encoding -/

private lemma length_flatMap_replicate {α : Type*} (bs : List (α × ℕ)) :
    (bs.flatMap (fun p ↦ List.replicate p.2 p.1)).length = (bs.map Prod.snd).sum := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma head?_flatMap_replicate {α : Type*} :
    ∀ {bs : List (α × ℕ)}, (∀ p ∈ bs, 1 ≤ p.2) →
      (bs.flatMap (fun p ↦ List.replicate p.2 p.1)).head? = bs.head?.map Prod.fst
  | [], _ => rfl
  | (a, r) :: _, hpos => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hpos (a, r) List.mem_cons_self)
    simp [Nat.add_comm 1 d, List.replicate_succ]

private lemma getLast?_flatMap_replicate {α : Type*} :
    ∀ {bs : List (α × ℕ)}, (∀ p ∈ bs, 1 ≤ p.2) →
      (bs.flatMap (fun p ↦ List.replicate p.2 p.1)).getLast? = bs.getLast?.map Prod.fst
  | [], _ => rfl
  | [p], hpos => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hpos p List.mem_cons_self)
    simp [hd, Nat.add_comm 1 d, List.replicate_succ']
  | p :: q :: rest, hpos => by
    have hpos' : ∀ x ∈ q :: rest, 1 ≤ x.2 := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    have hne : ((q :: rest).flatMap (fun x ↦ List.replicate x.2 x.1)) ≠ [] := by
      intro hnil; have hh := head?_flatMap_replicate hpos'; simp [hnil] at hh
    change (List.replicate p.2 p.1 ++
      (q :: rest).flatMap (fun x ↦ List.replicate x.2 x.1)).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ hne, getLast?_flatMap_replicate hpos',
      List.getLast?_cons_cons]

section RunBlocks

variable {α : Type*} [DecidableEq α]

/-- Maximal monochromatic run-length encoding of a finite sequence into blocks `(c, r)` with
`1 ≤ r` and distinct adjacent symbols. -/
def runBlocks : List α → List (α × ℕ)
  | [] => []
  | a :: xs => match runBlocks xs with
    | [] => [(a, 1)]
    | (b, r) :: rest => if a = b then (b, r + 1) :: rest else (a, 1) :: (b, r) :: rest
theorem runBlocks_def (w : List α) :
    runBlocks w = match w with
      | [] => []
      | a :: xs => match runBlocks xs with
        | [] => [(a, 1)]
        | (b, r) :: rest => if a = b then (b, r + 1) :: rest else (a, 1) :: (b, r) :: rest := by
  cases w <;> rfl
@[simp, grind =] theorem runBlocks_nil : runBlocks ([] : List α) = [] := by rfl
@[simp, grind =] theorem runBlocks_singleton (a : α) : runBlocks [a] = [(a, 1)] := by rfl
theorem runBlocks_cons (a : α) (xs : List α) :
    runBlocks (a :: xs) = match runBlocks xs with
      | [] => [(a, 1)]
      | (b, r) :: rest => if a = b then (b, r + 1) :: rest else (a, 1) :: (b, r) :: rest := by
  rfl

/-- Every block `(c, r)` in `runBlocks w` has positive multiplicity `1 ≤ r`. -/
theorem pos_snd_of_mem_runBlocks {w : List α} {p : α × ℕ} (hp : p ∈ runBlocks w) : 1 ≤ p.2 := by
  induction w generalizing p with
  | nil => simp at hp
  | cons a xs ih =>
    rw [runBlocks_cons] at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact le_rfl
    · rename_i b r rest hxs
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact Nat.le_add_left 1 r
        · exact ih (by simp [hxs, hmem])
      · simp only [hab, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact le_rfl
        · exact ih (by rw [hxs]; exact List.mem_cons.mpr hmem)

/-- Adjacent blocks in `runBlocks w` carry distinct symbols. -/
theorem isChain_ne_fst_runBlocks (w : List α) : (runBlocks w).IsChain (fun p q ↦ p.1 ≠ q.1) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a xs ih =>
    rw [runBlocks_cons]
    split
    · exact List.isChain_singleton _
    · rename_i b r rest hxs
      rw [hxs] at ih
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        cases rest with
        | nil => exact List.isChain_singleton _
        | cons q rest' => rw [List.isChain_cons_cons] at ih ⊢; exact ih
      · simp only [hab, ↓reduceIte]; exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

/-- Expanding each block `(c, r)` of `runBlocks w` into `List.replicate r c` recovers `w`. -/
theorem flatMap_runBlocks (w : List α) :
    (runBlocks w).flatMap (fun p ↦ List.replicate p.2 p.1) = w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    rw [runBlocks_cons]
    split
    · rename_i hxs; rw [hxs] at ih; simp only [List.flatMap_nil] at ih; subst ih; rfl
    · rename_i b r rest hxs
      rw [hxs] at ih
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, List.flatMap_cons, List.replicate_succ, List.cons_append]
        exact congrArg (a :: ·) ih
      · simp only [hab, ↓reduceIte, List.flatMap_cons, List.replicate_one, List.singleton_append]
        exact congrArg (a :: ·) ih

/-- The block lengths in `runBlocks w` sum to `w.length`. -/
theorem sum_snd_runBlocks (w : List α) : ((runBlocks w).map Prod.snd).sum = w.length := by
  rw [← length_flatMap_replicate, flatMap_runBlocks]

@[simp, grind =]
theorem runBlocks_eq_nil_iff {w : List α} : runBlocks w = [] ↔ w = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ runBlocks_nil⟩
  have hflat := flatMap_runBlocks w; rw [h, List.flatMap_nil] at hflat; exact hflat.symm

/-- The symbol of the first block of `runBlocks w` agrees with `w.head?`. -/
theorem head?_map_fst_runBlocks (w : List α) : (runBlocks w).head?.map Prod.fst = w.head? := by
  rw [← head?_flatMap_replicate (fun _ ↦ pos_snd_of_mem_runBlocks), flatMap_runBlocks]

/-- The symbol of the last block of `runBlocks w` agrees with `w.getLast?`. -/
theorem getLast?_map_fst_runBlocks (w : List α) :
    (runBlocks w).getLast?.map Prod.fst = w.getLast? := by
  rw [← getLast?_flatMap_replicate (fun _ ↦ pos_snd_of_mem_runBlocks), flatMap_runBlocks]

/-- Prepending `r ≥ 1` copies of `a` to `xs` whose head differs from `a` prepends `(a, r)` to
`runBlocks xs`. -/
theorem runBlocks_replicate_append {a : α} {r : ℕ} (hr : 1 ≤ r) {xs : List α}
    (hhead : ∀ x, xs.head? = some x → x ≠ a) :
    runBlocks (List.replicate r a ++ xs) = (a, r) :: runBlocks xs := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero =>
    simp only [Nat.add_zero, List.replicate_one, List.singleton_append, runBlocks_cons]
    split
    · rename_i hxs; rw [hxs]
    · rename_i b s rest hxs
      have hb : xs.head? = some b := by rw [← head?_map_fst_runBlocks xs, hxs]; rfl
      simp [(hhead b hb).symm, hxs]
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, List.replicate_succ, List.cons_append,
      runBlocks_cons, ih (Nat.le_add_right 1 d)]
    simp

/-- A monochromatic word `List.replicate r a` with `1 ≤ r` has single run block `[(a, r)]`. -/
theorem runBlocks_replicate {a : α} {r : ℕ} (hr : 1 ≤ r) :
    runBlocks (List.replicate r a) = [(a, r)] := by
  simpa using runBlocks_replicate_append hr (xs := []) (by simp)

/-- Uniqueness of maximal run-length encoding: any block list with positive lengths and distinct
adjacent symbols that flattens to `w` equals `runBlocks w`. -/
theorem eq_runBlocks_of_isChain_pos {bs : List (α × ℕ)} {w : List α}
    (hpos : ∀ p ∈ bs, 1 ≤ p.2) (hchain : bs.IsChain (fun p q ↦ p.1 ≠ q.1))
    (hflat : bs.flatMap (fun p ↦ List.replicate p.2 p.1) = w) : bs = runBlocks w := by
  subst hflat
  induction bs with
  | nil => exact runBlocks_nil.symm
  | cons p rest ih =>
    rcases p with ⟨a, r⟩
    have hr : 1 ≤ r := hpos (a, r) List.mem_cons_self
    have hpos_rest : ∀ q ∈ rest, 1 ≤ q.2 := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    simp only [List.flatMap_cons]
    cases rest with
    | nil => simp only [List.flatMap_nil, List.append_nil, runBlocks_replicate hr]
    | cons q rest' =>
      rw [List.isChain_cons_cons] at hchain
      have hhead : ∀ x, ((q :: rest').flatMap (fun p ↦ List.replicate p.2 p.1)).head? =
          some x → x ≠ a := by
        intro x hx; rw [head?_flatMap_replicate hpos_rest] at hx
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
        exact hx ▸ hchain.1.symm
      rw [runBlocks_replicate_append hr hhead, ← ih hpos_rest hchain.2]

/-- Run-length encoding distributes over concatenation whenever boundary symbols are distinct. -/
theorem runBlocks_append_of_ne {xs ys : List α}
    (hne : ∀ x y, xs.getLast? = some x → ys.head? = some y → x ≠ y) :
    runBlocks (xs ++ ys) = runBlocks xs ++ runBlocks ys := by
  symm
  refine eq_runBlocks_of_isChain_pos (fun p hp ↦ ?_) ?_ ?_
  · rcases List.mem_append.mp hp with hp | hp <;> exact pos_snd_of_mem_runBlocks hp
  · refine List.IsChain.append (isChain_ne_fst_runBlocks xs) (isChain_ne_fst_runBlocks ys) ?_
    intro p hp q hq
    exact hne p.1 q.1 (by rw [← getLast?_map_fst_runBlocks xs, Option.mem_def.mp hp]; rfl)
      (by rw [← head?_map_fst_runBlocks ys, Option.mem_def.mp hq]; rfl)
  · rw [List.flatMap_append, flatMap_runBlocks, flatMap_runBlocks]

/-- Appending `List.replicate r a` (`1 ≤ r`) when `xs` does not end in `a` appends `[(a, r)]` to
`runBlocks xs`. -/
theorem runBlocks_append_replicate {xs : List α} {a : α} {r : ℕ} (hr : 1 ≤ r)
    (hlast : ∀ x, xs.getLast? = some x → x ≠ a) :
    runBlocks (xs ++ List.replicate r a) = runBlocks xs ++ [(a, r)] := by
  rw [runBlocks_append_of_ne, runBlocks_replicate hr]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  intro x y hx hy
  simp only [Nat.add_comm 1 d, List.replicate_succ, List.head?_cons, Option.some.injEq] at hy
  exact hy ▸ hlast x hx

end RunBlocks

/-- Injections commute with `runBlocks` by acting on block symbols and preserving lengths. -/
theorem runBlocks_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    runBlocks (w.map f) = (runBlocks w).map (fun p ↦ (f p.1, p.2)) := by
  symm
  refine eq_runBlocks_of_isChain_pos ?_ ?_ ?_
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; dsimp only; exact pos_snd_of_mem_runBlocks hp
  · rw [List.isChain_map]; exact (isChain_ne_fst_runBlocks w).imp fun _ _ hpq h ↦ hpq (hf h)
  · rw [List.flatMap_map]
    have hmap : (runBlocks w).flatMap (fun p ↦ List.replicate p.2 (f p.1)) =
        ((runBlocks w).flatMap (fun p ↦ List.replicate p.2 p.1)).map f := by
      induction (runBlocks w) with
      | nil => rfl
      | cons _ _ ih => simp [List.map_replicate, ih]
    rw [hmap, flatMap_runBlocks]

/-! ### Part 2: Word-Level Unified and General Run Counts -/

/-- Boolean test checking `ℓ ≤ r` and the optional upper bound `r ≤ k` when `kOpt = some k`. -/
def inRunBounds (ℓ : ℕ) (kOpt : Option ℕ) (r : ℕ) : Bool :=
  decide (ℓ ≤ r) && match kOpt with | none => true | some k => decide (r ≤ k)
theorem inRunBounds_def (ℓ : ℕ) (kOpt : Option ℕ) (r : ℕ) :
    inRunBounds ℓ kOpt r =
      (decide (ℓ ≤ r) && match kOpt with | none => true | some k => decide (r ≤ k)) := by rfl
@[simp, grind =] theorem inRunBounds_none (ℓ r : ℕ) : inRunBounds ℓ none r = decide (ℓ ≤ r) := by
  simp [inRunBounds]
@[simp, grind =] theorem inRunBounds_some (ℓ k r : ℕ) :
    inRunBounds ℓ (some k) r = (decide (ℓ ≤ r) && decide (r ≤ k)) := by rfl

private lemma le_of_inRunBounds_eq_true {ℓ : ℕ} {kOpt : Option ℕ} {r : ℕ}
    (h : inRunBounds ℓ kOpt r = true) : ℓ ≤ r := by
  rw [inRunBounds_def, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- Boolean predicate testing whether a block slice `bs` of length `m` realizes states
`0, 1, ..., m - 1` in order with block multiplicities satisfying `inRunBounds (ℓ q) (kOpt q)`. -/
def isGeneralRunWindow (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) : Bool :=
  decide (bs.length = m) && (List.finRange m).all fun q ↦
    match bs[q.1]? with
    | some (c, r) => decide (c = q) && inRunBounds (ℓ q) (kOpt q) r
    | none => false
theorem isGeneralRunWindow_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) :
    isGeneralRunWindow m ℓ kOpt bs = (decide (bs.length = m) && (List.finRange m).all fun q ↦
      match bs[q.1]? with
      | some (c, r) => decide (c = q) && inRunBounds (ℓ q) (kOpt q) r
      | none => false) := by rfl

@[simp, grind =]
theorem isGeneralRunWindow_eq_true_iff {m : ℕ} {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    {bs : List (Fin m × ℕ)} :
    isGeneralRunWindow m ℓ kOpt bs = true ↔ bs.length = m ∧
      ∀ q : Fin m, ∃ r, bs[q.1]? = some (q, r) ∧ inRunBounds (ℓ q) (kOpt q) r = true := by
  rw [isGeneralRunWindow_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ ↦ ⟨fun h q ↦ ?_, fun h q _ ↦ ?_⟩
  · have hq := h q (List.mem_finRange q)
    split at hq
    · rename_i c r hget; rw [Bool.and_eq_true, decide_eq_true_eq] at hq
      rcases hq with ⟨rfl, hbounds⟩; exact ⟨r, hget, hbounds⟩
    · simp at hq
  · rcases h q with ⟨r, hr, hb⟩; simp [hr, hb]

/-- Number of occurrences of the general `(ℓ, kOpt)`-run pattern in `w : List (Fin m)`. -/
def generalRunWordCount (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (w : List (Fin m)) : ℕ :=
  ((List.range (runBlocks w).length).filter fun b ↦
    decide (b + m ≤ (runBlocks w).length) &&
      isGeneralRunWindow m ℓ kOpt (((runBlocks w).drop b).take m)).length
theorem generalRunWordCount_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : List (Fin m)) :
    generalRunWordCount m ℓ kOpt w = ((List.range (runBlocks w).length).filter fun b ↦
      decide (b + m ≤ (runBlocks w).length) &&
        isGeneralRunWindow m ℓ kOpt (((runBlocks w).drop b).take m)).length := by rfl

/-- Boolean predicate testing whether `runBlocks w` ends with a general `(ℓ, kOpt)`-run window. -/
def rightEndGeneralRun (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : List (Fin m)) : Bool :=
  decide (m ≤ (runBlocks w).length) &&
    isGeneralRunWindow m ℓ kOpt ((runBlocks w).drop ((runBlocks w).length - m))
theorem rightEndGeneralRun_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : List (Fin m)) :
    rightEndGeneralRun m ℓ kOpt w = (decide (m ≤ (runBlocks w).length) &&
      isGeneralRunWindow m ℓ kOpt ((runBlocks w).drop ((runBlocks w).length - m))) := by rfl

/-- Number of occurrences of the unified `(ℓ, k)`-run pattern (`ℓ_i ≤ r_i ≤ k_i`) in `w`. -/
def unifiedRunWordCount (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) : ℕ :=
  generalRunWordCount m ℓ (fun i ↦ some (k i)) w
theorem unifiedRunWordCount_def (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) :
    unifiedRunWordCount m ℓ k w = generalRunWordCount m ℓ (fun i ↦ some (k i)) w := by rfl

/-- Number of occurrences of the at-least `(ℓ_1, ..., ℓ_m)`-run pattern (`ℓ_i ≤ r_i`) in `w`. -/
def atLeastRunWordCount (m : ℕ) (ℓ : Fin m → ℕ) (w : List (Fin m)) : ℕ :=
  generalRunWordCount m ℓ (fun _ ↦ none) w
theorem atLeastRunWordCount_def (m : ℕ) (ℓ : Fin m → ℕ) (w : List (Fin m)) :
    atLeastRunWordCount m ℓ w = generalRunWordCount m ℓ (fun _ ↦ none) w := by rfl

/-- Number of occurrences of the exact `(k_1, ..., k_m)`-run pattern (`r_i = k_i`) in `w`. -/
def exactRunWordCount (m : ℕ) (k : Fin m → ℕ) (w : List (Fin m)) : ℕ :=
  unifiedRunWordCount m k k w
theorem exactRunWordCount_def (m : ℕ) (k : Fin m → ℕ) (w : List (Fin m)) :
    exactRunWordCount m k w = unifiedRunWordCount m k k w := by rfl

/-- Number of occurrences of the at-most `(k_1, ..., k_m)`-run pattern (`1 ≤ r_i ≤ k_i`) in `w`. -/
def atMostRunWordCount (m : ℕ) (k : Fin m → ℕ) (w : List (Fin m)) : ℕ :=
  unifiedRunWordCount m (fun _ ↦ 1) k w
theorem atMostRunWordCount_def (m : ℕ) (k : Fin m → ℕ) (w : List (Fin m)) :
    atMostRunWordCount m k w = unifiedRunWordCount m (fun _ ↦ 1) k w := by rfl

/-- Upper-bound profile imposing `some (k i)` on states `i.1 + 1 < m` and `none` on the last. -/
def unboundedLastOpt {m : ℕ} (k : Fin m → ℕ) (i : Fin m) : Option ℕ :=
  if i.1 + 1 < m then some (k i) else none
theorem unboundedLastOpt_def {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    unboundedLastOpt k i = if i.1 + 1 < m then some (k i) else none := by rfl
@[simp, grind =] theorem unboundedLastOpt_of_lt {m : ℕ} (k : Fin m → ℕ) {i : Fin m}
    (hi : i.1 + 1 < m) : unboundedLastOpt k i = some (k i) := by simp [unboundedLastOpt, hi]
@[simp, grind =] theorem unboundedLastOpt_of_not_lt {m : ℕ} (k : Fin m → ℕ) {i : Fin m}
    (hi : ¬ i.1 + 1 < m) : unboundedLastOpt k i = none := by simp [unboundedLastOpt, hi]

/-- Number of occurrences of the run pattern with bounded first `m - 1` blocks and unbounded last
block in `w`. -/
def unboundedLastRunWordCount (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) : ℕ :=
  generalRunWordCount m ℓ (unboundedLastOpt k) w
theorem unboundedLastRunWordCount_def (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) :
    unboundedLastRunWordCount m ℓ k w = generalRunWordCount m ℓ (unboundedLastOpt k) w := by rfl

/-- Boolean predicate testing whether `w` ends with a unified `(ℓ, k)`-run. -/
def rightEndUnifiedRun (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) : Bool :=
  rightEndGeneralRun m ℓ (fun i ↦ some (k i)) w
theorem rightEndUnifiedRun_def (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) :
    rightEndUnifiedRun m ℓ k w = rightEndGeneralRun m ℓ (fun i ↦ some (k i)) w := by rfl

/-- Boolean predicate testing whether `w` ends with an at-least `(ℓ_1, ..., ℓ_m)`-run. -/
def rightEndAtLeastRun (m : ℕ) (ℓ : Fin m → ℕ) (w : List (Fin m)) : Bool :=
  rightEndGeneralRun m ℓ (fun _ ↦ none) w
theorem rightEndAtLeastRun_def (m : ℕ) (ℓ : Fin m → ℕ) (w : List (Fin m)) :
    rightEndAtLeastRun m ℓ w = rightEndGeneralRun m ℓ (fun _ ↦ none) w := by rfl

@[simp, grind =] theorem generalRunWordCount_nil (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : generalRunWordCount m ℓ kOpt [] = 0 := by simp [generalRunWordCount]

@[simp, grind =] theorem rightEndGeneralRun_nil {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : rightEndGeneralRun m ℓ kOpt [] = false := by
  simp [rightEndGeneralRun, show ¬ m ≤ 0 by omega]

/-! #### Window Disjointness and Word-Length Bounds -/

/-- Distinct valid general-run windows in `bs` are disjoint: `b₁ < b₂ → b₁ + m ≤ b₂`. -/
theorem add_le_of_isGeneralRunWindow_lt {m : ℕ} {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    {bs : List (Fin m × ℕ)} {b₁ b₂ : ℕ}
    (h₁ : isGeneralRunWindow m ℓ kOpt ((bs.drop b₁).take m) = true)
    (h₂ : isGeneralRunWindow m ℓ kOpt ((bs.drop b₂).take m) = true) (hlt : b₁ < b₂) :
    b₁ + m ≤ b₂ := by
  by_contra hnot
  have hm0 : 0 < m := by omega
  have hdm : b₂ - b₁ < m := by omega
  rcases (isGeneralRunWindow_eq_true_iff.mp h₂).2 ⟨0, hm0⟩ with ⟨r₀, hr₀, -⟩
  rcases (isGeneralRunWindow_eq_true_iff.mp h₁).2 ⟨b₂ - b₁, hdm⟩ with ⟨rd, hrd, -⟩
  simp only [List.getElem?_take_of_lt hm0, List.getElem?_drop, Nat.add_zero] at hr₀
  simp only [List.getElem?_take_of_lt hdm, List.getElem?_drop,
    show b₁ + (b₂ - b₁) = b₂ by omega] at hrd
  rw [hr₀, Option.some.injEq, Prod.mk.injEq] at hrd
  have hval : (0 : ℕ) = b₂ - b₁ := congrArg Fin.val hrd.1
  omega

private lemma sum_ell_le_take_drop {m : ℕ} {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    {bs : List (Fin m × ℕ)} {b : ℕ}
    (hwin : isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m) = true) :
    ∑ i : Fin m, ℓ i ≤ (((bs.drop b).take m).map Prod.snd).sum := by
  have hlen : ((bs.drop b).take m).length = m := (isGeneralRunWindow_eq_true_iff.mp hwin).1
  have hsum_eq : (((bs.drop b).take m).map Prod.snd).sum =
      ∑ q : Fin m, (((bs.drop b).take m)[q.1]'(by omega)).2 := by
    conv_lhs => rw [← List.ofFn_getElem (xs := ((bs.drop b).take m).map Prod.snd)]
    simp only [List.length_map, List.getElem_map, List.sum_ofFn]
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
  rw [hsum_eq]; refine Finset.sum_le_sum fun q _ ↦ ?_
  rcases (isGeneralRunWindow_eq_true_iff.mp hwin).2 q with ⟨r, hr, hb⟩
  rw [show (((bs.drop b).take m)[q.1]'(by omega)) = (q, r) by
    rwa [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr]
  exact le_of_inRunBounds_eq_true hb

private lemma mul_length_valid_le_sum_drop {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) : ∀ (idxs : List ℕ) (a : ℕ), idxs.Pairwise (· < ·) →
      (∀ b ∈ idxs, b + m ≤ bs.length ∧
        isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m) = true) →
      (∀ b ∈ idxs, a ≤ b) → (∑ i : Fin m, ℓ i) * idxs.length ≤ ((bs.drop a).map Prod.snd).sum
  | [], _, _, _, _ => by simp
  | b :: rest, a, hpair, hvalid, hle => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨_, hwin⟩ := hvalid b List.mem_cons_self
    have hab : a ≤ b := hle b List.mem_cons_self
    have hvalid_rest : ∀ b' ∈ rest, b' + m ≤ bs.length ∧
        isGeneralRunWindow m ℓ kOpt ((bs.drop b').take m) = true :=
      fun b' hb' ↦ hvalid b' (List.mem_cons_of_mem _ hb')
    have ih := mul_length_valid_le_sum_drop ℓ kOpt bs rest (b + m) hpair.2 hvalid_rest fun b' hb' ↦
      add_le_of_isGeneralRunWindow_lt hwin (hvalid_rest b' hb').2 (hpair.1 b' hb')
    have hhead := sum_ell_le_take_drop hwin
    have hsum1 : (((bs.drop b).take m).map Prod.snd).sum + ((bs.drop (b + m)).map Prod.snd).sum =
        ((bs.drop b).map Prod.snd).sum := by
      have hs1 : bs.drop b = (bs.drop b).take m ++ bs.drop (b + m) := by
        rw [← List.drop_drop, List.take_append_drop]
      conv_rhs => rw [hs1, List.map_append, List.sum_append]
    have hsum0 : ((bs.drop b).map Prod.snd).sum ≤ ((bs.drop a).map Prod.snd).sum := by
      have hdd : (bs.drop a).drop (b - a) = bs.drop b := by
        rw [List.drop_drop, show a + (b - a) = b by omega]
      rw [← List.take_append_drop (b - a) (bs.drop a), hdd, List.map_append, List.sum_append]
      exact Nat.le_add_left _ _
    simp only [List.length_cons, Nat.mul_succ]; linarith

/-- Each occurrence of a general `(ℓ, kOpt)`-run consumes at least `∑ i, ℓ i` characters of `w`. -/
theorem mul_generalRunWordCount_le_length {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : List (Fin m)) : (∑ i : Fin m, ℓ i) * generalRunWordCount m ℓ kOpt w ≤ w.length := by
  rw [generalRunWordCount_def, ← sum_snd_runBlocks w]
  simpa using mul_length_valid_le_sum_drop ℓ kOpt (runBlocks w)
    ((List.range (runBlocks w).length).filter fun b ↦
      decide (b + m ≤ (runBlocks w).length) &&
        isGeneralRunWindow m ℓ kOpt (((runBlocks w).drop b).take m)) 0
    (List.Pairwise.filter _ List.pairwise_lt_range)
    (fun b hb ↦ by rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.2)
    (fun _ _ ↦ Nat.zero_le _)

private lemma length_le_sum_of_one_le : ∀ {ns : List ℕ}, (∀ x ∈ ns, 1 ≤ x) → ns.length ≤ ns.sum
  | [], _ => le_rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := length_le_sum_of_one_le fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.sum_cons]; omega

/-- The number of occurrences of any general `(ℓ, kOpt)`-run in `w` never exceeds `w.length`. -/
theorem generalRunWordCount_le_length (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : List (Fin m)) : generalRunWordCount m ℓ kOpt w ≤ w.length := by
  have h1 : generalRunWordCount m ℓ kOpt w ≤ (runBlocks w).length := by
    rw [generalRunWordCount_def]; exact (List.length_filter_le _ _).trans (by simp)
  have h2 : (runBlocks w).length ≤ ((runBlocks w).map Prod.snd).sum := by
    rw [← List.length_map (f := Prod.snd)]; refine length_le_sum_of_one_le fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact pos_snd_of_mem_runBlocks hp
  exact h1.trans (h2.trans (sum_snd_runBlocks w).le)

/-- A word strictly shorter than `∑ i, ℓ i` contains zero general `(ℓ, kOpt)`-runs. -/
theorem generalRunWordCount_eq_zero_of_lt {m : ℕ} {ℓ : Fin m → ℕ} (kOpt : Fin m → Option ℕ)
    {w : List (Fin m)} (hw : w.length < ∑ i : Fin m, ℓ i) :
    generalRunWordCount m ℓ kOpt w = 0 := by
  by_contra hne; have hmul := mul_generalRunWordCount_le_length ℓ kOpt w
  have hle := Nat.le_mul_of_pos_right (∑ i : Fin m, ℓ i) (Nat.one_le_iff_ne_zero.mpr hne); omega

/-! #### Truncation Stability -/

private lemma snd_le_length_of_mem_runBlocks {α : Type*} [DecidableEq α] {w : List α}
    {p : α × ℕ} (hp : p ∈ runBlocks w) : p.2 ≤ w.length := by
  rw [← sum_snd_runBlocks w]
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hp)

private lemma isGeneralRunWindow_eq_unified_of_le {m : ℕ} {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} {K : Fin m → ℕ} {bs : List (Fin m × ℕ)} {N : ℕ}
    (hbs : ∀ p ∈ bs, p.2 ≤ N) (hnone : ∀ i, kOpt i = none → N ≤ K i)
    (hsome : ∀ i k, kOpt i = some k → K i = k) :
    isGeneralRunWindow m ℓ kOpt bs = isGeneralRunWindow m ℓ (fun i ↦ some (K i)) bs := by
  rw [Bool.eq_iff_iff, isGeneralRunWindow_eq_true_iff, isGeneralRunWindow_eq_true_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ exists_congr fun r ↦
    and_congr_right fun hget ↦ ?_
  cases hk : kOpt q with
  | none => simp [(hbs (q, r) (List.mem_of_getElem? hget)).trans (hnone q hk)]
  | some k => simp [hsome q k hk]

/-- Replacing `none` upper bounds by any finite cap `K i ≥ w.length` leaves `generalRunWordCount`
unchanged on `w`. -/
theorem generalRunWordCount_eq_unified_of_length_le {m : ℕ} {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} {K : Fin m → ℕ} {w : List (Fin m)}
    (hnone : ∀ i, kOpt i = none → w.length ≤ K i)
    (hsome : ∀ i k, kOpt i = some k → K i = k) :
    generalRunWordCount m ℓ kOpt w = unifiedRunWordCount m ℓ K w := by
  rw [unifiedRunWordCount_def, generalRunWordCount_def, generalRunWordCount_def]
  congr 1; refine List.filter_congr fun b _ ↦ ?_; congr 1
  exact isGeneralRunWindow_eq_unified_of_le
    (fun _ hp ↦ snd_le_length_of_mem_runBlocks (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
    hnone hsome

/-- Replacing `none` upper bounds by any finite cap `K i ≥ w.length` leaves `rightEndGeneralRun`
unchanged on `w`. -/
theorem rightEndGeneralRun_eq_unified_of_length_le {m : ℕ} {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} {K : Fin m → ℕ} {w : List (Fin m)}
    (hnone : ∀ i, kOpt i = none → w.length ≤ K i)
    (hsome : ∀ i k, kOpt i = some k → K i = k) :
    rightEndGeneralRun m ℓ kOpt w = rightEndUnifiedRun m ℓ K w := by
  rw [rightEndUnifiedRun_def, rightEndGeneralRun_def, rightEndGeneralRun_def]; congr 1
  exact isGeneralRunWindow_eq_unified_of_le
    (fun _ hp ↦ snd_le_length_of_mem_runBlocks (List.mem_of_mem_drop hp)) hnone hsome

/-! #### Equivalence with Boundary-Guarded Position Indicators -/

/-- Boundary-guarded position predicate asserting that a maximal unified `(ℓ, k)`-run begins at
character index `pos` in `w`. -/
def IsUnifiedRunAt (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) (pos : ℕ) : Prop :=
  1 ≤ m ∧ (0 < pos → ∀ prev, w[pos - 1]? = some prev → prev.1 ≠ 0) ∧
    ∃ r : Fin m → ℕ, (∀ q, ℓ q ≤ r q ∧ r q ≤ k q) ∧ pos + ∑ q, r q ≤ w.length ∧
      (∀ q : Fin m, ∀ j, pos + ∑ u ∈ Finset.univ.filter (· < q), r u ≤ j →
        j < pos + ∑ u ∈ Finset.univ.filter (· ≤ q), r u → w[j]? = some q) ∧
      (∀ nxt, w[pos + ∑ q, r q]? = some nxt → nxt.1 ≠ m - 1)
theorem isUnifiedRunAt_iff (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) (pos : ℕ) :
    IsUnifiedRunAt m ℓ k w pos ↔
      1 ≤ m ∧ (0 < pos → ∀ prev, w[pos - 1]? = some prev → prev.1 ≠ 0) ∧
        ∃ r : Fin m → ℕ, (∀ q, ℓ q ≤ r q ∧ r q ≤ k q) ∧ pos + ∑ q, r q ≤ w.length ∧
          (∀ q : Fin m, ∀ j, pos + ∑ u ∈ Finset.univ.filter (· < q), r u ≤ j →
            j < pos + ∑ u ∈ Finset.univ.filter (· ≤ q), r u → w[j]? = some q) ∧
          (∀ nxt, w[pos + ∑ q, r q]? = some nxt → nxt.1 ≠ m - 1) := Iff.rfl

/-- Boundary-guarded position indicator (`1` or `0`) for a unified `(ℓ, k)`-run starting at index
`pos` in `w`. -/
noncomputable def unifiedRunIndicatorAt (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m))
    (pos : ℕ) : ℕ :=
  have := Classical.propDecidable (IsUnifiedRunAt m ℓ k w pos)
  if IsUnifiedRunAt m ℓ k w pos then 1 else 0
theorem unifiedRunIndicatorAt_def (m : ℕ) (ℓ k : Fin m → ℕ) (w : List (Fin m)) (pos : ℕ) :
    unifiedRunIndicatorAt m ℓ k w pos =
      (have := Classical.propDecidable (IsUnifiedRunAt m ℓ k w pos)
       if IsUnifiedRunAt m ℓ k w pos then 1 else 0) := by rfl
@[simp, grind =] theorem unifiedRunIndicatorAt_eq_one_iff {m : ℕ} {ℓ k : Fin m → ℕ}
    {w : List (Fin m)} {pos : ℕ} :
    unifiedRunIndicatorAt m ℓ k w pos = 1 ↔ IsUnifiedRunAt m ℓ k w pos := by
  classical simp [unifiedRunIndicatorAt]
@[simp, grind =] theorem unifiedRunIndicatorAt_eq_zero_iff {m : ℕ} {ℓ k : Fin m → ℕ}
    {w : List (Fin m)} {pos : ℕ} :
    unifiedRunIndicatorAt m ℓ k w pos = 0 ↔ ¬ IsUnifiedRunAt m ℓ k w pos := by
  classical simp [unifiedRunIndicatorAt]

private lemma sum_filter_le_eq_add {m : ℕ} (r : Fin m → ℕ) (q : Fin m) :
    ∑ u ∈ Finset.univ.filter (· ≤ q), r u =
      (∑ u ∈ Finset.univ.filter (· < q), r u) + r q := by
  have hsplit : (Finset.univ.filter (· ≤ q) : Finset (Fin m)) =
      insert q (Finset.univ.filter (· < q)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma exists_fin_interval_of_lt_sum :
    ∀ {m : ℕ} (r : Fin m → ℕ) {t : ℕ}, t < ∑ u : Fin m, r u →
      ∃ q : Fin m, ∑ u ∈ Finset.univ.filter (· < q), r u ≤ t ∧
        t < ∑ u ∈ Finset.univ.filter (· ≤ q), r u
  | 0, _, _, ht => by simp at ht
  | m + 1, r, t, ht => by
    rw [Fin.sum_univ_castSucc] at ht
    by_cases hlt : t < ∑ u : Fin m, r (Fin.castSucc u)
    · rcases exists_fin_interval_of_lt_sum (r ∘ Fin.castSucc) hlt with ⟨q, h1, h2⟩
      refine ⟨Fin.castSucc q, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter (· < Fin.castSucc q) : Finset (Fin (m + 1))) =
            (Finset.univ.filter (· < q)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          ext x; refine Fin.lastCases ?_ (fun _ ↦ by simp) x
          simp [Fin.not_lt.mpr (Fin.le_last (Fin.castSucc q))]
        simpa [hfilt] using h1
      · have hfilt : (Finset.univ.filter (· ≤ Fin.castSucc q) : Finset (Fin (m + 1))) =
            (Finset.univ.filter (· ≤ q)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          ext x; exact Fin.lastCases (by simp) (fun _ ↦ by simp) x
        simpa [hfilt] using h2
    · refine ⟨Fin.last m, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter (· < Fin.last m) : Finset (Fin (m + 1))) =
            Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          ext x; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_lt_last]) x
        rw [hfilt, Finset.sum_map]; exact Nat.not_lt.mp hlt
      · have hfilt : (Finset.univ.filter (· ≤ Fin.last m) : Finset (Fin (m + 1))) =
            Finset.univ := by ext x; simp [Fin.le_last]
        rw [hfilt, Fin.sum_univ_castSucc]; exact ht

private lemma flatMap_finRange_length {m : ℕ} (r : Fin m → ℕ) :
    (((List.finRange m).map (fun q ↦ (q, r q))).flatMap
      (fun p ↦ List.replicate p.2 p.1)).length = ∑ q : Fin m, r q := by
  rw [length_flatMap_replicate, List.map_map]
  exact (Fin.sum_univ_def r).symm

private lemma getElem?_flatMap_finRange {m : ℕ} (r : Fin m → ℕ) (q : Fin m) {t : ℕ}
    (hlo : ∑ u ∈ Finset.univ.filter (· < q), r u ≤ t)
    (hhi : t < ∑ u ∈ Finset.univ.filter (· ≤ q), r u) :
    (((List.finRange m).map (fun i ↦ (i, r i))).flatMap
      (fun p ↦ List.replicate p.2 p.1))[t]? = some q := by
  have hsplit_finRange : List.finRange m =
      (List.finRange m).take q.1 ++ q :: (List.finRange m).drop (q.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop q.1 (List.finRange m)]
    rw [List.drop_eq_getElem_cons (by simp), show (List.finRange m)[q.1]'(by simp) = q by simp]
  set pref := (((List.finRange m).take q.1).map (fun i ↦ (i, r i))).flatMap
    (fun p ↦ List.replicate p.2 p.1)
  set suf := (((List.finRange m).drop (q.1 + 1)).map (fun i ↦ (i, r i))).flatMap
    (fun p ↦ List.replicate p.2 p.1)
  have hpref_len : pref.length = ∑ u ∈ Finset.univ.filter (· < q), r u := by
    rw [length_flatMap_replicate, List.map_map,
      show (Prod.snd ∘ fun i : Fin m ↦ (i, r i)) = r from rfl,
      ← List.sum_toFinset _ (List.nodup_finRange m).take]
    congr 1; ext u
    simp only [List.mem_toFinset, List.mem_take_iff_getElem, List.length_finRange,
      List.getElem_finRange, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun hlt ↦ ⟨u.1, by omega, by ext; rfl⟩⟩
    rw [Fin.lt_def, show u.1 = i by simp [← heq]]; omega
  have hhi' : t < pref.length + r q := by rw [hpref_len, ← sum_filter_le_eq_add]; exact hhi
  have hflat_eq : (((List.finRange m).map (fun i ↦ (i, r i))).flatMap
      (fun p ↦ List.replicate p.2 p.1)) = pref ++ List.replicate (r q) q ++ suf := by
    conv_lhs => rw [hsplit_finRange]
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      List.append_assoc]; rfl
  have hsub : t - pref.length < r q := by omega
  rw [hflat_eq, List.append_assoc, List.getElem?_append_right (by rwa [hpref_len]),
    List.getElem?_append_left (by simp [hsub]), List.getElem?_replicate]; simp [hsub]

private lemma blockStart_strictMono {α : Type*} [DecidableEq α] (w : List α) {b₁ b₂ : ℕ}
    (h12 : b₁ < b₂) (hb₂ : b₂ ≤ (runBlocks w).length) :
    (((runBlocks w).take b₁).map Prod.snd).sum < (((runBlocks w).take b₂).map Prod.snd).sum := by
  have htake_add : (runBlocks w).take (b₁ + (b₂ - b₁)) =
      (runBlocks w).take b₁ ++ ((runBlocks w).drop b₁).take (b₂ - b₁) := List.take_add
  rw [show b₁ + (b₂ - b₁) = b₂ by omega] at htake_add
  rw [htake_add, List.map_append, List.sum_append]
  have hpos : 1 ≤ ((runBlocks w)[b₁]'(by omega)).2 := pos_snd_of_mem_runBlocks (List.getElem_mem _)
  rw [List.drop_eq_getElem_cons (by omega), show b₂ - b₁ = (b₂ - b₁ - 1) + 1 by omega,
    List.take_succ_cons, List.map_cons, List.sum_cons]
  omega

private lemma length_filter_range_eq_card (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((Finset.range n).filter (fun b ↦ f b = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases hf : f n <;> simp [hf, add_comm]

private lemma isUnifiedRunAt_of_validWindow {m : ℕ} (hm : 1 ≤ m) {ℓ k : Fin m → ℕ}
    (w : List (Fin m)) {b : ℕ} (hb_lt : b < (runBlocks w).length)
    (hbm : b + m ≤ (runBlocks w).length)
    (hwin : isGeneralRunWindow m ℓ (fun i ↦ some (k i))
      (((runBlocks w).drop b).take m) = true) :
    (((runBlocks w).take b).map Prod.snd).sum < w.length ∧
      IsUnifiedRunAt m ℓ k w (((runBlocks w).take b).map Prod.snd).sum := by
  set pos := (((runBlocks w).take b).map Prod.snd).sum
  refine ⟨by rw [← sum_snd_runBlocks w, ← List.take_length (l := runBlocks w)]
             exact blockStart_strictMono w hb_lt le_rfl, hm, ?_⟩
  let r : Fin m → ℕ := fun q ↦ ((runBlocks w)[b + q.1]'(by omega)).2
  have hfst_eq : ∀ q : Fin m, ((runBlocks w)[b + q.1]'(by omega)).1 = q := fun q ↦ by
    rcases (isGeneralRunWindow_eq_true_iff.mp hwin).2 q with ⟨rq, hrq, -⟩
    simp only [List.getElem?_take_of_lt q.isLt, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : b + q.1 < (runBlocks w).length),
      Option.some.injEq] at hrq
    exact congrArg Prod.fst hrq
  have hslice_eq : ((runBlocks w).drop b).take m = (List.finRange m).map (fun q ↦ (q, r q)) := by
    have hlen := (isGeneralRunWindow_eq_true_iff.mp hwin).1
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
    let qi : Fin m := ⟨i, by simpa [hlen] using hi₁⟩
    rw [show (((runBlocks w).drop b).take m)[i] = (runBlocks w)[b + i]'(by omega) by simp]
    simp [qi, r, Prod.ext_iff, hfst_eq qi]
  set w₁ := ((runBlocks w).take b).flatMap (fun p ↦ List.replicate p.2 p.1)
  set w₂ := (((runBlocks w).drop b).take m).flatMap (fun p ↦ List.replicate p.2 p.1)
  set w₃ := ((runBlocks w).drop (b + m)).flatMap (fun p ↦ List.replicate p.2 p.1)
  have hw_split : w = w₁ ++ w₂ ++ w₃ := by
    have hbs_split : runBlocks w = (runBlocks w).take b ++ ((runBlocks w).drop b).take m ++
        (runBlocks w).drop (b + m) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [← flatMap_runBlocks w, hbs_split]
    simp only [List.flatMap_append]; rfl
  have hw₁_len : w₁.length = pos := length_flatMap_replicate _
  have hw₂_eq : w₂ = (((List.finRange m).map (fun q ↦ (q, r q))).flatMap
      (fun p ↦ List.replicate p.2 p.1)) := by simp [w₂, hslice_eq]
  have hw₂_len : w₂.length = ∑ q : Fin m, r q := by rw [hw₂_eq, flatMap_finRange_length]
  refine ⟨?_, r, ?_, by rw [hw_split, List.length_append, List.length_append, hw₁_len, hw₂_len]
                        omega, ?_, ?_⟩
  · intro hpos0 prev hprev
    have hb0 : 0 < b := by by_contra hb0; simp [Nat.eq_zero_of_not_pos hb0, pos] at hpos0
    rw [hw_split, List.append_assoc, List.getElem?_append_left (by omega),
      ← hw₁_len, ← List.getLast?_eq_getElem?,
      getLast?_flatMap_replicate (fun _ hp ↦ pos_snd_of_mem_runBlocks (List.mem_of_mem_take hp)),
      List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), Option.map_some,
      Option.some.injEq] at hprev
    subst hprev
    have hadj := (List.isChain_iff_getElem.mp (isChain_ne_fst_runBlocks w)) (b - 1) (by omega)
    have hchain_pair : ((runBlocks w)[b - 1]'(by omega)).1 ≠ ((runBlocks w)[b]'(hb_lt)).1 := by
      simpa [show (b - 1) + 1 = b by omega] using hadj
    rw [show ((runBlocks w)[b]'(hb_lt)).1 = ⟨0, hm⟩ by simpa using hfst_eq ⟨0, hm⟩] at hchain_pair
    exact fun h0 ↦ hchain_pair (Fin.ext h0)
  · intro q; rcases (isGeneralRunWindow_eq_true_iff.mp hwin).2 q with ⟨rq, hrq, hbq⟩
    simp only [List.getElem?_take_of_lt q.isLt, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : b + q.1 < (runBlocks w).length),
      Option.some.injEq] at hrq
    rw [inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbq
    simpa [show r q = rq by simp [r, hrq]] using hbq
  · intro q j hj1 hj2
    have hle_sum := Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.filter (· ≤ q)) (f := r) fun _ ↦ Nat.zero_le _
    rw [hw_split, List.append_assoc, List.getElem?_append_right (by rw [hw₁_len]; omega),
      List.getElem?_append_left (by rw [hw₁_len, hw₂_len]; omega), hw₂_eq]
    exact getElem?_flatMap_finRange r q (by rw [hw₁_len]; omega) (by rw [hw₁_len]; omega)
  · intro nxt hnxt
    rw [hw_split, ← hw₁_len, ← hw₂_len, ← List.length_append,
      List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?,
      head?_flatMap_replicate fun _ hp ↦ pos_snd_of_mem_runBlocks (List.mem_of_mem_drop hp),
      List.head?_drop] at hnxt
    have hbm_lt : b + m < (runBlocks w).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnxt; simp at hnxt
    rw [List.getElem?_eq_getElem hbm_lt, Option.map_some, Option.some.injEq] at hnxt; subst hnxt
    have hadj := (List.isChain_iff_getElem.mp (isChain_ne_fst_runBlocks w))
      (b + (m - 1)) (by omega)
    have hchain_pair : ((runBlocks w)[b + (m - 1)]'(by omega)).1 ≠
        ((runBlocks w)[b + m]'(hbm_lt)).1 := by
      simpa [show (b + (m - 1)) + 1 = b + m by omega] using hadj
    rw [hfst_eq ⟨m - 1, by omega⟩] at hchain_pair
    exact fun hlast_eq ↦ hchain_pair (Fin.ext hlast_eq.symm)

private lemma exists_validWindow_of_isUnifiedRunAt {m : ℕ} (hm : 1 ≤ m) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (w : List (Fin m)) {pos : ℕ} (hpos_lt : pos < w.length)
    (hrun : IsUnifiedRunAt m ℓ k w pos) :
    ∃ b < (runBlocks w).length, (b + m ≤ (runBlocks w).length ∧
      isGeneralRunWindow m ℓ (fun i ↦ some (k i)) (((runBlocks w).drop b).take m) = true) ∧
      (((runBlocks w).take b).map Prod.snd).sum = pos := by
  obtain ⟨_, hleft, r, hr_bounds, hpos_len, hr_sym, hright⟩ := hrun
  set L := ∑ q : Fin m, r q
  set w₁ := w.take pos; set w₂ := (w.drop pos).take L; set w₃ := w.drop (pos + L)
  have hw_split : w = w₁ ++ w₂ ++ w₃ := by
    simp only [w₁, w₂, w₃, List.append_assoc]
    have hdd : (w.drop pos).drop L = w.drop (pos + L) := by rw [List.drop_drop, Nat.add_comm]
    rw [← hdd, List.take_append_drop, List.take_append_drop]
  set bs_mid := (List.finRange m).map (fun q ↦ (q, r q))
  have hw₂_eq : w₂ = bs_mid.flatMap (fun p ↦ List.replicate p.2 p.1) := by
    have hw₂_len : w₂.length = L := by simp [w₂]; omega
    refine List.ext_getElem (by rw [hw₂_len, flatMap_finRange_length]) fun t ht₁ ht₂ ↦ ?_
    have htL : t < L := by rwa [hw₂_len] at ht₁
    rcases exists_fin_interval_of_lt_sum r htL with ⟨q, hlo, hhi⟩
    have hget_w₂ : w₂[t]? = some q := by
      simp only [w₂, List.getElem?_take_of_lt htL, List.getElem?_drop,
        hr_sym q (pos + t) (by omega) (by omega)]
    have hget_mid := getElem?_flatMap_finRange r q hlo hhi
    rw [List.getElem?_eq_getElem ht₁] at hget_w₂; rw [List.getElem?_eq_getElem ht₂] at hget_mid
    exact Option.some.inj (hget_w₂.trans hget_mid.symm)
  have hmid_pos : ∀ p ∈ bs_mid, 1 ≤ p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact (hℓ q).trans (hr_bounds q).1
  have hmid_blocks : runBlocks w₂ = bs_mid := by
    symm; refine eq_runBlocks_of_isChain_pos hmid_pos ?_ hw₂_eq.symm
    rw [List.isChain_map]; exact (List.nodup_finRange m).isChain
  have hw₂_head : w₂.head? = some ⟨0, hm⟩ := by
    rw [hw₂_eq, head?_flatMap_replicate hmid_pos, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [bs_mid]; omega)]; simp [bs_mid]
  have hw₂_last : w₂.getLast? = some ⟨m - 1, by omega⟩ := by
    rw [hw₂_eq, getLast?_flatMap_replicate hmid_pos, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [bs_mid]; omega)]; simp [bs_mid]
  have hrb_12 : runBlocks (w₁ ++ w₂) = runBlocks w₁ ++ bs_mid := by
    rw [runBlocks_append_of_ne, hmid_blocks]; intro x y hx hy
    rw [hw₂_head, Option.some.injEq] at hy; subst hy
    have hpos0 : 0 < pos := by by_contra hp0; simp [w₁, Nat.eq_zero_of_not_pos hp0] at hx
    rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
      List.getElem?_take_of_lt (by omega)] at hx
    exact fun hxy ↦ hleft hpos0 x hx (by simp [hxy])
  have hw₂_ne : w₂ ≠ [] := by intro hnil; simp [hnil] at hw₂_head
  have hrb_all : runBlocks w = runBlocks w₁ ++ bs_mid ++ runBlocks w₃ := by
    conv_lhs => rw [hw_split]
    rw [runBlocks_append_of_ne, hrb_12]; intro x y hx hy
    rw [List.getLast?_append_of_ne_nil _ hw₂_ne, hw₂_last, Option.some.injEq] at hx; subst hx
    exact fun hxy ↦ hright y (by simpa [w₃, List.head?_eq_getElem?] using hy) (by simp [← hxy])
  have hbs_len : (runBlocks w).length = (runBlocks w₁).length + m + (runBlocks w₃).length := by
    rw [hrb_all, List.length_append, List.length_append]; simp [bs_mid]
  refine ⟨(runBlocks w₁).length, by omega, ⟨by omega, ?_⟩, ?_⟩
  · rw [hrb_all, List.append_assoc, List.drop_left, List.take_left' (by simp [bs_mid]),
      isGeneralRunWindow_eq_true_iff]
    refine ⟨by simp [bs_mid], fun q ↦ ⟨r q, ?_, by simp [(hr_bounds q).1, (hr_bounds q).2]⟩⟩
    rw [List.getElem?_eq_getElem (by simp [bs_mid] : q.1 < bs_mid.length)]; simp [bs_mid]
  · rw [hrb_all, List.append_assoc, List.take_left, sum_snd_runBlocks,
      List.length_take_of_le (by omega)]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `unifiedRunWordCount` equals the sum of boundary-guarded
position indicators `unifiedRunIndicatorAt` across all positions `pos < w.length`. -/
theorem unifiedRunWordCount_eq_sum_indicator {m : ℕ} (hm : 1 ≤ m) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (w : List (Fin m)) :
    unifiedRunWordCount m ℓ k w =
      ∑ pos ∈ Finset.range w.length, unifiedRunIndicatorAt m ℓ k w pos := by
  classical
  let validU : ℕ → Bool := fun b ↦ decide (b + m ≤ (runBlocks w).length) &&
    isGeneralRunWindow m ℓ (fun i ↦ some (k i)) (((runBlocks w).drop b).take m)
  have hcard_lhs : unifiedRunWordCount m ℓ k w =
      ((Finset.range (runBlocks w).length).filter (fun b ↦ validU b = true)).card := by
    rw [unifiedRunWordCount_def, generalRunWordCount_def]
    exact length_filter_range_eq_card (runBlocks w).length validU
  have hcard_rhs : ∑ pos ∈ Finset.range w.length, unifiedRunIndicatorAt m ℓ k w pos =
      ((Finset.range w.length).filter (IsUnifiedRunAt m ℓ k w)).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun pos _ ↦ ?_
    by_cases h : IsUnifiedRunAt m ℓ k w pos
    · simp [unifiedRunIndicatorAt_eq_one_iff.mpr h, h]
    · simp [unifiedRunIndicatorAt_eq_zero_iff.mpr h, h]
  rw [hcard_lhs, hcard_rhs]
  refine Finset.card_bij (fun b _ ↦ (((runBlocks w).take b).map Prod.snd).sum) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range, validU, Bool.and_eq_true,
      decide_eq_true_eq] at hb ⊢
    exact isUnifiedRunAt_of_validWindow hm w hb.1 hb.2.1 hb.2.2
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (blockStart_strictMono w hlt (by omega)))
    · rfl
    · exact absurd heq.symm (ne_of_lt (blockStart_strictMono w hgt (by omega)))
  · intro pos hpos
    simp only [Finset.mem_filter, Finset.mem_range] at hpos
    rcases exists_validWindow_of_isUnifiedRunAt hm hℓ w hpos.1 hpos.2 with
      ⟨b, hb_lt, ⟨hbm, hwin⟩, hsum⟩
    refine ⟨b, ?_, hsum⟩
    simp only [Finset.mem_filter, Finset.mem_range, validU, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb_lt, hbm, hwin⟩

/-! #### Source Erratum Witness for the Literal Polynomial Product -/

/-- The literal integer block-product formula
`∏_{q=1}^m ∏_{j = i + ∑_{u < q} r_u}^{i + ∑_{u ≤ q} r_u - 1} (q + 1 - ξ_j)` in 0-indexed `Fin m`
coordinates (`ξ_j` mapped to `(ξ j).1 + 1`). -/
def paperLiteralBlockProd {m : ℕ} (r : Fin m → ℕ) (ξ : ℕ → Fin m) (i : ℕ) : ℤ :=
  ∏ q : Fin m, ∏ j ∈ Finset.Ico (i + ∑ u ∈ Finset.univ.filter (· < q), r u)
      (i + ∑ u ∈ Finset.univ.filter (· ≤ q), r u), ((q.1 : ℤ) + 2 - ((ξ j).1 + 1))
theorem paperLiteralBlockProd_def {m : ℕ} (r : Fin m → ℕ) (ξ : ℕ → Fin m) (i : ℕ) :
    paperLiteralBlockProd r ξ i =
      ∏ q : Fin m, ∏ j ∈ Finset.Ico (i + ∑ u ∈ Finset.univ.filter (· < q), r u)
          (i + ∑ u ∈ Finset.univ.filter (· ≤ q), r u), ((q.1 : ℤ) + 2 - ((ξ j).1 + 1)) := by rfl

/-- On `ξ ≡ 0` (`[0, 0]`), `paperLiteralBlockProd ![1, 1] ξ 0 = 2` whereas `unifiedRunWordCount`
is `0`. -/
theorem paperLiteralBlockProd_counterexample :
    paperLiteralBlockProd ![1, 1] (fun _ ↦ (0 : Fin 2)) 0 = 2 ∧
      unifiedRunWordCount 2 ![1, 1] ![1, 1] [0, 0] = 0 := by decide

/-! ### Part 3: Canonical IID Multi-State Probability Space and Generating Functions -/

/-- Probability mass function on `Fin m` assigning probability `ENNReal.ofReal (p i)` to state `i`
for a nonnegative probability vector `p` with `∑ i, p i = 1`. -/
noncomputable def multiStatePMF {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : PMF (Fin m) :=
  ⟨fun i ↦ ENNReal.ofReal (p i), by
    have hsum : ∑ i : Fin m, ENNReal.ofReal (p i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nonneg i), hp_sum, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype (fun i : Fin m ↦ ENNReal.ofReal (p i))⟩
@[simp, grind =] theorem multiStatePMF_apply {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) (i : Fin m) :
    multiStatePMF p hp_nonneg hp_sum i = ENNReal.ofReal (p i) := by rfl

/-- Single-trial probability measure on `Fin m` induced by `multiStatePMF`. -/
noncomputable def multiStateSingleMeasure {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : Measure (Fin m) := (multiStatePMF p hp_nonneg hp_sum).toMeasure
theorem multiStateSingleMeasure_def {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : multiStateSingleMeasure p hp_nonneg hp_sum =
      (multiStatePMF p hp_nonneg hp_sum).toMeasure := by rfl
/-- `multiStateSingleMeasure` is a probability measure on `Fin m`. -/
instance instIsProbabilityMeasureMultiStateSingleMeasure {m : ℕ} (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    IsProbabilityMeasure (multiStateSingleMeasure p hp_nonneg hp_sum) :=
  PMF.toMeasure.isProbabilityMeasure _
@[simp, grind =] theorem measureReal_multiStateSingleMeasure_singleton {m : ℕ} (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (j : Fin m) :
    (multiStateSingleMeasure p hp_nonneg hp_sum).real {j} = p j := by
  rw [measureReal_def, multiStateSingleMeasure_def,
    PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j), multiStatePMF_apply,
    ENNReal.toReal_ofReal (hp_nonneg j)]

/-- Canonical infinite IID product probability measure on `ℕ → Fin m` with single-trial law
`multiStateSingleMeasure`. -/
noncomputable def multiStateIIDMeasure {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ ↦ multiStateSingleMeasure p hp_nonneg hp_sum)
theorem multiStateIIDMeasure_def {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) : multiStateIIDMeasure p hp_nonneg hp_sum =
      Measure.infinitePi (fun _ : ℕ ↦ multiStateSingleMeasure p hp_nonneg hp_sum) := by rfl
/-- `multiStateIIDMeasure` is a probability measure on `ℕ → Fin m`. -/
instance instIsProbabilityMeasureMultiStateIIDMeasure {m : ℕ} (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    IsProbabilityMeasure (multiStateIIDMeasure p hp_nonneg hp_sum) := by
  rw [multiStateIIDMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω t` on `ℕ → Fin m` is measurable. -/
theorem measurable_multiStateCoord {m : ℕ} (t : ℕ) : Measurable (fun ω : ℕ → Fin m ↦ ω t) :=
  measurable_pi_apply t

/-- The coordinate projections `fun t ω ↦ ω t` are mutually independent under
`multiStateIIDMeasure`. -/
theorem iIndepFun_multiStateCoord {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) :
    iIndepFun (fun (t : ℕ) (ω : ℕ → Fin m) ↦ ω t) (multiStateIIDMeasure p hp_nonneg hp_sum) := by
  rw [multiStateIIDMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Under `multiStateIIDMeasure`, coordinate `t` takes value `j` with probability `p j`. -/
theorem measureReal_multiStateCoord_eq {m : ℕ} (p : Fin m → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) (t : ℕ) (j : Fin m) :
    (multiStateIIDMeasure p hp_nonneg hp_sum).real {ω | ω t = j} = p j := by
  have hpre : ({ω : ℕ → Fin m | ω t = j} : Set (ℕ → Fin m)) = (fun ω ↦ ω t) ⁻¹' {j} := rfl
  rw [hpre, measureReal_def, multiStateIIDMeasure_def,
    ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton j),
    Measure.infinitePi_map_eval, ← measureReal_def, measureReal_multiStateSingleMeasure_singleton]

/-! #### Finite Words, Trial Prefixes, and Cylinder Factorization -/

/-- The finite set of all words in `List (Fin m)` of exact length `n`. -/
def wordsOfLength (m n : ℕ) : Finset (List (Fin m)) :=
  (Finset.univ : Finset (Fin n → Fin m)).image List.ofFn
theorem wordsOfLength_def (m n : ℕ) :
    wordsOfLength m n = (Finset.univ : Finset (Fin n → Fin m)).image List.ofFn := by rfl
@[simp, grind =] theorem mem_wordsOfLength_iff {m n : ℕ} {w : List (Fin m)} :
    w ∈ wordsOfLength m n ↔ w.length = n := by
  rw [wordsOfLength_def, Finset.mem_image]
  refine ⟨fun ⟨f, _, hf⟩ ↦ hf ▸ List.length_ofFn, fun hw ↦ ?_⟩
  exact ⟨fun i : Fin n ↦ w[i.1]'(by omega), Finset.mem_univ _,
    List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp⟩

/-- Summing `(w.map p).prod` over all words `w ∈ wordsOfLength m n` yields `(∑ i, p i) ^ n`. -/
theorem sum_wordsOfLength_prod_eq_pow (m n : ℕ) (p : Fin m → ℝ) :
    ∑ w ∈ wordsOfLength m n, (w.map p).prod = (∑ i : Fin m, p i) ^ n := by
  rw [wordsOfLength_def, Finset.sum_image fun _ _ _ _ hfg ↦ List.ofFn_inj.mp hfg]
  have hterm : ∀ f : Fin n → Fin m, ((List.ofFn f).map p).prod = ∏ t : Fin n, p (f t) := fun f ↦ by
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  simp_rw [hterm]; rw [Finset.sum_pow' (Finset.univ : Finset (Fin m)) p n, Fintype.piFinset_univ]

/-- Length-`n` prefix word `[ξ 0 ω, ..., ξ (n - 1) ω]` of a multi-state process `ξ`. -/
def prefixWord {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : List (Fin m) :=
  List.ofFn (fun t : Fin n ↦ ξ t.1 ω)
theorem prefixWord_def {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    prefixWord ξ n ω = List.ofFn (fun t : Fin n ↦ ξ t.1 ω) := by rfl
@[simp, grind =] theorem length_prefixWord {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (n : ℕ)
    (ω : Ω) : (prefixWord ξ n ω).length = n := by simp [prefixWord]
@[simp, grind =] theorem prefixWord_zero {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (ω : Ω) :
    prefixWord ξ 0 ω = [] := by simp [prefixWord]
/-- Every prefix word `prefixWord ξ n ω` belongs to `wordsOfLength m n`. -/
theorem mem_wordsOfLength_prefixWord {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    prefixWord ξ n ω ∈ wordsOfLength m n := by simp

private lemma prefixWord_eq_biInter {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) {n : ℕ}
    {w : List (Fin m)} (hw : w.length = n) :
    ({ω : Ω | prefixWord ξ n ω = w} : Set Ω) =
      ⋂ t ∈ Finset.range n, if ht : t < n then (ξ t) ⁻¹' {w[t]'(by omega)} else Set.univ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ List.ext_getElem (by simp [hw]) fun t ht₁ _ ↦ ?_⟩
  · simp only [ht, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff]
    have hget := congrArg (fun l ↦ l[t]?) h
    simp only [prefixWord_def, List.getElem?_ofFn, ht, ↓reduceDIte,
      List.getElem?_eq_getElem (by omega : t < w.length), Option.some.injEq] at hget
    exact hget
  · have ht : t < n := by simpa [prefixWord_def] using ht₁
    have hω := h t ht
    simp only [ht, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff] at hω
    simpa [prefixWord_def] using hω

/-- Cylinder event `{ω | prefixWord ξ n ω = w}` is measurable whenever each `ξ t` is measurable. -/
theorem measurableSet_prefixWord_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) (n : ℕ) (w : List (Fin m)) :
    MeasurableSet ({ω : Ω | prefixWord ξ n ω = w} : Set Ω) := by
  by_cases hw : w.length = n
  · rw [prefixWord_eq_biInter ξ hw]
    refine Finset.measurableSet_biInter _ fun t ht ↦ ?_
    rw [Finset.mem_range] at ht; simp only [ht, ↓reduceDIte]
    exact hmeas t (measurableSet_singleton _)
  · have hemp : ({ω : Ω | prefixWord ξ n ω = w} : Set Ω) = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hw (length_prefixWord ξ n ω)
    rw [hemp]; exact MeasurableSet.empty

/-- Any marginal state probability `p j = μ.real {ω | ξ t ω = j}` is nonnegative. -/
theorem prob_nonneg_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ} (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
    (j : Fin m) : 0 ≤ p j := by rw [← hprob 0 j]; exact measureReal_nonneg

/-- Under independent identically distributed multi-state trials `ξ`, the probability of realizing
a specific length-`n` word `w` equals `(w.map p).prod`. -/
theorem measureReal_prefixWord_eq_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ} (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {n : ℕ} {w : List (Fin m)} (hw : w.length = n) :
    μ.real {ω | prefixWord ξ n ω = w} = (w.map p).prod := by
  let s : ℕ → Set Ω := fun t ↦ if ht : t < n then (ξ t) ⁻¹' {w[t]'(by omega)} else Set.univ
  have hmeas_comap : ∀ t ∈ Finset.range n,
      @MeasurableSet Ω ((Fin.instMeasurableSpace m).comap (ξ t)) (s t) := by
    intro t ht; rw [Finset.mem_range] at ht
    exact ⟨{w[t]'(by omega)}, measurableSet_singleton _, by simp [s, ht]⟩
  have hprod := hindep.meas_biInter (S := Finset.range n) hmeas_comap
  rw [prefixWord_eq_biInter ξ hw, measureReal_def]
  change (μ (⋂ t ∈ Finset.range n, s t)).toReal = _
  rw [hprod, ENNReal.toReal_prod, ← Fin.prod_univ_eq_prod_range]
  have hsum_range : ∏ i : Fin n, (μ (s i.1)).toReal = ∏ i : Fin n, p (w[i.1]'(by omega)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [s, i.isLt, ↓reduceDIte, ← measureReal_def]; exact hprob i.1 (w[i.1]'(by omega))
  rw [hsum_range]; conv_rhs => rw [← List.ofFn_getElem (xs := w)]
  rw [List.map_ofFn, List.prod_ofFn]; exact Fintype.prod_equiv (finCongr hw.symm) _ _ fun _ ↦ rfl

section IIDSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- On a probability space, marginal state probabilities `p j = μ.real {ω | ξ t ω = j}` sum to
`1`. -/
theorem sum_prob_eq_one_of_iid {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) :
    ∑ j : Fin m, p j = 1 := by
  simp_rw [← hprob 0]
  have hpre := sum_measureReal_preimage_singleton (μ := μ)
    (Finset.univ : Finset (Fin m)) (f := ξ 0) (fun y _ ↦ hmeas 0 (measurableSet_singleton y))
  rw [Finset.coe_univ, Set.preimage_univ] at hpre; exact hpre.trans probReal_univ

/-- On a probability space, each marginal state probability satisfies `p j ≤ 1`. -/
theorem prob_le_one_of_iid {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (j : Fin m) : p j ≤ 1 := by
  rw [← hprob 0 j]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- The probability of any decidable word property `P (prefixWord ξ n ω)` equals the sum of word
weights `(w.map p).prod` over `w ∈ (wordsOfLength m n).filter P`. -/
theorem measureReal_prefixWord_pred {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
    (n : ℕ) (P : List (Fin m) → Prop) [DecidablePred P] :
    μ.real {ω | P (prefixWord ξ n ω)} = ∑ w ∈ (wordsOfLength m n).filter P, (w.map p).prod := by
  have hunion : ({ω : Ω | P (prefixWord ξ n ω)} : Set Ω) =
      ⋃ w ∈ (wordsOfLength m n).filter P, {ω | prefixWord ξ n ω = w} := by ext ω; simp
  rw [hunion, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_filter, mem_wordsOfLength_iff] at hw
    exact measureReal_prefixWord_eq_prod μ hindep hprob hw.1
  · intro u _ v _ huv; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.symm.trans h2)
  · intro w _; exact measurableSet_prefixWord_eq hmeas n w

end IIDSpace

/-! #### Run Random Variables, PMFs, PGFs, Moments, and Generating Functions -/

/-- Random variable counting general `(ℓ, kOpt)`-runs in the first `n` trials of `ξ`. -/
def generalRunRV {Ω : Type*} (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : ℕ := generalRunWordCount m ℓ kOpt (prefixWord ξ n ω)
theorem generalRunRV_def {Ω : Type*} (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    generalRunRV m ℓ kOpt ξ n ω = generalRunWordCount m ℓ kOpt (prefixWord ξ n ω) := by rfl

/-- Random variable counting unified `(ℓ, k)`-runs in the first `n` trials of `ξ`. -/
def unifiedRunRV {Ω : Type*} (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : ℕ :=
  unifiedRunWordCount m ℓ k (prefixWord ξ n ω)
theorem unifiedRunRV_def {Ω : Type*} (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ)
    (ω : Ω) : unifiedRunRV m ℓ k ξ n ω = unifiedRunWordCount m ℓ k (prefixWord ξ n ω) := by rfl

/-- Random variable counting at-least `(ℓ_1, ..., ℓ_m)`-runs in the first `n` trials of `ξ`. -/
def atLeastRunRV {Ω : Type*} (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : ℕ :=
  atLeastRunWordCount m ℓ (prefixWord ξ n ω)
theorem atLeastRunRV_def {Ω : Type*} (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ)
    (ω : Ω) : atLeastRunRV m ℓ ξ n ω = atLeastRunWordCount m ℓ (prefixWord ξ n ω) := by rfl

/-- Random variable counting exact `(k_1, ..., k_m)`-runs in the first `n` trials of `ξ`. -/
def exactRunRV {Ω : Type*} (m : ℕ) (k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : ℕ :=
  exactRunWordCount m k (prefixWord ξ n ω)
theorem exactRunRV_def {Ω : Type*} (m : ℕ) (k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    exactRunRV m k ξ n ω = exactRunWordCount m k (prefixWord ξ n ω) := by rfl

/-- Random variable counting at-most `(k_1, ..., k_m)`-runs in the first `n` trials of `ξ`. -/
def atMostRunRV {Ω : Type*} (m : ℕ) (k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : ℕ :=
  atMostRunWordCount m k (prefixWord ξ n ω)
theorem atMostRunRV_def {Ω : Type*} (m : ℕ) (k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    atMostRunRV m k ξ n ω = atMostRunWordCount m k (prefixWord ξ n ω) := by rfl

/-- Random variable counting runs with bounded first `m - 1` blocks and unbounded last block. -/
def unboundedLastRunRV {Ω : Type*} (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ)
    (ω : Ω) : ℕ := unboundedLastRunWordCount m ℓ k (prefixWord ξ n ω)
theorem unboundedLastRunRV_def {Ω : Type*} (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ)
    (ω : Ω) :
    unboundedLastRunRV m ℓ k ξ n ω = unboundedLastRunWordCount m ℓ k (prefixWord ξ n ω) := by rfl

/-- Pointwise upper bound `generalRunRV m ℓ kOpt ξ n ω ≤ n`. -/
theorem generalRunRV_le {Ω : Type*} (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) : generalRunRV m ℓ kOpt ξ n ω ≤ n := by
  simpa [generalRunRV_def] using generalRunWordCount_le_length m ℓ kOpt (prefixWord ξ n ω)

private lemma measurableSet_generalRunRV_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) (n r : ℕ) :
    MeasurableSet ({ω : Ω | generalRunRV m ℓ kOpt ξ n ω = r} : Set Ω) := by
  have hunion : ({ω : Ω | generalRunRV m ℓ kOpt ξ n ω = r} : Set Ω) =
      ⋃ u ∈ (wordsOfLength m n).filter (fun u ↦ generalRunWordCount m ℓ kOpt u = r),
        {ω | prefixWord ξ n ω = u} := by ext ω; simp [generalRunRV_def]
  rw [hunion]; exact Finset.measurableSet_biUnion _ fun u _ ↦ measurableSet_prefixWord_eq hmeas n u

/-- Measurability of `generalRunRV m ℓ kOpt ξ n` when all coordinates `ξ t` are measurable. -/
theorem measurable_generalRunRV {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n : ℕ) :
    Measurable (generalRunRV m ℓ kOpt ξ n) :=
  measurable_to_countable' fun r ↦ measurableSet_generalRunRV_eq ℓ kOpt hmeas n r

/-- Deterministic word-weighted probability generating function of length-`n` general run counts. -/
def wordPGF (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (n : ℕ)
    (w : ℝ) : ℝ := ∑ u ∈ wordsOfLength m n, (u.map p).prod * w ^ generalRunWordCount m ℓ kOpt u
theorem wordPGF_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (n : ℕ)
    (w : ℝ) : wordPGF m p ℓ kOpt n w =
      ∑ u ∈ wordsOfLength m n, (u.map p).prod * w ^ generalRunWordCount m ℓ kOpt u := by rfl
@[simp, grind =] theorem wordPGF_zero (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : ℝ) : wordPGF m p ℓ kOpt 0 w = 1 := by
  have h0 : wordsOfLength m 0 = {[]} := by ext u; simp
  simp [wordPGF_def, h0]

/-- Formal power series `∑_{n ≥ 0} wordPGF m p ℓ kOpt n w · X^n` in `PowerSeries ℝ`. -/
noncomputable def wordDoubleGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n ↦ wordPGF m p ℓ kOpt n w)
theorem wordDoubleGFSeries_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : ℝ) :
    wordDoubleGFSeries m p ℓ kOpt w = PowerSeries.mk (fun n ↦ wordPGF m p ℓ kOpt n w) := by rfl
@[simp, grind =] theorem coeff_wordDoubleGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : ℝ) (n : ℕ) :
    PowerSeries.coeff n (wordDoubleGFSeries m p ℓ kOpt w) = wordPGF m p ℓ kOpt n w := by
  simp [wordDoubleGFSeries]

/-- Deterministic formal power series `Y_m(X)` of words ending with a general `(ℓ, kOpt)`-run. -/
noncomputable def wordRightEndGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = true),
      (u.map p).prod
theorem wordRightEndGFSeries_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : wordRightEndGFSeries m p ℓ kOpt = PowerSeries.mk fun n ↦
      ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = true),
        (u.map p).prod := by rfl
@[simp, grind =] theorem coeff_wordRightEndGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (n : ℕ) :
    PowerSeries.coeff n (wordRightEndGFSeries m p ℓ kOpt) =
      ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = true),
        (u.map p).prod := by simp [wordRightEndGFSeries]

/-- Deterministic formal power series `N_m(X)` of nonempty words (`n ≥ 1`, constant term `0`) not
ending with a general `(ℓ, kOpt)`-run. -/
noncomputable def wordRightEndCompGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else
    ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = false),
      (u.map p).prod
theorem wordRightEndCompGFSeries_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) :
    wordRightEndCompGFSeries m p ℓ kOpt = PowerSeries.mk fun n ↦ if n = 0 then 0 else
      ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = false),
        (u.map p).prod := by rfl
@[simp, grind =] theorem coeff_wordRightEndCompGFSeries (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (n : ℕ) :
    PowerSeries.coeff n (wordRightEndCompGFSeries m p ℓ kOpt) = if n = 0 then 0 else
      ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ rightEndGeneralRun m ℓ kOpt u = false),
        (u.map p).prod := by simp [wordRightEndCompGFSeries]

section MeasureGF

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Real-valued probability mass function `μ.real {ω | generalRunRV m ℓ kOpt ξ n ω = r}`. -/
noncomputable def generalRunPMF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n r : ℕ) : ℝ := μ.real {ω | generalRunRV m ℓ kOpt ξ n ω = r}
theorem generalRunPMF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n r : ℕ) :
    generalRunPMF μ m ℓ kOpt ξ n r = μ.real {ω | generalRunRV m ℓ kOpt ξ n ω = r} := by rfl

/-- Real-valued probability mass function `p_{m,n}(r)` of `unifiedRunRV m ℓ k ξ n`. -/
noncomputable def unifiedRunPMF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) : ℝ :=
  generalRunPMF μ m ℓ (fun i ↦ some (k i)) ξ n r
theorem unifiedRunPMF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) :
    unifiedRunPMF μ m ℓ k ξ n r = generalRunPMF μ m ℓ (fun i ↦ some (k i)) ξ n r := by rfl

/-- `generalRunPMF` vanishes for `n < r`. -/
theorem generalRunPMF_eq_zero_of_gt (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) {n r : ℕ} (hr : n < r) : generalRunPMF μ m ℓ kOpt ξ n r = 0 := by
  have hemp : ({ω : Ω | generalRunRV m ℓ kOpt ξ n ω = r} : Set Ω) = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := generalRunRV_le m ℓ kOpt ξ n ω; omega
  rw [generalRunPMF_def, hemp, measureReal_empty]

/-- Probability generating function `∑' r : ℕ, generalRunPMF μ m ℓ kOpt ξ n r * w ^ r`. -/
noncomputable def generalRunPGF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) : ℝ := ∑' r : ℕ, generalRunPMF μ m ℓ kOpt ξ n r * w ^ r
theorem generalRunPGF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) :
    generalRunPGF μ m ℓ kOpt ξ n w = ∑' r : ℕ, generalRunPMF μ m ℓ kOpt ξ n r * w ^ r := by rfl

/-- Probability generating function `ϕ_{m,n}(w)` of `unifiedRunRV m ℓ k ξ n`. -/
noncomputable def unifiedRunPGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) : ℝ :=
  generalRunPGF μ m ℓ (fun i ↦ some (k i)) ξ n w
theorem unifiedRunPGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) :
    unifiedRunPGF μ m ℓ k ξ n w = generalRunPGF μ m ℓ (fun i ↦ some (k i)) ξ n w := by rfl

/-- The series defining `generalRunPGF` has finite support `Finset.range (n + 1)` and is
summable. -/
theorem summable_generalRunPMF_mul_pow (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) :
    Summable (fun r : ℕ ↦ generalRunPMF μ m ℓ kOpt ξ n r * w ^ r) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr; rw [generalRunPMF_eq_zero_of_gt μ m ℓ kOpt ξ hr, zero_mul]

/-- `generalRunPGF` equals the finite sum over `r ∈ Finset.range (n + 1)`. -/
theorem generalRunPGF_eq_sum_range (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) (w : ℝ) :
    generalRunPGF μ m ℓ kOpt ξ n w =
      ∑ r ∈ Finset.range (n + 1), generalRunPMF μ m ℓ kOpt ξ n r * w ^ r := by
  rw [generalRunPGF_def]; refine tsum_eq_sum fun r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr; rw [generalRunPMF_eq_zero_of_gt μ m ℓ kOpt ξ hr, zero_mul]

private lemma integral_comp_generalRunRV [IsFiniteMeasure μ] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n : ℕ)
    (g : ℕ → ℝ) :
    Integrable (fun ω ↦ g (generalRunRV m ℓ kOpt ξ n ω)) μ ∧
      ∫ ω, g (generalRunRV m ℓ kOpt ξ n ω) ∂μ =
        ∑ r ∈ Finset.range (n + 1), generalRunPMF μ m ℓ kOpt ξ n r * g r := by
  have hfn_eq : (fun ω : Ω ↦ g (generalRunRV m ℓ kOpt ξ n ω)) = fun ω ↦ ∑ r ∈ Finset.range (n + 1),
      ({ω' : Ω | generalRunRV m ℓ kOpt ξ n ω' = r}).indicator (fun _ ↦ g r) ω := by
    ext ω; rw [Finset.sum_eq_single (generalRunRV m ℓ kOpt ξ n ω)]
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (generalRunRV_le m ℓ kOpt ξ n ω))) hnot
  have hint_term : ∀ r ∈ Finset.range (n + 1),
      Integrable (({ω : Ω | generalRunRV m ℓ kOpt ξ n ω = r}).indicator (fun _ ↦ g r)) μ :=
    fun r _ ↦ (integrable_const (g r)).indicator (measurableSet_generalRunRV_eq ℓ kOpt hmeas n r)
  refine ⟨hfn_eq ▸ integrable_finsetSum _ hint_term, ?_⟩
  rw [hfn_eq, integral_finsetSum _ hint_term]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_generalRunRV_eq ℓ kOpt hmeas n r), smul_eq_mul,
    generalRunPMF_def]

/-- `ω ↦ w ^ generalRunRV m ℓ kOpt ξ n ω` is integrable on any finite measure space. -/
theorem integrable_pow_generalRunRV [IsFiniteMeasure μ] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n : ℕ)
    (w : ℝ) : Integrable (fun ω ↦ w ^ generalRunRV m ℓ kOpt ξ n ω) μ :=
  (integral_comp_generalRunRV μ ℓ kOpt hmeas n (fun r ↦ w ^ r)).1

/-- Bochner expectation representation `generalRunPGF μ m ℓ kOpt ξ n w = ∫ ω, w ^ RV ω ∂μ`. -/
theorem generalRunPGF_eq_integral [IsFiniteMeasure μ] {m : ℕ} (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n : ℕ)
    (w : ℝ) : generalRunPGF μ m ℓ kOpt ξ n w = ∫ ω, w ^ generalRunRV m ℓ kOpt ξ n ω ∂μ := by
  rw [generalRunPGF_eq_sum_range, (integral_comp_generalRunRV μ ℓ kOpt hmeas n (fun r ↦ w ^ r)).2]

/-- Non-central `r`-th moment `μ_{m,n,r} = ∫ ω, (unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r ∂μ`. -/
noncomputable def unifiedRunMoment (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) : ℝ :=
  ∫ ω, ((unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r) ∂μ
theorem unifiedRunMoment_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) :
    unifiedRunMoment μ m ℓ k ξ n r = ∫ ω, ((unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r) ∂μ := by rfl

/-- Integrability of `(unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r` on any finite measure space. -/
theorem integrable_unifiedRunRV_pow [IsFiniteMeasure μ] {m : ℕ} (ℓ k : Fin m → ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n r : ℕ) :
    Integrable (fun ω ↦ (unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r) μ :=
  (integral_comp_generalRunRV μ ℓ (fun i ↦ some (k i)) hmeas n (fun s : ℕ ↦ (s : ℝ) ^ r)).1

/-- Finite PMF sum expansion `unifiedRunMoment = ∑ s ∈ range (n + 1), s ^ r * unifiedRunPMF s`. -/
theorem unifiedRunMoment_eq_sum_pmf [IsFiniteMeasure μ] {m : ℕ} (ℓ k : Fin m → ℕ)
    {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t)) (n r : ℕ) :
    unifiedRunMoment μ m ℓ k ξ n r =
      ∑ s ∈ Finset.range (n + 1), (s : ℝ) ^ r * unifiedRunPMF μ m ℓ k ξ n s := by
  rw [unifiedRunMoment_def]
  have heq := (integral_comp_generalRunRV μ ℓ (fun i ↦ some (k i)) hmeas n
    (fun s : ℕ ↦ (s : ℝ) ^ r)).2
  exact heq.trans (Finset.sum_congr rfl fun s _ ↦ by rw [unifiedRunPMF_def, mul_comm])

/-- Formal double generating series `∑_{n ≥ 0} generalRunPGF μ m ℓ kOpt ξ n w · X^n`. -/
noncomputable def generalRunDoubleGFSeries (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (w : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n ↦ generalRunPGF μ m ℓ kOpt ξ n w)
theorem generalRunDoubleGFSeries_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (w : ℝ) :
    generalRunDoubleGFSeries μ m ℓ kOpt ξ w =
      PowerSeries.mk (fun n ↦ generalRunPGF μ m ℓ kOpt ξ n w) := by rfl
@[simp, grind =] theorem coeff_generalRunDoubleGFSeries (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (w : ℝ) (n : ℕ) :
    PowerSeries.coeff n (generalRunDoubleGFSeries μ m ℓ kOpt ξ w) =
      generalRunPGF μ m ℓ kOpt ξ n w := by simp [generalRunDoubleGFSeries]

/-- Formal double generating series `Φ_m(w, X)` for unified `(ℓ, k)`-runs in `PowerSeries ℝ`. -/
noncomputable def unifiedRunDoubleGFSeries (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    (w : ℝ) : PowerSeries ℝ := generalRunDoubleGFSeries μ m ℓ (fun i ↦ some (k i)) ξ w
theorem unifiedRunDoubleGFSeries_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (w : ℝ) :
    unifiedRunDoubleGFSeries μ m ℓ k ξ w =
      generalRunDoubleGFSeries μ m ℓ (fun i ↦ some (k i)) ξ w := by rfl
@[simp, grind =] theorem coeff_unifiedRunDoubleGFSeries (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (w : ℝ) (n : ℕ) :
    PowerSeries.coeff n (unifiedRunDoubleGFSeries μ m ℓ k ξ w) = unifiedRunPGF μ m ℓ k ξ n w := by
  simp [unifiedRunDoubleGFSeries, unifiedRunPGF_def]

/-- Analytic double generating function `∑' n : ℕ, generalRunPGF μ m ℓ kOpt ξ n w * z ^ n`. -/
noncomputable def generalRunDoubleGF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (w z : ℝ) : ℝ := ∑' n : ℕ, generalRunPGF μ m ℓ kOpt ξ n w * z ^ n
theorem generalRunDoubleGF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (w z : ℝ) :
    generalRunDoubleGF μ m ℓ kOpt ξ w z = ∑' n : ℕ, generalRunPGF μ m ℓ kOpt ξ n w * z ^ n := by rfl

/-- Analytic double generating function `Φ_m(w, z)` for unified `(ℓ, k)`-runs. -/
noncomputable def unifiedRunDoubleGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (w z : ℝ) : ℝ :=
  generalRunDoubleGF μ m ℓ (fun i ↦ some (k i)) ξ w z
theorem unifiedRunDoubleGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (w z : ℝ) :
    unifiedRunDoubleGF μ m ℓ k ξ w z = generalRunDoubleGF μ m ℓ (fun i ↦ some (k i)) ξ w z := by rfl

/-- Probabilistic formal power series of right-end general run probabilities. -/
noncomputable def rightEndGeneralGFSeries (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = true}
theorem rightEndGeneralGFSeries_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) : rightEndGeneralGFSeries μ m ℓ kOpt ξ =
      PowerSeries.mk fun n ↦ μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = true} :=
  by rfl
@[simp, grind =] theorem coeff_rightEndGeneralGFSeries (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    PowerSeries.coeff n (rightEndGeneralGFSeries μ m ℓ kOpt ξ) =
      μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = true} := by
  simp [rightEndGeneralGFSeries]

/-- Probabilistic formal power series of nonempty right-end complement probabilities (`n = 0` term
is `0`). -/
noncomputable def rightEndGeneralCompGFSeries (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = false}
theorem rightEndGeneralCompGFSeries_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) : rightEndGeneralCompGFSeries μ m ℓ kOpt ξ = PowerSeries.mk fun n ↦
      if n = 0 then 0 else μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = false} := by
  rfl
@[simp, grind =] theorem coeff_rightEndGeneralCompGFSeries (m : ℕ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    PowerSeries.coeff n (rightEndGeneralCompGFSeries μ m ℓ kOpt ξ) =
      if n = 0 then 0 else μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = false} := by
  simp [rightEndGeneralCompGFSeries]

/-- Analytic generating function `Y_m(z)` for right-end general `(ℓ, kOpt)`-runs. -/
noncomputable def rightEndGeneralGF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (z : ℝ) : ℝ :=
  ∑' n : ℕ, μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = true} * z ^ n
theorem rightEndGeneralGF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (z : ℝ) : rightEndGeneralGF μ m ℓ kOpt ξ z =
      ∑' n : ℕ, μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = true} * z ^ n := by
  rfl

/-- Analytic generating function `Y_m(z)` for right-end unified `(ℓ, k)`-runs. -/
noncomputable def rightEndUnifiedGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) : ℝ :=
  rightEndGeneralGF μ m ℓ (fun i ↦ some (k i)) ξ z
theorem rightEndUnifiedGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) :
    rightEndUnifiedGF μ m ℓ k ξ z = rightEndGeneralGF μ m ℓ (fun i ↦ some (k i)) ξ z := by rfl

/-- Analytic generating function `N_m(z)` for nonempty sequences not ending with a general
`(ℓ, kOpt)`-run. -/
noncomputable def rightEndGeneralCompGF (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (z : ℝ) : ℝ :=
  ∑' n : ℕ,
    (if n = 0 then 0 else μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = false}) *
      z ^ n
theorem rightEndGeneralCompGF_def (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (z : ℝ) : rightEndGeneralCompGF μ m ℓ kOpt ξ z = ∑' n : ℕ,
      (if n = 0 then 0 else μ.real {ω | rightEndGeneralRun m ℓ kOpt (prefixWord ξ n ω) = false}) *
        z ^ n := by rfl

/-- Analytic generating function `N_m(z)` for nonempty sequences not ending with a unified
`(ℓ, k)`-run. -/
noncomputable def rightEndUnifiedCompGF (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) : ℝ :=
  rightEndGeneralCompGF μ m ℓ (fun i ↦ some (k i)) ξ z
theorem rightEndUnifiedCompGF_def (m : ℕ) (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (z : ℝ) :
    rightEndUnifiedCompGF μ m ℓ k ξ z = rightEndGeneralCompGF μ m ℓ (fun i ↦ some (k i)) ξ z := by
  rfl

/-- Under IID multi-state trials, `generalRunPGF` agrees with `wordPGF`. -/
theorem generalRunPGF_eq_wordPGF [IsProbabilityMeasure μ] {m : ℕ} {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (n : ℕ) (w : ℝ) : generalRunPGF μ m ℓ kOpt ξ n w = wordPGF m p ℓ kOpt n w := by
  rw [generalRunPGF_eq_sum_range, wordPGF_def]
  have hpmf : ∀ r, generalRunPMF μ m ℓ kOpt ξ n r =
      ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ generalRunWordCount m ℓ kOpt u = r),
        (u.map p).prod := fun r ↦
    measureReal_prefixWord_pred μ hmeas hindep hprob n
      (fun u ↦ generalRunWordCount m ℓ kOpt u = r)
  simp_rw [hpmf, Finset.sum_mul]
  have hcongr : ∑ r ∈ Finset.range (n + 1),
        ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ generalRunWordCount m ℓ kOpt u = r),
          (u.map p).prod * w ^ r =
      ∑ r ∈ Finset.range (n + 1),
        ∑ u ∈ (wordsOfLength m n).filter (fun u ↦ generalRunWordCount m ℓ kOpt u = r),
          (u.map p).prod * w ^ generalRunWordCount m ℓ kOpt u :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr]
  refine Finset.sum_fiberwise_of_maps_to (g := fun u ↦ generalRunWordCount m ℓ kOpt u)
    (f := fun u ↦ (u.map p).prod * w ^ generalRunWordCount m ℓ kOpt u) fun u hu ↦ ?_
  rw [mem_wordsOfLength_iff] at hu
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hu ▸ generalRunWordCount_le_length m ℓ kOpt u))

/-- Under IID multi-state trials, `generalRunDoubleGFSeries` equals `wordDoubleGFSeries`. -/
theorem generalRunDoubleGFSeries_eq_wordDoubleGFSeries [IsProbabilityMeasure μ] {m : ℕ}
    {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (w : ℝ) : generalRunDoubleGFSeries μ m ℓ kOpt ξ w = wordDoubleGFSeries m p ℓ kOpt w := by
  ext n; simp [generalRunPGF_eq_wordPGF μ hmeas hindep hprob ℓ kOpt n w]

/-- Under IID multi-state trials, `rightEndGeneralGFSeries` equals `wordRightEndGFSeries`. -/
theorem rightEndGeneralGFSeries_eq_wordRightEndGFSeries [IsProbabilityMeasure μ] {m : ℕ}
    {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) :
    rightEndGeneralGFSeries μ m ℓ kOpt ξ = wordRightEndGFSeries m p ℓ kOpt := by
  ext n; simp only [coeff_rightEndGeneralGFSeries, coeff_wordRightEndGFSeries]
  exact measureReal_prefixWord_pred μ hmeas hindep hprob n
    (fun u ↦ rightEndGeneralRun m ℓ kOpt u = true)

/-- Under IID multi-state trials, `rightEndGeneralCompGFSeries` equals
`wordRightEndCompGFSeries`. -/
theorem rightEndGeneralCompGFSeries_eq_wordRightEndCompGFSeries [IsProbabilityMeasure μ] {m : ℕ}
    {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) :
    rightEndGeneralCompGFSeries μ m ℓ kOpt ξ = wordRightEndCompGFSeries m p ℓ kOpt := by
  ext n; simp only [coeff_rightEndGeneralCompGFSeries, coeff_wordRightEndCompGFSeries]
  split_ifs
  · rfl
  · exact measureReal_prefixWord_pred μ hmeas hindep hprob n
      (fun u ↦ rightEndGeneralRun m ℓ kOpt u = false)

end MeasureGF

end Papers.arxiv_2410_00571
