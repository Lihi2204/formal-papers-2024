module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Infinite Block Concatenation and Balanced-Pair Mismatch Contraction

Combinatorial infrastructure under standard Lean axioms for concatenating sequences of nonempty
finite blocks into one-sided infinite words, tracking slice realizations under substitution
iterates, and proving geometric contraction of non-coincidence first-projection lengths under
`SatisfiesCoincidenceCondition` for primitive substitutions.

## Main declarations

* `cumLen`, `blockIdx`, `concatBlocks`: cumulative block lengths, block-index lookup, and infinite
  concatenation of a sequence `B : ℕ → List β` of nonempty finite blocks.
* `IsSliceRealization`, `concatBlocks_of_isSliceRealization`, `isSliceRealization_concatBlocks`,
  `applyWord_iterate_infSlice_shift`, `isSliceRealization_applyWord_iterate`: identification of
  infinite block concatenations with shifted infinite words `fun j ↦ u (j + K)` and invariance
  under substitution iterates on fixed points.
* `mismatchFstLen`, `count_mismatch_le_mismatchFstLen`, `length_applyWord_iterate_le_mul`,
  `exists_iterate_coincidence_and_mismatch_bound`: simultaneous coincidence production and
  arbitrarily small mismatch-length ratio `η` under `SatisfiesCoincidenceCondition` for primitive
  substitutions.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{lem:binary}` (lines 813–869): block-concatenation slice realizations (`\eqref{eq:split}`,
  lines 813–829), primitive length-ratio bounds (`\eqref{eq:growth}`, lines 832–840), and mismatch
  density contraction under the coincidence condition (lines 842–869).

## Formalization Notes

None.
-/

public section

open Finset Function InfiniteWord SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### Infinite Block Concatenation and Shifted Slice Realizations -/

section BlockConcat

/-- Cumulative length `∑ i ∈ Finset.range r, (B i).length` of the first `r` blocks of `B`. -/
def cumLen {β : Type*} (B : ℕ → List β) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (B i).length

theorem cumLen_def {β : Type*} (B : ℕ → List β) (r : ℕ) :
    cumLen B r = ∑ i ∈ Finset.range r, (B i).length := by rfl

@[simp] theorem cumLen_zero {β : Type*} (B : ℕ → List β) : cumLen B 0 = 0 := by rfl

/-- Step recurrence `cumLen B (r + 1) = cumLen B r + (B r).length`. -/
theorem cumLen_succ {β : Type*} (B : ℕ → List β) (r : ℕ) :
    cumLen B (r + 1) = cumLen B r + (B r).length := by
  simp [cumLen, Finset.sum_range_succ]

@[simp] theorem cumLen_one {β : Type*} (B : ℕ → List β) : cumLen B 1 = (B 0).length := by
  rw [cumLen_succ, cumLen_zero, zero_add]

/-- Addition formula `cumLen B (a + b) = cumLen B a + ∑ i ∈ Finset.range b, (B (a + i)).length`. -/
theorem cumLen_add {β : Type*} (B : ℕ → List β) (a b : ℕ) :
    cumLen B (a + b) = cumLen B a + ∑ i ∈ Finset.range b, (B (a + i)).length := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, cumLen_succ, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- Two block sequences with equal block lengths up to `r` have the same `cumLen` at `r`. -/
theorem cumLen_congr {β₁ β₂ : Type*} {B₁ : ℕ → List β₁} {B₂ : ℕ → List β₂} {r : ℕ}
    (h : ∀ i < r, (B₁ i).length = (B₂ i).length) :
    cumLen B₁ r = cumLen B₂ r :=
  Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- Cumulative block lengths are strictly increasing when every block is nonempty. -/
theorem cumLen_strictMono {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ []) :
    StrictMono (cumLen B) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [cumLen_succ]; exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (hB r))

/-- For nonempty blocks `B`, every position `k : ℕ` lies strictly below `cumLen B (r + 1)` for some
block index `r`. -/
theorem exists_lt_cumLen_succ {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    (k : ℕ) : ∃ r : ℕ, k < cumLen B (r + 1) :=
  ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) ((cumLen_strictMono hB).id_le (k + 1))⟩

/-- Index `r` of the unique block `B r` covering position `k` in the infinite concatenation of `B`.
-/
def blockIdx {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) : ℕ :=
  Nat.find (exists_lt_cumLen_succ hB k)

theorem blockIdx_def {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) :
    blockIdx B hB k = Nat.find (exists_lt_cumLen_succ hB k) := by rfl

/-- Every index `k` satisfies `cumLen B (blockIdx B hB k) ≤ k < cumLen B (blockIdx B hB k + 1)`. -/
theorem blockIdx_bounds {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) :
    cumLen B (blockIdx B hB k) ≤ k ∧ k < cumLen B (blockIdx B hB k + 1) := by
  refine ⟨?_, Nat.find_spec (exists_lt_cumLen_succ hB k)⟩
  cases hr : blockIdx B hB k with
  | zero => simp [cumLen_zero]
  | succ r' =>
    have := Nat.find_min (exists_lt_cumLen_succ hB k) (show r' < blockIdx B hB k by omega)
    omega

/-- Uniqueness of `blockIdx B hB k` from two-sided cumulative-length bounds. -/
theorem blockIdx_eq_of_bounds {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    {r k : ℕ} (h1 : cumLen B r ≤ k) (h2 : k < cumLen B (r + 1)) :
    blockIdx B hB k = r := by
  obtain ⟨hb1, hb2⟩ := blockIdx_bounds hB k
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (cumLen_strictMono hB).monotone (by omega : blockIdx B hB k + 1 ≤ r); omega
  · have := (cumLen_strictMono hB).monotone (by omega : r + 1 ≤ blockIdx B hB k); omega

/-- Offset `k - cumLen B (blockIdx B hB k)` is a valid index into `B (blockIdx B hB k)`. -/
theorem sub_cumLen_blockIdx_lt {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) :
    k - cumLen B (blockIdx B hB k) < (B (blockIdx B hB k)).length := by
  have hb := blockIdx_bounds hB k
  rw [cumLen_succ] at hb
  omega

/-- Infinite word obtained by concatenating a sequence of nonempty finite blocks `B 0, B 1, …`. -/
def concatBlocks {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) : β :=
  (B (blockIdx B hB k))[k - cumLen B (blockIdx B hB k)]'(sub_cumLen_blockIdx_lt hB k)

theorem concatBlocks_def {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) :
    concatBlocks B hB k =
      (B (blockIdx B hB k))[k - cumLen B (blockIdx B hB k)]'(sub_cumLen_blockIdx_lt hB k) := by rfl

/-- Evaluation of `concatBlocks B hB k` inside block `B r` when `cumLen B r ≤ k < cumLen B (r + 1)`.
-/
theorem concatBlocks_eq_getElem {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    {r k : ℕ} (h1 : cumLen B r ≤ k) (h2 : k < cumLen B (r + 1))
    (hk : k - cumLen B r < (B r).length) :
    concatBlocks B hB k = (B r)[k - cumLen B r] := by
  have heq := blockIdx_eq_of_bounds hB h1 h2
  dsimp only [concatBlocks]
  generalize_proofs hp
  revert hp hk
  rw [heq]
  intros; rfl

/-- The prefix of length `cumLen B R` of `concatBlocks B hB` equals `(List.range R).flatMap B`. -/
theorem infSlice_concatBlocks_zero {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    (R : ℕ) : infSlice (concatBlocks B hB) 0 (cumLen B R) = (List.range R).flatMap B := by
  induction R with
  | zero => simp [cumLen_zero]
  | succ R ih =>
    rw [cumLen_succ, infSlice_add, zero_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    refine List.ext_getElem (by simp) fun j _ hj ↦ ?_
    rw [getElem_infSlice, concatBlocks_eq_getElem hB (Nat.le_add_right _ _)
      (by rw [cumLen_succ]; omega) (by omega)]
    simp

/-- Predicate stating that for every `R : ℕ`, the concatenation of the first `R` blocks of `G`
equals the finite factor `infSlice u K (cumLen G R)` of `u` starting at offset `K`. -/
def IsSliceRealization {α : Type*} (G : ℕ → List α) (u : ℕ → α) (K : ℕ) : Prop :=
  ∀ R : ℕ, (List.range R).flatMap G = infSlice u K (cumLen G R)

theorem isSliceRealization_def {α : Type*} (G : ℕ → List α) (u : ℕ → α) (K : ℕ) :
    IsSliceRealization G u K =
      ∀ R : ℕ, (List.range R).flatMap G = infSlice u K (cumLen G R) := by rfl

@[simp] theorem isSliceRealization_iff {α : Type*} {G : ℕ → List α} {u : ℕ → α} {K : ℕ} :
    IsSliceRealization G u K ↔
      ∀ R : ℕ, (List.range R).flatMap G = infSlice u K (cumLen G R) := by rfl

/-- Any nonempty block realization `IsSliceRealization G u K` identifies `concatBlocks G hG` with
the shifted infinite word `fun j ↦ u (j + K)`. -/
theorem concatBlocks_of_isSliceRealization {α : Type*} {G : ℕ → List α}
    (hG : ∀ r : ℕ, G r ≠ []) {u : ℕ → α} {K : ℕ} (hS : IsSliceRealization G u K) :
    concatBlocks G hG = fun j ↦ u (j + K) := by
  funext i
  let R := i + 1
  have hL : i < cumLen G R := lt_of_lt_of_le (Nat.lt_succ_self i) ((cumLen_strictMono hG).id_le R)
  have hi := congrArg (·[i]?) ((infSlice_concatBlocks_zero hG R).trans (hS R))
  rw [List.getElem?_eq_getElem (by simp [hL]), List.getElem?_eq_getElem (by simp [hL]),
    getElem_infSlice, getElem_infSlice, zero_add, Nat.add_comm] at hi
  exact Option.some.inj hi

private lemma isSliceRealization_of_coinitial {α : Type*} {G : ℕ → List α}
    (hG : ∀ r : ℕ, G r ≠ []) {u : ℕ → α} {K : ℕ}
    (hco : ∀ N : ℕ, ∃ R ≥ N, (List.range R).flatMap G = infSlice u K (cumLen G R)) :
    IsSliceRealization G u K := by
  have heq : concatBlocks G hG = fun j ↦ u (j + K) := by
    funext i
    obtain ⟨R, hR, hSR⟩ := hco (i + 1)
    have hL : i < cumLen G R := lt_of_lt_of_le hR ((cumLen_strictMono hG).id_le R)
    have hi := congrArg (·[i]?) ((infSlice_concatBlocks_zero hG R).trans hSR)
    rw [List.getElem?_eq_getElem (by simp [hL]), List.getElem?_eq_getElem (by simp [hL]),
      getElem_infSlice, getElem_infSlice, zero_add, Nat.add_comm] at hi
    exact Option.some.inj hi
  intro R
  rw [← infSlice_concatBlocks_zero hG R, heq]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [Nat.add_comm]

/-- Re-indexing a `flatMap`-block slice realization `(fun m ↦ (D m).flatMap f)` along individual
letters of `concatBlocks D hD` preserves `IsSliceRealization`. -/
theorem isSliceRealization_concatBlocks {α β : Type*} {D : ℕ → List β}
    (hD : ∀ m : ℕ, D m ≠ []) (f : β → List α)
    (hf : ∀ k : ℕ, f (concatBlocks D hD k) ≠ []) {u : ℕ → α} {K : ℕ}
    (hS : IsSliceRealization (fun m ↦ (D m).flatMap f) u K) :
    IsSliceRealization (fun k ↦ f (concatBlocks D hD k)) u K := by
  refine isSliceRealization_of_coinitial hf fun N ↦
    ⟨cumLen D N, (cumLen_strictMono hD).id_le N, ?_⟩
  have hflat : ∀ M : ℕ, (List.range M).flatMap (fun k ↦ f (concatBlocks D hD k)) =
      (infSlice (concatBlocks D hD) 0 M).flatMap f := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        infSlice_add, zero_add, infSlice_one, List.flatMap_append, List.flatMap_singleton]
  have hs : (List.range (cumLen D N)).flatMap (fun k ↦ f (concatBlocks D hD k)) =
      infSlice u K (cumLen (fun m ↦ (D m).flatMap f) N) := by
    rw [hflat (cumLen D N), infSlice_concatBlocks_zero hD N, List.flatMap_assoc]
    exact hS N
  have hlen : cumLen (fun k ↦ f (concatBlocks D hD k)) (cumLen D N) =
      cumLen (fun m ↦ (D m).flatMap f) N := by
    have h1 := congrArg List.length
      ((infSlice_concatBlocks_zero (B := fun k ↦ f (concatBlocks D hD k)) hf
        (cumLen D N)).trans hs)
    simpa using h1
  rw [hlen]
  exact hs

/-- Applying `(applyWord φ)^[d]` to a slice `infSlice u K R` of a fixed point `u` of `φ` produces
the slice of `u` starting at `((applyWord φ)^[d] (infSlice u 0 K)).length`. -/
theorem applyWord_iterate_infSlice_shift {α : Type*} {φ : α → List α} {u : ℕ → α}
    (hu : IsFixedPoint φ u) (d K R : ℕ) :
    (applyWord φ)^[d] (infSlice u K R) =
      infSlice u (((applyWord φ)^[d] (infSlice u 0 K)).length)
        (((applyWord φ)^[d] (infSlice u K R)).length) := by
  have hzero : ∀ m N : ℕ, (applyWord φ)^[m] (infSlice u 0 N) =
      infSlice u 0 (((applyWord φ)^[m] (infSlice u 0 N)).length) := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro N
      have hstep : (applyWord φ)^[m + 1] (infSlice u 0 N) =
          infSlice u 0 (blockStart φ u ((applyWord φ)^[m] (infSlice u 0 N)).length) := by
        conv_lhs => rw [Function.iterate_succ_apply', ih N, hu.applyWord_infSlice]
      have hlen := congrArg List.length hstep
      rw [length_infSlice] at hlen
      rwa [← hlen] at hstep
  have hfull := hzero d (K + R)
  rw [infSlice_add, zero_add, applyWord_iterate_append, List.length_append,
    infSlice_add, zero_add, ← hzero d K] at hfull
  exact List.append_cancel_left hfull

/-- Applying `(applyWord φ)^[d]` blockwise to a slice realization of a fixed point `u` of `φ` yields
a slice realization at offset `((applyWord φ)^[d] (infSlice u 0 K)).length`. -/
theorem isSliceRealization_applyWord_iterate {α : Type*} {φ : α → List α}
    {G : ℕ → List α} {u : ℕ → α} (hu : IsFixedPoint φ u) {K : ℕ}
    (hS : IsSliceRealization G u K) (d : ℕ) :
    IsSliceRealization (fun r ↦ (applyWord φ)^[d] (G r)) u
      (((applyWord φ)^[d] (infSlice u 0 K)).length) := by
  intro R
  have hhom : (List.range R).flatMap (fun r ↦ (applyWord φ)^[d] (G r)) =
      (applyWord φ)^[d] ((List.range R).flatMap G) := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        List.flatMap_append, List.flatMap_singleton, applyWord_iterate_append]
  have hlen : ((applyWord φ)^[d] (infSlice u K (cumLen G R))).length =
      cumLen (fun r ↦ (applyWord φ)^[d] (G r)) R := by
    rw [← hS R, ← hhom]
    clear hhom hS
    induction R with
    | zero => simp [cumLen_zero]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        cumLen_succ, ih]
  rw [hhom, hS R, applyWord_iterate_infSlice_shift hu d K (cumLen G R), hlen]

end BlockConcat

/-! ### Balanced-Pair Mismatch Contraction under the Coincidence Condition -/

section MismatchContraction

private lemma applyWord_balancedLift_iterate_coincidence {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → List α) (k : ℕ) (a : α) :
    (applyWord (balancedLift φ))^[k] [([a], [a])] =
      ((applyWord φ)^[k] [a]).map fun b ↦ ([b], [b]) := by
  have hmap : ∀ v : List α, applyWord (balancedLift φ) (v.map fun b ↦ ([b], [b])) =
      (applyWord φ v).map fun b ↦ ([b], [b]) := fun v ↦ by
    induction v with
    | nil => rfl
    | cons c t ih =>
      rw [List.map_cons, applyWord_cons, balancedLift_coincidence, ih, applyWord_cons,
        List.map_append]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hmap, Function.iterate_succ_apply']

/-- Total first-projection length of all non-coincidence (`q.1.length ≠ 1`) pairs in a list `l` of
word pairs. -/
def mismatchFstLen {α : Type*} (l : List (List α × List α)) : ℕ :=
  ((l.filter fun q ↦ decide (q.1.length ≠ 1)).map fun q ↦ q.1.length).sum

theorem mismatchFstLen_def {α : Type*} (l : List (List α × List α)) :
    mismatchFstLen l =
      ((l.filter fun q ↦ decide (q.1.length ≠ 1)).map fun q ↦ q.1.length).sum := by rfl

@[simp] theorem mismatchFstLen_nil {α : Type*} :
    mismatchFstLen ([] : List (List α × List α)) = 0 := by rfl

/-- `mismatchFstLen` is additive over list concatenation. -/
theorem mismatchFstLen_append {α : Type*} (l₁ l₂ : List (List α × List α)) :
    mismatchFstLen (l₁ ++ l₂) = mismatchFstLen l₁ + mismatchFstLen l₂ := by
  simp [mismatchFstLen, List.filter_append, List.map_append, List.sum_append]

private lemma mismatchFstLen_coincidence_iterate {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → List α) (k : ℕ) {q : List α × List α} (hq : IsCoincidence q) :
    mismatchFstLen ((applyWord (balancedLift φ))^[k] [q]) = 0 := by
  rcases hq with ⟨a, rfl⟩
  rw [applyWord_balancedLift_iterate_coincidence]
  generalize (applyWord φ)^[k] [a] = v
  induction v with
  | nil => rfl
  | cons b t ih => simpa [mismatchFstLen] using ih

/-- When every pair in `l` has nonempty first projection, the count of pairs with `q.1.length ≠ 1`
is bounded above by `mismatchFstLen l`. -/
theorem count_mismatch_le_mismatchFstLen {α : Type*} :
    ∀ (l : List (List α × List α)), (∀ q ∈ l, q.1 ≠ []) →
      (l.filter fun q ↦ decide (q.1.length ≠ 1)).length ≤ mismatchFstLen l := by
  intro l; induction l with
  | nil => intro _; simp [mismatchFstLen]
  | cons q t ih =>
    intro hne
    have hq_pos : 1 ≤ q.1.length := List.length_pos_of_ne_nil (hne q (List.mem_cons_self ..))
    have ht := ih fun r hr ↦ hne r (List.mem_cons_of_mem _ hr)
    simp only [mismatchFstLen, List.filter_cons] at ht ⊢
    rcases h : decide (q.1.length ≠ 1) with _ | _ <;> simp_all; omega

/-- Uniform upper bound on `((applyWord φ)^[d] v).length` from single-letter length-ratio bounds.
-/
theorem length_applyWord_iterate_le_mul {α : Type*} {φ : α → List α} {c₀ : ℕ}
    (hc₀ : ∀ (n : ℕ) (a b : α),
      ((applyWord φ)^[n] [a]).length ≤ c₀ * ((applyWord φ)^[n] [b]).length)
    (d : ℕ) (v : List α) (b : α) :
    ((applyWord φ)^[d] v).length ≤ v.length * c₀ * ((applyWord φ)^[d] [b]).length := by
  induction v with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, show a :: t = [a] ++ t from rfl, applyWord_iterate_append,
      List.length_append]
    calc ((applyWord φ)^[d] [a]).length + ((applyWord φ)^[d] t).length
        ≤ c₀ * ((applyWord φ)^[d] [b]).length +
            t.length * c₀ * ((applyWord φ)^[d] [b]).length := Nat.add_le_add (hc₀ d a b) ih
      _ = (t.length + 1) * c₀ * ((applyWord φ)^[d] [b]).length := by ring

private lemma mismatchFstLen_applyWord_iterate_le {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} {Γ : Finset (List α × List α)} {d : ℕ} {θ : ℝ}
    (hbound : ∀ q ∈ Γ,
      (mismatchFstLen ((applyWord (balancedLift φ))^[d] [q]) : ℝ) ≤
        θ * (((applyWord φ)^[d] q.1).length : ℝ)) :
    ∀ l : List (List α × List α), (∀ q ∈ l, q ∈ Γ) →
      (mismatchFstLen ((applyWord (balancedLift φ))^[d] l) : ℝ) ≤
        θ * (((applyWord φ)^[d] (l.flatMap Prod.fst)).length : ℝ) := by
  intro l; induction l with
  | nil => intro _; simp [mismatchFstLen]
  | cons q t ih =>
    intro hl
    rw [show q :: t = [q] ++ t from rfl, applyWord_iterate_append, mismatchFstLen_append,
      Nat.cast_add, List.flatMap_append, List.flatMap_singleton, applyWord_iterate_append,
      List.length_append, Nat.cast_add, mul_add]
    exact add_le_add (hbound q (hl q (List.mem_cons_self ..)))
      (ih fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))

/-- **Simultaneous coincidence production and geometric mismatch contraction**: for a primitive
substitution `φ` and a nonempty finite balanced-pair alphabet `Γ` satisfying
`SatisfiesCoincidenceCondition φ Γ`, for every `η > 0` there exists an iterate `n₀ : ℕ` such that
`(applyWord (balancedLift φ))^[n₀] [p]` contains a coincidence pair and has `mismatchFstLen` at most
`η * ((applyWord φ)^[n₀] p.1).length` for every `p ∈ Γ`. -/
theorem exists_iterate_coincidence_and_mismatch_bound {α : Type*} [Fintype α]
    [DecidableEq α] {φ : α → List α} (hprim : IsPrimitive φ)
    {Γ : Finset (List α × List α)} (hcoinc : SatisfiesCoincidenceCondition φ Γ)
    (hΓ_ne : Γ.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ,
      (∀ p ∈ Γ, ∃ q ∈ (applyWord (balancedLift φ))^[n₀] [p], IsCoincidence q) ∧
      (∀ p ∈ Γ,
        (mismatchFstLen ((applyWord (balancedLift φ))^[n₀] [p]) : ℝ) ≤
          η * (((applyWord φ)^[n₀] p.1).length : ℝ)) := by
  classical
  have hne : IsNonErasing φ := hprim.isNonErasing
  obtain ⟨hΓ_closed, hΓ_c⟩ := hcoinc
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hprim.exists_length_ratio_bound
  choose k_fn hk_fn using fun p : {p // p ∈ Γ} ↦ hΓ_c p.1 p.2
  let K : ℕ := Finset.univ.sup k_fn + 1
  have hcoinc_step : ∀ (d : ℕ) {p : List α × List α},
      (∃ q ∈ (applyWord (balancedLift φ))^[K] [p], IsCoincidence q) →
      ∃ q ∈ (applyWord (balancedLift φ))^[d + K] [p], IsCoincidence q := by
    rintro d p ⟨q₀, hq₀_mem, a, rfl⟩
    obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem hq₀_mem
    have hcons : s₁ ++ ([a], [a]) :: s₂ = s₁ ++ [([a], [a])] ++ s₂ := by simp
    rw [Function.iterate_add_apply, hsplit, hcons, applyWord_iterate_append,
      applyWord_iterate_append, applyWord_balancedLift_iterate_coincidence]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _
      (hne.applyWord_iterate_ne_nil d (List.cons_ne_nil a []))
    exact ⟨([b], [b]), List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨b, hb, rfl⟩)), ⟨b, rfl⟩⟩
  have hK_coinc : ∀ p ∈ Γ, ∃ q ∈ (applyWord (balancedLift φ))^[K] [p], IsCoincidence q := by
    intro p hp
    obtain ⟨q₀, hq₀_mem, a, rfl⟩ := hk_fn ⟨p, hp⟩
    have hk_le : k_fn ⟨p, hp⟩ ≤ K :=
      (Finset.le_sup (f := k_fn) (Finset.mem_univ ⟨p, hp⟩)).trans (Nat.le_succ _)
    obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem hq₀_mem
    have hcons : s₁ ++ ([a], [a]) :: s₂ = s₁ ++ [([a], [a])] ++ s₂ := by simp
    rw [show K = (K - k_fn ⟨p, hp⟩) + k_fn ⟨p, hp⟩ by omega, Function.iterate_add_apply,
      hsplit, hcons, applyWord_iterate_append, applyWord_iterate_append,
      applyWord_balancedLift_iterate_coincidence]
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _
      (hne.applyWord_iterate_ne_nil _ (List.cons_ne_nil a []))
    exact ⟨([b], [b]), List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨b, hb, rfl⟩)), ⟨b, rfl⟩⟩
  let L_K : ℕ := Γ.sup fun p ↦ ((applyWord φ)^[K] p.1).length
  obtain ⟨p₀, hp₀⟩ := hΓ_ne
  have hLK_pos : 1 ≤ L_K :=
    lt_of_lt_of_le
      (List.length_pos_of_ne_nil (hne.applyWord_iterate_ne_nil K (hΓ_closed.1 p₀ hp₀).1.1))
      (Finset.le_sup (f := fun p ↦ ((applyWord φ)^[K] p.1).length) hp₀)
  let M : ℕ := L_K * c₀ + 1
  have hM2 : 2 ≤ M := by have := Nat.mul_pos hLK_pos hc₀_pos; omega
  let ρ : ℝ := 1 - 1 / (M : ℝ)
  have hρ_nonneg : 0 ≤ ρ := by
    have : 1 / (M : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) (by positivity)
    linarith
  have hρ_lt : ρ < 1 := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have hdecay : ∀ m : ℕ, ∀ p ∈ Γ,
      (mismatchFstLen ((applyWord (balancedLift φ))^[m * K] [p]) : ℝ) ≤
        ρ ^ m * (((applyWord φ)^[m * K] p.1).length : ℝ) := by
    intro m; induction m with
    | zero =>
      intro p _; simp only [zero_mul, pow_zero, one_mul, Function.iterate_zero_apply]
      have : mismatchFstLen [p] ≤ p.1.length := by
        simp only [mismatchFstLen, List.filter_cons, List.filter_nil]; split_ifs <;> simp
      exact_mod_cast this
    | succ m ih =>
      intro p hp
      obtain ⟨q₀, hq₀_mem, hq₀_coinc⟩ := hK_coinc p hp
      obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem hq₀_mem
      have hcons : s₁ ++ q₀ :: s₂ = s₁ ++ [q₀] ++ s₂ := by simp
      have hl_mem : ∀ r ∈ (applyWord (balancedLift φ))^[K] [p], r ∈ Γ :=
        hΓ_closed.mem_applyWord_balancedLift_iterate K fun _ hr ↦
          (List.mem_singleton.mp hr) ▸ hp
      rw [show (m + 1) * K = m * K + K by ring]
      rw [Function.iterate_add_apply, hsplit, hcons,
        applyWord_iterate_append, applyWord_iterate_append, mismatchFstLen_append,
        mismatchFstLen_append, mismatchFstLen_coincidence_iterate φ (m * K) hq₀_coinc, add_zero,
        Nat.cast_add]
      have hb₁ := mismatchFstLen_applyWord_iterate_le ih s₁
        (fun r hr ↦ hl_mem r (hsplit ▸ List.mem_append_left _ hr))
      have hb₂ := mismatchFstLen_applyWord_iterate_le ih s₂
        (fun r hr ↦ hl_mem r (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
      have hlen_sum :
          ((applyWord φ)^[m * K] (s₁.flatMap Prod.fst)).length +
          ((applyWord φ)^[m * K] q₀.1).length +
          ((applyWord φ)^[m * K] (s₂.flatMap Prod.fst)).length =
          ((applyWord φ)^[m * K + K] p.1).length := by
        have hfst := flatMap_fst_applyWord_balancedLift_iterate hne K
          (l := [p]) (fun _ hr ↦ (List.mem_singleton.mp hr) ▸
            (hΓ_closed.1 p hp).isBalancedPair)
        rw [List.flatMap_singleton] at hfst
        have h2 := congrArg (fun w ↦ ((applyWord φ)^[m * K] w).length) hfst
        rwa [← Function.iterate_add_apply, hsplit, hcons, List.flatMap_append,
          List.flatMap_append, List.flatMap_singleton, applyWord_iterate_append,
          applyWord_iterate_append, List.length_append, List.length_append] at h2
      rcases hq₀_coinc with ⟨a₀, rfl⟩
      have hM_bound : ((applyWord φ)^[m * K + K] p.1).length ≤
          M * ((applyWord φ)^[m * K] [a₀]).length := by
        rw [Function.iterate_add_apply]
        calc ((applyWord φ)^[m * K] ((applyWord φ)^[K] p.1)).length
            ≤ ((applyWord φ)^[K] p.1).length * c₀ * ((applyWord φ)^[m * K] [a₀]).length :=
              length_applyWord_iterate_le_mul hc₀ (m * K) _ a₀
          _ ≤ L_K * c₀ * ((applyWord φ)^[m * K] [a₀]).length := Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right c₀
                (Finset.le_sup (f := fun r ↦ ((applyWord φ)^[K] r.1).length) hp))
          _ ≤ M * ((applyWord φ)^[m * K] [a₀]).length := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hM_real : (((applyWord φ)^[m * K + K] p.1).length : ℝ) / (M : ℝ) ≤
          (((applyWord φ)^[m * K] [a₀]).length : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)), mul_comm _ (M : ℝ)]
        exact_mod_cast hM_bound
      have hrem : (((applyWord φ)^[m * K] (s₁.flatMap Prod.fst)).length : ℝ) +
          (((applyWord φ)^[m * K] (s₂.flatMap Prod.fst)).length : ℝ) ≤
          ρ * (((applyWord φ)^[m * K + K] p.1).length : ℝ) := by
        have hsumR : (((applyWord φ)^[m * K] (s₁.flatMap Prod.fst)).length : ℝ) +
            (((applyWord φ)^[m * K] [a₀]).length : ℝ) +
            (((applyWord φ)^[m * K] (s₂.flatMap Prod.fst)).length : ℝ) =
            (((applyWord φ)^[m * K + K] p.1).length : ℝ) := by exact_mod_cast hlen_sum
        have hexp : ρ * (((applyWord φ)^[m * K + K] p.1).length : ℝ) =
            (((applyWord φ)^[m * K + K] p.1).length : ℝ) -
              (((applyWord φ)^[m * K + K] p.1).length : ℝ) / (M : ℝ) := by dsimp only [ρ]; ring
        linarith
      calc (mismatchFstLen ((applyWord (balancedLift φ))^[m * K] s₁) : ℝ) +
            (mismatchFstLen ((applyWord (balancedLift φ))^[m * K] s₂) : ℝ)
          ≤ ρ ^ m * ((((applyWord φ)^[m * K] (s₁.flatMap Prod.fst)).length : ℝ) +
              (((applyWord φ)^[m * K] (s₂.flatMap Prod.fst)).length : ℝ)) := by linarith
        _ ≤ ρ ^ m * (ρ * (((applyWord φ)^[m * K + K] p.1).length : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem (pow_nonneg hρ_nonneg m)
        _ = ρ ^ (m + 1) * (((applyWord φ)^[m * K + K] p.1).length : ℝ) := by
            rw [pow_succ]; ring
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hη hρ_lt
  refine ⟨(m₀ + 1) * K, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [show (m₀ + 1) * K = m₀ * K + K by ring]; exact hcoinc_step (m₀ * K) (hK_coinc p hp)
  · exact (hdecay (m₀ + 1) p hp).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hρ_nonneg hρ_lt.le (Nat.le_succ m₀)).trans hm₀.le)
      (Nat.cast_nonneg _))

end MismatchContraction

end Papers.arxiv_2405_05279
