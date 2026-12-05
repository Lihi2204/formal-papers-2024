module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rana Shahout, Ibrahim Sabek, Michael
   Mitzenmacher, "Learning-Augmented Frequency Estimation in Sliding Windows", arXiv:2409.11516,
   https://arxiv.org/abs/2409.11516. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Learning-Augmented Frequency Estimation in Sliding Windows

This module formalizes the foundational objects from *Learning-Augmented Frequency Estimation in
Sliding Windows* by Rana Shahout, Ibrahim Sabek, and Michael Mitzenmacher (`arXiv:2409.11516`):

* Sliding window extraction and item frequency $f_i^W$ over the last $W$ arrivals (Section 2).
* The $(W, \varepsilon)$-WFrequency guarantee (`definition:wfrequency_error_guarantee`,
  `main.tex:488-493`) built on the canonical `Cslib.Streaming.Algorithm` carrier.
* Approximate membership filters with no false negatives and a concrete bit-array Bloom filter
  (`BloomState`, `bloomFilter`) whose no-false-negatives property is proved unconditionally.
* The LWCSS learning-augmented wrapper (`lwcss`, `lwcssBloom`) combining a frame-based sliding
  window algorithm, a black-box next-occurrence predictor, and a per-frame Bloom filter
  (Section 4, `main.tex:849-984`).

## Main definitions

* `Papers.arxiv_2409_11516.slidingWindow`: the last `W` arrivals of a finite stream.
* `Papers.arxiv_2409_11516.windowFreq`: frequency $f_i^W$ of item `i` in the last `W` arrivals.
* `Papers.arxiv_2409_11516.WFrequencyGuarantee`,
  `Papers.arxiv_2409_11516.SolvesWFrequency`: Definition 1 (`main.tex:488-493`).
* `Papers.arxiv_2409_11516.SolvesOptionWFrequency`: frame-aligned variant accepting filtered
  blank ticks `none : Option α`.
* `Papers.arxiv_2409_11516.MembershipFilter`, `Papers.arxiv_2409_11516.BloomState`,
  `Papers.arxiv_2409_11516.bloomFilter`: general and concrete hash-based Bloom filters.
* `Papers.arxiv_2409_11516.LWCSSMemory`, `Papers.arxiv_2409_11516.lwcss`,
  `Papers.arxiv_2409_11516.lwcssBloom`: the LWCSS streaming algorithm.

## Main results

* `Papers.arxiv_2409_11516.bloomFilter_noFalseNegatives`: concrete hash-based Bloom filters
  have no false negatives and are monotone under insertions.
* `Papers.arxiv_2409_11516.SolvesWFrequency.toOption`: any `(W, ε)`-WFrequency algorithm on
  `Option α` satisfies `SolvesOptionWFrequency`.
-/

public section

namespace Papers.arxiv_2409_11516

/-! ### Sliding window and frequency (Section 2, `main.tex:475-493`) -/

section SlidingWindow

variable {α : Type*}

/-- The sliding window consisting of the last `W` arrivals of a finite stream `s` (read from left
to right, so the most recent arrival is at the end of `s`). When `s.length < W`, all arrivals so
far belong to the window. -/
def slidingWindow (W : ℕ) (s : List α) : List α :=
  s.drop (s.length - W)

@[simp]
theorem slidingWindow_nil (W : ℕ) : slidingWindow W ([] : List α) = [] := by
  simp [slidingWindow]

@[simp]
theorem slidingWindow_zero (s : List α) : slidingWindow 0 s = [] := by
  simp [slidingWindow]

theorem slidingWindow_eq_drop (W : ℕ) (s : List α) :
    slidingWindow W s = s.drop (s.length - W) := by
  rfl

theorem slidingWindow_eq_self_of_length_le {W : ℕ} {s : List α} (h : s.length ≤ W) :
    slidingWindow W s = s := by
  simp [slidingWindow, Nat.sub_eq_zero_of_le h]

theorem slidingWindow_length (W : ℕ) (s : List α) :
    (slidingWindow W s).length = min s.length W := by
  simp [slidingWindow]
  omega

theorem slidingWindow_length_le (W : ℕ) (s : List α) :
    (slidingWindow W s).length ≤ W := by
  rw [slidingWindow_length]
  exact Nat.min_le_right _ _

/-- The sliding window frequency $f_i^W$ of item `i` over the last `W` arrivals of stream `s`
(Section 2, `main.tex:479`). Defined via `List.countP` to avoid `BEq` instance diamonds on
compound item types such as `Option α`; see `windowFreq_eq_count`. -/
def windowFreq [DecidableEq α] (W : ℕ) (s : List α) (i : α) : ℕ :=
  (slidingWindow W s).countP (fun x ↦ decide (x = i))

@[simp]
theorem windowFreq_nil [DecidableEq α] (W : ℕ) (i : α) :
    windowFreq W ([] : List α) i = 0 := by
  simp [windowFreq]

@[simp]
theorem windowFreq_zero [DecidableEq α] (s : List α) (i : α) :
    windowFreq 0 s i = 0 := by
  simp [windowFreq]

theorem windowFreq_eq_count [DecidableEq α] [BEq α] [LawfulBEq α]
    (W : ℕ) (s : List α) (i : α) :
    windowFreq W s i = (slidingWindow W s).count i := by
  simp only [windowFreq, List.count_eq_countP]
  congr 1
  funext x
  by_cases h : x = i
  · subst h; simp
  · simp [h]

theorem windowFreq_eq_countP_drop [DecidableEq α] (W : ℕ) (s : List α) (i : α) :
    windowFreq W s i = (s.drop (s.length - W)).countP (fun x ↦ decide (x = i)) := by
  rfl

theorem windowFreq_eq_countP_of_length_le [DecidableEq α] {W : ℕ} {s : List α}
    (h : s.length ≤ W) (i : α) :
    windowFreq W s i = s.countP (fun x ↦ decide (x = i)) := by
  simp [windowFreq, slidingWindow_eq_self_of_length_le h]

theorem windowFreq_le_countP [DecidableEq α] (W : ℕ) (s : List α) (i : α) :
    windowFreq W s i ≤ s.countP (fun x ↦ decide (x = i)) := by
  rw [windowFreq, slidingWindow]
  have hsplit : s = s.take (s.length - W) ++ s.drop (s.length - W) :=
    (List.take_append_drop (s.length - W) s).symm
  conv_rhs => rw [hsplit]
  rw [List.countP_append]
  exact Nat.le_add_left _ _

theorem windowFreq_le_window [DecidableEq α] (W : ℕ) (s : List α) (i : α) :
    windowFreq W s i ≤ W :=
  (List.countP_le_length).trans (slidingWindow_length_le W s)

end SlidingWindow

/-! ### Definition 1: $(W, \varepsilon)$-WFrequency (`main.tex:488-493`) -/

section ProblemDefinition

variable {σ α : Type*}

/-- The $(W, \varepsilon)$-WFrequency error guarantee (`definition:wfrequency_error_guarantee`,
`main.tex:488-493`) for a single query on item `i` after stream `s`:
$f_i^W \le \widehat{f_i^W} \le f_i^W + W \varepsilon$. -/
def WFrequencyGuarantee [DecidableEq α] (W : ℕ) (ε : ℝ) (s : List α) (i : α)
    (est : ℝ) : Prop :=
  (windowFreq W s i : ℝ) ≤ est ∧ est ≤ (windowFreq W s i : ℝ) + (W : ℝ) * ε

theorem wFrequencyGuarantee_iff [DecidableEq α] (W : ℕ) (ε : ℝ) (s : List α) (i : α)
    (est : ℝ) :
    WFrequencyGuarantee W ε s i est ↔
      (windowFreq W s i : ℝ) ≤ est ∧ est ≤ (windowFreq W s i : ℝ) + (W : ℝ) * ε := by
  rfl

theorem WFrequencyGuarantee.mono [DecidableEq α] {W : ℕ} {ε ε' : ℝ} {s : List α}
    {i : α} {est : ℝ} (h : WFrequencyGuarantee W ε s i est) (hε : ε ≤ ε') :
    WFrequencyGuarantee W ε' s i est := by
  rw [wFrequencyGuarantee_iff] at h ⊢
  refine ⟨h.1, h.2.trans ?_⟩
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  nlinarith

/-- Definition 1 (`definition:wfrequency_error_guarantee`, `main.tex:488-493`): a streaming
algorithm `A` solves $(W, \varepsilon)$-WFrequency if for every finite stream `s` and every
queried item `i`, its query answer $\widehat{f_i^W}$ satisfies
$f_i^W \le \widehat{f_i^W} \le f_i^W + W \varepsilon$. -/
def SolvesWFrequency [DecidableEq α] (A : Cslib.Streaming.Algorithm σ α (α → ℝ))
    (W : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : List α) (i : α), WFrequencyGuarantee W ε s i (A.run s i)

theorem solvesWFrequency_iff [DecidableEq α] (A : Cslib.Streaming.Algorithm σ α (α → ℝ))
    (W : ℕ) (ε : ℝ) :
    SolvesWFrequency A W ε ↔
      ∀ (s : List α) (i : α),
        (windowFreq W s i : ℝ) ≤ A.run s i ∧
          A.run s i ≤ (windowFreq W s i : ℝ) + (W : ℝ) * ε := by
  rfl

theorem SolvesWFrequency.mono [DecidableEq α] {A : Cslib.Streaming.Algorithm σ α (α → ℝ)}
    {W : ℕ} {ε ε' : ℝ} (h : SolvesWFrequency A W ε) (hε : ε ≤ ε') :
    SolvesWFrequency A W ε' :=
  fun s i ↦ (h s i).mono hε

/-- Frame-aligned sliding window frequency guarantee for an algorithm `A` that reads streams over
`Option α` (where `some x` is a counted item arrival and `none` is a filtered/blank arrival tick
advancing the sliding window clock without inserting an item into the underlying sketch) and
answers frequency queries for real items `i : α`. -/
def SolvesOptionWFrequency [DecidableEq α]
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ)) (W : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : List (Option α)) (i : α),
    (windowFreq W s (some i) : ℝ) ≤ A.run s i ∧
      A.run s i ≤ (windowFreq W s (some i) : ℝ) + (W : ℝ) * ε

theorem solvesOptionWFrequency_iff [DecidableEq α]
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ)) (W : ℕ) (ε : ℝ) :
    SolvesOptionWFrequency A W ε ↔
      ∀ (s : List (Option α)) (i : α),
        (windowFreq W s (some i) : ℝ) ≤ A.run s i ∧
          A.run s i ≤ (windowFreq W s (some i) : ℝ) + (W : ℝ) * ε := by
  rfl

theorem SolvesOptionWFrequency.mono [DecidableEq α]
    {A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ)} {W : ℕ} {ε ε' : ℝ}
    (h : SolvesOptionWFrequency A W ε) (hε : ε ≤ ε') :
    SolvesOptionWFrequency A W ε' := by
  intro s i
  obtain ⟨hlo, hhi⟩ := h s i
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  exact ⟨hlo, hhi.trans (by nlinarith)⟩

/-- Lift a `ℕ`-valued frequency estimation algorithm to `ℝ`-valued outputs. -/
def liftNatOutput (A : Cslib.Streaming.Algorithm σ α (α → ℕ)) :
    Cslib.Streaming.Algorithm σ α (α → ℝ) where
  init := A.init
  update := A.update
  output q i := (A.output q i : ℝ)

@[simp]
theorem liftNatOutput_state (A : Cslib.Streaming.Algorithm σ α (α → ℕ)) (s : List α) :
    (liftNatOutput A).state s = A.state s := by
  rfl

@[simp]
theorem liftNatOutput_run (A : Cslib.Streaming.Algorithm σ α (α → ℕ)) (s : List α) (i : α) :
    (liftNatOutput A).run s i = (A.run s i : ℝ) := by
  rfl

/-- Restrict a frequency estimation algorithm over `Option α` to query only real items `some i`. -/
def restrictOptionOutput (A : Cslib.Streaming.Algorithm σ (Option α) (Option α → ℝ)) :
    Cslib.Streaming.Algorithm σ (Option α) (α → ℝ) where
  init := A.init
  update := A.update
  output q i := A.output q (some i)

@[simp]
theorem restrictOptionOutput_run (A : Cslib.Streaming.Algorithm σ (Option α) (Option α → ℝ))
    (s : List (Option α)) (i : α) :
    (restrictOptionOutput A).run s i = A.run s (some i) := by
  rfl

/-- Any algorithm solving $(W, \varepsilon)$-WFrequency on `Option α` immediately solves
`SolvesOptionWFrequency` on real items `some i`. -/
theorem SolvesWFrequency.toOption [DecidableEq α]
    {A : Cslib.Streaming.Algorithm σ (Option α) (Option α → ℝ)} {W : ℕ} {ε : ℝ}
    (hA : SolvesWFrequency A W ε) :
    SolvesOptionWFrequency (restrictOptionOutput A) W ε := by
  intro s i
  exact (wFrequencyGuarantee_iff _ _ _ _ _).1 (hA s (some i))

/-- View an `Option α`-stream algorithm as a plain `α`-stream algorithm by wrapping each arrival
as `some x`. -/
def ofOptionInput (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ)) :
    Cslib.Streaming.Algorithm σ α (α → ℝ) where
  init := A.init
  update q x := A.update q (some x)
  output := A.output

theorem ofOptionInput_state (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (s : List α) :
    (ofOptionInput A).state s = A.state (s.map some) := by
  simp only [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom,
    ofOptionInput, List.foldl_map]

theorem ofOptionInput_run (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (s : List α) (i : α) :
    (ofOptionInput A).run s i = A.run (s.map some) i := by
  rw [Cslib.Streaming.Algorithm.run, ofOptionInput_state]
  rfl

/-- Any `SolvesOptionWFrequency` algorithm solves `(W, ε)`-WFrequency on ordinary `α`-streams. -/
theorem SolvesOptionWFrequency.toWFrequency [DecidableEq α]
    {A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ)} {W : ℕ} {ε : ℝ}
    (hA : SolvesOptionWFrequency A W ε) :
    SolvesWFrequency (ofOptionInput A) W ε := by
  intro s i
  have hfreq : windowFreq W (s.map some) (some i) = windowFreq W s i := by
    simp only [windowFreq, slidingWindow, List.length_map, ← List.map_drop, List.countP_map,
      Function.comp_def, Option.some.injEq]
  have h := hA (s.map some) i
  rw [hfreq] at h
  rw [wFrequencyGuarantee_iff, ofOptionInput_run]
  exact h

end ProblemDefinition

/-! ### Approximate membership filters and concrete Bloom filters (`main.tex:903-904`) -/

section BloomFilter

/-- An insert-only approximate membership filter with state type `β` over item universe `α`,
supporting initialization/flushing (`empty`), insertion (`insert`), and membership testing
(`contains`). -/
@[ext]
structure MembershipFilter (β α : Type*) where
  /-- Empty (flushed) filter state. -/
  empty : β
  /-- Insert an item into the filter. -/
  insert : β → α → β
  /-- Query whether an item may be present in the filter. -/
  contains : β → α → Bool

/-- A membership filter has **no false negatives** if inserting an item causes subsequent queries
for that item to return `true`, and further insertions preserve all positive query results. -/
def MembershipFilter.NoFalseNegatives {β α : Type*} (F : MembershipFilter β α) : Prop :=
  (∀ b x, F.contains (F.insert b x) x = true) ∧
    (∀ b x y, F.contains b y = true → F.contains (F.insert b x) y = true)

theorem MembershipFilter.noFalseNegatives_iff {β α : Type*} (F : MembershipFilter β α) :
    F.NoFalseNegatives ↔
      (∀ b x, F.contains (F.insert b x) x = true) ∧
        (∀ b x y, F.contains b y = true → F.contains (F.insert b x) y = true) := by
  rfl

theorem MembershipFilter.NoFalseNegatives.contains_insert_self {β α : Type*}
    {F : MembershipFilter β α} (hF : F.NoFalseNegatives) (b : β) (x : α) :
    F.contains (F.insert b x) x = true :=
  hF.1 b x

theorem MembershipFilter.NoFalseNegatives.contains_insert_of_contains {β α : Type*}
    {F : MembershipFilter β α} (hF : F.NoFalseNegatives) {b : β} {y : α}
    (hy : F.contains b y = true) (x : α) :
    F.contains (F.insert b x) y = true :=
  hF.2 b x y hy

/-- Bit-array state of an `m`-bit Bloom filter. -/
@[ext]
structure BloomState (m : ℕ) where
  /-- Bit vector of length `m`. -/
  bits : Fin m → Bool

/-- The all-zero (flushed) `m`-bit Bloom filter state. -/
def BloomState.empty (m : ℕ) : BloomState m where
  bits _ := false

@[simp]
theorem BloomState.empty_bits (m : ℕ) (i : Fin m) : (BloomState.empty m).bits i = false := by
  rfl

/-- Insert item `x` into an `m`-bit Bloom filter using `r` hash functions `hashes`. -/
def bloomInsert {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) : BloomState m where
  bits i := bf.bits i || (List.finRange r).any (fun j ↦ decide (hashes j x = i))

/-- Query whether all `r` hash positions of `x` are set in `bf`. -/
def bloomContains {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) : Bool :=
  (List.finRange r).all (fun j ↦ bf.bits (hashes j x))

@[simp]
theorem bloomInsert_bits {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) (i : Fin m) :
    (bloomInsert hashes bf x).bits i =
      (bf.bits i || (List.finRange r).any (fun j ↦ decide (hashes j x = i))) := by
  rfl

theorem bloomContains_eq_true_iff {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) :
    bloomContains hashes bf x = true ↔ ∀ j : Fin r, bf.bits (hashes j x) = true := by
  simp [bloomContains]

/-- The concrete `m`-bit, `r`-hash Bloom filter over universe `α` as a `MembershipFilter`. -/
def bloomFilter {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m) :
    MembershipFilter (BloomState m) α where
  empty := BloomState.empty m
  insert := bloomInsert hashes
  contains := bloomContains hashes

@[simp]
theorem bloomFilter_empty {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m) :
    (bloomFilter hashes).empty = BloomState.empty m := by
  rfl

@[simp]
theorem bloomFilter_insert {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) :
    (bloomFilter hashes).insert bf x = bloomInsert hashes bf x := by
  rfl

@[simp]
theorem bloomFilter_contains {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) :
    (bloomFilter hashes).contains bf x = bloomContains hashes bf x := by
  rfl

theorem bloomContains_empty {α : Type*} {m r : ℕ} (hr : 0 < r)
    (hashes : Fin r → α → Fin m) (x : α) :
    bloomContains hashes (BloomState.empty m) x = false := by
  simp only [bloomContains, BloomState.empty_bits, List.all_eq_false]
  exact ⟨⟨0, hr⟩, List.mem_finRange _, Bool.false_ne_true⟩

theorem bloomContains_insert_self {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    (bf : BloomState m) (x : α) :
    bloomContains hashes (bloomInsert hashes bf x) x = true := by
  simp only [bloomContains, bloomInsert, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  intro j hj
  exact Or.inr ⟨j, hj, rfl⟩

theorem bloomContains_insert_of_contains {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m)
    {bf : BloomState m} {y : α} (hy : bloomContains hashes bf y = true) (x : α) :
    bloomContains hashes (bloomInsert hashes bf x) y = true := by
  simp only [bloomContains, bloomInsert, List.all_eq_true, Bool.or_eq_true] at hy ⊢
  intro j hj
  exact Or.inl (hy j hj)

/-- Every concrete hash-based Bloom filter has no false negatives (unconditionally, for arbitrary
bit-array size `m`, hash count `r`, and hash family `hashes`). -/
theorem bloomFilter_noFalseNegatives {α : Type*} {m r : ℕ} (hashes : Fin r → α → Fin m) :
    (bloomFilter hashes).NoFalseNegatives :=
  ⟨bloomContains_insert_self hashes, fun _ x _ hy ↦ bloomContains_insert_of_contains hashes hy x⟩

end BloomFilter

/-! ### Next-occurrence oracles and the LWCSS construction (Section 4, `main.tex:849-984`) -/

section LWCSS

variable {σ β τ α : Type*}

/-- Build a next-occurrence oracle from a function of timestamp and arriving item
(`main.tex:879`: "for a specific item $i$ and timestamp $t$"). Returns `true` when the next
occurrence is predicted to fall within the window size $W$, and `false` otherwise. -/
def timestampOracle (pred : ℕ → α → Bool) : Cslib.Streaming.Algorithm ℕ α (α → Bool) where
  init := 0
  update t _ := t + 1
  output t x := pred t x

/-- Build a next-occurrence oracle from a function of the full arrival history so far and the
arriving item (`main.tex:956`: sequence-based predictor such as an LSTM). -/
def historyOracle (pred : List α → α → Bool) :
    Cslib.Streaming.Algorithm (List α) α (α → Bool) where
  init := []
  update h x := h ++ [x]
  output h x := pred h x

/-- Memory state of LWCSS (`main.tex:884-914`): the underlying sliding-window sketch state, the
per-frame Bloom filter state, the black-box predictor state, and the arrival counter tracking
frame boundaries. -/
@[ext]
structure LWCSSMemory (σ β τ : Type*) where
  /-- State of the underlying frame-based sliding window algorithm $\mathcal{A}$. -/
  algState : σ
  /-- State of the per-frame approximate membership filter (flushed every `W` arrivals). -/
  filterState : β
  /-- Internal state of the black-box next-occurrence predictor. -/
  oracleState : τ
  /-- Total arrivals processed so far (determines frame boundaries `stepCount % W = 0`). -/
  stepCount : ℕ

/-- The **LWCSS** learning-augmented sliding window algorithm (Section 4, `main.tex:884-984`).

At arrival index `t = st.stepCount`:
1. If `t % W = 0`, the per-frame membership filter `F` is flushed to `F.empty`.
2. The black-box next-occurrence oracle `P` classifies whether item `x` is predicted to reappear
   within `W` arrivals (`true`) or beyond `W` arrivals (`false`), and updates its state.
3. If `x` is predicted essential (`true`) or already positive in `F`, `some x` is passed to the
   underlying sliding window algorithm `A`. Otherwise, `x` is inserted into `F` and a blank clock
   tick `none` is passed to `A` (excluding `x` from the inner sketch while advancing the window).
4. On `Query(i)`, LWCSS returns `A.output st.algState i + 2` (`main.tex:977`). -/
def lwcss (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α) :
    Cslib.Streaming.Algorithm (LWCSSMemory σ β τ) α (α → ℝ) where
  init := ⟨A.init, F.empty, P.init, 0⟩
  update st x :=
    let bf := if st.stepCount % W = 0 then F.empty else st.filterState
    let keep := P.output st.oracleState x || F.contains bf x
    let nextOracle := P.update st.oracleState x
    if keep then
      ⟨A.update st.algState (some x), bf, nextOracle, st.stepCount + 1⟩
    else
      ⟨A.update st.algState none, F.insert bf x, nextOracle, st.stepCount + 1⟩
  output st i := A.output st.algState i + 2

/-- LWCSS instantiated with a concrete `m`-bit, `r`-hash Bloom filter (`main.tex:903-904`). -/
def lwcssBloom {m r : ℕ} (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (hashes : Fin r → α → Fin m) :
    Cslib.Streaming.Algorithm (LWCSSMemory σ (BloomState m) τ) α (α → ℝ) :=
  lwcss W A P (bloomFilter hashes)

@[simp]
theorem lwcss_init (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α) :
    (lwcss W A P F).init = ⟨A.init, F.empty, P.init, 0⟩ := by
  rfl

@[simp]
theorem lwcss_output (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (st : LWCSSMemory σ β τ) (i : α) :
    (lwcss W A P F).output st i = A.output st.algState i + 2 := by
  rfl

theorem lwcss_update_stepCount (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (st : LWCSSMemory σ β τ) (x : α) :
    ((lwcss W A P F).update st x).stepCount = st.stepCount + 1 := by
  dsimp [lwcss]
  split_ifs <;> rfl

theorem lwcss_update_eq (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (st : LWCSSMemory σ β τ) (x : α) :
    (lwcss W A P F).update st x =
      let bf := if st.stepCount % W = 0 then F.empty else st.filterState
      if P.output st.oracleState x || F.contains bf x then
        ⟨A.update st.algState (some x), bf, P.update st.oracleState x, st.stepCount + 1⟩
      else
        ⟨A.update st.algState none, F.insert bf x,
          P.update st.oracleState x, st.stepCount + 1⟩ := by
  rfl

theorem lwcssBloom_eq {m r : ℕ} (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (hashes : Fin r → α → Fin m) :
    lwcssBloom W A P hashes = lwcss W A P (bloomFilter hashes) := by
  rfl

@[simp]
theorem timestampOracle_init (pred : ℕ → α → Bool) :
    (timestampOracle pred).init = 0 := by
  rfl

@[simp]
theorem timestampOracle_update (pred : ℕ → α → Bool) (t : ℕ) (x : α) :
    (timestampOracle pred).update t x = t + 1 := by
  rfl

@[simp]
theorem timestampOracle_output (pred : ℕ → α → Bool) (t : ℕ) (x : α) :
    (timestampOracle pred).output t x = pred t x := by
  rfl

theorem timestampOracle_state (pred : ℕ → α → Bool) (s : List α) :
    (timestampOracle pred).state s = s.length := by
  suffices ∀ (n : ℕ) (l : List α), (timestampOracle pred).stateFrom n l = n + l.length by
    simpa [Cslib.Streaming.Algorithm.state, timestampOracle] using this 0 s
  intro n l
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
    change n + 1 + xs.length = n + (xs.length + 1)
    omega

theorem timestampOracle_run (pred : ℕ → α → Bool) (s : List α) (x : α) :
    (timestampOracle pred).run s x = pred s.length x := by
  rw [Cslib.Streaming.Algorithm.run, timestampOracle_state]
  rfl

@[simp]
theorem historyOracle_init (pred : List α → α → Bool) :
    (historyOracle pred).init = [] := by
  rfl

@[simp]
theorem historyOracle_update (pred : List α → α → Bool) (h : List α) (x : α) :
    (historyOracle pred).update h x = h ++ [x] := by
  rfl

@[simp]
theorem historyOracle_output (pred : List α → α → Bool) (h : List α) (x : α) :
    (historyOracle pred).output h x = pred h x := by
  rfl

theorem historyOracle_state (pred : List α → α → Bool) (s : List α) :
    (historyOracle pred).state s = s := by
  suffices ∀ (h l : List α), (historyOracle pred).stateFrom h l = h ++ l by
    simpa [Cslib.Streaming.Algorithm.state, historyOracle] using this [] s
  intro h l
  induction l generalizing h with
  | nil => simp
  | cons x xs ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
    change (h ++ [x]) ++ xs = h ++ x :: xs
    simp

theorem historyOracle_run (pred : List α → α → Bool) (s : List α) (x : α) :
    (historyOracle pred).run s x = pred s x := by
  rw [Cslib.Streaming.Algorithm.run, historyOracle_state]
  rfl

theorem lwcss_state_stepCount (W : ℕ) (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (s : List α) :
    ((lwcss W A P F).state s).stepCount = s.length := by
  suffices ∀ (st : LWCSSMemory σ β τ) (l : List α),
      ((lwcss W A P F).stateFrom st l).stepCount = st.stepCount + l.length by
    simpa [Cslib.Streaming.Algorithm.state] using this (lwcss W A P F).init s
  intro st l
  induction l generalizing st with
  | nil => simp
  | cons x xs ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, ih, lwcss_update_stepCount,
      List.length_cons]
    omega

end LWCSS

end Papers.arxiv_2409_11516
