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

public import Papers.arxiv_2409_11516.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Robustness Analysis of LWCSS (Theorem 1)

This module proves the main theoretical result of *Learning-Augmented Frequency Estimation in
Sliding Windows* (`arXiv:2409.11516`, Section 4.3, `theorem:allow_correctness`,
`main.tex:969-984`), together with the structural frame-overlap, Bloom-filter necessity,
sharpness of the `+ 2` query offset, and single-occurrence filtering claims from Sections 1, 3,
and 4.1–4.3.

## Main definitions

* `Papers.arxiv_2409_11516.filteredStreamFrom`, `Papers.arxiv_2409_11516.filteredStream`:
  the frame-aligned `Option α` stream produced by LWCSS's predictor and per-frame Bloom filter.
* `Papers.arxiv_2409_11516.exactOptionWFrequency`: exact sliding-window frequency baseline
  on `Option α` streams (used in sharpness and no-filter lower bounds).

## Main results

* `Papers.arxiv_2409_11516.window_overlaps_at_most_two_frames`: any window of `W > 0`
  consecutive timestamps intersects at most two frames of size `W` (`main.tex:550, 913, 975`).
* `Papers.arxiv_2409_11516.windowFreq_filteredStream_le` and
  `Papers.arxiv_2409_11516.windowFreq_le_filteredStream_add_two`: any item is undercounted
  at most twice over any window of length `W` (`main.tex:975`).
* `Papers.arxiv_2409_11516.theorem_allow_correctness`: Theorem 1 (`main.tex:969-972`) for
  any no-false-negatives membership filter `F`.
* `Papers.arxiv_2409_11516.theorem_allow_correctness_bloom`: Theorem 1 (`main.tex:969-972`)
  instantiated with a concrete hash-based Bloom filter (zero filter hypotheses).
* `Papers.arxiv_2409_11516.lwcss_undercount_sharp`: an undercount of `2` is achievable across
  a frame boundary for every `W ≥ 2`, showing the `+ 2` query offset is tight (`main.tex:911-913`).
* `Papers.arxiv_2409_11516.noFilter_violates_wfrequency`: omitting the Bloom filter leads to
  unbounded underestimation error (`main.tex:893-894`).
* `Papers.arxiv_2409_11516.filteredStream_getElem_eq_none_of_predicted_nonEssential`:
  a non-essential item not yet flagged by the Bloom filter is excluded (`none`) from the
  underlying sketch (`main.tex:448-449, 884-887`).
-/

public section

namespace Papers.arxiv_2409_11516

/-! ### Frame overlap arithmetic (`main.tex:550, 913, 975`) -/

/-- Any contiguous window `[a, a + W)` of `W > 0` timestamps intersects at most two consecutive
frames of size `W` (`main.tex:550`, `main.tex:913`, `main.tex:975`). -/
theorem window_overlaps_at_most_two_frames {W a t : ℕ} (hW : 0 < W) (ha : a ≤ t)
    (ht : t < a + W) :
    t / W = a / W ∨ t / W = a / W + 1 := by
  have hlo : a / W ≤ t / W := Nat.div_le_div_right ha
  have hhi : t / W ≤ a / W + 1 := by
    have hlt : t < (a / W + 2) * W := by
      have hdiv : a < (a / W + 1) * W := by
        have := Nat.div_add_mod a W
        have := Nat.mod_lt a hW
        nlinarith
      nlinarith
    have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    omega
  omega

/-! ### Filtered stream trace of LWCSS -/

section FilteredStream

variable {σ β τ α : Type*}

/-- The sequence of `Option α` symbols (`some x` for kept arrivals, `none` for filtered arrivals)
fed to the underlying algorithm `A` when LWCSS processes `s` from filter state `bf`, oracle state
`o`, and arrival index `t`. -/
def filteredStreamFrom (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) : β → τ → ℕ → List α → List (Option α)
  | _, _, _, [] => []
  | bf, o, t, x :: xs =>
    let bf₀ := if t % W = 0 then F.empty else bf
    if P.output o x || F.contains bf₀ x then
      some x :: filteredStreamFrom W P F bf₀ (P.update o x) (t + 1) xs
    else
      none :: filteredStreamFrom W P F (F.insert bf₀ x) (P.update o x) (t + 1) xs

/-- The final filter and oracle states after processing `s` from `(bf, o, t)`. -/
def filterStateFrom (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) : β → τ → ℕ → List α → β × τ
  | bf, o, _, [] => (bf, o)
  | bf, o, t, x :: xs =>
    let bf₀ := if t % W = 0 then F.empty else bf
    if P.output o x || F.contains bf₀ x then
      filterStateFrom W P F bf₀ (P.update o x) (t + 1) xs
    else
      filterStateFrom W P F (F.insert bf₀ x) (P.update o x) (t + 1) xs

/-- The `Option α` stream fed to the underlying sliding window algorithm `A` by LWCSS on input
stream `s`. -/
def filteredStream (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (s : List α) : List (Option α) :=
  filteredStreamFrom W P F F.empty P.init 0 s

@[simp]
theorem filteredStreamFrom_nil (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (bf : β) (o : τ) (t : ℕ) :
    filteredStreamFrom W P F bf o t [] = [] := by
  rfl

@[simp]
theorem filteredStream_nil (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) :
    filteredStream W P F [] = [] := by
  rfl

@[simp]
theorem filteredStreamFrom_length (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (bf : β) (o : τ) (t : ℕ) (s : List α) :
    (filteredStreamFrom W P F bf o t s).length = s.length := by
  induction s generalizing bf o t with
  | nil => simp [filteredStreamFrom]
  | cons x xs ih =>
    simp only [filteredStreamFrom]
    split_ifs <;> simp [ih]

@[simp]
theorem filteredStream_length (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (s : List α) :
    (filteredStream W P F s).length = s.length :=
  filteredStreamFrom_length W P F F.empty P.init 0 s

theorem filteredStreamFrom_append (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (bf : β) (o : τ) (t : ℕ) (s₁ s₂ : List α) :
    filteredStreamFrom W P F bf o t (s₁ ++ s₂) =
      filteredStreamFrom W P F bf o t s₁ ++
        filteredStreamFrom W P F
          (filterStateFrom W P F bf o t s₁).1
          (filterStateFrom W P F bf o t s₁).2
          (t + s₁.length) s₂ := by
  induction s₁ generalizing bf o t with
  | nil =>
    simp [filteredStreamFrom, filterStateFrom]
  | cons x xs ih =>
    simp only [List.cons_append]
    dsimp only [filteredStreamFrom, filterStateFrom]
    set bf₀ := if t % W = 0 then F.empty else bf
    split_ifs with hkeep
    · simp only [List.cons_append, List.length_cons]
      rw [ih bf₀ (P.update o x) (t + 1), Nat.add_assoc, Nat.add_comm 1 xs.length]
    · simp only [List.cons_append, List.length_cons]
      rw [ih (F.insert bf₀ x) (P.update o x) (t + 1), Nat.add_assoc, Nat.add_comm 1 xs.length]

theorem lwcss_stateFrom_algState (W : ℕ)
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (st : LWCSSMemory σ β τ) (s : List α) :
    ((lwcss W A P F).stateFrom st s).algState =
      A.stateFrom st.algState
        (filteredStreamFrom W P F st.filterState st.oracleState st.stepCount s) := by
  induction s generalizing st with
  | nil =>
    simp [filteredStreamFrom]
  | cons x xs ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih, lwcss_update_eq]
    dsimp only [filteredStreamFrom]
    split_ifs <;> simp [Cslib.Streaming.Algorithm.stateFrom_cons]

theorem lwcss_state_algState (W : ℕ)
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (s : List α) :
    ((lwcss W A P F).state s).algState = A.state (filteredStream W P F s) := by
  simpa only [Cslib.Streaming.Algorithm.state, filteredStream, lwcss_init] using
    lwcss_stateFrom_algState W A P F (lwcss W A P F).init s

/-- Query output of LWCSS equals the query output of the underlying algorithm `A` on the filtered
stream plus `2` (`main.tex:977`). -/
theorem lwcss_run_eq (W : ℕ)
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (s : List α) (i : α) :
    (lwcss W A P F).run s i = A.run (filteredStream W P F s) i + 2 := by
  rw [Cslib.Streaming.Algorithm.run, lwcss_output, lwcss_state_algState,
    Cslib.Streaming.Algorithm.run]

/-! ### Upper and lower frequency bounds on the filtered stream -/

private theorem filteredStream_drop (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α) (s : List α) (k : ℕ) (hk : k ≤ s.length) :
    (filteredStream W P F s).drop k =
      filteredStreamFrom W P F
        (filterStateFrom W P F F.empty P.init 0 (s.take k)).1
        (filterStateFrom W P F F.empty P.init 0 (s.take k)).2
        k (s.drop k) := by
  have hsplit : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
  have hlen : (s.take k).length = k := List.length_take_of_le hk
  have hmain :
      filteredStream W P F s =
        filteredStreamFrom W P F F.empty P.init 0 (s.take k) ++
          filteredStreamFrom W P F
            (filterStateFrom W P F F.empty P.init 0 (s.take k)).1
            (filterStateFrom W P F F.empty P.init 0 (s.take k)).2
            k (s.drop k) := by
    conv_lhs => rw [filteredStream, hsplit]
    rw [filteredStreamFrom_append, hlen, Nat.zero_add]
  rw [hmain, List.drop_append_of_le_length (by rw [filteredStreamFrom_length, hlen])]
  simp [filteredStreamFrom_length, hlen]

private theorem countP_filteredStreamFrom_le [DecidableEq α] (W : ℕ)
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (bf : β) (o : τ) (t : ℕ) (s : List α) (i : α) :
    (filteredStreamFrom W P F bf o t s).countP (fun y ↦ decide (y = some i)) ≤
      s.countP (fun x ↦ decide (x = i)) := by
  induction s generalizing bf o t with
  | nil => simp [filteredStreamFrom]
  | cons x xs ih =>
    dsimp only [filteredStreamFrom]
    set bf₀ := if t % W = 0 then F.empty else bf
    split_ifs with hkeep
    · have hrec := ih bf₀ (P.update o x) (t + 1)
      rw [List.countP_cons, List.countP_cons]
      by_cases hxi : x = i
      · subst hxi
        simp only [decide_true, ↓reduceIte]
        omega
      · simp only [hxi, decide_false, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact hrec
    · have hrec := ih (F.insert bf₀ x) (P.update o x) (t + 1)
      rw [List.countP_cons, List.countP_cons]
      by_cases hxi : x = i
      · subst hxi
        simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          decide_true]
        omega
      · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hxi]
        exact hrec

/-- Filtering never increases the sliding window frequency of any item `i`. -/
theorem windowFreq_filteredStream_le [DecidableEq α] (W : ℕ)
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (s : List α) (i : α) :
    windowFreq W (filteredStream W P F s) (some i) ≤ windowFreq W s i := by
  rw [windowFreq_eq_countP_drop, windowFreq_eq_countP_drop, filteredStream_length,
    filteredStream_drop W P F s (s.length - W) (Nat.sub_le _ _)]
  exact countP_filteredStreamFrom_le W P F _ _ _ _ i

/-- Once `i` is positive in a no-false-negatives filter `F`, no further occurrence of `i` can be
dropped before the next frame boundary. -/
private theorem countP_eq_of_contains_within_frame [DecidableEq α] {W : ℕ}
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) {F : MembershipFilter β α}
    (hF : F.NoFalseNegatives) {bf : β} {o : τ} {t : ℕ} {s : List α} {i : α}
    (hpos : 0 < t % W) (hframe : t % W + s.length ≤ W)
    (hmem : F.contains bf i = true) :
    s.countP (fun x ↦ decide (x = i)) =
      (filteredStreamFrom W P F bf o t s).countP (fun y ↦ decide (y = some i)) := by
  induction s generalizing bf o t with
  | nil => simp [filteredStreamFrom]
  | cons x xs ih =>
    have hne : t % W ≠ 0 := Nat.ne_of_gt hpos
    simp only [filteredStreamFrom, hne, ↓reduceIte]
    cases xs with
    | nil =>
      by_cases hxi : x = i
      · subst hxi
        simp [hmem, filteredStreamFrom]
      · by_cases hkeep : (P.output o x || F.contains bf x) = true <;>
          simp [hkeep, hxi, filteredStreamFrom]
    | cons y ys =>
      have hW_gt : t % W + 1 < W := by
        simp only [List.length_cons] at hframe
        omega
      have hmod : (t + 1) % W = t % W + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W)]
        exact Nat.mod_eq_of_lt hW_gt
      have hpos' : 0 < (t + 1) % W := by omega
      have hframe' : (t + 1) % W + (y :: ys).length ≤ W := by
        simp only [List.length_cons] at hframe ⊢
        omega
      by_cases hxi : x = i
      · subst hxi
        have hrec := ih hpos' hframe' hmem (o := P.update o x)
        simp [hmem, hrec]
      · by_cases hkeep : (P.output o x || F.contains bf x) = true
        · have hrec := ih hpos' hframe' hmem (o := P.update o x)
          simp [hkeep, hxi, hrec]
        · have hrec := ih hpos' hframe' (hF.contains_insert_of_contains hmem x) (o := P.update o x)
          simp [hkeep, hxi, hrec]

/-- Within any single frame of size `W`, LWCSS drops at most one occurrence of any item `i`
(`main.tex:975`). -/
theorem single_frame_undercount_le_one [DecidableEq α] {W : ℕ}
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) {F : MembershipFilter β α}
    (hF : F.NoFalseNegatives) (bf : β) (o : τ) (t : ℕ) (s : List α) (i : α)
    (hframe : t % W + s.length ≤ W) :
    s.countP (fun x ↦ decide (x = i)) ≤
      (filteredStreamFrom W P F bf o t s).countP (fun y ↦ decide (y = some i)) + 1 := by
  induction s generalizing bf o t with
  | nil => simp [filteredStreamFrom]
  | cons x xs ih =>
    simp only [filteredStreamFrom]
    set bf₀ := if t % W = 0 then F.empty else bf
    cases xs with
    | nil =>
      by_cases hkeep : (P.output o x || F.contains bf₀ x) = true <;>
        by_cases hxi : x = i <;>
        simp [hkeep, hxi, filteredStreamFrom]
    | cons y ys =>
      have hW_gt : t % W + 1 < W := by
        simp only [List.length_cons] at hframe
        omega
      have hmod : (t + 1) % W = t % W + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W)]
        exact Nat.mod_eq_of_lt hW_gt
      have hpos' : 0 < (t + 1) % W := by omega
      have hframe' : (t + 1) % W + (y :: ys).length ≤ W := by
        simp only [List.length_cons] at hframe ⊢
        omega
      split_ifs with hkeep
      · have hrec := ih bf₀ (P.update o x) (t + 1) hframe'
        conv_lhs => rw [List.countP_cons]
        conv_rhs => rw [List.countP_cons]
        by_cases hxi : x = i
        · subst hxi
          simp only [decide_true, ↓reduceIte]
          omega
        · simp only [hxi, decide_false, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero]
          exact hrec
      · conv_lhs => rw [List.countP_cons]
        conv_rhs => rw [List.countP_cons]
        by_cases hxi : x = i
        · subst hxi
          have heq := countP_eq_of_contains_within_frame P hF hpos' hframe'
            (hF.contains_insert_self bf₀ x) (o := P.update o x)
          simp only [decide_true, ↓reduceIte, reduceCtorEq, decide_false, Bool.false_eq_true,
            Nat.add_zero]
          omega
        · have hrec := ih (F.insert bf₀ x) (P.update o x) (t + 1) hframe'
          simp only [hxi, decide_false, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hrec

/-- Over any slice of at most `W` consecutive arrivals (overlapping at most two frames), LWCSS
drops at most two occurrences of any item `i` (`main.tex:975`). -/
theorem window_slice_undercount_le_two [DecidableEq α] {W : ℕ} (hW : 0 < W)
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) {F : MembershipFilter β α}
    (hF : F.NoFalseNegatives) (bf : β) (o : τ) (t : ℕ) (s : List α) (i : α)
    (hlen : s.length ≤ W) :
    s.countP (fun x ↦ decide (x = i)) ≤
      (filteredStreamFrom W P F bf o t s).countP (fun y ↦ decide (y = some i)) + 2 := by
  set r := W - t % W
  have hr_pos : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt t hW)
  have hsplit : s = s.take r ++ s.drop r := (List.take_append_drop r s).symm
  conv_lhs => rw [hsplit, List.countP_append]
  conv_rhs => rw [hsplit, filteredStreamFrom_append, List.countP_append]
  have hframe₁ : t % W + (s.take r).length ≤ W := by
    simp only [List.length_take]
    have := Nat.min_le_left r s.length
    omega
  have h₁ := single_frame_undercount_le_one P hF bf o t (s.take r) i hframe₁
  by_cases hsr : s.length ≤ r
  · have hdrop : s.drop r = [] := List.drop_eq_nil_of_le hsr
    simp only [hdrop, List.countP_nil, filteredStreamFrom_nil, Nat.add_zero]
    omega
  · have htake_len : (s.take r).length = r := List.length_take_of_le (by omega)
    have ht₂_mod : (t + (s.take r).length) % W = 0 := by
      rw [htake_len]
      have hmod_lt : t % W < W := Nat.mod_lt t hW
      have hdiv := Nat.div_add_mod t W
      have heq : t + (W - t % W) = W * (t / W + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.mul_mod_right]
    have hframe₂ : (t + (s.take r).length) % W + (s.drop r).length ≤ W := by
      rw [ht₂_mod, Nat.zero_add, List.length_drop]
      omega
    have h₂ := single_frame_undercount_le_one P hF
      (filterStateFrom W P F bf o t (s.take r)).1
      (filterStateFrom W P F bf o t (s.take r)).2
      (t + (s.take r).length) (s.drop r) i hframe₂
    omega

/-- Over the sliding window of the last `W` arrivals, LWCSS undercounts any item `i` by at most
`2` (`main.tex:975`). -/
theorem windowFreq_le_filteredStream_add_two [DecidableEq α] {W : ℕ} (hW : 0 < W)
    (P : Cslib.Streaming.Algorithm τ α (α → Bool)) {F : MembershipFilter β α}
    (hF : F.NoFalseNegatives) (s : List α) (i : α) :
    windowFreq W s i ≤ windowFreq W (filteredStream W P F s) (some i) + 2 := by
  rw [windowFreq_eq_countP_drop, windowFreq_eq_countP_drop, filteredStream_length,
    filteredStream_drop W P F s (s.length - W) (Nat.sub_le _ _)]
  have hlen : (s.drop (s.length - W)).length ≤ W := by
    simp only [List.length_drop]
    omega
  exact window_slice_undercount_le_two hW P hF _ _ _ _ i hlen

/-! ### Theorem 1: Robustness Result (`theorem:allow_correctness`, `main.tex:969-984`) -/

/-- **Theorem 1** (`theorem:allow_correctness`, `main.tex:969-972`):
Let `A` be a frame-aligned algorithm for $(W, \varepsilon - 2/W)$-WFrequency (with `W > 0`),
let `P` be an arbitrary (possibly adversarial) next-occurrence predictor, and let `F` be any
per-frame membership filter with no false negatives. Then `lwcss W A P F` solves
$(W, \varepsilon)$-WFrequency. -/
theorem theorem_allow_correctness [DecidableEq α] {W : ℕ} (hW : 0 < W) {ε : ℝ}
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (F : MembershipFilter β α)
    (hF : F.NoFalseNegatives)
    (hA : SolvesOptionWFrequency A W (ε - 2 / (W : ℝ))) :
    SolvesWFrequency (lwcss W A P F) W ε := by
  rw [solvesWFrequency_iff]
  rw [solvesOptionWFrequency_iff] at hA
  intro s i
  rw [lwcss_run_eq]
  set s' := filteredStream W P F s
  obtain ⟨hlo, hhi⟩ := hA s' i
  have hle : (windowFreq W s' (some i) : ℝ) ≤ (windowFreq W s i : ℝ) := by
    exact_mod_cast windowFreq_filteredStream_le W P F s i
  have hge : (windowFreq W s i : ℝ) ≤ (windowFreq W s' (some i) : ℝ) + 2 := by
    exact_mod_cast windowFreq_le_filteredStream_add_two hW P hF s i
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hW)
  have herr : (W : ℝ) * (ε - 2 / (W : ℝ)) = (W : ℝ) * ε - 2 := by
    field_simp [hW_ne]
  rw [herr] at hhi
  constructor <;> linarith

/-- **Theorem 1** (`theorem:allow_correctness`, `main.tex:969-972`) instantiated with a concrete
`m`-bit, `r`-hash Bloom filter (`main.tex:903-904`): no filter hypotheses are required because
`bloomFilter_noFalseNegatives` is proved unconditionally. -/
theorem theorem_allow_correctness_bloom [DecidableEq α] {W m r : ℕ} (hW : 0 < W) {ε : ℝ}
    (A : Cslib.Streaming.Algorithm σ (Option α) (α → ℝ))
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (hashes : Fin r → α → Fin m)
    (hA : SolvesOptionWFrequency A W (ε - 2 / (W : ℝ))) :
    SolvesWFrequency (lwcssBloom W A P hashes) W ε := by
  rw [lwcssBloom_eq]
  exact theorem_allow_correctness hW A P (bloomFilter hashes)
    (bloomFilter_noFalseNegatives hashes) hA

end FilteredStream

/-! ### Sharpness, Bloom-filter necessity, and single-occurrence filtering (`main.tex:884-914`) -/

section SupportingClaims

variable {α : Type*}

/-- Exact sliding-window frequency algorithm on `Option α` streams (maintaining the last `W`
arrivals explicitly). Solves `(W, 0)`-WFrequency and serves as a reference baseline for
sharpness and Bloom-filter necessity proofs. -/
def exactOptionWFrequency [DecidableEq α] (W : ℕ) :
    Cslib.Streaming.Algorithm (List (Option α)) (Option α) (α → ℝ) where
  init := []
  update hist x := hist ++ [x]
  output hist i := (windowFreq W hist (some i) : ℝ)

theorem exactOptionWFrequency_state [DecidableEq α] (W : ℕ) (s : List (Option α)) :
    (exactOptionWFrequency W).state s = s := by
  suffices ∀ (h l : List (Option α)),
      (exactOptionWFrequency W).stateFrom h l = h ++ l by
    simpa [Cslib.Streaming.Algorithm.state, exactOptionWFrequency] using this [] s
  intro h l
  induction l generalizing h with
  | nil => simp
  | cons x xs ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
    change (h ++ [x]) ++ xs = h ++ x :: xs
    simp

theorem exactOptionWFrequency_run [DecidableEq α] (W : ℕ) (s : List (Option α)) (i : α) :
    (exactOptionWFrequency W).run s i = (windowFreq W s (some i) : ℝ) := by
  rw [Cslib.Streaming.Algorithm.run, exactOptionWFrequency_state]
  rfl

theorem exactOptionWFrequency_solves [DecidableEq α] (W : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    SolvesOptionWFrequency (exactOptionWFrequency (α := α) W) W ε := by
  rw [solvesOptionWFrequency_iff]
  intro s i
  rw [exactOptionWFrequency_run]
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  exact ⟨le_rfl, by nlinarith⟩

/-- Helper lemma: on `replicate n 0` when the predictor returns `true` for all timestamps
`t < W - 1`, the first `k` items are kept. -/
private theorem filteredStreamFrom_replicate_keep (W : ℕ) {β : Type*}
    (F : MembershipFilter β ℕ) (bf : β) (k t : ℕ) (hk : t + k ≤ W - 1) :
    filteredStreamFrom W (timestampOracle (fun u _ ↦ decide (u < W - 1))) F bf t t
        (List.replicate k 0) =
      List.replicate k (some 0) := by
  induction k generalizing bf t with
  | zero => simp
  | succ k ih =>
    have hlt : t < W - 1 := by omega
    simp only [List.replicate_succ, filteredStreamFrom, timestampOracle_output,
      timestampOracle_update, hlt, decide_true, Bool.true_or, ↓reduceIte]
    congr 1
    exact ih (if t % W = 0 then F.empty else bf) (t + 1) (by omega)

/-- Helper lemma: final state after `k` steps of `timestampOracle`. -/
private theorem filterStateFrom_replicate_keep (W : ℕ) {β : Type*}
    (F : MembershipFilter β ℕ) (bf : β) (k t : ℕ) (hk : t + k ≤ W - 1) (ht : 0 < t)
    (hW : t + k < W) :
    filterStateFrom W (timestampOracle (fun u _ ↦ decide (u < W - 1))) F bf t t
        (List.replicate k 0) = (bf, t + k) := by
  induction k generalizing bf t with
  | zero => simp [filterStateFrom]
  | succ k ih =>
    have hlt : t < W - 1 := by omega
    have hne : t % W ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [List.replicate_succ, filterStateFrom, timestampOracle_output,
      timestampOracle_update, hne, hlt, decide_true, Bool.true_or, ↓reduceIte]
    rw [ih bf (t + 1) (by omega) (by omega) (by omega)]
    ext
    · rfl
    · dsimp; omega

/-- **Sharpness of the `+ 2` offset** (`main.tex:911-913`, `main.tex:975`):
For every window size `W ≥ 2`, there exist a stream `s` of length `W + 1`, a timestamp predictor
`P`, and a concrete 1-bit Bloom filter such that item `0` is undercounted by **exactly `2`**
within the sliding window of length `W` (once at the end of frame 0 and once at the start of
frame 1 after the Bloom filter flushes). Consequently, the `+ 2` query offset in Theorem 1 cannot
be reduced below `2`. -/
theorem lwcss_undercount_sharp {W : ℕ} (hW : 2 ≤ W) :
    let P := timestampOracle (fun (u : ℕ) (_ : ℕ) ↦ decide (u < W - 1))
    let hashes : Fin 1 → ℕ → Fin 1 := fun _ _ ↦ ⟨0, by omega⟩
    let s : List ℕ := List.replicate (W + 1) 0
    windowFreq W (filteredStream W P (bloomFilter hashes) s) (some 0) + 2 =
      windowFreq W s 0 := by
  intro P hashes s
  have hfreq_s : windowFreq W s 0 = W := by
    rw [windowFreq_eq_countP_drop]
    have hlen : s.length = W + 1 := List.length_replicate
    rw [hlen, show W + 1 - W = 1 by omega]
    have hdrop : (List.replicate (W + 1) (0 : ℕ)).drop 1 = List.replicate W 0 := by
      simp [List.replicate_succ]
    rw [hdrop, List.countP_replicate]
    simp
  rw [hfreq_s]
  have hs_eq : s = [0] ++ List.replicate (W - 2) 0 ++ [0, 0] := by
    have hlen : W + 1 = 1 + (W - 2) + 2 := by omega
    change List.replicate (W + 1) 0 =
      List.replicate 1 0 ++ List.replicate (W - 2) 0 ++ List.replicate 2 0
    rw [← List.replicate_add, ← List.replicate_add, hlen]
  have hfilt :
      filteredStream W P (bloomFilter hashes) s =
        List.replicate (W - 1) (some 0) ++ [none, none] := by
    unfold filteredStream
    rw [hs_eq, bloomFilter_empty]
    have hinit : P.init = 0 := timestampOracle_init _
    rw [hinit]
    have hstep0 :
        filteredStreamFrom W P (bloomFilter hashes) (BloomState.empty 1) 0 0
          ([0] ++ List.replicate (W - 2) 0 ++ [0, 0]) =
        some 0 :: filteredStreamFrom W P (bloomFilter hashes) (BloomState.empty 1) 1 1
          (List.replicate (W - 2) 0 ++ [0, 0]) := by
      have h0 : 0 < W - 1 := by omega
      simp [filteredStreamFrom, P, h0]
    rw [hstep0, filteredStreamFrom_append]
    have hmid := filteredStreamFrom_replicate_keep W (bloomFilter hashes)
      (BloomState.empty 1) (W - 2) 1 (by omega)
    have hst := filterStateFrom_replicate_keep W (bloomFilter hashes)
      (BloomState.empty 1) (W - 2) 1 (by omega) (by omega) (by omega)
    rw [hmid, hst]
    dsimp only
    have ht1 : 1 + (List.replicate (W - 2) (0 : ℕ)).length = W - 1 := by
      rw [List.length_replicate]; omega
    rw [ht1, show 1 + (W - 2) = W - 1 by omega]
    have hmod1 : (W - 1) % W ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hnot1 : ¬ (W - 1 < W - 1) := lt_irrefl _
    have hmod2 : (W - 1 + 1) % W = 0 := by
      rw [show W - 1 + 1 = W by omega, Nat.mod_self]
    have hnot2 : ¬ (W - 1 + 1 < W - 1) := by omega
    have hbf_empty : bloomContains hashes (BloomState.empty 1) 0 = false :=
      bloomContains_empty (by omega) hashes 0
    have htail :
        filteredStreamFrom W P (bloomFilter hashes) (BloomState.empty 1) (W - 1) (W - 1) [0, 0] =
          [none, none] := by
      simp only [filteredStreamFrom, P, timestampOracle_output, timestampOracle_update, hmod1,
        hnot1, hmod2, hnot2, bloomFilter_contains, bloomFilter_empty, hbf_empty, decide_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [htail]
    have hcons :
        some (0 : ℕ) :: (List.replicate (W - 2) (some 0) ++ [none, none]) =
          List.replicate (W - 1) (some 0) ++ [none, none] := by
      rw [← List.cons_append, ← List.replicate_succ, show W - 2 + 1 = W - 1 by omega]
    exact hcons
  rw [hfilt, windowFreq_eq_countP_drop]
  have hlen : (List.replicate (W - 1) (some (0 : ℕ)) ++ [none, none]).length = W + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  rw [hlen, show W + 1 - W = 1 by omega]
  have hdrop :
      (List.replicate (W - 1) (some (0 : ℕ)) ++ [none, none]).drop 1 =
        List.replicate (W - 2) (some 0) ++ [none, none] := by
    rw [show W - 1 = (W - 2) + 1 by omega, List.replicate_succ, List.cons_append,
      List.drop_succ_cons, List.drop_zero]
  rw [hdrop, List.countP_append, List.countP_replicate]
  simp only [decide_true, ↓reduceIte, List.countP_cons, reduceCtorEq, decide_false,
    Bool.false_eq_true, List.countP_nil, Nat.add_zero]
  omega

/-- Trivial no-op filter (always returns `false`), modeling LWCSS *without* a Bloom filter
(`main.tex:893-894`). -/
def noFilter (α : Type*) : MembershipFilter Unit α where
  empty := ()
  insert _ _ := ()
  contains _ _ := false

/-- **Necessity of the Bloom filter** (`main.tex:893-894`):
Without a Bloom filter (`noFilter`), an adversarial predictor that falsely marks a heavy item as
non-essential causes every occurrence of that item to be excluded from the underlying algorithm
`A`. Even when `A` is exact (`exactOptionWFrequency W`), LWCSS without a Bloom filter returns `2`
on a stream of `W` identical arrivals (true frequency `W`), violating Definition 1 for every
`W ≥ 3` and any `ε : ℝ` (with underestimation error `W - 2`, unbounded as `W → ∞`). -/
theorem noFilter_violates_wfrequency {W : ℕ} (hW : 3 ≤ W) (ε : ℝ) :
    let P := timestampOracle (fun (_ : ℕ) (_ : ℕ) ↦ false)
    ¬ SolvesWFrequency (lwcss W (exactOptionWFrequency W) P (noFilter ℕ)) W ε := by
  intro P hsol
  rw [solvesWFrequency_iff] at hsol
  have hrun := hsol (List.replicate W 0) 0
  rw [lwcss_run_eq, exactOptionWFrequency_run] at hrun
  have hfilt :
      ∀ (t k : ℕ),
        filteredStreamFrom W P (noFilter ℕ) () t t (List.replicate k 0) =
          List.replicate k none := by
    intro t k
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, filteredStreamFrom, P, timestampOracle_output,
        timestampOracle_update, noFilter, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact ih (t + 1)
  have hfs : filteredStream W P (noFilter ℕ) (List.replicate W 0) = List.replicate W none := by
    unfold filteredStream
    have hinit : P.init = 0 := timestampOracle_init _
    rw [hinit]
    exact hfilt 0 W
  have hfreq_filt : windowFreq W (filteredStream W P (noFilter ℕ) (List.replicate W 0))
      (some 0) = 0 := by
    rw [hfs, windowFreq_eq_countP_of_length_le (by simp), List.countP_replicate]
    simp
  have hfreq_orig : windowFreq W (List.replicate W 0) 0 = W := by
    rw [windowFreq_eq_countP_of_length_le (by simp), List.countP_replicate]
    simp
  rw [hfreq_filt, hfreq_orig, Nat.cast_zero] at hrun
  have hW_real : (3 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  linarith [hrun.1]

/-- **Single-occurrence filtering** (`main.tex:448-449`, `main.tex:884-887`):
Whenever an item `x` arriving at timestamp `t` (with prefix `s₁` of length `t`) is classified
non-essential by the oracle (`P.output o x = false`) and is not flagged positive in the current
frame's Bloom filter (`F.contains bf₀ x = false`), LWCSS excludes it (`none`) from the filtered
stream fed to the underlying sketch. In particular, under a true next-arrival predictor with no
prior Bloom-filter collision in the frame, single-occurrence items are omitted from the sketch. -/
theorem filteredStream_getElem_eq_none_of_predicted_nonEssential {β τ : Type*}
    (W : ℕ) (P : Cslib.Streaming.Algorithm τ α (α → Bool)) (F : MembershipFilter β α)
    (s₁ s₂ : List α) (x : α)
    (hpred : P.output (filterStateFrom W P F F.empty P.init 0 s₁).2 x = false)
    (hbf : F.contains
      (if s₁.length % W = 0 then F.empty else (filterStateFrom W P F F.empty P.init 0 s₁).1)
      x = false) :
    (filteredStream W P F (s₁ ++ x :: s₂))[s₁.length]'(by simp) = none := by
  have heq :
      filteredStream W P F (s₁ ++ x :: s₂) =
        filteredStreamFrom W P F F.empty P.init 0 s₁ ++
          none :: filteredStreamFrom W P F
            (F.insert (if s₁.length % W = 0 then F.empty
              else (filterStateFrom W P F F.empty P.init 0 s₁).1) x)
            (P.update (filterStateFrom W P F F.empty P.init 0 s₁).2 x)
            (s₁.length + 1) s₂ := by
    unfold filteredStream
    rw [filteredStreamFrom_append, Nat.zero_add]
    simp only [filteredStreamFrom, hpred, hbf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hlen : (filteredStreamFrom W P F F.empty P.init 0 s₁).length = s₁.length :=
    filteredStreamFrom_length W P F F.empty P.init 0 s₁
  rw [List.getElem_of_eq heq]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

end SupportingClaims

end Papers.arxiv_2409_11516
