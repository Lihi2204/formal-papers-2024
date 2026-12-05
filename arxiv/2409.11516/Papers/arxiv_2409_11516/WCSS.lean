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

public import Papers.arxiv_2409_11516.Robustness
public import Papers.arxiv_2409_11516.SpaceSaving
import Mathlib.Tactic.Linarith

/-!
# Concrete WCSS Instantiation and Intended-Domain Witnesses

This module formalizes the concrete **Window Compact Space-Saving (WCSS)** algorithm described in
Section 3 of *Learning-Augmented Frequency Estimation in Sliding Windows* (`arXiv:2409.11516`,
`main.tex:547-564`, following Ben Basat et al. 2016) on top of the per-frame Space-Saving
summary in `SpaceSaving.lean`, proves that WCSS solves $(W, \varepsilon)$-WFrequency on
frame-aligned `Option α` streams (and on ordinary `α`-streams), instantiates Theorem 1
(`theorem:allow_correctness`) end-to-end with concrete WCSS and a concrete hash-based Bloom
filter, and provides an unconditional non-degenerate joint-hypothesis witness.

## Main definitions

* `Papers.arxiv_2409_11516.WCSSMemory`, `Papers.arxiv_2409_11516.wcss`: Window Compact
  Space-Saving with `k` blocks of size `s` (window size `W = k * s`), resetting Space-Saving
  each frame and maintaining at most `k + 1` block overflow queues.
* `Papers.arxiv_2409_11516.witnessHashes`, `Papers.arxiv_2409_11516.witnessOracle`:
  non-degenerate concrete Bloom-filter hash family and imperfect predictor used in witnesses.

## Main results

* `Papers.arxiv_2409_11516.wcss_queues_le`: WCSS maintains at most `k + 1` active block queues
  at every step (`main.tex:559`).
* `Papers.arxiv_2409_11516.wcss_solves_option_wfrequency`: WCSS solves
  $(k s, \varepsilon)$-WFrequency on `Option α` streams whenever `4 / k ≤ ε`.
* `Papers.arxiv_2409_11516.wcss_solves_wfrequency`: WCSS solves $(k s, \varepsilon)$-WFrequency
  on ordinary `α`-streams whenever `4 / k ≤ ε` (`main.tex:548`).
* `Papers.arxiv_2409_11516.theorem_allow_correctness_wcss`: end-to-end instantiation of
  Theorem 1 (`main.tex:969-972`) pairing `lwcssBloom` with concrete `wcss k s`.
* `Papers.arxiv_2409_11516.bloomFilter_has_false_positive` and
  `Papers.arxiv_2409_11516.theorem_allow_correctness_nonvacuous`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2409_11516

/-! ### Arithmetic and list helpers -/

private theorem frame_offset_le {t W : ℕ} (hW : 0 < W) :
    t + 1 - t / W * W ≤ W := by
  have h1 : W * (t / W) + t % W = t := Nat.div_add_mod t W
  have h2 : t % W < W := Nat.mod_lt t hW
  rw [Nat.mul_comm] at h1
  omega

private theorem frame_offset_pos {t W : ℕ} :
    1 ≤ t + 1 - t / W * W := by
  have h1 : t / W * W ≤ t := Nat.div_mul_le_self t W
  omega

private theorem frame_prev_div {r W : ℕ} (hr : 0 < r) (hW : 0 < W) :
    (r * W - 1) / W = r - 1 := by
  have h1 : r * W - 1 = (r - 1) * W + (W - 1) := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : W ≤ r * W := Nat.le_mul_of_pos_left W hr
    omega
  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega : W - 1 < W),
    Nat.zero_add]

private theorem frame_same_div {t W : ℕ} (hW : 0 < W) (hne : t % W ≠ 0) :
    (t - 1) / W = t / W := by
  have h1 : W * (t / W) + t % W = t := Nat.div_add_mod t W
  have h2 : t % W < W := Nat.mod_lt t hW
  have hpos : 0 < t % W := Nat.pos_of_ne_zero hne
  have ht1 : t - 1 = (t % W - 1) + (t / W) * W := by
    rw [Nat.mul_comm] at h1
    omega
  rw [ht1, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega : t % W - 1 < W), Nat.zero_add]

private theorem flatten_take_tail {α : Type*} {L : List (List α)} (hne : L ≠ []) (j : ℕ) :
    (L.take (1 + j)).flatten = (L.take 1).flatten ++ (L.tail.take j).flatten := by
  cases L with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    rw [show 1 + j = j + 1 by omega, List.take_succ_cons, List.flatten_cons]
    simp

/-! ### Concrete WCSS algorithm (Section 3, `main.tex:547-564`) -/

section WCSS

variable {α : Type*} [DecidableEq α]

/-- Memory state of Window Compact Space-Saving (WCSS, Section 3, `main.tex:547-564`):
a per-frame Space-Saving instance `ss`, the remaining block overflow queues `prevBlocks` from the
previous frame, the completed block queues `curBlocks` and open block queue `curBlock` of the
current frame, and the total arrival count `stepCount`. -/
@[ext]
structure WCSSMemory (α : Type*) where
  /-- Current frame's Space-Saving summary (`k` counters, reset every `k * s` arrivals). -/
  ss : Multiset α
  /-- Active block overflow queues from the previous frame (`overflowsRecord` tail). -/
  prevBlocks : List (List α)
  /-- Completed block overflow queues from the current frame (`overflowsRecord` head). -/
  curBlocks : List (List α)
  /-- Overflow queue for the currently filling block of the current frame. -/
  curBlock : List α
  /-- Total arrivals processed so far. -/
  stepCount : ℕ

/-- Concrete **Window Compact Space-Saving (WCSS)** (`main.tex:547-564`, Ben Basat et al. 2016)
with `k` blocks of size `s` (window size `W = k * s`) operating on frame-aligned `Option α`
streams (`some a` updates Space-Saving and records overflows at multiples of `s`; `none` advances
the frame/block clock without inserting into Space-Saving). -/
noncomputable def wcss (k s : ℕ) :
    Cslib.Streaming.Algorithm (WCSSMemory α) (Option α) (α → ℝ) where
  init := ⟨0, [], [], [], 0⟩
  update st x :=
    let W := k * s
    let atNewFrame := st.stepCount % W = 0 ∧ 0 < st.stepCount
    let ss₀ := if atNewFrame then 0 else st.ss
    let prev₀ := if atNewFrame then st.curBlocks else st.prevBlocks
    let cur₀ := if atNewFrame then [] else st.curBlocks
    let blk₀ := if atNewFrame then [] else st.curBlock
    let pair := frameStep k s (ss₀, blk₀) x
    let t' := st.stepCount + 1
    if t' % s = 0 then
      ⟨pair.1, prev₀.tail, cur₀ ++ [pair.2], [], t'⟩
    else
      ⟨pair.1, prev₀, cur₀, pair.2, t'⟩
  output st i :=
    let prevOvs := countItem st.prevBlocks.flatten i
    if st.prevBlocks.isEmpty then
      (ssQuery k st.ss i : ℝ)
    else
      (((prevOvs + 1) * s + ssQuery k st.ss i : ℕ) : ℝ)

private theorem wcss_update_stepCount (k s : ℕ) (st : WCSSMemory α) (x : Option α) :
    ((wcss k s).update st x).stepCount = st.stepCount + 1 := by
  dsimp only [wcss]
  by_cases h : (st.stepCount + 1) % s = 0
  · simp [h]
  · simp [h]

private theorem wcss_update_of_atNewFrame (k s : ℕ) (st : WCSSMemory α) (x : Option α)
    (h : st.stepCount % (k * s) = 0 ∧ 0 < st.stepCount) :
    (wcss k s).update st x =
      if (st.stepCount + 1) % s = 0 then
        ⟨(frameStep k s (0, []) x).1, st.curBlocks.tail, [(frameStep k s (0, []) x).2], [],
          st.stepCount + 1⟩
      else
        ⟨(frameStep k s (0, []) x).1, st.curBlocks, [], (frameStep k s (0, []) x).2,
          st.stepCount + 1⟩ := by
  dsimp only [wcss]
  simp only [h, and_self, ↓reduceIte, List.nil_append]

private theorem wcss_update_of_not_atNewFrame (k s : ℕ) (st : WCSSMemory α) (x : Option α)
    (h : ¬ (st.stepCount % (k * s) = 0 ∧ 0 < st.stepCount)) :
    (wcss k s).update st x =
      if (st.stepCount + 1) % s = 0 then
        ⟨(frameStep k s (st.ss, st.curBlock) x).1, st.prevBlocks.tail,
          st.curBlocks ++ [(frameStep k s (st.ss, st.curBlock) x).2], [], st.stepCount + 1⟩
      else
        ⟨(frameStep k s (st.ss, st.curBlock) x).1, st.prevBlocks, st.curBlocks,
          (frameStep k s (st.ss, st.curBlock) x).2, st.stepCount + 1⟩ := by
  dsimp only [wcss]
  simp only [h, ↓reduceIte]

/-- Invariant for nonempty streams linking `WCSSMemory` to single-frame `frameRun` traces. -/
private structure NonemptyWCSSInv (k s : ℕ) (st : WCSSMemory α)
    (stream : List (Option α)) : Prop where
  ss_eq : st.ss = (frameRun k s (stream.drop ((stream.length - 1) / (k * s) * (k * s)))).1
  curBlocks_len :
    st.curBlocks.length = (stream.length - (stream.length - 1) / (k * s) * (k * s)) / s
  cur_flat :
    st.curBlocks.flatten ++ st.curBlock =
      (frameRun k s (stream.drop ((stream.length - 1) / (k * s) * (k * s)))).2
  curBlock_empty_of_mod :
    (stream.length - (stream.length - 1) / (k * s) * (k * s)) % s = 0 → st.curBlock = []
  curBlocks_take :
    ∀ j ≤ (stream.length - (stream.length - 1) / (k * s) * (k * s)) / s,
      (st.curBlocks.take j).flatten =
        (frameRun k s ((stream.drop ((stream.length - 1) / (k * s) * (k * s))).take (j * s))).2
  prevBlocks_r0 : (stream.length - 1) / (k * s) = 0 → st.prevBlocks = []
  prevBlocks_len :
    0 < (stream.length - 1) / (k * s) →
      st.prevBlocks.length =
        k - (stream.length - (stream.length - 1) / (k * s) * (k * s)) / s
  prevBlocks_take :
    0 < (stream.length - 1) / (k * s) →
      let W := k * s
      let r := (stream.length - 1) / W
      let b := (stream.length - r * W) / s
      let prevFrame := (stream.drop ((r - 1) * W)).take W
      ∀ j ≤ k - b,
        (frameRun k s (prevFrame.take ((b + j) * s))).2 =
          (frameRun k s (prevFrame.take (b * s))).2 ++ (st.prevBlocks.take j).flatten

/-- Full invariant for `(wcss k s).state stream`. -/
private structure WCSSInv (k s : ℕ) (st : WCSSMemory α) (stream : List (Option α)) : Prop where
  step_eq : st.stepCount = stream.length
  empty_case : stream.length = 0 →
    st.ss = 0 ∧ st.prevBlocks = [] ∧ st.curBlocks = [] ∧ st.curBlock = []
  nonempty_case : 0 < stream.length → NonemptyWCSSInv k s st stream

private theorem wcssInv_step_newFrame {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    {stream : List (Option α)} {st : WCSSMemory α} (ih : WCSSInv k s st stream)
    (hnew : stream.length % (k * s) = 0) (x : Option α) :
    NonemptyWCSSInv k s ((wcss k s).update st x) (stream ++ [x]) := by
  set W := k * s
  have hW : 0 < W := Nat.mul_pos hk hs
  set t := stream.length
  set r' := t / W
  have ht_eq : st.stepCount = t := ih.step_eq
  have ht_rW : t = r' * W := by
    have hdiv : W * r' + t % W = t := Nat.div_add_mod t W
    rw [Nat.mul_comm, hnew, Nat.add_zero] at hdiv
    exact hdiv.symm
  have hr'_eq : ((stream ++ [x]).length - 1) / W = r' := by simp [r', t]
  have hm'_eq : (stream ++ [x]).length - r' * W = 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hcurFrame : (stream ++ [x]).drop (r' * W) = [x] := by
    rw [← ht_rW, List.drop_append_of_le_length le_rfl]
    simp
  have ht1_mod : (t + 1) % s = 1 % s := by
    have ht_mul : t = (r' * k) * s := by rw [ht_rW]; exact (Nat.mul_assoc r' k s).symm
    rw [ht_mul, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  -- Unify `t = 0` and `t > 0` into one exact formula for `(wcss k s).update st x`
  set prev₀ : List (List α) := if 0 < t then st.curBlocks else []
  have hupd_eq :
      (wcss k s).update st x =
        if (t + 1) % s = 0 then
          ⟨(frameStep k s (0, []) x).1, prev₀.tail, [(frameStep k s (0, []) x).2], [], t + 1⟩
        else
          ⟨(frameStep k s (0, []) x).1, prev₀, [], (frameStep k s (0, []) x).2, t + 1⟩ := by
    by_cases ht0 : t = 0
    · obtain ⟨hss0, hp0, hc0, hb0⟩ := ih.empty_case ht0
      have hnot : ¬ (st.stepCount % W = 0 ∧ 0 < st.stepCount) := by omega
      rw [wcss_update_of_not_atNewFrame k s st x hnot]
      simp only [ht_eq, ht0, lt_self_iff_false, ↓reduceIte, prev₀, hss0, hp0, hc0, hb0,
        List.nil_append]
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      have hat : st.stepCount % W = 0 ∧ 0 < st.stepCount := ⟨by rwa [ht_eq], by omega⟩
      rw [wcss_update_of_atNewFrame k s st x hat]
      simp only [ht_eq, htpos, ↓reduceIte, prev₀]
  have hprev0_r0 : r' = 0 → prev₀ = [] := by
    intro hr0
    have ht0 : t = 0 := by rw [ht_rW, hr0, Nat.zero_mul]
    simp [prev₀, ht0]
  have hprev0_rpos : 0 < r' →
      let prevFrame := ((stream ++ [x]).drop ((r' - 1) * W)).take W
      prev₀ = st.curBlocks ∧
      st.curBlocks.length = k ∧
      ∀ j ≤ k, (frameRun k s (prevFrame.take (j * s))).2 = (st.curBlocks.take j).flatten := by
    intro hrpos
    have htpos : 0 < t := by rw [ht_rW]; exact Nat.mul_pos hrpos hW
    have hprev := ih.nonempty_case htpos
    have hprev_r : (t - 1) / W = r' - 1 := by rw [ht_rW]; exact frame_prev_div hrpos hW
    have hprev_m : t - (r' - 1) * W = W := by
      rw [ht_rW, Nat.sub_mul, Nat.one_mul]
      have : W ≤ r' * W := Nat.le_mul_of_pos_left W hrpos
      omega
    have hprev_b : (t - (r' - 1) * W) / s = k := by
      rw [hprev_m]; exact Nat.mul_div_cancel k hs
    have hprevFrame_eq :
        ((stream ++ [x]).drop ((r' - 1) * W)).take W = stream.drop ((r' - 1) * W) := by
      have hle : (r' - 1) * W ≤ t := by omega
      rw [List.drop_append_of_le_length hle]
      have hdrop_len : (stream.drop ((r' - 1) * W)).length = W := by
        rw [List.length_drop]; exact hprev_m
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    refine ⟨by simp [prev₀, htpos], ?_, ?_⟩
    · have hlen := hprev.curBlocks_len
      change st.curBlocks.length = (t - (t - 1) / W * W) / s at hlen
      rw [hprev_r, hprev_b] at hlen
      exact hlen
    · intro j hj
      rw [hprevFrame_eq]
      have htk := hprev.curBlocks_take
      change ∀ j ≤ (t - (t - 1) / W * W) / s,
        (st.curBlocks.take j).flatten =
          (frameRun k s ((stream.drop ((t - 1) / W * W)).take (j * s))).2 at htk
      rw [hprev_r, hprev_b] at htk
      exact (htk j hj).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ss_eq
    rw [hr'_eq, hcurFrame, hupd_eq, frameRun_singleton]
    split_ifs <;> rfl
  · -- curBlocks_len
    rw [hr'_eq, hm'_eq, hupd_eq]
    by_cases hs1 : s = 1
    · subst hs1; simp [Nat.mod_one]
    · have h1m : (t + 1) % s ≠ 0 := by rw [ht1_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have h1d : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
      simp [h1m, h1d]
  · -- cur_flat
    rw [hr'_eq, hcurFrame, hupd_eq, frameRun_singleton]
    split_ifs <;> simp
  · -- curBlock_empty_of_mod
    rw [hr'_eq, hm'_eq, hupd_eq]
    intro hmod1
    have hs1 : s = 1 := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega : 1 < s)] at hmod1
      omega
    subst hs1; simp [Nat.mod_one]
  · -- curBlocks_take
    rw [hr'_eq, hm'_eq, hcurFrame, hupd_eq]
    intro j hj
    by_cases hs1 : s = 1
    · subst hs1
      simp only [Nat.mod_one, ↓reduceIte, Nat.div_one, Nat.mul_one] at hj ⊢
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp
      · simp [frameRun_singleton]
    · have h1m : (t + 1) % s ≠ 0 := by rw [ht1_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have h1d : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h1m, ↓reduceIte, h1d] at hj ⊢
      have hj0 : j = 0 := by omega
      subst hj0; simp
  · -- prevBlocks_r0
    rw [hr'_eq, hupd_eq]
    intro hr0
    have hp0 : prev₀ = [] := hprev0_r0 hr0
    split_ifs <;> simp [hp0]
  · -- prevBlocks_len
    rw [hr'_eq, hm'_eq, hupd_eq]
    intro hrpos
    obtain ⟨hp_eq, hp_len, _⟩ := hprev0_rpos hrpos
    by_cases hs1 : s = 1
    · subst hs1; simp [Nat.mod_one, hp_eq, hp_len]
    · have h1m : (t + 1) % s ≠ 0 := by rw [ht1_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have h1d : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
      simp [h1m, h1d, hp_eq, hp_len]
  · -- prevBlocks_take
    intro hrpos
    dsimp only
    rw [hr'_eq, hm'_eq, hupd_eq]
    rw [hr'_eq] at hrpos
    obtain ⟨hp_eq, hp_len, hp_take⟩ := hprev0_rpos hrpos
    intro j hj
    by_cases hs1 : s = 1
    · subst hs1
      simp only [Nat.mod_one, ↓reduceIte, Nat.div_one, hp_eq] at hj ⊢
      have hne : st.curBlocks ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h1 := hp_take 1 (by omega)
      have h1j := hp_take (1 + j) (by omega)
      rw [h1j, flatten_take_tail hne j, ← h1]
    · have h1m : (t + 1) % s ≠ 0 := by rw [ht1_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have h1d : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h1m, ↓reduceIte, h1d, Nat.zero_add, Nat.zero_mul, List.take_zero, frameRun_nil,
        List.nil_append, hp_eq] at hj ⊢
      exact hp_take j (by omega)

private theorem wcssInv_step_sameFrame {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    {stream : List (Option α)} {st : WCSSMemory α} (ih : WCSSInv k s st stream)
    (hne : stream.length % (k * s) ≠ 0) (x : Option α) :
    NonemptyWCSSInv k s ((wcss k s).update st x) (stream ++ [x]) := by
  set W := k * s
  have hW : 0 < W := Nat.mul_pos hk hs
  set t := stream.length
  have htpos : 0 < t := Nat.pos_of_ne_zero (fun ht0 ↦ hne (by simp [ht0]))
  have hprev := ih.nonempty_case htpos
  have ht_eq : st.stepCount = t := ih.step_eq
  set r := t / W
  have hr_old : (t - 1) / W = r := frame_same_div hW hne
  have hr_new : ((stream ++ [x]).length - 1) / W = r := by simp [r, t]
  set m := t - r * W
  set m' := t + 1 - r * W
  set b := m / s
  set b' := m' / s
  have hrW_le : r * W ≤ t := Nat.div_mul_le_self t W
  have hm_eq : m' = m + 1 := by dsimp only [m, m']; omega
  have hm_lt : m < W := by
    have hdiv : W * r + t % W = t := Nat.div_add_mod t W
    have hmod := Nat.mod_lt t hW
    rw [Nat.mul_comm] at hdiv
    dsimp only [m]; omega
  have hb_lt : b < k := by
    have : m < s * k := by rw [Nat.mul_comm]; exact hm_lt
    exact Nat.div_lt_of_lt_mul this
  have hm'_eq_len : (stream ++ [x]).length - r * W = m' := by simp [m', t]
  have hcur_append : (stream ++ [x]).drop (r * W) = stream.drop (r * W) ++ [x] :=
    List.drop_append_of_le_length hrW_le
  have hcur_len : (stream.drop (r * W)).length = m := List.length_drop
  -- Extract named hypotheses from `hprev` with `hr_old` rewritten
  have hss_eq : st.ss = (frameRun k s (stream.drop (r * W))).1 := by
    have h := hprev.ss_eq; rwa [hr_old] at h
  have hcurBlocks_len : st.curBlocks.length = b := by
    have h := hprev.curBlocks_len; rwa [hr_old] at h
  have hcur_flat : st.curBlocks.flatten ++ st.curBlock =
      (frameRun k s (stream.drop (r * W))).2 := by
    have h := hprev.cur_flat; rwa [hr_old] at h
  have hcur_take : ∀ j ≤ b, (st.curBlocks.take j).flatten =
      (frameRun k s ((stream.drop (r * W)).take (j * s))).2 := by
    have h := hprev.curBlocks_take; rwa [hr_old] at h
  have hprev_r0 : r = 0 → st.prevBlocks = [] := by
    have h := hprev.prevBlocks_r0; rwa [hr_old] at h
  have hprev_len : 0 < r → st.prevBlocks.length = k - b := by
    have h := hprev.prevBlocks_len; rwa [hr_old] at h
  have hprev_take : 0 < r →
      ∀ j ≤ k - b,
        (frameRun k s (((stream.drop ((r - 1) * W)).take W).take ((b + j) * s))).2 =
          (frameRun k s (((stream.drop ((r - 1) * W)).take W).take (b * s))).2 ++
            (st.prevBlocks.take j).flatten := by
    intro hrpos j hj
    have h := hprev.prevBlocks_take (by rwa [hr_old])
    dsimp only at h
    rw [hr_old] at h
    exact h j hj
  have hprevFrame_same : 0 < r →
      ((stream ++ [x]).drop ((r - 1) * W)).take W = (stream.drop ((r - 1) * W)).take W := by
    intro hrpos
    have hsub_W : (r - 1) * W + W = r * W := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : W ≤ r * W := Nat.le_mul_of_pos_left W hrpos
      omega
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hmod_eq : (t + 1) % s = m' % s := by
    have ht1 : t + 1 = m' + (r * k) * s := by
      have hrks : (r * k) * s = r * W := Nat.mul_assoc r k s
      dsimp only [m']; omega
    rw [ht1, Nat.add_mul_mod_self_right]
  have hb'_eq : b' = b + if m' % s = 0 then 1 else 0 := by
    dsimp only [b', b]
    rw [hm_eq]
    exact div_succ_eq hs
  have hpair_ss :
      (frameStep k s (st.ss, st.curBlock) x).1 =
        (frameStep k s (frameRun k s (stream.drop (r * W))) x).1 := by
    cases x with
    | none => simpa using hss_eq
    | some a => simp [hss_eq]
  have hpair_flat :
      st.curBlocks.flatten ++ (frameStep k s (st.ss, st.curBlock) x).2 =
        (frameStep k s (frameRun k s (stream.drop (r * W))) x).2 := by
    cases x with
    | none => simpa using hcur_flat
    | some a =>
      simp only [frameStep_some, ← hss_eq]
      split_ifs
      · rw [← List.append_assoc, hcur_flat]
      · exact hcur_flat
  have hnot_new : ¬ (st.stepCount % W = 0 ∧ 0 < st.stepCount) := by
    rw [ht_eq]; exact fun h ↦ hne h.1
  have hupd_eq :
      (wcss k s).update st x =
        if (t + 1) % s = 0 then
          ⟨(frameStep k s (st.ss, st.curBlock) x).1, st.prevBlocks.tail,
            st.curBlocks ++ [(frameStep k s (st.ss, st.curBlock) x).2], [], t + 1⟩
        else
          ⟨(frameStep k s (st.ss, st.curBlock) x).1, st.prevBlocks, st.curBlocks,
            (frameStep k s (st.ss, st.curBlock) x).2, t + 1⟩ := by
    rw [wcss_update_of_not_atNewFrame k s st x hnot_new, ht_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ss_eq
    rw [hr_new, hcur_append, frameRun_append_singleton, hupd_eq]
    split_ifs <;> exact hpair_ss
  · -- curBlocks_len
    rw [hr_new, hm'_eq_len, hupd_eq]
    by_cases hclose : (t + 1) % s = 0
    · have hm'_mod : m' % s = 0 := hmod_eq.symm.trans hclose
      have hb'_succ : b' = b + 1 := by rw [hb'_eq, hm'_mod]; simp
      simp only [hclose, ↓reduceIte, List.length_append, List.length_singleton, hcurBlocks_len]
      exact hb'_succ.symm
    · have hm'_mod : m' % s ≠ 0 := fun h ↦ hclose (hmod_eq.trans h)
      have hb'_same : b' = b := by rw [hb'_eq]; simp [hm'_mod]
      simp only [hclose, ↓reduceIte, hcurBlocks_len]
      exact hb'_same.symm
  · -- cur_flat
    rw [hr_new, hcur_append, frameRun_append_singleton, hupd_eq]
    split_ifs
    · simp only [List.flatten_append, List.flatten_singleton, List.append_nil]
      exact hpair_flat
    · exact hpair_flat
  · -- curBlock_empty_of_mod
    rw [hr_new, hm'_eq_len, hupd_eq]
    intro hm'_mod
    have hclose : (t + 1) % s = 0 := hmod_eq.trans hm'_mod
    simp [hclose]
  · -- curBlocks_take
    rw [hr_new, hm'_eq_len, hcur_append, hupd_eq]
    intro j hj
    by_cases hclose : (t + 1) % s = 0
    · have hm'_mod : m' % s = 0 := hmod_eq.symm.trans hclose
      have hb'_succ : b' = b + 1 := by rw [hb'_eq, hm'_mod]; simp
      simp only [hclose, ↓reduceIte]
      have hj_le : j ≤ b + 1 := by change j ≤ b' at hj; omega
      by_cases hjb : j ≤ b
      · rw [List.take_append_of_le_length (by omega)]
        have hjs_le : j * s ≤ m := by
          have : b * s ≤ m := Nat.div_mul_le_self m s
          exact (Nat.mul_le_mul_right s hjb).trans this
        rw [List.take_append_of_le_length (by rw [hcur_len]; exact hjs_le)]
        exact hcur_take j hjb
      · have hjeq : j = b + 1 := by omega
        subst hjeq
        have hjs_eq : (b + 1) * s = m' := by
          have hdiv : s * b' + m' % s = m' := Nat.div_add_mod m' s
          rw [hb'_succ, hm'_mod, Nat.add_zero, Nat.mul_comm] at hdiv
          exact hdiv
        have htake_all : (stream.drop (r * W) ++ [x]).take ((b + 1) * s) =
            stream.drop (r * W) ++ [x] := by
          rw [List.take_of_length_le]
          simp only [List.length_append, hcur_len, List.length_singleton]
          omega
        rw [htake_all, frameRun_append_singleton,
          List.take_of_length_le (by simp [hcurBlocks_len]),
          List.flatten_append, List.flatten_singleton]
        exact hpair_flat
    · have hm'_mod : m' % s ≠ 0 := fun h ↦ hclose (hmod_eq.trans h)
      have hb'_same : b' = b := by rw [hb'_eq]; simp [hm'_mod]
      simp only [hclose, ↓reduceIte]
      have hjb : j ≤ b := by change j ≤ b' at hj; omega
      have hjs_le : j * s ≤ m := by
        have : b * s ≤ m := Nat.div_mul_le_self m s
        exact (Nat.mul_le_mul_right s hjb).trans this
      rw [List.take_append_of_le_length (by rw [hcur_len]; exact hjs_le)]
      exact hcur_take j hjb
  · -- prevBlocks_r0
    rw [hr_new, hupd_eq]
    intro hr0
    split_ifs <;> simp [hprev_r0 hr0]
  · -- prevBlocks_len
    rw [hr_new, hm'_eq_len, hupd_eq]
    intro hrpos
    have hplen := hprev_len hrpos
    by_cases hclose : (t + 1) % s = 0
    · have hm'_mod : m' % s = 0 := hmod_eq.symm.trans hclose
      have hb'_succ : b' = b + 1 := by rw [hb'_eq, hm'_mod]; simp
      simp only [hclose, ↓reduceIte, List.length_tail, hplen]
      change k - b - 1 = k - b'
      omega
    · have hm'_mod : m' % s ≠ 0 := fun h ↦ hclose (hmod_eq.trans h)
      have hb'_same : b' = b := by rw [hb'_eq]; simp [hm'_mod]
      simp only [hclose, ↓reduceIte, hplen]
      change k - b = k - b'
      omega
  · -- prevBlocks_take
    intro hrpos
    dsimp only
    rw [hr_new] at hrpos
    rw [hr_new, hm'_eq_len, hupd_eq, hprevFrame_same hrpos]
    have hplen := hprev_len hrpos
    have hptake := hprev_take hrpos
    intro j hj
    by_cases hclose : (t + 1) % s = 0
    · have hm'_mod : m' % s = 0 := hmod_eq.symm.trans hclose
      have hb'_succ : b' = b + 1 := by rw [hb'_eq, hm'_mod]; simp
      simp only [hclose, ↓reduceIte]
      have hj_le : j ≤ k - (b + 1) := by change j ≤ k - b' at hj; omega
      have hne_prev : st.prevBlocks ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h1 := hptake 1 (by omega)
      have h1j := hptake (1 + j) (by omega)
      have hb_rw : m' / s + j = b + (1 + j) := by change b' + j = b + (1 + j); omega
      have hb_rw1 : m' / s = b + 1 := hb'_succ
      rw [hb_rw, h1j, flatten_take_tail hne_prev j, ← List.append_assoc, ← h1, ← hb_rw1]
    · have hm'_mod : m' % s ≠ 0 := fun h ↦ hclose (hmod_eq.trans h)
      have hb'_same : b' = b := by rw [hb'_eq]; simp [hm'_mod]
      simp only [hclose, ↓reduceIte]
      have hb_eq : m' / s = b := hb'_same
      rw [hb_eq]
      exact hptake j (by change j ≤ k - b' at hj; omega)

private theorem wcssInv_state {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (stream : List (Option α)) :
    WCSSInv k s ((wcss k s).state stream) stream := by
  induction stream using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ by simp at h⟩
  | append_singleton stream x ih =>
    rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
      Cslib.Streaming.Algorithm.stateFrom_nil]
    have hstep : ((wcss k s).update ((wcss k s).state stream) x).stepCount =
        (stream ++ [x]).length := by
      rw [wcss_update_stepCount, ih.step_eq]
      simp
    refine ⟨hstep, fun h0 ↦ by simp at h0, fun _ ↦ ?_⟩
    by_cases hnew : stream.length % (k * s) = 0
    · exact wcssInv_step_newFrame hk hs ih hnew x
    · exact wcssInv_step_sameFrame hk hs ih hnew x

/-- **Queue bound for WCSS** (`main.tex:559`):
`overflowsRecord` maintains at most `k + 1` active block queues at every step. -/
theorem wcss_queues_le {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (stream : List (Option α)) :
    let st := (wcss k s).state stream
    st.prevBlocks.length + st.curBlocks.length + (if st.curBlock.isEmpty then 0 else 1) ≤
      k + 1 := by
  have hinv := wcssInv_state hk hs stream
  by_cases h0 : stream.length = 0
  · obtain ⟨_, hp, hc, hb⟩ := hinv.empty_case h0
    simp [hp, hc, hb]
  · have h := hinv.nonempty_case (Nat.pos_of_ne_zero h0)
    set W := k * s
    have hW : 0 < W := Nat.mul_pos hk hs
    set r := (stream.length - 1) / W
    set m := stream.length - r * W
    set b := m / s
    have hm_le : m ≤ W := by
      have := frame_offset_le (t := stream.length - 1) hW
      have hpos : 0 < stream.length := Nat.pos_of_ne_zero h0
      have heq : stream.length - 1 + 1 = stream.length := by omega
      rwa [heq] at this
    have hb_le : b ≤ k :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self m s).trans hm_le) hs
    have hclen : ((wcss k s).state stream).curBlocks.length = b := h.curBlocks_len
    dsimp only
    by_cases hr0 : r = 0
    · have hpnil : ((wcss k s).state stream).prevBlocks = [] := h.prevBlocks_r0 hr0
      rw [hpnil, List.length_nil, hclen]
      split_ifs <;> omega
    · have hplen : ((wcss k s).state stream).prevBlocks.length = k - b :=
        h.prevBlocks_len (Nat.pos_of_ne_zero hr0)
      rw [hplen, hclen]
      split_ifs <;> omega

/-- **Correctness of concrete WCSS on frame-aligned `Option α` streams** (`main.tex:548-561`,
Ben Basat et al. 2016):
For `k > 0` blocks of size `s > 0` (window size `W = k * s`), the WCSS estimate on any `Option α`
stream lies in `[f_i^W, f_i^W + 4s]`. Consequently, whenever `4 / k ≤ ε`, `wcss k s` solves
`SolvesOptionWFrequency (wcss k s) (k * s) ε`. -/
theorem wcss_solves_option_wfrequency {k s : ℕ} (hk : 0 < k) (hs : 0 < s) {ε : ℝ}
    (hε : 4 / (k : ℝ) ≤ ε) :
    SolvesOptionWFrequency (wcss (α := α) k s) (k * s) ε := by
  rw [solvesOptionWFrequency_iff]
  intro stream i
  set W := k * s
  have hW : 0 < W := Nat.mul_pos hk hs
  have h4s_le : (4 * s : ℝ) ≤ (W : ℝ) * ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h4 : (4 : ℝ) ≤ ε * (k : ℝ) := (div_le_iff₀ hk_pos).1 hε
    have hW_cast : (W : ℝ) = (k : ℝ) * (s : ℝ) := by exact_mod_cast (rfl : W = k * s)
    rw [hW_cast]
    nlinarith
  suffices hnat :
      (windowFreq W stream (some i) : ℝ) ≤ (wcss k s).run stream i ∧
        (wcss k s).run stream i ≤ (windowFreq W stream (some i) : ℝ) + (4 * s : ℝ) by
    exact ⟨hnat.1, hnat.2.trans (by linarith)⟩
  by_cases h0 : stream.length = 0
  · have hnil : stream = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [windowFreq_nil, Nat.cast_zero, Cslib.Streaming.Algorithm.run,
      Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil, wcss,
      List.isEmpty_nil, ↓reduceIte, ssQuery_zero hk]
    exact ⟨le_rfl, by positivity⟩
  · have hpos := Nat.pos_of_ne_zero h0
    have h := (wcssInv_state hk hs stream).nonempty_case hpos
    set st := (wcss k s).state stream
    set r := (stream.length - 1) / W
    set m := stream.length - r * W
    set b := m / s
    set curFrame := stream.drop (r * W)
    have hcur_len : curFrame.length = m := List.length_drop
    have hm_le : m ≤ W := by
      have := frame_offset_le (t := stream.length - 1) hW
      have heq : stream.length - 1 + 1 = stream.length := by omega
      rwa [heq] at this
    have hm_pos : 1 ≤ m := by
      have := frame_offset_pos (t := stream.length - 1) (W := W)
      have heq : stream.length - 1 + 1 = stream.length := by omega
      rwa [heq] at this
    have hcurInv := frameInv_of_length_le hk hs curFrame (by rw [hcur_len]; exact hm_le)
    have hss_eq : st.ss = (frameRun k s curFrame).1 := h.ss_eq
    have hcur_lo : countSome curFrame i ≤ ssQuery k st.ss i := by
      rw [hss_eq, ← count_someMultiset]
      exact hcurInv.ssInv.count_le_query i
    have hcur_hi : ssQuery k st.ss i ≤ countSome curFrame i + ssMinCount k st.ss := by
      rw [hss_eq, ← count_someMultiset]
      exact hcurInv.ssInv.query_le_add_min i
    have hmin_le_s : ssMinCount k st.ss ≤ s := by
      rw [hss_eq]
      have hmul := mul_ssMinCount_le_card hcurInv.ssInv.card_toFinset_le
      have hcard : Multiset.card (frameRun k s curFrame).1 ≤ k * s := by
        rw [hcurInv.ssInv.card_eq]
        exact (card_someMultiset_le curFrame).trans (by rw [hcur_len]; exact hm_le)
      exact Nat.le_of_mul_le_mul_left (hmul.trans hcard) hk
    change (windowFreq W stream (some i) : ℝ) ≤ (wcss k s).output st i ∧
      (wcss k s).output st i ≤ (windowFreq W stream (some i) : ℝ) + (4 * s : ℝ)
    dsimp only [wcss]
    by_cases hempty : st.prevBlocks.isEmpty
    · simp only [hempty, ↓reduceIte]
      have hwin_eq : stream.drop (stream.length - W) = curFrame := by
        have hprev_nil : st.prevBlocks = [] := List.isEmpty_iff.1 hempty
        by_cases hr0 : r = 0
        · have hle : stream.length ≤ W := by
            have hm' : stream.length - r * W ≤ W := hm_le
            rw [hr0, Nat.zero_mul, Nat.sub_zero] at hm'
            exact hm'
          simp [curFrame, hr0, Nat.sub_eq_zero_of_le hle]
        · have hlen_p : st.prevBlocks.length = k - b :=
            h.prevBlocks_len (Nat.pos_of_ne_zero hr0)
          rw [hprev_nil, List.length_nil] at hlen_p
          have hb_le : b ≤ k :=
            Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self m s).trans hm_le) hs
          have hbk : b = k := by omega
          have hmW : m = W := by
            have : k * s ≤ m := by rw [← hbk]; exact Nat.div_mul_le_self m s
            omega
          have hsub : stream.length - W = r * W := by omega
          simp [curFrame, hsub]
      have hfreq_eq : windowFreq W stream (some i) = countSome curFrame i := by
        rw [windowFreq_eq_countP_drop, hwin_eq, countSome_eq_countP]
      rw [hfreq_eq]
      have hhi_nat : ssQuery k st.ss i ≤ countSome curFrame i + 4 * s := by omega
      exact ⟨by exact_mod_cast hcur_lo, by exact_mod_cast hhi_nat⟩
    · simp only [hempty]
      have hrpos : 0 < r := by
        by_contra hr0
        have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
        have hp_nil := h.prevBlocks_r0 hr0'
        simp [hp_nil] at hempty
      have hp_len : st.prevBlocks.length = k - b := h.prevBlocks_len hrpos
      have hp_take := h.prevBlocks_take hrpos
      have hb_lt : b < k := by
        have hp_ne : st.prevBlocks ≠ [] := fun hn ↦ by simp [hn] at hempty
        have : 0 < st.prevBlocks.length := List.length_pos_of_ne_nil hp_ne
        omega
      have hm_lt : m < W := by
        have h1 : s * b + m % s = m := Nat.div_add_mod m s
        have h2 : m % s < s := Nat.mod_lt m hs
        have h3 : s * (b + 1) ≤ s * k := Nat.mul_le_mul_left s hb_lt
        rw [Nat.mul_add, Nat.mul_one] at h3
        have h4 : s * k = W := Nat.mul_comm s k
        omega
      have hmin_lt_s : ssMinCount k st.ss < s := by
        rw [hss_eq]
        have hmul := mul_ssMinCount_le_card hcurInv.ssInv.card_toFinset_le
        have hcard : Multiset.card (frameRun k s curFrame).1 < k * s := by
          rw [hcurInv.ssInv.card_eq]
          exact (card_someMultiset_le curFrame).trans_lt (by rw [hcur_len]; exact hm_lt)
        by_contra hge
        have : k * s ≤ k * ssMinCount k (frameRun k s curFrame).1 :=
          Nat.mul_le_mul_left k (by omega)
        omega
      set prevFrame := (stream.drop ((r - 1) * W)).take W
      have hsub_W : (r - 1) * W + W = r * W := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : W ≤ r * W := Nat.le_mul_of_pos_left W hrpos
        omega
      have hprev_len : prevFrame.length = W := by
        rw [List.length_take, List.length_drop]
        omega
      have hsplit_win : stream.drop (stream.length - W) = prevFrame.drop m ++ curFrame := by
        have hidx1 : (r - 1) * W + m = stream.length - W := by omega
        have htake_drop :
            prevFrame.drop m = (stream.drop (stream.length - W)).take (W - m) := by
          dsimp only [prevFrame]
          rw [List.drop_take, List.drop_drop, hidx1]
        have hdrop_drop : curFrame = (stream.drop (stream.length - W)).drop (W - m) := by
          dsimp only [curFrame]
          rw [List.drop_drop]
          congr 1
          omega
        rw [htake_drop, hdrop_drop, List.take_append_drop]
      have hfreq_split :
          windowFreq W stream (some i) = countSome (prevFrame.drop m) i + countSome curFrame i := by
        rw [windowFreq_eq_countP_drop, hsplit_win, ← countSome_eq_countP, countSome_append]
      have hbs_le_m : b * s ≤ m := Nat.div_mul_le_self m s
      have hm_sub_bs : m - b * s < s := by
        have hdiv : s * b + m % s = m := Nat.div_add_mod m s
        have hmod : m % s < s := Nat.mod_lt m hs
        rw [Nat.mul_comm] at hdiv
        omega
      have hblk_split :
          prevFrame.drop (b * s) =
            (prevFrame.drop (b * s)).take (m - b * s) ++ prevFrame.drop m := by
        have := (List.take_append_drop (m - b * s) (prevFrame.drop (b * s))).symm
        rwa [List.drop_drop, show b * s + (m - b * s) = m by omega] at this
      have hpartial_le : countSome ((prevFrame.drop (b * s)).take (m - b * s)) i ≤ s - 1 := by
        have h1 : countSome ((prevFrame.drop (b * s)).take (m - b * s)) i ≤
            ((prevFrame.drop (b * s)).take (m - b * s)).length := countSome_le_length _ _
        have h2 : ((prevFrame.drop (b * s)).take (m - b * s)).length ≤ m - b * s :=
          List.length_take_le _ _
        omega
      have hcnt_blk_eq :
          countSome (prevFrame.drop (b * s)) i =
            countSome ((prevFrame.drop (b * s)).take (m - b * s)) i +
              countSome (prevFrame.drop m) i := by
        conv_lhs => rw [hblk_split]
        exact countSome_append _ _ _
      have hprev_eq := hp_take (k - b) le_rfl
      have hbk_eq : (b + (k - b)) * s = W := by rw [show b + (k - b) = k by omega]
      change (frameRun k s (prevFrame.take ((b + (k - b)) * s))).2 =
        (frameRun k s (prevFrame.take (b * s))).2 ++ (st.prevBlocks.take (k - b)).flatten
        at hprev_eq
      have htake_prev : prevFrame.take W = prevFrame :=
        List.take_of_length_le (le_of_eq hprev_len)
      have htake_blks : st.prevBlocks.take (k - b) = st.prevBlocks :=
        List.take_of_length_le (le_of_eq hp_len)
      rw [hbk_eq, htake_prev, htake_blks] at hprev_eq
      have hov_diff :
          countItem st.prevBlocks.flatten i =
            countItem (frameRun k s prevFrame).2 i -
              countItem (frameRun k s (prevFrame.take (b * s))).2 i := by
        have hcnt := congrArg (fun l ↦ countItem l i) hprev_eq
        rw [countItem_append] at hcnt
        omega
      have hpf_split : prevFrame = prevFrame.take (b * s) ++ prevFrame.drop (b * s) :=
        (List.take_append_drop (b * s) prevFrame).symm
      have hbounds := frame_suffix_bounds hk hs
        (prevFrame.take (b * s)) (prevFrame.drop (b * s))
        (by rw [← hpf_split, hprev_len]) i
      rw [← hpf_split, ← hov_diff] at hbounds
      obtain ⟨hblk_lo, hblk_hi⟩ := hbounds
      rw [hfreq_split]
      have hlo_nat :
          countSome (prevFrame.drop m) i + countSome curFrame i ≤
            (countItem st.prevBlocks.flatten i + 1) * s + ssQuery k st.ss i := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hhi_nat :
          (countItem st.prevBlocks.flatten i + 1) * s + ssQuery k st.ss i ≤
            countSome (prevFrame.drop m) i + countSome curFrame i + 4 * s := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact ⟨by exact_mod_cast hlo_nat, by exact_mod_cast hhi_nat⟩

/-- Concrete WCSS solves $(k s, \varepsilon)$-WFrequency on ordinary `α`-streams whenever
`4 / k ≤ ε` (`main.tex:548`). -/
theorem wcss_solves_wfrequency {k s : ℕ} (hk : 0 < k) (hs : 0 < s) {ε : ℝ}
    (hε : 4 / (k : ℝ) ≤ ε) :
    SolvesWFrequency (ofOptionInput (wcss (α := α) k s)) (k * s) ε :=
  (wcss_solves_option_wfrequency hk hs hε).toWFrequency

/-! ### End-to-end concrete LWCSS + WCSS theorem (`theorem:allow_correctness`) -/

/-- **End-to-end Theorem 1 instantiated with concrete WCSS and a concrete Bloom filter**:
For any `k > 0`, `s > 0`, accuracy `ε` satisfying `4 / k + 2 / (k * s) ≤ ε`, any next-occurrence
oracle `P`, and any `m`-bit, `r`-hash Bloom filter `hashes`,
`lwcssBloom (k * s) (wcss k s) P hashes` solves `(k * s, ε)`-WFrequency unconditionally under
standard Lean axioms. -/
theorem theorem_allow_correctness_wcss {τ : Type*} {k s m r : ℕ} (hk : 0 < k) (hs : 0 < s)
    {ε : ℝ} (hε : 4 / (k : ℝ) + 2 / ((k * s : ℕ) : ℝ) ≤ ε)
    (P : Cslib.Streaming.Algorithm τ α (α → Bool))
    (hashes : Fin r → α → Fin m) :
    SolvesWFrequency (lwcssBloom (k * s) (wcss k s) P hashes) (k * s) ε :=
  theorem_allow_correctness_bloom (Nat.mul_pos hk hs) (wcss k s) P hashes
    (wcss_solves_option_wfrequency hk hs (by linarith))

end WCSS

/-! ### Unconditional non-degenerate intended-domain witnesses -/

section Witnesses

/-- Concrete 4-bit, 2-hash family on `ℕ` exhibiting genuine hash collisions (false positives). -/
def witnessHashes : Fin 2 → ℕ → Fin 4
  | ⟨0, _⟩, x => ⟨x % 4, Nat.mod_lt x (by decide)⟩
  | ⟨1, _⟩, x => ⟨(x + 1) % 4, Nat.mod_lt (x + 1) (by decide)⟩

/-- Concrete imperfect timestamp predictor on `ℕ` (predicts `true` iff `t % 3 = 0`). -/
def witnessOracle : Cslib.Streaming.Algorithm ℕ ℕ (ℕ → Bool) :=
  timestampOracle (fun t _ ↦ decide (t % 3 = 0))

/-- The concrete `BloomFilter` with `witnessHashes` exhibits genuine false positives: inserting
`0` and `2` sets all four bits, causing the uninserted item `1` to query `true`. -/
theorem bloomFilter_has_false_positive :
    let bf₁ := bloomInsert witnessHashes (BloomState.empty 4) 0
    let bf₂ := bloomInsert witnessHashes bf₁ 2
    bloomContains witnessHashes bf₂ 1 = true := by
  dsimp only
  rw [bloomContains_eq_true_iff]
  intro j
  fin_cases j <;> simp [witnessHashes]

/-- **Unconditional non-degenerate joint-hypothesis witness** for `theorem_allow_correctness` and
`theorem_allow_correctness_bloom` on `α = ℕ`, `W = 16` (`k = 8` blocks of size `s = 2 > 1`),
`ε = 3 / 4`, using concrete `wcss 8 2`, the collision-prone 4-bit 2-hash Bloom filter
`witnessHashes`, and the imperfect predictor `witnessOracle`. -/
theorem theorem_allow_correctness_nonvacuous :
    0 < (16 : ℕ) ∧
    (bloomFilter witnessHashes).NoFalseNegatives ∧
    SolvesOptionWFrequency (wcss (α := ℕ) 8 2) 16 ((3 / 4 : ℝ) - 2 / (16 : ℕ)) ∧
    SolvesWFrequency (lwcssBloom 16 (wcss (α := ℕ) 8 2) witnessOracle witnessHashes)
      16 (3 / 4 : ℝ) := by
  have hW : 0 < (16 : ℕ) := by decide
  have hF : (bloomFilter witnessHashes).NoFalseNegatives :=
    bloomFilter_noFalseNegatives witnessHashes
  have hA : SolvesOptionWFrequency (wcss (α := ℕ) 8 2) 16 ((3 / 4 : ℝ) - 2 / (16 : ℕ)) :=
    wcss_solves_option_wfrequency (k := 8) (s := 2) (by decide) (by decide) (by norm_num)
  exact ⟨hW, hF, hA, theorem_allow_correctness_bloom hW (wcss 8 2) witnessOracle witnessHashes hA⟩

end Witnesses

end Papers.arxiv_2409_11516
