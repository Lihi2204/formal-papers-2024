module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import Papers.arxiv_2403_09893.WordRAM.MergeSort

import CslibFrontier.Foundations.Data.List.Lex
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Word-RAM Prefix-Doubling Suffix Array Construction (`arXiv:2403.09893`, §4)

This module implements `buildSAProg`, a deterministic prefix-doubling suffix array and inverse
suffix array constructor in `Memory.Prog` using `mergeSortPairsProg` (`O(n log² n)` memory ops
and local work, `5 * n` words of space, zero `ReadsWidth`), verified against
`Cslib.Algorithms.Lean.SuffixArray.{IsSuffixArray, rankArray}`.

## Main definitions

* `SAArgs`, `SAWork`, `ValidSAWork`: word-encoded arguments, allocated workspace (`5 * n` words),
  and layout invariants for suffix array construction.
* `RankEnv`, `RankState`: word-encoded parameters and scan state for compact rank assignment.
* `buildSAProg`, `BuildSASafe`, `buildSAWork`: Word-RAM `Memory.Prog` client, domain predicate,
  and local work budget.

## Main results

* `buildSAProg_realizes`: Word-RAM realization certificate (`Realizes .exact`).
* `buildSAProg_spec`: exact `IsSuffixArray` and `rankArray` correctness, `5 * n` space bound,
  frame preservation on `[0, s₀.frontier)`, and `O(n log² n)` memory-cost bound.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Pure Prefix-Doubling Lemmas -/

private def sufTake (T : List ℕ) (d i : ℕ) : List ℕ :=
  (T.drop i).take d

private theorem sufTake_two_mul (T : List ℕ) (d i : ℕ) :
    sufTake T (d + d) i = sufTake T d i ++ sufTake T d (i + d) := by
  unfold sufTake
  rw [List.take_add, List.drop_drop, Nat.add_comm]

private theorem append_lt_append_of_lt_of_length_ge {a b : List ℕ} (h : a < b)
    (hlen : b.length ≤ a.length) (c d : List ℕ) : a ++ c < b ++ d := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hlen))
  | rel hxy => exact List.Lex.rel hxy

private theorem append_lt_append_left (a : List ℕ) {b c : List ℕ} (h : b < c) :
    a ++ b < a ++ c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih => exact List.Lex.cons ih

private theorem sufTake_one_eq {T : List ℕ} {i : ℕ} (hi : i < T.length) :
    sufTake T 1 i = [T[i]] := by
  unfold sufTake
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
  have hk0 : k = 0 := by simp at hk2; omega
  subst hk0
  simp [List.getElem_take, List.getElem_drop]

private theorem sufTake_eq_nil_iff {T : List ℕ} {d i : ℕ} (hd : 0 < d) :
    sufTake T d i = [] ↔ T.length ≤ i := by
  unfold sufTake
  constructor
  · intro h
    have hlen : ((T.drop i).take d).length = 0 := by rw [h]; rfl
    simp only [List.length_take, List.length_drop] at hlen
    omega
  · intro h
    rw [List.drop_eq_nil_of_le h, List.take_nil]

private theorem keyLe_one_iff {T : List ℕ} {k1 k2 : ℕ → ℕ}
    (h1 : ∀ i (hi : i < T.length), k1 i = T[i]'hi)
    (h2 : ∀ i < T.length, k2 i = 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    KeyLe k1 k2 i j ↔ sufTake T 1 i ≤ sufTake T 1 j := by
  rw [sufTake_one_eq hi, sufTake_one_eq hj, List.cons_le_cons_iff']
  simp only [keyLe_iff, h1 i hi, h1 j hj, h2 i hi, h2 j hj, le_refl, and_true]

private theorem keyEq_one_iff {T : List ℕ} {k1 k2 : ℕ → ℕ}
    (h1 : ∀ i (hi : i < T.length), k1 i = T[i]'hi)
    (h2 : ∀ i < T.length, k2 i = 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    (k1 i = k1 j ∧ k2 i = k2 j) ↔ sufTake T 1 i = sufTake T 1 j := by
  rw [sufTake_one_eq hi, sufTake_one_eq hj]
  simp only [List.cons.injEq, and_true, h1 i hi, h1 j hj, h2 i hi, h2 j hj]

private def RankSpec (T : List ℕ) (d : ℕ) (rk : ℕ → ℕ) : Prop :=
  (∀ i < T.length, 1 ≤ rk i ∧ rk i ≤ T.length) ∧
  (∀ i < T.length, ∀ j < T.length,
    (rk i < rk j ↔ sufTake T d i < sufTake T d j) ∧
    (rk i = rk j ↔ sufTake T d i = sufTake T d j))

private theorem keyLt_double_imp {T : List ℕ} {d : ℕ} (hd : 0 < d)
    {rk k1 k2 : ℕ → ℕ} (hrk : RankSpec T d rk)
    (hk1 : ∀ i < T.length, k1 i = rk i)
    (hk2 : ∀ i < T.length, k2 i = if i + d < T.length then rk (i + d) else 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (hlt : k1 i < k1 j ∨ (k1 i = k1 j ∧ k2 i < k2 j)) :
    sufTake T (d + d) i < sufTake T (d + d) j := by
  rw [sufTake_two_mul, sufTake_two_mul]
  rcases hlt with h1 | ⟨h1, h2⟩
  · rw [hk1 i hi, hk1 j hj] at h1
    have hs : sufTake T d i < sufTake T d j := (hrk.2 i hi j hj).1.mp h1
    by_cases hid : i + d ≤ T.length
    · refine append_lt_append_of_lt_of_length_ge hs ?_ _ _
      simp only [sufTake, List.length_take, List.length_drop]
      omega
    · have hnil : sufTake T d (i + d) = [] := (sufTake_eq_nil_iff hd).mpr (by omega)
      rw [hnil, List.append_nil]
      exact lt_of_lt_of_le hs (List.isPrefix_le (List.prefix_append _ _))
  · rw [hk1 i hi, hk1 j hj] at h1
    rw [hk2 i hi, hk2 j hj] at h2
    have hseq : sufTake T d i = sufTake T d j := (hrk.2 i hi j hj).2.mp h1
    rw [hseq]
    refine append_lt_append_left (sufTake T d j) ?_
    by_cases hjd : j + d < T.length
    · rw [ite_eq_left hjd] at h2
      by_cases hid : i + d < T.length
      · rw [ite_eq_left hid] at h2
        exact (hrk.2 (i + d) hid (j + d) hjd).1.mp h2
      · have hnil_i : sufTake T d (i + d) = [] := (sufTake_eq_nil_iff hd).mpr (by omega)
        have hne_j : sufTake T d (j + d) ≠ [] := by
          intro h; have := (sufTake_eq_nil_iff hd).mp h; omega
        rw [hnil_i]
        cases h : sufTake T d (j + d) with
        | nil => exact absurd h hne_j
        | cons _ _ => exact List.Lex.nil
    · rw [ite_eq_right hjd] at h2; omega

private theorem keyEq_double_imp {T : List ℕ} {d : ℕ} (hd : 0 < d)
    {rk k1 k2 : ℕ → ℕ} (hrk : RankSpec T d rk)
    (hk1 : ∀ i < T.length, k1 i = rk i)
    (hk2 : ∀ i < T.length, k2 i = if i + d < T.length then rk (i + d) else 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (heq : k1 i = k1 j ∧ k2 i = k2 j) :
    sufTake T (d + d) i = sufTake T (d + d) j := by
  rw [sufTake_two_mul, sufTake_two_mul]
  have h1 : rk i = rk j := by rw [← hk1 i hi, ← hk1 j hj]; exact heq.1
  have hs1 : sufTake T d i = sufTake T d j := (hrk.2 i hi j hj).2.mp h1
  rw [hs1]
  congr 1
  have h2 := heq.2
  rw [hk2 i hi, hk2 j hj] at h2
  by_cases hid : i + d < T.length <;> by_cases hjd : j + d < T.length
  · rw [ite_eq_left hid, ite_eq_left hjd] at h2
    exact (hrk.2 (i + d) hid (j + d) hjd).2.mp h2
  · rw [ite_eq_left hid, ite_eq_right hjd] at h2
    have := (hrk.1 (i + d) hid).1; omega
  · rw [ite_eq_right hid, ite_eq_left hjd] at h2
    have := (hrk.1 (j + d) hjd).1; omega
  · rw [(sufTake_eq_nil_iff hd).mpr (by omega), (sufTake_eq_nil_iff hd).mpr (by omega)]

private theorem keyLe_double_iff {T : List ℕ} {d : ℕ} (hd : 0 < d)
    {rk k1 k2 : ℕ → ℕ} (hrk : RankSpec T d rk)
    (hk1 : ∀ i < T.length, k1 i = rk i)
    (hk2 : ∀ i < T.length, k2 i = if i + d < T.length then rk (i + d) else 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    KeyLe k1 k2 i j ↔ sufTake T (d + d) i ≤ sufTake T (d + d) j := by
  constructor
  · intro h
    by_cases hlt : k1 i < k1 j ∨ (k1 i = k1 j ∧ k2 i < k2 j)
    · exact le_of_lt (keyLt_double_imp hd hrk hk1 hk2 hi hj hlt)
    · have heq : k1 i = k1 j ∧ k2 i = k2 j := by rw [keyLe_iff] at h; omega
      exact le_of_eq (keyEq_double_imp hd hrk hk1 hk2 hi hj heq)
  · intro h
    by_contra hnot
    have hlt_ji : k1 j < k1 i ∨ (k1 j = k1 i ∧ k2 j < k2 i) := by rw [keyLe_iff] at hnot; omega
    exact not_lt_of_ge h (keyLt_double_imp hd hrk hk1 hk2 hj hi hlt_ji)

private theorem keyEq_double_iff {T : List ℕ} {d : ℕ} (hd : 0 < d)
    {rk k1 k2 : ℕ → ℕ} (hrk : RankSpec T d rk)
    (hk1 : ∀ i < T.length, k1 i = rk i)
    (hk2 : ∀ i < T.length, k2 i = if i + d < T.length then rk (i + d) else 0)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    (k1 i = k1 j ∧ k2 i = k2 j) ↔ sufTake T (d + d) i = sufTake T (d + d) j := by
  constructor
  · exact keyEq_double_imp hd hrk hk1 hk2 hi hj
  · intro heq
    by_contra hne
    rcases (by omega : (k1 i < k1 j ∨ (k1 i = k1 j ∧ k2 i < k2 j)) ∨
        (k1 j < k1 i ∨ (k1 j = k1 i ∧ k2 j < k2 i))) with hlt | hgt
    · exact ne_of_lt (keyLt_double_imp hd hrk hk1 hk2 hi hj hlt) heq
    · exact ne_of_gt (keyLt_double_imp hd hrk hk1 hk2 hj hi hgt) heq

private theorem isSuffixArray_of_sufTake_sorted {T sa : List ℕ} {d : ℕ} (hd : T.length ≤ d)
    (hperm : sa.Perm (List.range T.length))
    (hsort : sa.Pairwise (fun i j => sufTake T d i ≤ sufTake T d j)) :
    IsSuffixArray T sa := by
  refine ⟨hperm, ?_⟩
  have hnodup : sa.Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro r₁ r₂ hr₁ hr₂ hlt
  have hle := hsort r₁ r₂ hr₁ hr₂ hlt
  have hi : sa[r₁] < T.length := List.mem_range.mp (hperm.subset (List.getElem_mem hr₁))
  have hj : sa[r₂] < T.length := List.mem_range.mp (hperm.subset (List.getElem_mem hr₂))
  have hdi : sufTake T d sa[r₁] = T.drop sa[r₁] := by
    unfold sufTake; exact List.take_of_length_le (by simp; omega)
  have hdj : sufTake T d sa[r₂] = T.drop sa[r₂] := by
    unfold sufTake; exact List.take_of_length_le (by simp; omega)
  rw [hdi, hdj] at hle
  have hne_idx : sa[r₁] ≠ sa[r₂] := fun heq => by
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨r₁, hr₁⟩) (a₂ := ⟨r₂, hr₂⟩) heq
    simp at this; omega
  have hne_drop : T.drop sa[r₁] ≠ T.drop sa[r₂] := fun heq => by
    have hlen := congrArg List.length heq
    simp only [List.length_drop] at hlen; omega
  exact lt_of_le_of_ne hle hne_drop

/-! ## Word-Encoded Types and Workspace Layout -/

/-- Arguments to `buildSAProg`: text base address `tBase`, length `n`, and doubling rounds `L`. -/
@[ext]
structure SAArgs where
  /-- Base address of the text `T[0..n)` in memory. -/
  tBase : ℕ
  /-- Length of the text `T`. -/
  n : ℕ
  /-- Number of prefix-doubling rounds (`n ≤ 2 ^ L`). -/
  L : ℕ
  deriving DecidableEq, Repr

/-- Faithful 3-word encoding of `SAArgs`. -/
word_enc_structure encSAArgs : SAArgs where
  tBase : wordWords,
  n : wordWords,
  L : wordWords

/-- Registered `WordEncoding` for `SAArgs`. -/
instance instWordEncodingSAArgs : WordEncoding SAArgs := ⟨3, encSAArgs⟩

/-- Allocated workspace returned by `buildSAProg` (`5 * n` words). -/
@[ext]
structure SAWork where
  /-- Length of the text `T`. -/
  n : ℕ
  /-- Base address of `T[0..n)`. -/
  tBase : ℕ
  /-- Base address of `SA[0..n)`. -/
  bSA : ℕ
  /-- Base address of scratch buffer `bTmp[0..n)`. -/
  bTmp : ℕ
  /-- Base address of `ISA[0..n)` (used as rank array during doubling). -/
  bISA : ℕ
  /-- Base address of primary sort key array `bK1[0..n)`. -/
  bK1 : ℕ
  /-- Base address of secondary sort key array `bK2[0..n)`. -/
  bK2 : ℕ
  /-- Doubling parameter `L` (`n ≤ 2 ^ L`). -/
  L : ℕ
  deriving DecidableEq, Repr

/-- Faithful 8-word encoding of `SAWork`. -/
word_enc_structure encSAWork : SAWork where
  n : wordWords,
  tBase : wordWords,
  bSA : wordWords,
  bTmp : wordWords,
  bISA : wordWords,
  bK1 : wordWords,
  bK2 : wordWords,
  L : wordWords

/-- Registered `WordEncoding` for `SAWork`. -/
instance instWordEncodingSAWork : WordEncoding SAWork := ⟨8, encSAWork⟩

/-- Contiguous layout and frontier invariant for `SAWork`. -/
structure ValidSAWork (ws : SAWork) (s : Memory.State) : Prop where
  /-- Text lies strictly before the allocated workspace. -/
  htBase : ws.tBase + ws.n ≤ ws.bSA
  /-- `bTmp` starts immediately after `bSA`. -/
  hbTmp : ws.bTmp = ws.bSA + ws.n
  /-- `bISA` starts immediately after `bTmp`. -/
  hbISA : ws.bISA = ws.bTmp + ws.n
  /-- `bK1` starts immediately after `bISA`. -/
  hbK1 : ws.bK1 = ws.bISA + ws.n
  /-- `bK2` starts immediately after `bK1`. -/
  hbK2 : ws.bK2 = ws.bK1 + ws.n
  /-- All five arrays lie below `s.frontier`. -/
  hfr : ws.bK2 + ws.n ≤ s.frontier

/-- `ValidSAWork` gives a `ValidSortEnv` for `mergeSortPairsProg`. -/
theorem ValidSAWork.toValidSortEnv {ws : SAWork} {s : Memory.State} (h : ValidSAWork ws s) :
    ValidSortEnv ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩ s := by
  have h1 := h.hbTmp; have h2 := h.hbISA; have h3 := h.hbK1
  have h4 := h.hbK2; have h5 := h.hfr
  exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h5,
    Or.inl (by dsimp only; omega), Or.inr (by dsimp only; omega),
    Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega),
    Or.inr (by dsimp only; omega)⟩

/-- Environment for compact 1-indexed rank assignment over sorted `bSA`. -/
@[ext]
structure RankEnv where
  /-- Array length `n`. -/
  n : ℕ
  /-- Base address of sorted index array `bSA[0..n)`. -/
  bSA : ℕ
  /-- Base address of primary key array `bK1[0..n)`. -/
  bK1 : ℕ
  /-- Base address of secondary key array `bK2[0..n)`. -/
  bK2 : ℕ
  /-- Base address of output rank array `bRk[0..n)`. -/
  bRk : ℕ
  deriving DecidableEq, Repr

/-- Faithful 5-word encoding of `RankEnv`. -/
word_enc_structure encRankEnv : RankEnv where
  n : wordWords,
  bSA : wordWords,
  bK1 : wordWords,
  bK2 : wordWords,
  bRk : wordWords

/-- Registered `WordEncoding` for `RankEnv`. -/
instance instWordEncodingRankEnv : WordEncoding RankEnv := ⟨5, encRankEnv⟩

/-- State of the linear rank-assignment scan. -/
@[ext]
structure RankState where
  /-- Next rank position to process. -/
  r : ℕ
  /-- Current assigned compact rank (`≥ 1`). -/
  curRank : ℕ
  /-- Index `bSA[r - 1]` of the preceding suffix. -/
  prevIdx : ℕ
  deriving DecidableEq, Repr

/-- Faithful 3-word encoding of `RankState`. -/
word_enc_structure encRankState : RankState where
  r : wordWords,
  curRank : wordWords,
  prevIdx : wordWords

/-- Registered `WordEncoding` for `RankState`. -/
instance instWordEncodingRankState : WordEncoding RankState := ⟨3, encRankState⟩

private theorem iterationSafe_map_env_sa {δ₁ δ₂ σ : Type} (f : δ₁ → δ₂)
    (body : δ₂ × σ → Memory.Prog σ) (safe : ℕ → δ₂ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ₁) (n : ℕ) (a : σ) (s : Memory.State)
    (h : iterationSafe body safe w (f d) n a s) :
    iterationSafe (fun x => body (f x.1, x.2)) (fun w x s => safe w (f x.1, x.2) s) w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih _ _ h.2⟩

private theorem validHistory_iterate_of_stepInv {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (w : ℕ) (d : δ) (I : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ rem a s, I (rem + 1) a s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body (d, a))) ∧
      I rem ((Memory.spec 0).clientResult s (body (d, a)))
            ((Memory.spec 0).clientState s (body (d, a)))) :
    ∀ m a s, I m a s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate body d m a)) := by
  intro m; induction m with
  | zero => intro _ _ _; exact validHistory_pure w _ _
  | succ m ih =>
    intro a s hI; obtain ⟨hv1, hI'⟩ := hstep m a s hI
    exact validHistory_bind_step hv1 (ih _ _ hI')

/-! ## Subprograms of Prefix-Doubling Suffix Array Construction -/

private def initSAKeysStep (x : SAWork × ℕ) : Memory.Prog ℕ := do
  let w := x.1
  let i := x.2
  Memory.write (w.bSA + i) i
  let ch ← Memory.read (w.tBase + i)
  Memory.write (w.bK1 + i) ch
  Memory.write (w.bK2 + i) 0
  pure (i + 1)

private abbrev InitSAKeysSafe (w : ℕ) (x : SAWork × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.bSA + x.2) ∧ Fits w (x.1.tBase + x.2) ∧
  Fits w (x.1.bK1 + x.2) ∧ Fits w (x.1.bK2 + x.2) ∧ Fits w (x.2 + 1)

private theorem initSAKeysStep_realizes :
    Realizes .exact initSAKeysStep (appendWords encSAWork wordWords) wordWords
      InitSAKeysSafe (fun _ _ => 0) := by
  unfold initSAKeysStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _⟩
    assumption

private theorem initSAKeysStep_cost (ws : SAWork) (idx : ℕ) (s : Memory.State) :
    memoryCost (initSAKeysStep (ws, idx)) s ≤ 4 := by
  unfold initSAKeysStep; dsimp only
  exact memoryCost_write_bind_le (k := 3) fun _ _ =>
    memoryCost_read_bind_le (k := 2) fun _ _ =>
    memoryCost_write_bind_le (k := 1) fun _ _ =>
    memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le

private theorem initSAKeys_spec {w : ℕ} (ws : SAWork) (s₀ : Memory.State)
    (hv : ValidSAWork ws s₀) (hfit : Fits w s₀.frontier)
    (hfitT : ∀ i < ws.n, Fits w (s₀.mem (ws.tBase + i))) :
    let p := iterate initSAKeysStep ws ws.n 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe initSAKeysStep InitSAKeysSafe w ws ws.n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 4 * ws.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a < ws.bSA, s'.mem a = s₀.mem a) ∧
      (memSlice s'.mem ws.bSA ws.n = List.range ws.n) ∧
      (∀ i < ws.n, s'.mem (ws.bK1 + i) = s₀.mem (ws.tBase + i)) ∧
      (∀ i < ws.n, s'.mem (ws.bK2 + i) = 0) := by
  have hbT := hv.htBase; have hbTmp := hv.hbTmp; have hbISA := hv.hbISA
  have hbK1 := hv.hbK1; have hbK2 := hv.hbK2; have hfr := hv.hfr
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = ws.n ∧ s.frontier = s₀.frontier ∧
    (∀ a < ws.bSA, s.mem a = s₀.mem a) ∧
    (∀ k < idx, s.mem (ws.bSA + k) = k) ∧
    (∀ k < idx, s.mem (ws.bK1 + k) = s₀.mem (ws.tBase + k)) ∧
    (∀ k < idx, s.mem (ws.bK2 + k) = 0)
  have hstep : ∀ rem idx s, Inv (rem + 1) idx s →
      InitSAKeysSafe w (ws, idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (initSAKeysStep (ws, idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (initSAKeysStep (ws, idx)))
              ((Memory.spec 0).clientState s (initSAKeysStep (ws, idx))) := by
    intro rem idx s ⟨hsum, hsfr, hpre, hsa, hk1, hk2⟩
    have hidx : idx < ws.n := by omega
    have ht_eq : s.mem (ws.tBase + idx) = s₀.mem (ws.tBase + idx) := hpre _ (by omega)
    have hres : (Memory.spec 0).clientResult s (initSAKeysStep (ws, idx)) = idx + 1 := rfl
    have hst : (Memory.spec 0).clientState s (initSAKeysStep (ws, idx)) =
        ⟨Function.update (Function.update (Function.update s.mem (ws.bSA + idx) idx)
          (ws.bK1 + idx) (s.mem (ws.tBase + idx))) (ws.bK2 + idx) 0, s.frontier⟩ := by
      change (⟨Function.update (Function.update (Function.update s.mem (ws.bSA + idx) idx)
          (ws.bK1 + idx) (Function.update s.mem (ws.bSA + idx) idx (ws.tBase + idx)))
          (ws.bK2 + idx) 0, s.frontier⟩ : Memory.State) = _
      rw [Function.update_of_ne (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [InitSAKeysSafe]
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
        hfit.of_le (by omega), hfit.of_le (by omega)⟩
    · unfold initSAKeysStep; dsimp only
      refine validHistory_write_bind (by omega) (hfit.of_le (by omega))
        (validHistory_read_bind (by dsimp only; omega)
          (validHistory_write_bind (by dsimp only; omega) ?_
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure w _ _))))
      dsimp only; rw [Function.update_of_ne (by omega), ht_eq]; exact hfitT idx hidx
    · rw [hres, hst]; dsimp only [Inv]
      refine ⟨by omega, hsfr, fun a ha => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hpre a ha
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases hki : k = idx
        · subst hki; simp
        · rw [Function.update_of_ne (by omega)]; exact hsa k (by omega)
      · rw [Function.update_of_ne (by omega)]
        by_cases hki : k = idx
        · subst hki; simp [ht_eq]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hk1 k (by omega)
      · by_cases hki : k = idx
        · subst hki; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hk2 k (by omega)
  have hinit : Inv ws.n 0 s₀ :=
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv initSAKeysStep InitSAKeysSafe w ws Inv
    (fun rem idx s hI => let h := hstep rem idx s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_of_stepInv initSAKeysStep w ws Inv
    (fun rem idx s hI => (hstep rem idx s hI).2) ws.n 0 s₀ hinit
  have hmc := memoryCost_iterate_le_of initSAKeysStep 4 ws (initSAKeysStep_cost ws) ws.n 0 s₀
  obtain ⟨hsum, hfr', hpre', hsa', hk1', hk2'⟩ :=
    iterate_invariant_of initSAKeysStep ws Inv
      (fun rem idx s hI => (hstep rem idx s hI).2.2) hinit
  refine ⟨hsafe, hvh, hmc, hfr', hpre', ?_, ?_, ?_⟩
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [length_memSlice] at hi
    rw [getElem_memSlice, List.getElem_range]
    exact hsa' i (by omega)
  · intro i hi; exact hk1' i (by omega)
  · intro i hi; exact hk2' i (by omega)

private def assignRankStep (x : RankEnv × RankState) : Memory.Prog RankState := do
  let e := x.1
  let st := x.2
  let cur ← Memory.read (e.bSA + st.r)
  let k1p ← Memory.read (e.bK1 + st.prevIdx)
  let k2p ← Memory.read (e.bK2 + st.prevIdx)
  let k1c ← Memory.read (e.bK1 + cur)
  let k2c ← Memory.read (e.bK2 + cur)
  if k1p = k1c ∧ k2p = k2c then
    Memory.write (e.bRk + cur) st.curRank
    pure ⟨st.r + 1, st.curRank, cur⟩
  else
    Memory.write (e.bRk + cur) (st.curRank + 1)
    pure ⟨st.r + 1, st.curRank + 1, cur⟩

private abbrev AssignRankStepSafe (w : ℕ) (x : RankEnv × RankState) (s : Memory.State) : Prop :=
  let e := x.1
  let st := x.2
  let cur := s.mem (e.bSA + st.r)
  Fits w (e.bSA + st.r) ∧ Fits w (e.bK1 + st.prevIdx) ∧ Fits w (e.bK2 + st.prevIdx) ∧
  Fits w (e.bK1 + cur) ∧ Fits w (e.bK2 + cur) ∧ Fits w (e.bRk + cur) ∧
  Fits w (st.r + 1) ∧ Fits w (st.curRank + 1)

private theorem assignRankStep_realizes :
    Realizes .exact assignRankStep (appendWords encRankEnv encRankState) encRankState
      AssignRankStepSafe (fun _ _ => 0) := by
  unfold assignRankStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _, _⟩
    assumption

private def assignRanksProg (e : RankEnv) : Memory.Prog ℕ := do
  if 0 < e.n then
    let a0 ← Memory.read e.bSA
    Memory.write (e.bRk + a0) 1
    let _ ← iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩
    pure 0
  else
    pure 0

private abbrev AssignRanksSafe (w : ℕ) (e : RankEnv) (s : Memory.State) : Prop :=
  0 < e.n →
    let a0 := s.mem e.bSA
    let s1 : Memory.State := ⟨Function.update s.mem (e.bRk + a0) 1, s.frontier⟩
    Fits w (e.bRk + a0) ∧ Fits w 1 ∧ Fits w (e.n - 1) ∧
      iterationSafe assignRankStep AssignRankStepSafe w e (e.n - 1) ⟨1, 1, a0⟩ s1

private theorem assignRanksProg_realizes :
    Realizes .exact assignRanksProg encRankEnv wordWords AssignRanksSafe (fun _ _ => 0) := by
  unfold assignRanksProg
  realize [assignRankStep_realizes]
  all_goals
    have hpos : 0 < d.n := by omega
    obtain ⟨h1, h2, h3, h4⟩ := h hpos
    first
    | assumption
    | omega
    | exact iterationSafe_map_env_sa (f := fun d' : ((RankEnv × ℕ) × ℕ) × Unit => d'.1.1.1)
        assignRankStep AssignRankStepSafe w _ (d.n - 1) ⟨1, 1, s.mem d.bSA⟩ _ h4

private theorem assignRankStep_cost (e : RankEnv) (st : RankState) (s : Memory.State) :
    memoryCost (assignRankStep (e, st)) s ≤ 6 := by
  unfold assignRankStep; dsimp only
  exact memoryCost_read_bind_le (k := 5) fun _ _ =>
    memoryCost_read_bind_le (k := 4) fun _ _ =>
    memoryCost_read_bind_le (k := 3) fun _ _ =>
    memoryCost_read_bind_le (k := 2) fun _ _ =>
    memoryCost_read_bind_le (k := 1) fun _ _ =>
    memoryCost_ite_le
      (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
      (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)

private theorem memSlice_perm_lt {mem : ℕ → ℕ} {base n : ℕ}
    (hperm : (memSlice mem base n).Perm (List.range n)) {r : ℕ} (hr : r < n) :
    mem (base + r) < n := by
  have hlt : r < (memSlice mem base n).length := by simp [hr]
  have hmem : mem (base + r) ∈ memSlice mem base n := by
    rw [← getElem_memSlice mem base n r hlt]; exact List.getElem_mem hlt
  exact List.mem_range.mp (hperm.subset hmem)

private theorem memSlice_perm_inj {mem : ℕ → ℕ} {base n : ℕ}
    (hperm : (memSlice mem base n).Perm (List.range n)) {r₁ r₂ : ℕ}
    (h1 : r₁ < n) (h2 : r₂ < n) (heq : mem (base + r₁) = mem (base + r₂)) : r₁ = r₂ := by
  have hnodup : (memSlice mem base n).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hget : (memSlice mem base n)[r₁]'(by simp [h1]) =
      (memSlice mem base n)[r₂]'(by simp [h2]) := by simpa using heq
  have := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨r₁, by simp [h1]⟩) (a₂ := ⟨r₂, by simp [h2]⟩) hget
  simpa using this

private theorem assignRanksProg_spec {w : ℕ} (e : RankEnv) (s₀ : Memory.State)
    (hSA : e.bSA + e.n ≤ s₀.frontier) (hK1 : e.bK1 + e.n ≤ s₀.frontier)
    (hK2 : e.bK2 + e.n ≤ s₀.frontier) (hRk : e.bRk + e.n ≤ s₀.frontier)
    (hDisjRS : e.bRk + e.n ≤ e.bSA ∨ e.bSA + e.n ≤ e.bRk)
    (hDisjRK1 : e.bRk + e.n ≤ e.bK1 ∨ e.bK1 + e.n ≤ e.bRk)
    (hDisjRK2 : e.bRk + e.n ≤ e.bK2 ∨ e.bK2 + e.n ≤ e.bRk)
    (hfit : Fits w s₀.frontier) (hfit1 : Fits w 1)
    (hperm : (memSlice s₀.mem e.bSA e.n).Perm (List.range e.n))
    (hsort : (memSlice s₀.mem e.bSA e.n).Pairwise
      (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a)))) :
    let s' := (Memory.spec 0).clientState s₀ (assignRanksProg e)
    let k1 : ℕ → ℕ := fun a => s₀.mem (e.bK1 + a)
    let k2 : ℕ → ℕ := fun a => s₀.mem (e.bK2 + a)
    AssignRanksSafe w e s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (assignRanksProg e)) ∧
      memoryCost (assignRanksProg e) s₀ ≤ 6 * e.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bRk ≤ a ∧ a < e.bRk + e.n) → s'.mem a = s₀.mem a) ∧
      (∀ i < e.n, 1 ≤ s'.mem (e.bRk + i) ∧ s'.mem (e.bRk + i) ≤ e.n) ∧
      (∀ i < e.n, ∀ j < e.n,
        (s'.mem (e.bRk + i) < s'.mem (e.bRk + j) ↔
          k1 i < k1 j ∨ (k1 i = k1 j ∧ k2 i < k2 j)) ∧
        (s'.mem (e.bRk + i) = s'.mem (e.bRk + j) ↔ k1 i = k1 j ∧ k2 i = k2 j)) := by
  set k1 : ℕ → ℕ := fun a => s₀.mem (e.bK1 + a)
  set k2 : ℕ → ℕ := fun a => s₀.mem (e.bK2 + a)
  set sa := memSlice s₀.mem e.bSA e.n
  have hsa_lt : ∀ r < e.n, s₀.mem (e.bSA + r) < e.n := fun _ hr => memSlice_perm_lt hperm hr
  have hsa_inj : ∀ r₁ r₂, r₁ < e.n → r₂ < e.n →
      s₀.mem (e.bSA + r₁) = s₀.mem (e.bSA + r₂) → r₁ = r₂ :=
    fun _ _ h1 h2 heq => memSlice_perm_inj hperm h1 h2 heq
  have hsa_le : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < e.n →
      KeyLe k1 k2 (s₀.mem (e.bSA + r₁)) (s₀.mem (e.bSA + r₂)) := by
    intro r₁ r₂ hle h2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact keyLe_refl k1 k2 _
    · rw [List.pairwise_iff_getElem] at hsort
      have hget := hsort r₁ r₂ (by simp [sa]; omega) (by simp [sa, h2]) hlt
      simpa [sa] using hget
  rcases Nat.eq_zero_or_pos e.n with hn0 | hnpos
  · have hp : assignRanksProg e = pure 0 := by unfold assignRanksProg; simp [hn0]
    refine ⟨fun h => by omega, ?_, ?_, ?_, ?_, fun i hi => by omega, fun i hi => by omega⟩
    · rw [hp]; exact validHistory_pure w _ _
    · rw [hp]; simp [hn0]
    · rw [hp]; rfl
    · intro a _; rw [hp]; rfl
  · set a0 := s₀.mem e.bSA
    have ha0_eq : a0 = s₀.mem (e.bSA + 0) := by simp [a0]
    have ha0_lt : a0 < e.n := ha0_eq ▸ hsa_lt 0 hnpos
    set s1 : Memory.State := ⟨Function.update s₀.mem (e.bRk + a0) 1, s₀.frontier⟩
    let Inv : ℕ → RankState → Memory.State → Prop := fun rem st s =>
      st.r + rem = e.n ∧ 1 ≤ st.r ∧ 1 ≤ st.curRank ∧ st.curRank ≤ st.r ∧
      st.prevIdx = s₀.mem (e.bSA + (st.r - 1)) ∧
      s.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bRk ≤ a ∧ a < e.bRk + e.n) → s.mem a = s₀.mem a) ∧
      (∀ r < st.r, 1 ≤ s.mem (e.bRk + s₀.mem (e.bSA + r)) ∧
        s.mem (e.bRk + s₀.mem (e.bSA + r)) ≤ st.curRank) ∧
      s.mem (e.bRk + st.prevIdx) = st.curRank ∧
      (∀ r₁ r₂, r₁ < r₂ → r₂ < st.r →
        s.mem (e.bRk + s₀.mem (e.bSA + r₁)) ≤ s.mem (e.bRk + s₀.mem (e.bSA + r₂)) ∧
        (s.mem (e.bRk + s₀.mem (e.bSA + r₁)) = s.mem (e.bRk + s₀.mem (e.bSA + r₂)) ↔
          k1 (s₀.mem (e.bSA + r₁)) = k1 (s₀.mem (e.bSA + r₂)) ∧
          k2 (s₀.mem (e.bSA + r₁)) = k2 (s₀.mem (e.bSA + r₂))))
    have hstep : ∀ rem st s, Inv (rem + 1) st s →
        AssignRankStepSafe w (e, st) s ∧
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (assignRankStep (e, st))) ∧
        Inv rem ((Memory.spec 0).clientResult s (assignRankStep (e, st)))
                ((Memory.spec 0).clientState s (assignRankStep (e, st))) := by
      intro rem st s ⟨hsum, hr1, hcr1, hcrle, hprev, hsfr, hframe, hbd, hlast, hord⟩
      have hrl : st.r < e.n := by omega
      have hcur_eq : s.mem (e.bSA + st.r) = s₀.mem (e.bSA + st.r) :=
        hframe _ (by rcases hDisjRS with h | h <;> omega)
      set cur := s₀.mem (e.bSA + st.r)
      have hcur_lt : cur < e.n := hsa_lt st.r hrl
      have hprev_lt : st.prevIdx < e.n := hprev ▸ hsa_lt (st.r - 1) (by omega)
      have hk1p : s.mem (e.bK1 + st.prevIdx) = k1 st.prevIdx :=
        hframe _ (by rcases hDisjRK1 with h | h <;> omega)
      have hk2p : s.mem (e.bK2 + st.prevIdx) = k2 st.prevIdx :=
        hframe _ (by rcases hDisjRK2 with h | h <;> omega)
      have hk1c : s.mem (e.bK1 + cur) = k1 cur :=
        hframe _ (by rcases hDisjRK1 with h | h <;> omega)
      have hk2c : s.mem (e.bK2 + cur) = k2 cur :=
        hframe _ (by rcases hDisjRK2 with h | h <;> omega)
      have hsafe_s : AssignRankStepSafe w (e, st) s := by
        dsimp only [AssignRankStepSafe]
        rw [hcur_eq]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hvh_s : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (assignRankStep (e, st))) := by
        unfold assignRankStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by rw [hcur_eq]; omega)
            (validHistory_read_bind (by rw [hcur_eq]; omega) (validHistory_ite
              (fun _ => validHistory_write_bind (by rw [hcur_eq]; omega)
                (hfit.of_le (by omega)) (validHistory_pure w _ _))
              (fun _ => validHistory_write_bind (by rw [hcur_eq]; omega)
                (hfit.of_le (by omega)) (validHistory_pure w _ _)))))))
      set nextRk := if k1 st.prevIdx = k1 cur ∧ k2 st.prevIdx = k2 cur
        then st.curRank else st.curRank + 1
      have hrun_eq :
          (Memory.spec 0).clientResult s (assignRankStep (e, st)) = ⟨st.r + 1, nextRk, cur⟩ ∧
          (Memory.spec 0).clientState s (assignRankStep (e, st)) =
            ⟨Function.update s.mem (e.bRk + cur) nextRk, s.frontier⟩ := by
        unfold assignRankStep; dsimp only
        have hstep_if :
            (Memory.spec 0).runClient s
              (if s.mem (e.bK1 + st.prevIdx) = s.mem (e.bK1 + s.mem (e.bSA + st.r)) ∧
                  s.mem (e.bK2 + st.prevIdx) = s.mem (e.bK2 + s.mem (e.bSA + st.r)) then
                Memory.write (e.bRk + s.mem (e.bSA + st.r)) st.curRank >>= fun _ =>
                  pure (RankState.mk (st.r + 1) st.curRank (s.mem (e.bSA + st.r)))
              else
                Memory.write (e.bRk + s.mem (e.bSA + st.r)) (st.curRank + 1) >>= fun _ =>
                  pure (RankState.mk (st.r + 1) (st.curRank + 1) (s.mem (e.bSA + st.r)))) =
            (⟨st.r + 1, nextRk, cur⟩,
              ⟨Function.update s.mem (e.bRk + cur) nextRk, s.frontier⟩,
              [Memory.Op.write (e.bRk + cur) nextRk]) := by
          rw [hcur_eq, hk1p, hk2p, hk1c, hk2c]; dsimp only [nextRk]; split_ifs <;> rfl
        exact ⟨congrArg Prod.fst hstep_if, congrArg (fun x => x.2.1) hstep_if⟩
      obtain ⟨hres_eq, hst_eq⟩ := hrun_eq
      refine ⟨hsafe_s, hvh_s, ?_⟩
      rw [hres_eq, hst_eq]; dsimp only [Inv]
      have hcur_ne : ∀ r < st.r, s₀.mem (e.bSA + r) ≠ cur := fun r hr heq => by
        have := hsa_inj r st.r (by omega) hrl heq; omega
      have hnrk_ge : st.curRank ≤ nextRk := by dsimp only [nextRk]; split_ifs <;> omega
      have hnrk_le : nextRk ≤ st.r + 1 := by dsimp only [nextRk]; split_ifs <;> omega
      refine ⟨by omega, by omega, by omega, hnrk_le, by simp [cur], hsfr, fun a ha => ?_,
        fun r hr => ?_, by simp, fun r₁ r₂ hr12 hr2 => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hframe a ha
      · by_cases hrr : r = st.r
        · subst hrr; simp only [cur, Function.update_self]; omega
        · rw [Function.update_of_ne (by have := hcur_ne r (by omega); omega)]
          have := hbd r (by omega); omega
      · by_cases hr2_eq : r₂ = st.r
        · subst hr2_eq
          rw [Function.update_of_ne (by have := hcur_ne r₁ (by omega); omega)]
          simp only [cur, Function.update_self]
          have hle1 : s.mem (e.bRk + s₀.mem (e.bSA + r₁)) ≤ st.curRank :=
            (hbd r₁ (by omega)).2
          refine ⟨le_trans hle1 hnrk_ge, ?_⟩
          have hle_1p : KeyLe k1 k2 (s₀.mem (e.bSA + r₁)) st.prevIdx := by
            rw [hprev]; exact hsa_le r₁ (st.r - 1) (by omega) (by omega)
          have hle_pc : KeyLe k1 k2 st.prevIdx cur := by
            rw [hprev]; exact hsa_le (st.r - 1) st.r (by omega) hrl
          by_cases hpc : k1 st.prevIdx = k1 cur ∧ k2 st.prevIdx = k2 cur
          · have hnr : nextRk = st.curRank := by simp [nextRk, hpc]
            rw [hnr]; dsimp only [cur] at hpc
            by_cases hr1p : r₁ = st.r - 1
            · subst hr1p; rw [← hprev, hlast]; simp [hpc]
            · obtain ⟨_, heq_1p⟩ := hord r₁ (st.r - 1) (by omega) (by omega)
              rw [← hprev, hlast] at heq_1p
              rw [heq_1p]; omega
          · have hnr : nextRk = st.curRank + 1 := by simp [nextRk, hpc]
            rw [hnr]; dsimp only [cur] at hpc hle_pc
            constructor
            · intro h; omega
            · intro h1c; rw [keyLe_iff] at hle_1p hle_pc; omega
        · rw [Function.update_of_ne (by have := hcur_ne r₁ (by omega); omega),
            Function.update_of_ne (by have := hcur_ne r₂ (by omega); omega)]
          exact hord r₁ r₂ hr12 (by omega)
    have hinit : Inv (e.n - 1) ⟨1, 1, a0⟩ s1 := by
      dsimp only [Inv, s1]
      refine ⟨by omega, le_rfl, le_rfl, le_rfl, ha0_eq, rfl, fun a ha => ?_, fun r hr => ?_,
        by simp, fun r₁ r₂ hr12 hr2 => by omega⟩
      · exact Function.update_of_ne (by omega) _ _
      · have hr0 : r = 0 := by omega
        subst hr0; rw [← ha0_eq]; simp
    have hsafe_it := iterationSafe_of_stepInv assignRankStep AssignRankStepSafe w e Inv
      (fun rem st s hI => let h := hstep rem st s hI; ⟨h.1, h.2.2⟩) hinit
    have hvh_it := validHistory_iterate_of_stepInv assignRankStep w e Inv
      (fun rem st s hI => (hstep rem st s hI).2) (e.n - 1) ⟨1, 1, a0⟩ s1 hinit
    have hmc_it := memoryCost_iterate_le_of assignRankStep 6 e (assignRankStep_cost e)
      (e.n - 1) ⟨1, 1, a0⟩ s1
    obtain ⟨hsum, _, _, hcrle, _, hfr', hframe', hbd', _, hord'⟩ :=
      iterate_invariant_of assignRankStep e Inv
        (fun rem st s hI => (hstep rem st s hI).2.2) hinit
    have hr_end : ((Memory.spec 0).clientResult s1
        (iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩)).r = e.n := by omega
    set sEnd := (Memory.spec 0).clientState s1 (iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩)
    have hp_eq : assignRanksProg e =
        (Memory.read e.bSA >>= fun a0 =>
          Memory.write (e.bRk + a0) 1 >>= fun _ =>
          iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩ >>= fun _ => pure 0) := by
      unfold assignRanksProg; rw [ite_eq_left hnpos]
    have hst_end : (Memory.spec 0).clientState s₀ (assignRanksProg e) = sEnd := by
      rw [hp_eq]
      change (Memory.spec 0).clientState s1
        (iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩ >>= fun _ => pure 0) = sEnd
      rw [clientState_bind, clientState_pure]
    have hsafe : AssignRanksSafe w e s₀ := fun _ =>
      ⟨hfit.of_le (by omega), hfit1, hfit.of_le (by omega), hsafe_it⟩
    have hvh : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (assignRanksProg e)) := by
      rw [hp_eq]
      exact validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) hfit1
          (validHistory_bind_step hvh_it (validHistory_pure w _ _)))
    have hmc : memoryCost (assignRanksProg e) s₀ ≤ 6 * e.n := by
      rw [hp_eq]
      have h1 : memoryCost (Memory.read e.bSA >>= fun a0 =>
          Memory.write (e.bRk + a0) 1 >>= fun _ =>
          iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩ >>= fun _ => pure 0) s₀ =
          1 + 1 + memoryCost (iterate assignRankStep e (e.n - 1) ⟨1, 1, a0⟩) s1 := by
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_pure]; dsimp only [a0, s1]; omega
      omega
    have hex_pos : ∀ i < e.n, ∃ r < e.n, s₀.mem (e.bSA + r) = i := fun i hi => by
      have hmem : i ∈ sa := hperm.symm.subset (List.mem_range.mpr hi)
      obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hmem
      simp only [sa, length_memSlice, getElem_memSlice] at hr hr_eq
      exact ⟨r, hr, hr_eq⟩
    refine ⟨hsafe, hvh, hmc, hst_end ▸ hfr', fun a ha => hst_end ▸ hframe' a ha,
      fun i hi => ?_, fun i hi j hj => ?_⟩
    · rw [hst_end]
      obtain ⟨r, hr, rfl⟩ := hex_pos i hi
      have h1 := hbd' r (by omega)
      omega
    · rw [hst_end]
      obtain ⟨r₁, hr₁, rfl⟩ := hex_pos i hi
      obtain ⟨r₂, hr₂, rfl⟩ := hex_pos j hj
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · obtain ⟨hrk_le, hrk_eq⟩ := hord' r₁ r₂ hlt (by omega)
        have hkle := hsa_le r₁ r₂ (le_of_lt hlt) hr₂
        rw [keyLe_iff] at hkle
        refine ⟨?_, hrk_eq⟩
        constructor
        · intro h; have hne := mt hrk_eq.mpr (ne_of_lt h); omega
        · intro h; have hne := mt hrk_eq.mp (by omega); omega
      · simp
      · obtain ⟨hrk_le, hrk_eq⟩ := hord' r₂ r₁ hgt (by omega)
        have hkle := hsa_le r₂ r₁ (le_of_lt hgt) hr₁
        rw [keyLe_iff] at hkle
        have hrk_eq' : sEnd.mem (e.bRk + s₀.mem (e.bSA + r₁)) =
            sEnd.mem (e.bRk + s₀.mem (e.bSA + r₂)) ↔
            k1 (s₀.mem (e.bSA + r₁)) = k1 (s₀.mem (e.bSA + r₂)) ∧
            k2 (s₀.mem (e.bSA + r₁)) = k2 (s₀.mem (e.bSA + r₂)) := by
          rw [eq_comm, hrk_eq]
          exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
        refine ⟨?_, hrk_eq'⟩
        constructor
        · intro h; omega
        · intro h; omega

private def fillDoubleKeysStep (x : (SAWork × ℕ) × ℕ) : Memory.Prog ℕ := do
  let w := x.1.1
  let d := x.1.2
  let i := x.2
  let r1 ← Memory.read (w.bISA + i)
  Memory.write (w.bK1 + i) r1
  if i + d < w.n then
    let r2 ← Memory.read (w.bISA + (i + d))
    Memory.write (w.bK2 + i) r2
    pure (i + 1)
  else
    Memory.write (w.bK2 + i) 0
    pure (i + 1)

private abbrev FillDoubleSafe (w : ℕ) (x : (SAWork × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  let ws := x.1.1
  let d := x.1.2
  let i := x.2
  Fits w (ws.bISA + i) ∧ Fits w (ws.bK1 + i) ∧ Fits w (ws.bK2 + i) ∧
  Fits w (i + d) ∧ Fits w (i + 1) ∧ (i + d < ws.n → Fits w (ws.bISA + (i + d)))

private theorem fillDoubleKeysStep_realizes :
    Realizes .exact fillDoubleKeysStep
      (appendWords (appendWords encSAWork wordWords) wordWords) wordWords
      FillDoubleSafe (fun _ _ => 0) := by
  unfold fillDoubleKeysStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, h6⟩
    first
    | assumption
    | exact h6 ‹_›

private theorem fillDoubleKeysStep_cost (ws : SAWork) (d idx : ℕ) (s : Memory.State) :
    memoryCost (fillDoubleKeysStep ((ws, d), idx)) s ≤ 4 := by
  unfold fillDoubleKeysStep; dsimp only
  exact memoryCost_read_bind_le (k := 3) fun _ _ =>
    memoryCost_write_bind_le (k := 2) fun _ _ =>
    memoryCost_ite_le
      (memoryCost_read_bind_le (k := 1) fun _ _ =>
        memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
      (by
        set s1 : Memory.State :=
          ⟨Function.update s.mem (ws.bK1 + idx) (s.mem (ws.bISA + idx)), s.frontier⟩
        have h1 : memoryCost (Memory.write (ws.bK2 + idx) 0 >>= fun _ => pure (idx + 1)) s1 ≤ 1 :=
          memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
        exact h1.trans (by decide))

private theorem fillDoubleKeys_spec {w : ℕ} (ws : SAWork) (d : ℕ) (s₀ : Memory.State)
    (hv : ValidSAWork ws s₀) (hfit : Fits w s₀.frontier) (hfit_nd : Fits w (ws.n + d))
    (hrk_fit : ∀ i < ws.n, Fits w (s₀.mem (ws.bISA + i))) :
    let p := iterate fillDoubleKeysStep (ws, d) ws.n 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe fillDoubleKeysStep FillDoubleSafe w (ws, d) ws.n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 4 * ws.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a < ws.bK1, s'.mem a = s₀.mem a) ∧
      (∀ i < ws.n, s'.mem (ws.bK1 + i) = s₀.mem (ws.bISA + i)) ∧
      (∀ i < ws.n, s'.mem (ws.bK2 + i) =
        if i + d < ws.n then s₀.mem (ws.bISA + (i + d)) else 0) := by
  have hbTmp := hv.hbTmp; have hbISA := hv.hbISA; have hbK1 := hv.hbK1
  have hbK2 := hv.hbK2; have hfr := hv.hfr
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = ws.n ∧ s.frontier = s₀.frontier ∧
    (∀ a < ws.bK1, s.mem a = s₀.mem a) ∧
    (∀ k < idx, s.mem (ws.bK1 + k) = s₀.mem (ws.bISA + k)) ∧
    (∀ k < idx, s.mem (ws.bK2 + k) =
      if k + d < ws.n then s₀.mem (ws.bISA + (k + d)) else 0)
  have hstep : ∀ rem idx s, Inv (rem + 1) idx s →
      FillDoubleSafe w ((ws, d), idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (fillDoubleKeysStep ((ws, d), idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (fillDoubleKeysStep ((ws, d), idx)))
              ((Memory.spec 0).clientState s (fillDoubleKeysStep ((ws, d), idx))) := by
    intro rem idx s ⟨hsum, hsfr, hpre, hk1, hk2⟩
    have hidx : idx < ws.n := by omega
    have hr1 : s.mem (ws.bISA + idx) = s₀.mem (ws.bISA + idx) := hpre _ (by omega)
    set v2 := if idx + d < ws.n then s₀.mem (ws.bISA + (idx + d)) else 0
    have hres : (Memory.spec 0).clientResult s (fillDoubleKeysStep ((ws, d), idx)) = idx + 1 := by
      unfold fillDoubleKeysStep; dsimp only
      by_cases hid : idx + d < ws.n
      · rw [ite_eq_left hid]; rfl
      · rw [ite_eq_right hid]; rfl
    have hst : (Memory.spec 0).clientState s (fillDoubleKeysStep ((ws, d), idx)) =
        ⟨Function.update (Function.update s.mem (ws.bK1 + idx) (s₀.mem (ws.bISA + idx)))
          (ws.bK2 + idx) v2, s.frontier⟩ := by
      unfold fillDoubleKeysStep; dsimp only
      change (Memory.spec 0).clientState
        ⟨Function.update s.mem (ws.bK1 + idx) (s.mem (ws.bISA + idx)), s.frontier⟩
        (if idx + d < ws.n then
          Memory.read (ws.bISA + (idx + d)) >>= fun r2 =>
          Memory.write (ws.bK2 + idx) r2 >>= fun _ => pure (idx + 1)
        else Memory.write (ws.bK2 + idx) 0 >>= fun _ => pure (idx + 1)) = _
      by_cases hid : idx + d < ws.n
      · have hv2 : v2 = s₀.mem (ws.bISA + (idx + d)) := by simp [v2, hid]
        rw [hv2, ite_eq_left hid, hr1]
        change (⟨Function.update (Function.update s.mem (ws.bK1 + idx) (s₀.mem (ws.bISA + idx)))
          (ws.bK2 + idx) (Function.update s.mem (ws.bK1 + idx) (s₀.mem (ws.bISA + idx))
            (ws.bISA + (idx + d))), s.frontier⟩ : Memory.State) = _
        rw [Function.update_of_ne (by omega), hpre _ (by omega)]
      · have hv2 : v2 = 0 := by simp [v2, hid]
        rw [hv2, ite_eq_right hid, hr1]; rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [FillDoubleSafe]
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
        hfit_nd.of_le (by omega), hfit.of_le (by omega), fun _ => hfit.of_le (by omega)⟩
    · unfold fillDoubleKeysStep; dsimp only
      refine validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (by rw [hr1]; exact hrk_fit idx hidx)
          (validHistory_ite
            (fun hid => validHistory_read_bind (by dsimp only; omega)
              (validHistory_write_bind (by dsimp only; omega) ?_ (validHistory_pure w _ _)))
            (fun _ => validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure w _ _))))
      dsimp only; rw [Function.update_of_ne (by omega), hpre _ (by omega)]
      exact hrk_fit (idx + d) hid
    · rw [hres, hst]; dsimp only [Inv]
      refine ⟨by omega, hsfr, fun a ha => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpre a ha
      · rw [Function.update_of_ne (by omega)]
        by_cases hki : k = idx
        · subst hki; simp
        · rw [Function.update_of_ne (by omega)]; exact hk1 k (by omega)
      · by_cases hki : k = idx
        · subst hki; simp [v2]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hk2 k (by omega)
  have hinit : Inv ws.n 0 s₀ :=
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv fillDoubleKeysStep FillDoubleSafe w (ws, d) Inv
    (fun rem idx s hI => let h := hstep rem idx s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_of_stepInv fillDoubleKeysStep w (ws, d) Inv
    (fun rem idx s hI => (hstep rem idx s hI).2) ws.n 0 s₀ hinit
  have hmc := memoryCost_iterate_le_of fillDoubleKeysStep 4 (ws, d)
    (fillDoubleKeysStep_cost ws d) ws.n 0 s₀
  obtain ⟨_, hfr', hpre', hk1', hk2'⟩ :=
    iterate_invariant_of fillDoubleKeysStep (ws, d) Inv
      (fun rem idx s hI => (hstep rem idx s hI).2.2) hinit
  exact ⟨hsafe, hvh, hmc, hfr', hpre',
    fun i hi => hk1' i (by omega), fun i hi => hk2' i (by omega)⟩

private def doublingRoundStep (x : SAWork × ℕ) : Memory.Prog ℕ := do
  let w := x.1
  let d := x.2
  let _ ← iterate fillDoubleKeysStep (w, d) w.n 0
  let _ ← mergeSortPairsProg ⟨w.n, w.bSA, w.bTmp, w.bK1, w.bK2, w.L⟩
  let _ ← assignRanksProg ⟨w.n, w.bSA, w.bK1, w.bK2, w.bISA⟩
  pure (d + d)

private abbrev DoublingRoundSafe (w : ℕ) (x : SAWork × ℕ) (s : Memory.State) : Prop :=
  let ws := x.1
  let d := x.2
  let s1 := (Memory.spec 0).clientState s (iterate fillDoubleKeysStep (ws, d) ws.n 0)
  let s2 := (Memory.spec 0).clientState s1
    (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩)
  iterationSafe fillDoubleKeysStep FillDoubleSafe w (ws, d) ws.n 0 s ∧
  MergeSortSafe w ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩ s1 ∧
  AssignRanksSafe w ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩ s2 ∧
  Fits w (d + d)

private theorem doublingRoundStep_realizes :
    Realizes .exact doublingRoundStep (appendWords encSAWork wordWords) wordWords
      DoublingRoundSafe (fun x _ => x.1.L * (2 * x.1.n + 1)) := by
  unfold doublingRoundStep
  realize [fillDoubleKeysStep_realizes, mergeSortPairsProg_realizes, assignRanksProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    assumption

private def scatterISAStep (x : SAWork × ℕ) : Memory.Prog ℕ := do
  let w := x.1
  let r := x.2
  let s ← Memory.read (w.bSA + r)
  Memory.write (w.bISA + s) r
  pure (r + 1)

private abbrev ScatterISASafe (w : ℕ) (x : SAWork × ℕ) (s : Memory.State) : Prop :=
  Fits w (x.1.bSA + x.2) ∧ Fits w (x.1.bISA + s.mem (x.1.bSA + x.2)) ∧ Fits w (x.2 + 1)

private theorem scatterISAStep_realizes :
    Realizes .exact scatterISAStep (appendWords encSAWork wordWords) wordWords
      ScatterISASafe (fun _ _ => 0) := by
  unfold scatterISAStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

private theorem scatterISA_spec {w : ℕ} (ws : SAWork) (s₀ : Memory.State)
    (hv : ValidSAWork ws s₀) (hfit : Fits w s₀.frontier)
    (hperm : (memSlice s₀.mem ws.bSA ws.n).Perm (List.range ws.n)) :
    let p := iterate scatterISAStep ws ws.n 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe scatterISAStep ScatterISASafe w ws ws.n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * ws.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(ws.bISA ≤ a ∧ a < ws.bISA + ws.n) → s'.mem a = s₀.mem a) ∧
      (∀ s < ws.n,
        s'.mem (ws.bISA + s) = (rankArray ws.n (memSlice s₀.mem ws.bSA ws.n))[s]!) := by
  have hbTmp := hv.hbTmp; have hbISA := hv.hbISA; have hbK1 := hv.hbK1
  have hbK2 := hv.hbK2; have hfr := hv.hfr
  set sa := memSlice s₀.mem ws.bSA ws.n
  have hnodup : sa.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hsa_lt : ∀ r < ws.n, s₀.mem (ws.bSA + r) < ws.n := fun _ hr => memSlice_perm_lt hperm hr
  have hsa_inj : ∀ r₁ r₂, r₁ < ws.n → r₂ < ws.n →
      s₀.mem (ws.bSA + r₁) = s₀.mem (ws.bSA + r₂) → r₁ = r₂ :=
    fun _ _ h1 h2 heq => memSlice_perm_inj hperm h1 h2 heq
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = ws.n ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(ws.bISA ≤ a ∧ a < ws.bISA + ws.n) → s.mem a = s₀.mem a) ∧
    (∀ r < idx, s.mem (ws.bISA + s₀.mem (ws.bSA + r)) = r)
  have hstep : ∀ rem idx s, Inv (rem + 1) idx s →
      ScatterISASafe w (ws, idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (scatterISAStep (ws, idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (scatterISAStep (ws, idx)))
              ((Memory.spec 0).clientState s (scatterISAStep (ws, idx))) := by
    intro rem idx s ⟨hsum, hsfr, hframe, hscat⟩
    have hidx : idx < ws.n := by omega
    have hsa_eq : s.mem (ws.bSA + idx) = s₀.mem (ws.bSA + idx) := hframe _ (by omega)
    have hval_lt : s₀.mem (ws.bSA + idx) < ws.n := hsa_lt idx hidx
    have hres : (Memory.spec 0).clientResult s (scatterISAStep (ws, idx)) = idx + 1 := rfl
    have hst : (Memory.spec 0).clientState s (scatterISAStep (ws, idx)) =
        ⟨Function.update s.mem (ws.bISA + s₀.mem (ws.bSA + idx)) idx, s.frontier⟩ := by
      change (⟨Function.update s.mem (ws.bISA + s.mem (ws.bSA + idx)) idx, s.frontier⟩ :
        Memory.State) = _
      rw [hsa_eq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ScatterISASafe]
      exact ⟨hfit.of_le (by omega), by rw [hsa_eq]; exact hfit.of_le (by omega),
        hfit.of_le (by omega)⟩
    · unfold scatterISAStep; dsimp only
      exact validHistory_read_bind (by omega)
        (validHistory_write_bind (by rw [hsa_eq]; omega) (hfit.of_le (by omega))
          (validHistory_pure w _ _))
    · rw [hres, hst]; dsimp only [Inv]
      refine ⟨by omega, hsfr, fun a ha => ?_, fun r hr => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hframe a ha
      · by_cases hri : r = idx
        · subst hri; simp
        · rw [Function.update_of_ne (by
            intro heq; have := hsa_inj r idx (by omega) hidx (by omega); omega)]
          exact hscat r (by omega)
  have hinit : Inv ws.n 0 s₀ :=
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv scatterISAStep ScatterISASafe w ws Inv
    (fun rem idx s hI => let h := hstep rem idx s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_of_stepInv scatterISAStep w ws Inv
    (fun rem idx s hI => (hstep rem idx s hI).2) ws.n 0 s₀ hinit
  have hmc : memoryCost (iterate scatterISAStep ws ws.n 0) s₀ ≤ 2 * ws.n := by
    refine memoryCost_iterate_le_of scatterISAStep 2 ws (fun idx s => ?_) ws.n 0 s₀
    unfold scatterISAStep; dsimp only
    exact memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  obtain ⟨_, hfr', hframe', hscat'⟩ :=
    iterate_invariant_of scatterISAStep ws Inv (fun rem idx s hI => (hstep rem idx s hI).2.2) hinit
  refine ⟨hsafe, hvh, hmc, hfr', hframe', fun s hs => ?_⟩
  have hmem : s ∈ sa := hperm.symm.subset (List.mem_range.mpr hs)
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hmem
  have hrn : r < ws.n := by simpa [sa] using hr
  have hs_eq : s₀.mem (ws.bSA + r) = s := by simpa [sa] using hr_eq
  rw [← hs_eq, hscat' r (by omega)]
  have hget := getElem!_rankArray (n := ws.n) hnodup
    (fun x hx => List.mem_range.mp (hperm.subset hx)) hr
  simpa [sa] using hget.symm

/-! ## Prefix-Doubling Suffix Array Construction (`buildSAProg`) -/

/-- Build the suffix array `SA[0..n)` and inverse suffix array `ISA[0..n)` for the text
`T[0..n)` stored at `args.tBase` in `O(n log² n)` memory operations and `5 * n` words of space. -/
def buildSAProg (args : SAArgs) : Memory.Prog SAWork := do
  let bSA ← Memory.allocDirty args.n
  let bTmp ← Memory.allocDirty args.n
  let bISA ← Memory.allocDirty args.n
  let bK1 ← Memory.allocDirty args.n
  let bK2 ← Memory.allocDirty args.n
  let ws : SAWork := ⟨args.n, args.tBase, bSA, bTmp, bISA, bK1, bK2, args.L⟩
  let _ ← iterate initSAKeysStep ws ws.n 0
  let _ ← mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩
  let _ ← assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩
  let _ ← iterate doublingRoundStep ws ws.L 1
  let _ ← iterate scatterISAStep ws ws.n 0
  pure ws

/-- Local work budget of `buildSAProg` (`O(n log² n)`). -/
@[expose] def buildSAWork (args : SAArgs) : ℕ :=
  args.L * (args.L * (2 * args.n + 1) + 1) + args.L * (2 * args.n + 1)

/-- Closed-form polynomial expression for `buildSAWork`. -/
theorem buildSAWork_eq_poly (args : SAArgs) :
    buildSAWork args = args.L * (args.L * (2 * args.n + 1) + 1) + args.L * (2 * args.n + 1) := rfl

/-- Domain predicate for `buildSAProg` realization. -/
def BuildSASafe (w : ℕ) (args : SAArgs) (s₀ : Memory.State) : Prop :=
  let bSA := s₀.frontier
  let bTmp := bSA + args.n
  let bISA := bTmp + args.n
  let bK1 := bISA + args.n
  let bK2 := bK1 + args.n
  let sA : Memory.State := ⟨s₀.mem, bK2 + args.n⟩
  let ws : SAWork := ⟨args.n, args.tBase, bSA, bTmp, bISA, bK1, bK2, args.L⟩
  let s1 := (Memory.spec 0).clientState sA (iterate initSAKeysStep ws ws.n 0)
  let s2 := (Memory.spec 0).clientState s1
    (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩)
  let s3 := (Memory.spec 0).clientState s2
    (assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩)
  let s4 := (Memory.spec 0).clientState s3 (iterate doublingRoundStep ws ws.L 1)
  Fits w 1 ∧
  iterationSafe initSAKeysStep InitSAKeysSafe w ws ws.n 0 sA ∧
  MergeSortSafe w ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩ s1 ∧
  AssignRanksSafe w ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩ s2 ∧
  iterationSafe doublingRoundStep DoublingRoundSafe w ws ws.L 1 s3 ∧
  iterationSafe scatterISAStep ScatterISASafe w ws ws.n 0 s4

private theorem iterationWork_const_sa {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (m : ℕ) (a : σ) (t : Memory.State) :
    iterationWork body (fun _ _ => c) d m a t = m * (c + 1) := by
  induction m generalizing a t with
  | zero => simp [iterationWork]
  | succ m ih => simp only [iterationWork, ih]; ring

/-- Word-RAM realization certificate for `buildSAProg`. -/
theorem buildSAProg_realizes :
    Realizes .exact buildSAProg encSAArgs encSAWork BuildSASafe
      (fun args _ => buildSAWork args) := by
  unfold buildSAProg
  realize [initSAKeysStep_realizes, mergeSortPairsProg_realizes, assignRanksProg_realizes,
    doublingRoundStep_realizes, scatterISAStep_realizes]
  all_goals
    rcases h with ⟨hfit1, h1, h2, h3, h4, h5⟩
    first
    | assumption
    | exact iterationSafe_map_env_sa
        (f := fun d' : (((((SAArgs × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
          (⟨d'.1.1.1.1.1.n, d'.1.1.1.1.1.tBase, d'.1.1.1.1.2, d'.1.1.1.2, d'.1.1.2, d'.1.2,
            d'.2, d'.1.1.1.1.1.L⟩ : SAWork))
        initSAKeysStep InitSAKeysSafe w _ d.n 0 _ h1
    | exact iterationSafe_map_env_sa
        (f := fun d' :
          ((((((((SAArgs × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
          (⟨d'.1.1.1.1.1.1.1.1.n, d'.1.1.1.1.1.1.1.1.tBase, d'.1.1.1.1.1.1.1.2,
            d'.1.1.1.1.1.1.2, d'.1.1.1.1.1.2, d'.1.1.1.1.2, d'.1.1.1.2,
            d'.1.1.1.1.1.1.1.1.L⟩ : SAWork))
        doublingRoundStep DoublingRoundSafe w _ d.L 1 _ h4
    | exact iterationSafe_map_env_sa
        (f := fun d' :
          (((((((((SAArgs × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
          (⟨d'.1.1.1.1.1.1.1.1.1.n, d'.1.1.1.1.1.1.1.1.1.tBase, d'.1.1.1.1.1.1.1.1.2,
            d'.1.1.1.1.1.1.1.2, d'.1.1.1.1.1.1.2, d'.1.1.1.1.1.2, d'.1.1.1.1.2,
            d'.1.1.1.1.1.1.1.1.1.L⟩ : SAWork))
        scatterISAStep ScatterISASafe w _ d.n 0 _ h5
    | (simp only [buildSAWork]; rw [iterationWork_const_sa]; omega)

/-- **Prefix-doubling suffix array specification (`O(n log² n)` memory ops, `5 * n` words):**
given `args.n ≤ 2 ^ args.L` and `T = memSlice s₀.mem args.tBase args.n` in `w`-bit words,
`buildSAProg args` allocates `5 * args.n` words without modifying `[0, s₀.frontier)`, builds a
valid `SAWork` whose `bSA` satisfies `IsSuffixArray T sa` and whose `bISA` equals `rankArray n sa`,
using at most `40 * args.n * (args.L + 1) ^ 2 + 5` memory operations. -/
theorem buildSAProg_spec {w : ℕ} (args : SAArgs) (s₀ : Memory.State)
    (htBase : args.tBase + args.n ≤ s₀.frontier) (hnL : args.n ≤ 2 ^ args.L)
    (hfit_fr : Fits w (s₀.frontier + 5 * args.n)) (hfit_pow : Fits w (args.n + 2 ^ args.L))
    (hfit_1 : Fits w 1) (hfit_T : ∀ i < args.n, Fits w (s₀.mem (args.tBase + i))) :
    let ws := (Memory.spec 0).clientResult s₀ (buildSAProg args)
    let s' := (Memory.spec 0).clientState s₀ (buildSAProg args)
    BuildSASafe w args s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (buildSAProg args)) ∧
      memoryCost (buildSAProg args) s₀ ≤ 40 * args.n * (args.L + 1) ^ 2 + 5 ∧
      s'.frontier = s₀.frontier + 5 * args.n ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      ws.n = args.n ∧ ws.tBase = args.tBase ∧ ws.L = args.L ∧ ValidSAWork ws s' ∧
      IsSuffixArray (memSlice s₀.mem args.tBase args.n) (memSlice s'.mem ws.bSA args.n) ∧
      (∀ s < args.n, s'.mem (ws.bISA + s) =
        (rankArray args.n (memSlice s'.mem ws.bSA args.n))[s]!) := by
  set T := memSlice s₀.mem args.tBase args.n
  have hTlen : T.length = args.n := length_memSlice _ _ _
  set bSA := s₀.frontier; set bTmp := bSA + args.n; set bISA := bTmp + args.n
  set bK1 := bISA + args.n; set bK2 := bK1 + args.n
  set sA : Memory.State := ⟨s₀.mem, bK2 + args.n⟩
  set ws : SAWork := ⟨args.n, args.tBase, bSA, bTmp, bISA, bK1, bK2, args.L⟩
  have hws_n : ws.n = args.n := rfl; have hws_L : ws.L = args.L := rfl
  have hws_SA : ws.bSA = s₀.frontier := rfl; have hws_Tmp : ws.bTmp = ws.bSA + ws.n := rfl
  have hws_ISA : ws.bISA = ws.bTmp + ws.n := rfl; have hws_K1 : ws.bK1 = ws.bISA + ws.n := rfl
  have hws_K2 : ws.bK2 = ws.bK1 + ws.n := rfl
  have hsA_fr : sA.frontier = s₀.frontier + 5 * args.n := by
    simp only [sA, bK2, bK1, bISA, bTmp, bSA]; omega
  have hvA : ValidSAWork ws sA := ⟨htBase, rfl, rfl, rfl, rfl, le_rfl⟩
  have hfitA : Fits w sA.frontier := hsA_fr.symm ▸ hfit_fr
  obtain ⟨hsafe1, hv1, hmc1, hfr1, hpre1, hsa1, hk1_1, hk2_1⟩ :=
    initSAKeys_spec ws sA hvA hfitA hfit_T
  set s1 := (Memory.spec 0).clientState sA (iterate initSAKeysStep ws ws.n 0)
  have hv1W : ValidSAWork ws s1 := ⟨htBase, rfl, rfl, rfl, rfl, by rw [hfr1]⟩
  have hbound1 : ∀ k < ws.n, s1.mem (ws.bSA + k) < ws.n := fun k hk => by
    have hget := congrArg (fun l => l[k]?) hsa1
    rw [List.getElem?_eq_getElem (by simp [hk]), getElem_memSlice,
      List.getElem?_eq_getElem (by simp [hk]), List.getElem_range] at hget
    have := Option.some.inj hget; omega
  obtain ⟨hsafe2, hv2, hmc2, hfr2, hframe2, hperm2, hsort2⟩ :=
    mergeSortPairsProg_spec ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩ s1
      hv1W.toValidSortEnv hnL (hfr1.symm ▸ hfitA) hfit_1 hfit_pow hbound1
  dsimp only at hmc2 hfr2 hframe2 hperm2 hsort2
  set s2 := (Memory.spec 0).clientState s1
    (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩)
  have hperm2' : (memSlice s2.mem ws.bSA ws.n).Perm (List.range ws.n) := hsa1 ▸ hperm2
  have hsort2' : (memSlice s2.mem ws.bSA ws.n).Pairwise
      (KeyLe (fun a => s2.mem (ws.bK1 + a)) (fun a => s2.mem (ws.bK2 + a))) := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsort2
    have ha_lt : a < ws.n := List.mem_range.mp (hperm2'.subset ha)
    have hb_lt : b < ws.n := List.mem_range.mp (hperm2'.subset hb)
    have h1a : s2.mem (ws.bK1 + a) = s1.mem (ws.bK1 + a) := hframe2 _ (by omega) (by omega)
    have h2a : s2.mem (ws.bK2 + a) = s1.mem (ws.bK2 + a) := hframe2 _ (by omega) (by omega)
    have h1b : s2.mem (ws.bK1 + b) = s1.mem (ws.bK1 + b) := hframe2 _ (by omega) (by omega)
    have h2b : s2.mem (ws.bK2 + b) = s1.mem (ws.bK2 + b) := hframe2 _ (by omega) (by omega)
    rw [keyLe_iff] at hab ⊢; rw [h1a, h2a, h1b, h2b]; exact hab
  obtain ⟨hsafe3, hv3, hmc3, hfr3, hframe3, hrk_bd3, hrk_ord3⟩ :=
    assignRanksProg_spec ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩ s2
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
      (Or.inl (by dsimp only; omega)) (by rw [hfr2, hfr1]; exact hfitA) hfit_1 hperm2' hsort2'
  dsimp only at hmc3 hfr3 hframe3 hrk_bd3 hrk_ord3
  set s3 := (Memory.spec 0).clientState s2
    (assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩)
  have hpre3 : ∀ a < s₀.frontier, s3.mem a = s₀.mem a := fun a ha => by
    rw [hframe3 a (by omega), hframe2 a (by omega) (by omega), hpre1 a (by omega)]
  have hperm3 : (memSlice s3.mem ws.bSA ws.n).Perm (List.range ws.n) := by
    rw [memSlice_congr fun k hk => hframe3 _ (by omega)]; exact hperm2'
  have hsort3 : (memSlice s3.mem ws.bSA ws.n).Pairwise
      (fun i j => sufTake T 1 i ≤ sufTake T 1 j) := by
    rw [memSlice_congr fun k hk => hframe3 _ (by omega)]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsort2
    have ha_lt : a < T.length := by rw [hTlen]; exact List.mem_range.mp (hperm2'.subset ha)
    have hb_lt : b < T.length := by rw [hTlen]; exact List.mem_range.mp (hperm2'.subset hb)
    exact (keyLe_one_iff (fun i hi => by
        rw [hk1_1 i (by omega)]; exact (getElem_memSlice _ _ _ i hi).symm)
      (fun i hi => hk2_1 i (by omega)) ha_lt hb_lt).mp hab
  have hrk3 : RankSpec T 1 (fun a => s3.mem (ws.bISA + a)) := by
    have hk1_s2 : ∀ i (hi : i < T.length), s2.mem (ws.bK1 + i) = T[i]'hi := fun i hi => by
      rw [hframe2 _ (by omega) (by omega), hk1_1 i (by omega)]
      exact (getElem_memSlice _ _ _ i hi).symm
    have hk2_s2 : ∀ i < T.length, s2.mem (ws.bK2 + i) = 0 := fun i hi => by
      rw [hframe2 _ (by omega) (by omega), hk2_1 i (by omega)]
    refine ⟨fun i hi => by rw [hTlen] at hi ⊢; exact hrk_bd3 i hi, fun i hi j hj => ?_⟩
    obtain ⟨hlt_iff, heq_iff⟩ := hrk_ord3 i (by omega) j (by omega)
    refine ⟨?_, ?_⟩
    · rw [hlt_iff, sufTake_one_eq hi, sufTake_one_eq hj, hk1_s2 i hi, hk1_s2 j hj,
        hk2_s2 i hi, hk2_s2 j hj]
      simp only [lt_self_iff_false, and_false, or_false]
      refine ⟨fun h => List.Lex.rel h, fun h => ?_⟩
      have h' : List.Lex (· < ·) [T[i]] [T[j]] := h
      rw [List.cons_lex_cons_iff] at h'
      rcases h' with hlt | ⟨_, hnil⟩
      · exact hlt
      · cases hnil
    · rw [heq_iff, keyEq_one_iff hk1_s2 hk2_s2 hi hj]
  let InvD : ℕ → ℕ → Memory.State → Prop := fun rem d s =>
    d = 2 ^ (args.L - rem) ∧ rem ≤ args.L ∧ s.frontier = sA.frontier ∧
    (∀ a < s₀.frontier, s.mem a = s₀.mem a) ∧
    (memSlice s.mem ws.bSA ws.n).Perm (List.range ws.n) ∧
    (memSlice s.mem ws.bSA ws.n).Pairwise (fun i j => sufTake T d i ≤ sufTake T d j) ∧
    RankSpec T d (fun a => s.mem (ws.bISA + a))
  have hstepD : ∀ rem d s, InvD (rem + 1) d s →
      DoublingRoundSafe w (ws, d) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (doublingRoundStep (ws, d))) ∧
      memoryCost (doublingRoundStep (ws, d)) s ≤ (10 + 9 * args.L) * args.n ∧
      InvD rem ((Memory.spec 0).clientResult s (doublingRoundStep (ws, d)))
               ((Memory.spec 0).clientState s (doublingRoundStep (ws, d))) := by
    intro rem d s ⟨hd_eq, hrem, hsfr, hpre, hperm, _, hrk⟩
    have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.two_pow_pos _
    have h2d_le : d + d ≤ 2 ^ args.L := by
      have h1 : 2 ^ (args.L - (rem + 1) + 1) ≤ 2 ^ args.L :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [hd_eq, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]; exact h1
    have hv_s : ValidSAWork ws s := ⟨htBase, rfl, rfl, rfl, rfl, by rw [hsfr]⟩
    have hrk_fit : ∀ i < ws.n, Fits w (s.mem (ws.bISA + i)) := fun i hi => by
      have hle := (hrk.1 i (by rw [hTlen]; exact hi)).2; dsimp only at hle; rw [hTlen] at hle
      exact hfitA.of_le (by rw [hsA_fr]; omega)
    obtain ⟨hsF, hvF, hmcF, hfrF, hpreF, hk1F, hk2F⟩ :=
      fillDoubleKeys_spec ws d s hv_s (hsfr.symm ▸ hfitA)
        (hfit_pow.of_le (by omega)) hrk_fit
    set sF := (Memory.spec 0).clientState s (iterate fillDoubleKeysStep (ws, d) ws.n 0)
    have hvF_W : ValidSAWork ws sF := ⟨htBase, rfl, rfl, rfl, rfl, by rw [hfrF, hsfr]⟩
    have hsa_eqF : memSlice sF.mem ws.bSA ws.n = memSlice s.mem ws.bSA ws.n :=
      memSlice_congr fun k hk => hpreF _ (by omega)
    have hboundF : ∀ k < ws.n, sF.mem (ws.bSA + k) < ws.n := fun k hk =>
      memSlice_perm_lt (hsa_eqF.symm ▸ hperm) hk
    obtain ⟨hsM, hvM, hmcM, hfrM, hframeM, hpermM, hsortM⟩ :=
      mergeSortPairsProg_spec ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩ sF
        hvF_W.toValidSortEnv hnL (by rw [hfrF, hsfr]; exact hfitA) hfit_1 hfit_pow hboundF
    dsimp only at hmcM hfrM hframeM hpermM hsortM
    set sM := (Memory.spec 0).clientState sF
      (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩)
    have hpermM' : (memSlice sM.mem ws.bSA ws.n).Perm (List.range ws.n) := by
      rw [hsa_eqF] at hpermM; exact hpermM.trans hperm
    have hk1M : ∀ i < ws.n, sM.mem (ws.bK1 + i) = sF.mem (ws.bK1 + i) := fun i hi =>
      hframeM _ (by omega) (by omega)
    have hk2M : ∀ i < ws.n, sM.mem (ws.bK2 + i) = sF.mem (ws.bK2 + i) := fun i hi =>
      hframeM _ (by omega) (by omega)
    have hsortM' : (memSlice sM.mem ws.bSA ws.n).Pairwise
        (KeyLe (fun a => sM.mem (ws.bK1 + a)) (fun a => sM.mem (ws.bK2 + a))) := by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsortM
      have ha_lt : a < ws.n := List.mem_range.mp (hpermM'.subset ha)
      have hb_lt : b < ws.n := List.mem_range.mp (hpermM'.subset hb)
      rw [keyLe_iff] at hab ⊢
      rw [hk1M a ha_lt, hk2M a ha_lt, hk1M b hb_lt, hk2M b hb_lt]; exact hab
    obtain ⟨hsR, hvR, hmcR, hfrR, hframeR, hrk_bdR, hrk_ordR⟩ :=
      assignRanksProg_spec ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩ sM
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (Or.inr (by dsimp only; omega)) (Or.inl (by dsimp only; omega))
        (Or.inl (by dsimp only; omega))
        (by rw [hfrM, hfrF, hsfr]; exact hfitA) hfit_1 hpermM' hsortM'
    dsimp only at hmcR hfrR hframeR hrk_bdR hrk_ordR
    set sR := (Memory.spec 0).clientState sM
      (assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩)
    have hres_eq : (Memory.spec 0).clientResult s (doublingRoundStep (ws, d)) = d + d := by
      unfold doublingRoundStep; dsimp only
      rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
    have hst_eq : (Memory.spec 0).clientState s (doublingRoundStep (ws, d)) = sR := by
      unfold doublingRoundStep; dsimp only
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    have hvh_D : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (doublingRoundStep (ws, d))) := by
      unfold doublingRoundStep; dsimp only
      exact validHistory_bind_step hvF (validHistory_bind_step hvM
        (validHistory_bind_step hvR (validHistory_pure w _ _)))
    have hmc_D : memoryCost (doublingRoundStep (ws, d)) s ≤ (10 + 9 * args.L) * args.n := by
      unfold doublingRoundStep; dsimp only
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
      have hmul : (10 + 9 * args.L) * args.n = 4 * ws.n + 9 * ws.n * ws.L + 6 * ws.n := by
        rw [hws_n, hws_L]; ring
      change memoryCost (iterate fillDoubleKeysStep (ws, d) ws.n 0) s +
        (memoryCost (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩) sF +
          (memoryCost (assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩) sM + 0)) ≤ _
      omega
    refine ⟨⟨hsF, hsM, hsR, hfit_pow.of_le (by omega)⟩, hvh_D, hmc_D, ?_⟩
    rw [hres_eq, hst_eq]
    have h2d_eq : d + d = 2 ^ (args.L - rem) := by
      rw [hd_eq, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    have hsa_eqR : memSlice sR.mem ws.bSA ws.n = memSlice sM.mem ws.bSA ws.n :=
      memSlice_congr fun k hk => hframeR _ (by omega)
    have hk1_T : ∀ i < T.length, sF.mem (ws.bK1 + i) = s.mem (ws.bISA + i) := fun i hi =>
      hk1F i (by omega)
    have hk2_T : ∀ i < T.length, sF.mem (ws.bK2 + i) =
        if i + d < T.length then s.mem (ws.bISA + (i + d)) else 0 := fun i hi => by
      rw [hk2F i (by omega), hTlen]
    refine ⟨h2d_eq, by omega, hfrR.trans (hfrM.trans (hfrF.trans hsfr)), fun a ha => ?_,
      hsa_eqR ▸ hpermM', ?_, ?_⟩
    · rw [hframeR a (by omega), hframeM a (by omega) (by omega), hpreF a (by omega)]
      exact hpre a ha
    · rw [hsa_eqR]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsortM
      have ha_lt : a < T.length := by rw [hTlen]; exact List.mem_range.mp (hpermM'.subset ha)
      have hb_lt : b < T.length := by rw [hTlen]; exact List.mem_range.mp (hpermM'.subset hb)
      exact (keyLe_double_iff hd_pos hrk hk1_T hk2_T ha_lt hb_lt).mp hab
    · refine ⟨fun i hi => by rw [hTlen] at hi ⊢; exact hrk_bdR i hi, fun i hi j hj => ?_⟩
      obtain ⟨hlt_iff, heq_iff⟩ := hrk_ordR i (by omega) j (by omega)
      have hk1M_T : ∀ a < T.length, sM.mem (ws.bK1 + a) = s.mem (ws.bISA + a) := fun a ha => by
        rw [hk1M a (by omega)]; exact hk1_T a ha
      have hk2M_T : ∀ a < T.length, sM.mem (ws.bK2 + a) =
          if a + d < T.length then s.mem (ws.bISA + (a + d)) else 0 := fun a ha => by
        rw [hk2M a (by omega)]; exact hk2_T a ha
      refine ⟨?_, ?_⟩
      · rw [hlt_iff]
        refine ⟨keyLt_double_imp hd_pos hrk hk1M_T hk2M_T hi hj, fun hlt => ?_⟩
        by_contra hnot
        have hge : KeyLe (fun a => sM.mem (ws.bK1 + a)) (fun a => sM.mem (ws.bK2 + a)) j i := by
          rw [keyLe_iff]; omega
        exact not_lt_of_ge ((keyLe_double_iff hd_pos hrk hk1M_T hk2M_T hj hi).mp hge) hlt
      · rw [heq_iff, keyEq_double_iff hd_pos hrk hk1M_T hk2M_T hi hj]
  have hinitD : InvD args.L 1 s3 :=
    ⟨by simp, le_rfl, hfr3.trans (hfr2.trans hfr1), hpre3, hperm3, hsort3, hrk3⟩
  have hsafe4 := iterationSafe_of_stepInv doublingRoundStep DoublingRoundSafe w ws InvD
    (fun rem d s hI => let h := hstepD rem d s hI; ⟨h.1, h.2.2.2⟩) hinitD
  have hvh4 := validHistory_iterate_of_stepInv doublingRoundStep w ws InvD
    (fun rem d s hI => let h := hstepD rem d s hI; ⟨h.2.1, h.2.2.2⟩) args.L 1 s3 hinitD
  have hmc4 : ∀ rem d s, InvD rem d s →
      memoryCost (iterate doublingRoundStep ws rem d) s ≤ rem * ((10 + 9 * args.L) * args.n) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro d s hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepD rem d s hI
      change memoryCost (doublingRoundStep (ws, d) >>= iterate doublingRoundStep ws rem) s ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
  obtain ⟨hd_end, _, hfr4, hpre4, hperm4, hsort4, _⟩ :=
    iterate_invariant_of doublingRoundStep ws InvD
      (fun rem d s hI => (hstepD rem d s hI).2.2.2) hinitD
  set s4 := (Memory.spec 0).clientState s3 (iterate doublingRoundStep ws ws.L 1)
  have hv4W : ValidSAWork ws s4 := ⟨htBase, rfl, rfl, rfl, rfl, by rw [hfr4]⟩
  obtain ⟨hsafe5, hv5, hmc5, hfr5, hframe5, hisa5⟩ :=
    scatterISA_spec (w := w) ws s4 hv4W (hfr4.symm ▸ hfitA) hperm4
  set s5 := (Memory.spec 0).clientState s4 (iterate scatterISAStep ws ws.n 0)
  have hres_all : (Memory.spec 0).clientResult s₀ (buildSAProg args) = ws := by
    unfold buildSAProg
    simp only [clientResult_bind, clientResult_allocDirty, clientResult_pure]; rfl
  have hst_all : (Memory.spec 0).clientState s₀ (buildSAProg args) = s5 := by
    unfold buildSAProg
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure]
  have hvh_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (buildSAProg args)) := by
    unfold buildSAProg
    refine validHistory_allocDirty_bind (hfit_fr.of_le (by omega))
      (validHistory_allocDirty_bind (by dsimp only; exact hfit_fr.of_le (by omega))
        (validHistory_allocDirty_bind (by dsimp only; exact hfit_fr.of_le (by omega))
          (validHistory_allocDirty_bind (by dsimp only; exact hfit_fr.of_le (by omega))
            (validHistory_allocDirty_bind (by dsimp only; exact hfit_fr.of_le (by omega)) ?_))))
    exact validHistory_bind_step hv1 (validHistory_bind_step hv2 (validHistory_bind_step hv3
      (validHistory_bind_step hvh4 (validHistory_bind_step hv5 (validHistory_pure w _ _)))))
  have hmc_all : memoryCost (buildSAProg args) s₀ ≤ 40 * args.n * (args.L + 1) ^ 2 + 5 := by
    unfold buildSAProg
    have h4 := hmc4 args.L 1 s3 hinitD
    have halg : 4 * args.n + 9 * args.n * args.L + 6 * args.n +
        args.L * ((10 + 9 * args.L) * args.n) + 2 * args.n ≤ 40 * args.n * (args.L + 1) ^ 2 := by
      have h1 : 4 * args.n + 9 * args.n * args.L + 6 * args.n +
          args.L * ((10 + 9 * args.L) * args.n) + 2 * args.n =
          9 * args.n * (args.L * args.L) + 19 * args.n * args.L + 12 * args.n := by ring
      have h2 : 40 * args.n * (args.L + 1) ^ 2 =
          40 * args.n * (args.L * args.L) + 80 * args.n * args.L + 40 * args.n := by ring
      rw [h1, h2]
      have := Nat.mul_le_mul_right (args.L * args.L) (show 9 * args.n ≤ 40 * args.n by omega)
      have := Nat.mul_le_mul_right args.L (show 19 * args.n ≤ 80 * args.n by omega)
      omega
    simp only [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, memoryCost_pure]
    change 1 + (1 + (1 + (1 + (1 + (memoryCost (iterate initSAKeysStep ws ws.n 0) sA +
      (memoryCost (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩) s1 +
      (memoryCost (assignRanksProg ⟨ws.n, ws.bSA, ws.bK1, ws.bK2, ws.bISA⟩) s2 +
      (memoryCost (iterate doublingRoundStep ws args.L 1) s3 +
      (memoryCost (iterate scatterISAStep ws ws.n 0) s4 + 0))))))))) ≤ _
    have hmc2' : memoryCost (mergeSortPairsProg ⟨ws.n, ws.bSA, ws.bTmp, ws.bK1, ws.bK2, ws.L⟩) s1 ≤
        9 * args.n * args.L := hmc2
    omega
  have hsa5_eq : memSlice s5.mem ws.bSA ws.n = memSlice s4.mem ws.bSA ws.n :=
    memSlice_congr fun k hk => hframe5 _ (by omega)
  have hd_ge : T.length ≤
      (Memory.spec 0).clientResult s3 (iterate doublingRoundStep ws ws.L 1) := by
    rw [hd_end, Nat.sub_zero, hTlen]; exact hnL
  refine ⟨⟨hfit_1, hsafe1, hsafe2, hsafe3, hsafe4, hsafe5⟩, hvh_all, hmc_all,
    by rw [hst_all, hfr5, hfr4, hsA_fr],
    fun a ha => by rw [hst_all, hframe5 a (by omega)]; exact hpre4 a ha,
    by rw [hres_all], by rw [hres_all], by rw [hres_all],
    by rw [hres_all, hst_all]; exact ⟨htBase, rfl, rfl, rfl, rfl, by rw [hfr5, hfr4]⟩,
    by rw [hres_all, hst_all, hsa5_eq]
       exact isSuffixArray_of_sufTake_sorted hd_ge (hTlen.symm ▸ hperm4) hsort4,
    fun s hs => by rw [hres_all, hst_all, hsa5_eq]; exact hisa5 s hs⟩

end Papers.arxiv_2403_09893
