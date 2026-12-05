module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PascalDP
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Realized Word-RAM Range-Sum, Accumulation, and Scaling Subroutines

This module provides the block-index decomposition of `[0, pascalTotalLen D q)` together with
three core `Realizes .exact` (width-blind, deterministic) Word-RAM subroutines used to prepare the
polynomial-method matrices:

1. `sumRangeProg`: sums `len` consecutive words starting at `base` (used to compute the empirical
   bit count `S_X` of `X` in `O(n d)` steps).
2. `accumPascalProg`: accumulates the degree-`≤ q` Pascal-DP buffer into a flat `M_tot`-word counter
   array `uAccBase`.
3. `scaleXRowProg`: multiplies each degree-`t` block of `uAccBase` by `Signed.encode (newtonCoeff
   a b q t)` via `signedMulProg` into one row of `X'`.

## Main definitions

* `sumRangeProg`, `accumPascalProg`, `scaleXRowProg`.

## Main results

* `exists_pascal_block`, `pascal_block_inj`: unique block decomposition of `[0, pascalTotalLen)`.
* `sumRangeProg_realizes`, `sumRangeProg_spec`, `sumRange_vecPairInput_X`.
* `accumPascalProg_realizes`, `accumPascalProg_spec`.
* `scaleXRowProg_realizes`, `scaleXRowProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BigOperators

/-- Congruence for `iterationWork` holding the loop environment `d` fixed. -/
theorem iterationWork_congr_env {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w1 w2 : δ × σ → Memory.State → ℕ} {d : δ} (h : ∀ a s, w1 (d, a) s = w2 (d, a) s) :
    ∀ (n : ℕ) (a : σ) (s : Memory.State),
      iterationWork body w1 d n a s = iterationWork body w2 d n a s := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro a s
    simp only [iterationWork, h, ih]

/-! ### 0. Block decomposition of `[0, pascalTotalLen D q)` -/

/-- Explicit sum formula for `pascalPrefixLen D m`. -/
theorem pascalPrefixLen_eq_sum (D m : ℕ) :
    pascalPrefixLen D m = ∑ r ∈ Finset.range m, D.choose r := by
  induction m with
  | zero => rw [pascalPrefixLen_zero]; simp
  | succ m ih => rw [pascalPrefixLen_succ, ih, Finset.sum_range_succ]

/-- `pascalTotalLen D q` equals `pascalPrefixLen D (q + 1)`. -/
theorem pascalTotalLen_eq_prefixLen (D q : ℕ) :
    pascalTotalLen D q = pascalPrefixLen D (q + 1) := by
  rw [pascalTotalLen_eq, pascalPrefixLen_eq_sum]

/-- Every index `c < pascalTotalLen D q` lies in some block `t ≤ q` at offset `idx < D.choose t`. -/
theorem exists_pascal_block {D q c : ℕ} (hc : c < pascalTotalLen D q) :
    ∃ t ≤ q, ∃ idx < D.choose t, c = pascalPrefixLen D t + idx := by
  have hgen : ∀ m, c < pascalPrefixLen D m →
      ∃ t < m, ∃ idx < D.choose t, c = pascalPrefixLen D t + idx := by
    intro m
    induction m with
    | zero => rw [pascalPrefixLen_zero]; omega
    | succ m ih =>
      intro hm
      rw [pascalPrefixLen_succ] at hm
      by_cases hlt : c < pascalPrefixLen D m
      · obtain ⟨t, ht, idx, hidx, rfl⟩ := ih hlt
        exact ⟨t, Nat.lt_succ_of_lt ht, idx, hidx, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, c - pascalPrefixLen D m, by omega, by omega⟩
  obtain ⟨t, ht, idx, hidx, rfl⟩ := hgen (q + 1) (pascalTotalLen_eq_prefixLen D q ▸ hc)
  exact ⟨t, Nat.lt_succ_iff.mp ht, idx, hidx, rfl⟩

/-- Monotonicity of `pascalPrefixLen D`. -/
theorem pascalPrefixLen_mono {D t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pascalPrefixLen D t₁ ≤ pascalPrefixLen D t₂ := by
  rw [pascalPrefixLen_eq_sum, pascalPrefixLen_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- Block coordinates `(t, idx)` (`idx < D.choose t`) uniquely determine
`pascalPrefixLen D t + idx`. -/
theorem pascal_block_inj {D t₁ t₂ idx₁ idx₂ : ℕ}
    (h1 : idx₁ < D.choose t₁) (h2 : idx₂ < D.choose t₂)
    (heq : pascalPrefixLen D t₁ + idx₁ = pascalPrefixLen D t₂ + idx₂) :
    t₁ = t₂ ∧ idx₁ = idx₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hstep : pascalPrefixLen D (t₁ + 1) ≤ pascalPrefixLen D t₂ := pascalPrefixLen_mono hlt
    rw [pascalPrefixLen_succ] at hstep; omega
  · exact ⟨rfl, by omega⟩
  · have hstep : pascalPrefixLen D (t₂ + 1) ≤ pascalPrefixLen D t₁ := pascalPrefixLen_mono hgt
    rw [pascalPrefixLen_succ] at hstep; omega

/-- Every block element `(t, idx)` (`t ≤ q, idx < D.choose t`) lies in `[0, pascalTotalLen D q)`. -/
theorem pascal_block_lt_total {D q t idx : ℕ} (ht : t ≤ q) (hidx : idx < D.choose t) :
    pascalPrefixLen D t + idx < pascalTotalLen D q := by
  rw [pascalTotalLen_eq_prefixLen]
  have h1 : pascalPrefixLen D (t + 1) ≤ pascalPrefixLen D (q + 1) :=
    pascalPrefixLen_mono (Nat.succ_le_succ ht)
  rw [pascalPrefixLen_succ] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) h1

/-! ### 1. Realized `sumRangeProg`: sums `len` words starting at `base` -/

/-- One addition step `acc ← acc + mem[base + j]`. -/
def sumRangeStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := Prod.fst x
  let j := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  let v ← Memory.read (base + j)
  pure (j + 1, acc + v)

/-- Safety predicate for `sumRangeStep`. -/
abbrev SumRangeStepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let base := Prod.fst x
  let j := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  Fits w (base + j) ∧ Fits w (j + 1) ∧ Fits w (acc + s.mem (base + j))

theorem sumRangeStep_realizes :
    Realizes .exact sumRangeStep
      (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) SumRangeStepSafe (fun _ _ => 0) := by
  unfold sumRangeStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Sums `len` consecutive words starting at `base`. -/
def sumRangeProg (p : ℕ × ℕ) : Memory.Prog ℕ := do
  let res ← iterate sumRangeStep (Prod.fst p) (Prod.snd p) (0, 0)
  pure (Prod.snd res)

/-- Safety predicate for `sumRangeProg`. -/
abbrev SumRangeSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe sumRangeStep SumRangeStepSafe w (Prod.fst p) (Prod.snd p) (0, 0) s

theorem sumRangeProg_realizes :
    Realizes .exact sumRangeProg (appendWords wordWords wordWords) wordWords
      SumRangeSafe (fun p _ => Prod.snd p) := by
  unfold sumRangeProg
  realize [sumRangeStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `sumRangeProg`. -/
theorem sumRangeProg_spec {w : ℕ} (base len : ℕ) (s₀ : Memory.State)
    (hfr : base + len ≤ s₀.frontier)
    (hfit : Fits w (base + len + ∑ j ∈ Finset.range len, s₀.mem (base + j) + 1)) :
    SumRangeSafe w (base, len) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (sumRangeProg (base, len))) ∧
    memoryCost (sumRangeProg (base, len)) s₀ ≤ len ∧
    (Memory.spec 0).clientState s₀ (sumRangeProg (base, len)) = s₀ ∧
    (Memory.spec 0).clientResult s₀ (sumRangeProg (base, len)) =
      ∑ j ∈ Finset.range len, s₀.mem (base + j) := by
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun jDone p st =>
    s₀ = st ∧ (jDone, ∑ j ∈ Finset.range jDone, s₀.mem (base + j)) = p
  have hit := iterate_spec_full sumRangeStep SumRangeStepSafe (fun _ _ => 0) base 1 0 len Inv
    (fun j hj p st hinv => by
      rcases hinv with ⟨rfl, rfl⟩
      have hsum_le : (∑ i ∈ Finset.range j, s₀.mem (base + i)) + s₀.mem (base + j) ≤
          ∑ i ∈ Finset.range len, s₀.mem (base + i) := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Nat.zero_le _)
      have hstep_eq : sumRangeStep (base, (j, ∑ i ∈ Finset.range j, s₀.mem (base + i))) =
          (Memory.read (base + j) >>= fun v =>
            pure (j + 1, (∑ i ∈ Finset.range j, s₀.mem (base + i)) + v)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
          hfit.of_le (by dsimp only; omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', memoryCost_read, memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientState_pure]
        dsimp only [Inv]
        rw [Finset.sum_range_succ]
        exact ⟨rfl, rfl⟩)
    (0, 0) s₀ ⟨rfl, by simp⟩
  have hprog_eq : sumRangeProg (base, len) =
      (iterate sumRangeStep base len (0, 0) >>= fun res => pure (Prod.snd res)) := rfl
  refine ⟨hit.1, ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]; exact validHistory_bind_step hit.2.1 (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    simpa using hit.2.2.1
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hit.2.2.2.2.1.symm
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    rw [← hit.2.2.2.2.2]

/-- Summing `[3, 3 + n * d)` in `Memory.State.init (vecPairInput X Y)` yields the total number of
`true` bits in `X`. -/
theorem sumRange_vecPairInput_X {n d : ℕ} (X Y : Fin n → Fin d → Bool) :
    ∑ k ∈ Finset.range (n * d), (Memory.State.init (vecPairInput X Y)).mem (3 + k) =
      ∑ i : Fin n, ∑ j : Fin d, if X i j then 1 else 0 := by
  have hm := (vecPairInput_mem X Y).2.2.2.1
  have hrange : ∀ m, m ≤ n →
      ∑ k ∈ Finset.range (m * d), (Memory.State.init (vecPairInput X Y)).mem (3 + k) =
        ∑ i ∈ Finset.range m, ∑ j : Fin d,
          if h : i < n then if X ⟨i, h⟩ j then 1 else 0 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm_le
      rw [Nat.add_one_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : m < n := by omega
      simp only [hlt, ↓reduceDIte]
      have haddr : 3 + (m * d + j.val) = 3 + m * d + j.val := by omega
      rw [haddr, hm ⟨m, hlt⟩ j]
  rw [hrange n le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte]

/-! ### 2. Realized `accumPascalProg`: adds `bufBase` blocks into `uAccBase` -/

/-- One element accumulation step `uAcc[dstBase + idx] += buf[srcBase + idx]`. -/
def accumIdxStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let srcBase := Prod.fst (Prod.fst x)
  let dstBase := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  let v ← Memory.read (srcBase + idx)
  let cur ← Memory.read (dstBase + idx)
  Memory.write (dstBase + idx) (cur + v)
  pure (idx + 1)

/-- Safety predicate for `accumIdxStep`. -/
abbrev AccumIdxSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let srcBase := Prod.fst (Prod.fst x)
  let dstBase := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  Fits w (srcBase + idx) ∧ Fits w (dstBase + idx) ∧ Fits w (idx + 1) ∧
  Fits w (s.mem (dstBase + idx) + s.mem (srcBase + idx))

theorem accumIdxStep_realizes :
    Realizes .exact accumIdxStep (appendWords (appendWords wordWords wordWords) wordWords)
      wordWords AccumIdxSafe (fun _ _ => 0) := by
  unfold accumIdxStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2
  · exact h.2.2.1

/-- Environment for `accumPascalProg`. -/
structure AccumEnv where
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Per-degree buffer stride. -/ stride : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ

/-- Word encoding of `AccumEnv`. -/
word_enc_structure encAccumEnv : AccumEnv where
  q : wordWords, stride : wordWords, lenBase : wordWords,
  offBase : wordWords, bufBase : wordWords, uAccBase : wordWords

/-- One degree-`t` row step of `accumPascalProg`. -/
def accumRowStep (x : AccumEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let t := Prod.snd x
  let lt ← Memory.read (env.lenBase + t)
  let off ← Memory.read (env.offBase + t)
  let _ ← iterate accumIdxStep (env.bufBase + t * env.stride, env.uAccBase + off) lt 0
  pure (t + 1)

/-- Safety predicate for `accumRowStep`. -/
abbrev AccumRowSafe (w : ℕ) (x : AccumEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let t := Prod.snd x
  let lt := s.mem (env.lenBase + t)
  let off := s.mem (env.offBase + t)
  Fits w (env.lenBase + t) ∧ Fits w (env.offBase + t) ∧
  Fits w (t * env.stride) ∧ Fits w (env.bufBase + t * env.stride) ∧
  Fits w (env.uAccBase + off) ∧ Fits w (t + 1) ∧
  iterationSafe accumIdxStep AccumIdxSafe w
    (env.bufBase + t * env.stride, env.uAccBase + off) lt 0 s

theorem accumRowStep_realizes :
    Realizes .exact accumRowStep (appendWords encAccumEnv wordWords) wordWords
      AccumRowSafe (fun x s => s.mem ((Prod.fst x).lenBase + Prod.snd x)) := by
  unfold accumRowStep
  realize [accumIdxStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2 (fun _ => rfl)
        (fun _ _ hs => ⟨h.2.2.2.1, h.2.2.2.2.1, hs⟩)

/-- Accumulates `bufBase[t * stride + idx]` into `uAccBase[offBase[t] + idx]` for `0 ≤ t ≤ q`. -/
def accumPascalProg (env : AccumEnv) : Memory.Prog ℕ :=
  iterate accumRowStep env (env.q + 1) 0

/-- Safety predicate for `accumPascalProg`. -/
abbrev AccumPascalSafe (w : ℕ) (env : AccumEnv) (s : Memory.State) : Prop :=
  Fits w (env.q + 1) ∧
  iterationSafe accumRowStep AccumRowSafe w env (env.q + 1) 0 s

/-- Work function for `accumPascalProg`. -/
def accumPascalWork (env : AccumEnv) (s : Memory.State) : ℕ :=
  iterationWork accumRowStep (fun x st => st.mem ((Prod.fst x).lenBase + Prod.snd x))
    env (env.q + 1) 0 s

theorem accumPascalProg_realizes :
    Realizes .exact accumPascalProg encAccumEnv wordWords AccumPascalSafe accumPascalWork := by
  unfold accumPascalProg
  realize [accumRowStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `accumPascalProg`. -/
theorem accumPascalProg_spec {w D q stride lenBase offBase bufBase uAccBase : ℕ}
    (v : Fin D → Bool) (curAcc : ℕ → ℕ) (bound : ℕ) (s₀ : Memory.State)
    (hstride : pascalTotalLen D q ≤ stride)
    (hlen_disj : lenBase + q + 1 ≤ uAccBase)
    (hoff_disj : offBase + q + 1 ≤ uAccBase)
    (hbuf_disj : bufBase + (q + 1) * stride ≤ uAccBase)
    (hfr : uAccBase + pascalTotalLen D q ≤ s₀.frontier)
    (hlen_mem : ∀ t ≤ q, s₀.mem (lenBase + t) = D.choose t)
    (hoff_mem : ∀ t ≤ q, s₀.mem (offBase + t) = pascalPrefixLen D t)
    (hbuf_mem : ∀ t ≤ q, ∀ idx < D.choose t,
      s₀.mem (bufBase + t * stride + idx) = (pascalList D v t).getD idx 0)
    (hu_mem : ∀ c < pascalTotalLen D q, s₀.mem (uAccBase + c) = curAcc c)
    (hu_le : ∀ c < pascalTotalLen D q, curAcc c ≤ bound)
    (hfit : Fits w (uAccBase + pascalTotalLen D q + (q + 1) * stride + bound + q + 4)) :
    let env : AccumEnv := ⟨q, stride, lenBase, offBase, bufBase, uAccBase⟩
    AccumPascalSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (accumPascalProg env)) ∧
    memoryCost (accumPascalProg env) s₀ ≤ (q + 1) * (2 + 3 * stride) ∧
    accumPascalWork env s₀ ≤ (q + 1) * (stride + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (accumPascalProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < uAccBase ∨ uAccBase + pascalTotalLen D q ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, ∀ idx < D.choose t,
      s'.mem (uAccBase + (pascalPrefixLen D t + idx)) =
        curAcc (pascalPrefixLen D t + idx) + (pascalList D v t).getD idx 0) := by
  dsimp only
  set M_tot := pascalTotalLen D q with hM_def
  let env : AccumEnv := ⟨q, stride, lenBase, offBase, bufBase, uAccBase⟩
  have hch_le : ∀ t ≤ q, D.choose t ≤ stride := fun t ht => by
    have h1 : D.choose t ≤ M_tot := by
      rw [hM_def, pascalTotalLen_eq]
      exact Finset.single_le_sum (f := fun r => D.choose r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  have hst_pos : 1 ≤ stride := (pascalTotalLen_pos D q).trans hstride
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun tDone tCur st =>
    tDone = tCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < uAccBase ∨ uAccBase + M_tot ≤ a → st.mem a = s₀.mem a) ∧
    (∀ t < tDone, ∀ idx < D.choose t,
      st.mem (uAccBase + (pascalPrefixLen D t + idx)) =
        curAcc (pascalPrefixLen D t + idx) + (pascalList D v t).getD idx 0) ∧
    (∀ t, tDone ≤ t → t ≤ q → ∀ idx < D.choose t,
      st.mem (uAccBase + (pascalPrefixLen D t + idx)) = curAcc (pascalPrefixLen D t + idx))
  have houter := iterate_spec_full accumRowStep AccumRowSafe
    (fun x st => st.mem ((Prod.fst x).lenBase + Prod.snd x)) env (2 + 3 * stride) stride (q + 1)
    InvOut
    (fun t ht tCur st ⟨rfl, hfr', hout', hdone', htodo'⟩ => by
      have htq : t ≤ q := by omega
      have hlen_t : st.mem (lenBase + t) = D.choose t := by
        rw [hout' _ (Or.inl (by omega))]; exact hlen_mem t htq
      have hoff_t : st.mem (offBase + t) = pascalPrefixLen D t := by
        rw [hout' _ (Or.inl (by omega))]; exact hoff_mem t htq
      have hoff_le : pascalPrefixLen D t + D.choose t ≤ M_tot := by
        rw [hM_def, pascalTotalLen_eq_prefixLen, ← pascalPrefixLen_succ]
        exact pascalPrefixLen_mono (Nat.succ_le_succ htq)
      have htmul : t * stride + stride ≤ (q + 1) * stride := by
        have h1 : (t + 1) * stride ≤ (q + 1) * stride := Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_one_mul] at h1; omega
      set srcB := bufBase + t * stride
      set dstB := uAccBase + pascalPrefixLen D t
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun jDone jCur st' =>
        jDone = jCur ∧ st'.frontier = s₀.frontier ∧
        (∀ a, a < dstB ∨ dstB + D.choose t ≤ a → st'.mem a = st.mem a) ∧
        (∀ i < jDone, st'.mem (dstB + i) =
          curAcc (pascalPrefixLen D t + i) + (pascalList D v t).getD i 0) ∧
        (∀ i, jDone ≤ i → i < D.choose t → st'.mem (dstB + i) = curAcc (pascalPrefixLen D t + i))
      have hinner := iterate_spec_full accumIdxStep AccumIdxSafe (fun _ _ => 0)
        (srcB, dstB) 3 0 (D.choose t) InvIn
        (fun idx hidx jCur st' ⟨rfl, hfr'', hout'', hdi, hti⟩ => by
          have hch_t : D.choose t ≤ stride := hch_le t htq
          have hsrc_lt : srcB + idx < dstB := by omega
          have hsrc_val : st'.mem (srcB + idx) = (pascalList D v t).getD idx 0 := by
            rw [hout'' _ (Or.inl hsrc_lt), hout' _ (Or.inl (by omega))]
            exact hbuf_mem t htq idx hidx
          have hdst_val : st'.mem (dstB + idx) = curAcc (pascalPrefixLen D t + idx) :=
            hti idx le_rfl hidx
          have hval_le1 : (pascalList D v t).getD idx 0 ≤ 1 := by
            rw [list_getD_of_lt _ _ (by rw [pascalList_length]; exact hidx)]
            exact pascalList_le_one D v t _ (List.getElem_mem _)
          have hcur_le : curAcc (pascalPrefixLen D t + idx) ≤ bound := hu_le _ (by omega)
          have hstep_i : accumIdxStep ((srcB, dstB), idx) =
              (Memory.read (srcB + idx) >>= fun v =>
                Memory.read (dstB + idx) >>= fun cur =>
                Memory.write (dstB + idx) (cur + v) >>= fun _ => pure (idx + 1)) := rfl
          refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
              hfit.of_le (by dsimp only; omega),
              by dsimp only; rw [hsrc_val, hdst_val]; exact hfit.of_le (by omega)⟩,
            ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_i]
            refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
            rw [hsrc_val, hdst_val]
            exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
              (validHistory_pure w _ _)
          · rw [hstep_i, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [hstep_i, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientState_write,
              StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
              clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
              clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
              clientState_write, StateTransitionSpec.clientState_pure, hsrc_val, hdst_val]
            refine ⟨rfl, hfr'', fun a ha => ?_, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
            · dsimp only
              rw [Function.update_of_ne (show a ≠ dstB + idx by omega)]
              exact hout'' a ha
            · dsimp only
              by_cases hieq : i = idx
              · subst hieq; simp
              · rw [Function.update_of_ne (show dstB + i ≠ dstB + idx by omega)]
                exact hdi i (by omega)
            · dsimp only
              rw [Function.update_of_ne (show dstB + i ≠ dstB + idx by omega)]
              exact hti i (by omega) hi2)
        0 st ⟨rfl, hfr', fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
          fun i _ hi => by
            have haddr : dstB + i = uAccBase + (pascalPrefixLen D t + i) := by omega
            rw [haddr]; exact htodo' t le_rfl htq i hi⟩
      have hstep_r : accumRowStep (env, t) =
          (Memory.read (lenBase + t) >>= fun lt =>
            Memory.read (offBase + t) >>= fun off =>
            iterate accumIdxStep (bufBase + t * stride, uAccBase + off) lt 0 >>= fun _ =>
            pure (t + 1)) := rfl
      have hsafe_r : AccumRowSafe w (env, t) st := by
        dsimp only [AccumRowSafe, env]
        rw [hlen_t, hoff_t]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hinner.1⟩
      refine ⟨hsafe_r, ?_, ?_, by dsimp only [env]; rw [hlen_t]; exact hch_le t htq, ?_⟩
      · rw [hstep_r]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hlen_t, hoff_t]
        exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hstep_r, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hlen_t, hoff_t,
          memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have h1 : memoryCost (iterate accumIdxStep (srcB, dstB) (D.choose t) 0) st ≤
            D.choose t * 3 := hinner.2.2.1
        have h2 := hch_le t htq
        dsimp only [srcB, dstB] at h1
        omega
      · rw [hstep_r, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          hlen_t, hoff_t, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, hlen_t, hoff_t,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr'', hout'', hdi, _⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr'', fun a ha => ?_, fun t' ht' idx hidx => ?_,
          fun t' ht'1 ht'2 idx hidx => ?_⟩
        · rw [hout'' a (by rcases ha with h | h <;> [left; right] <;> omega)]
          exact hout' a ha
        · by_cases hteq : t' = t
          · subst hteq
            have haddr : uAccBase + (pascalPrefixLen D t' + idx) = dstB + idx := by omega
            rw [haddr]; exact hdi idx hidx
          · have hlt_addr : uAccBase + (pascalPrefixLen D t' + idx) < dstB := by
              have hmono : pascalPrefixLen D (t' + 1) ≤ pascalPrefixLen D t :=
                pascalPrefixLen_mono (by omega)
              rw [pascalPrefixLen_succ] at hmono; omega
            rw [hout'' _ (Or.inl hlt_addr)]
            exact hdone' t' (by omega) idx hidx
        · have hge_addr : dstB + D.choose t ≤ uAccBase + (pascalPrefixLen D t' + idx) := by
            have hmono : pascalPrefixLen D (t + 1) ≤ pascalPrefixLen D t' :=
              pascalPrefixLen_mono (by omega)
            rw [pascalPrefixLen_succ] at hmono; omega
          rw [hout'' _ (Or.inr hge_addr)]
          exact htodo' t' (by omega) ht'2 idx hidx)
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun t _ ht idx hidx => hu_mem _ (pascal_block_lt_total ht hidx)⟩
  obtain ⟨_, hfr', hout', hdone', _⟩ := houter.2.2.2.2
  exact ⟨⟨hfit.of_le (by dsimp only [env]; omega), houter.1⟩, houter.2.1, houter.2.2.1,
    houter.2.2.2.1, hfr', hout', fun t ht idx hidx => hdone' t (by omega) idx hidx⟩

/-! ### 3. Realized `scaleXRowProg`: multiplies `uAccBase` blocks by `coeffBase` into `xRowBase` -/

/-- One element scaling step `xRow[xOff + idx] := signedMul(cf, 2 * uAcc[uOff + idx])`. -/
def scaleIdxStep (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let uBase := Prod.fst (Prod.fst (Prod.fst x))
  let xBase := Prod.snd (Prod.fst (Prod.fst x))
  let cf := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  let cnt ← Memory.read (uBase + idx)
  let prod ← signedMulProg (cf, 2 * cnt)
  Memory.write (xBase + idx) prod
  pure (idx + 1)

/-- Safety predicate for `scaleIdxStep`. -/
abbrev ScaleIdxSafe (w : ℕ) (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let uBase := Prod.fst (Prod.fst (Prod.fst x))
  let xBase := Prod.snd (Prod.fst (Prod.fst x))
  let cf := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  let cnt := s.mem (uBase + idx)
  Fits w 2 ∧ Fits w (uBase + idx) ∧ Fits w (xBase + idx) ∧ Fits w (idx + 1) ∧
  Fits w (2 * cnt) ∧ SignedMulSafe w (cf, 2 * cnt) s

theorem scaleIdxStep_realizes :
    Realizes .exact scaleIdxStep
      (appendWords (appendWords (appendWords wordWords wordWords) wordWords) wordWords)
      wordWords ScaleIdxSafe (fun _ _ => 0) := by
  unfold scaleIdxStep
  realize [signedMulProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2

/-- Environment for `scaleXRowProg`. -/
structure ScaleEnv where
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Newton coefficient array. -/ coeffBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ
  /-- Base address of the destination row in `X'`. -/ xRowBase : ℕ

/-- Word encoding of `ScaleEnv`. -/
word_enc_structure encScaleEnv : ScaleEnv where
  q : wordWords, lenBase : wordWords, offBase : wordWords,
  coeffBase : wordWords, uAccBase : wordWords, xRowBase : wordWords

/-- One degree-`t` row step of `scaleXRowProg`. -/
def scaleRowStep (x : ScaleEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let t := Prod.snd x
  let lt ← Memory.read (env.lenBase + t)
  let off ← Memory.read (env.offBase + t)
  let cf ← Memory.read (env.coeffBase + t)
  let _ ← iterate scaleIdxStep ((env.uAccBase + off, env.xRowBase + off), cf) lt 0
  pure (t + 1)

/-- Safety predicate for `scaleRowStep`. -/
abbrev ScaleRowSafe (w : ℕ) (x : ScaleEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let t := Prod.snd x
  let lt := s.mem (env.lenBase + t)
  let off := s.mem (env.offBase + t)
  let cf := s.mem (env.coeffBase + t)
  Fits w (env.lenBase + t) ∧ Fits w (env.offBase + t) ∧ Fits w (env.coeffBase + t) ∧
  Fits w (env.uAccBase + off) ∧ Fits w (env.xRowBase + off) ∧ Fits w (t + 1) ∧
  iterationSafe scaleIdxStep ScaleIdxSafe w
    ((env.uAccBase + off, env.xRowBase + off), cf) lt 0 s

theorem scaleRowStep_realizes :
    Realizes .exact scaleRowStep (appendWords encScaleEnv wordWords) wordWords
      ScaleRowSafe (fun x s => s.mem ((Prod.fst x).lenBase + Prod.snd x)) := by
  unfold scaleRowStep
  realize [scaleIdxStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2 (fun _ => rfl)
        (fun _ _ hs => ⟨h.2.2.2.1, h.2.2.2.2.1, hs⟩)

/-- Scales `uAccBase` degree-`t` blocks by `coeffBase[t]` into `xRowBase`. -/
def scaleXRowProg (env : ScaleEnv) : Memory.Prog ℕ :=
  iterate scaleRowStep env (env.q + 1) 0

/-- Safety predicate for `scaleXRowProg`. -/
abbrev ScaleXRowSafe (w : ℕ) (env : ScaleEnv) (s : Memory.State) : Prop :=
  Fits w (env.q + 1) ∧
  iterationSafe scaleRowStep ScaleRowSafe w env (env.q + 1) 0 s

/-- Work function for `scaleXRowProg`. -/
def scaleXRowWork (env : ScaleEnv) (s : Memory.State) : ℕ :=
  iterationWork scaleRowStep (fun x st => st.mem ((Prod.fst x).lenBase + Prod.snd x))
    env (env.q + 1) 0 s

theorem scaleXRowProg_realizes :
    Realizes .exact scaleXRowProg encScaleEnv wordWords ScaleXRowSafe scaleXRowWork := by
  unfold scaleXRowProg
  realize [scaleRowStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `scaleXRowProg`. -/
theorem scaleXRowProg_spec {w D q lenBase offBase coeffBase uAccBase xRowBase : ℕ}
    (a b : ℤ) (uAcc : ℕ → ℕ) (sBound cBound : ℕ) (s₀ : Memory.State)
    (hlen_disj : lenBase + q + 1 ≤ xRowBase)
    (hoff_disj : offBase + q + 1 ≤ xRowBase)
    (hcf_disj : coeffBase + q + 1 ≤ xRowBase)
    (hu_disj : uAccBase + pascalTotalLen D q ≤ xRowBase)
    (hfr : xRowBase + pascalTotalLen D q ≤ s₀.frontier)
    (hlen_mem : ∀ t ≤ q, s₀.mem (lenBase + t) = D.choose t)
    (hoff_mem : ∀ t ≤ q, s₀.mem (offBase + t) = pascalPrefixLen D t)
    (hcf_mem : ∀ t ≤ q, s₀.mem (coeffBase + t) = Signed.encode (newtonCoeff a b q t))
    (hcf_abs : ∀ t ≤ q, (newtonCoeff a b q t).natAbs ≤ cBound)
    (hu_mem : ∀ c < pascalTotalLen D q, s₀.mem (uAccBase + c) = uAcc c)
    (hu_le : ∀ c < pascalTotalLen D q, uAcc c ≤ sBound)
    (hfit : Fits w (xRowBase + pascalTotalLen D q +
      8 * (cBound * sBound + cBound + sBound + 2) + q + 4)) :
    let M_tot := pascalTotalLen D q
    let env : ScaleEnv := ⟨q, lenBase, offBase, coeffBase, uAccBase, xRowBase⟩
    ScaleXRowSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scaleXRowProg env)) ∧
    memoryCost (scaleXRowProg env) s₀ ≤ (q + 1) * (3 + 2 * M_tot) ∧
    scaleXRowWork env s₀ ≤ (q + 1) * (M_tot + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (scaleXRowProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < xRowBase ∨ xRowBase + M_tot ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, ∀ idx < D.choose t,
      s'.mem (xRowBase + (pascalPrefixLen D t + idx)) =
        Signed.encode (newtonCoeff a b q t * (uAcc (pascalPrefixLen D t + idx) : ℤ))) := by
  dsimp only
  set M_tot := pascalTotalLen D q with hM_def
  let env : ScaleEnv := ⟨q, lenBase, offBase, coeffBase, uAccBase, xRowBase⟩
  have hch_le : ∀ t ≤ q, D.choose t ≤ M_tot := fun t ht => by
    rw [hM_def, pascalTotalLen_eq]
    exact Finset.single_le_sum (f := fun r => D.choose r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun tDone tCur st =>
    tDone = tCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < xRowBase ∨ xRowBase + M_tot ≤ a → st.mem a = s₀.mem a) ∧
    (∀ t < tDone, ∀ idx < D.choose t,
      st.mem (xRowBase + (pascalPrefixLen D t + idx)) =
        Signed.encode (newtonCoeff a b q t * (uAcc (pascalPrefixLen D t + idx) : ℤ)))
  have houter := iterate_spec_full scaleRowStep ScaleRowSafe
    (fun x st => st.mem ((Prod.fst x).lenBase + Prod.snd x)) env (3 + 2 * M_tot) M_tot (q + 1)
    InvOut
    (fun t ht tCur st ⟨rfl, hfr', hout', hdone'⟩ => by
      have htq : t ≤ q := by omega
      have hlen_t : st.mem (lenBase + t) = D.choose t := by
        rw [hout' _ (Or.inl (by omega))]; exact hlen_mem t htq
      have hoff_t : st.mem (offBase + t) = pascalPrefixLen D t := by
        rw [hout' _ (Or.inl (by omega))]; exact hoff_mem t htq
      have hcf_t : st.mem (coeffBase + t) = Signed.encode (newtonCoeff a b q t) := by
        rw [hout' _ (Or.inl (by omega))]; exact hcf_mem t htq
      have hoff_le : pascalPrefixLen D t + D.choose t ≤ M_tot := by
        rw [hM_def, pascalTotalLen_eq_prefixLen, ← pascalPrefixLen_succ]
        exact pascalPrefixLen_mono (Nat.succ_le_succ htq)
      set uB := uAccBase + pascalPrefixLen D t
      set xB := xRowBase + pascalPrefixLen D t
      set cfW := Signed.encode (newtonCoeff a b q t)
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun jDone jCur st' =>
        jDone = jCur ∧ st'.frontier = s₀.frontier ∧
        (∀ a, a < xB ∨ xB + D.choose t ≤ a → st'.mem a = st.mem a) ∧
        (∀ i < jDone, st'.mem (xB + i) =
          Signed.encode (newtonCoeff a b q t * (uAcc (pascalPrefixLen D t + i) : ℤ)))
      have hinner := iterate_spec_full scaleIdxStep ScaleIdxSafe (fun _ _ => 0)
        ((uB, xB), cfW) 2 0 (D.choose t) InvIn
        (fun idx hidx jCur st' ⟨rfl, hfr'', hout'', hdi⟩ => by
          have hu_val : st'.mem (uB + idx) = uAcc (pascalPrefixLen D t + idx) := by
            rw [hout'' _ (Or.inl (by omega)), hout' _ (Or.inl (by omega))]
            have haddr : uB + idx = uAccBase + (pascalPrefixLen D t + idx) := by omega
            rw [haddr]; exact hu_mem _ (by omega)
          have hcnt_le : uAcc (pascalPrefixLen D t + idx) ≤ sBound := hu_le _ (by omega)
          have hcf_le : (newtonCoeff a b q t).natAbs ≤ cBound := hcf_abs t htq
          have hprod_le : (newtonCoeff a b q t).natAbs * uAcc (pascalPrefixLen D t + idx) ≤
              cBound * sBound := Nat.mul_le_mul hcf_le hcnt_le
          have hmul := signedMulProg_spec (newtonCoeff a b q t)
            ((uAcc (pascalPrefixLen D t + idx) : ℕ) : ℤ) st'
            (hfit.of_le (by rw [Int.natAbs_natCast]; omega))
          have h2cnt : 2 * uAcc (pascalPrefixLen D t + idx) =
              Signed.encode ((uAcc (pascalPrefixLen D t + idx) : ℕ) : ℤ) := by
            rw [signed_encode_eq]; simp
          have hfit_res : Fits w (Signed.encode
              (newtonCoeff a b q t * (uAcc (pascalPrefixLen D t + idx) : ℤ))) := by
            have hle := Signed.encode_le_two_mul_add_one
              (z := newtonCoeff a b q t * (uAcc (pascalPrefixLen D t + idx) : ℤ)) le_rfl
            rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
            exact hfit.of_le (by omega)
          have hstep_i : scaleIdxStep (((uB, xB), cfW), idx) =
              (Memory.read (uB + idx) >>= fun cnt =>
                signedMulProg (cfW, 2 * cnt) >>= fun prod =>
                Memory.write (xB + idx) prod >>= fun _ => pure (idx + 1)) := rfl
          refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
              hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
              hfit.of_le (by dsimp only; rw [hu_val]; omega),
              by dsimp only; rw [hu_val, h2cnt]; exact hmul.1⟩, ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_i]
            refine validHistory_read_bind (by omega) ?_
            rw [hu_val, h2cnt]
            refine validHistory_bind_step hmul.2.1 ?_
            rw [clientState_width, hmul.2.2.2.1, clientResult_width, hmul.2.2.2.2]
            exact validHistory_write_bind (by omega) hfit_res (validHistory_pure w _ _)
          · rw [hstep_i, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              hu_val, h2cnt, memoryCost_bind', hmul.2.2.1, clientState_width 0, hmul.2.2.2.1,
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [hstep_i, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, hu_val, h2cnt, StateTransitionSpec.clientResult_bind,
              hmul.2.2.2.1, hmul.2.2.2.2, StateTransitionSpec.clientResult_bind,
              clientState_write, StateTransitionSpec.clientResult_pure,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              hu_val, h2cnt, StateTransitionSpec.clientState_bind, hmul.2.2.2.1, hmul.2.2.2.2,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_pure]
            refine ⟨rfl, hfr'', fun a ha => ?_, fun i hi => ?_⟩
            · dsimp only
              rw [Function.update_of_ne (show a ≠ xB + idx by omega)]
              exact hout'' a ha
            · dsimp only
              by_cases hieq : i = idx
              · subst hieq; simp
              · rw [Function.update_of_ne (show xB + i ≠ xB + idx by omega)]
                exact hdi i (by omega))
        0 st ⟨rfl, hfr', fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      have hstep_r : scaleRowStep (env, t) =
          (Memory.read (lenBase + t) >>= fun lt =>
            Memory.read (offBase + t) >>= fun off =>
            Memory.read (coeffBase + t) >>= fun cf =>
            iterate scaleIdxStep ((uAccBase + off, xRowBase + off), cf) lt 0 >>= fun _ =>
            pure (t + 1)) := rfl
      have hsafe_r : ScaleRowSafe w (env, t) st := by
        dsimp only [ScaleRowSafe, env]
        rw [hlen_t, hoff_t, hcf_t]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), hinner.1⟩
      refine ⟨hsafe_r, ?_, ?_, by dsimp only [env]; rw [hlen_t]; exact hch_le t htq, ?_⟩
      · rw [hstep_r]
        refine validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
        rw [hlen_t, hoff_t, hcf_t]
        exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hstep_r, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          hlen_t, hoff_t, hcf_t, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have h1 : memoryCost (iterate scaleIdxStep ((uB, xB), cfW) (D.choose t) 0) st ≤
            D.choose t * 2 := hinner.2.2.1
        have h2 := hch_le t htq
        dsimp only [uB, xB, cfW] at h1 ⊢
        omega
      · rw [hstep_r, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          hlen_t, hoff_t, hcf_t, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
          clientResult_read, clientState_read, hlen_t, hoff_t, hcf_t,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr'', hout'', hdi⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr'', fun a ha => ?_, fun t' ht' idx hidx => ?_⟩
        · rw [hout'' a (by rcases ha with h | h <;> [left; right] <;> omega)]
          exact hout' a ha
        · by_cases hteq : t' = t
          · subst hteq
            have haddr : xRowBase + (pascalPrefixLen D t' + idx) = xB + idx := by omega
            rw [haddr]; exact hdi idx hidx
          · have hlt_addr : xRowBase + (pascalPrefixLen D t' + idx) < xB := by
              have hmono : pascalPrefixLen D (t' + 1) ≤ pascalPrefixLen D t :=
                pascalPrefixLen_mono (by omega)
              rw [pascalPrefixLen_succ] at hmono; omega
            rw [hout'' _ (Or.inl hlt_addr)]
            exact hdone' t' (by omega) idx hidx)
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hfr', hout', hdone'⟩ := houter.2.2.2.2
  exact ⟨⟨hfit.of_le (by dsimp only [env]; omega), houter.1⟩, houter.2.1, houter.2.2.1,
    houter.2.2.2.1, hfr', hout', fun t ht idx hidx => hdone' t (by omega) idx hidx⟩

end Papers.arxiv_2410_22477
