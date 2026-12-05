module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2410_00209.LZ77
public import Papers.arxiv_2410_00209.StaticYFast

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Closed Repeats: Application 3 — Substring Compression Queries (Rightmost LZ77)

This module formalizes the `O(n log n)`-space, `O(z log log ℓ)`-time data structure for Section 5,
Application 3 (*Substring Compression Queries*, `main.tex:357-370`) of Dmitry Kosolobov,
"Closed Repeats" (`arXiv:2410.00209`).

## Main definitions

* `Papers.arxiv_2410_00209.SubstringLZ77Index`: the `O(n log n)`-space static data structure
  storing per-position distance-bucketed and length-bucketed `StaticYFast` tries with `prevMax` /
  `nextMin` summaries and a precomputed `logTable`.
* `Papers.arxiv_2410_00209.SubstringLZ77Index.build`, `SubstringLZ77Index.query`: construction
  and `O(z log log ℓ)`-time query in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main results

* `Papers.arxiv_2410_00209.SubstringLZ77Index.wordSpace_build_le`: `O(n log n)` word-space
  bound.
* `Papers.arxiv_2410_00209.SubstringLZ77Index.query_ret_eq_rightmostLZ77`: `query i ℓ` computes
  the exact rightmost LZ77 parsing of `substring s i ℓ` (`main.tex:369`).
* `Papers.arxiv_2410_00209.SubstringLZ77Index.query_time_le`: `O(z log log ℓ)` worst-case query
  time where `z = (rightmostLZ77 (substring s i ℓ)).length`.
* `Papers.arxiv_2410_00209.banana_substringLZ77_witness`: concrete ground witness on `"banana"`.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open scoped BigOperators

/-- Distance-bucketed items for position `p` and bucket `b`: all `(p - q, (q, t))` from
`rightClosedRepeatsWithNext s p` with `Nat.log 2 (p - q) = b`. -/
private def distBucketItems {α : Type} [DecidableEq α] (s : List α) (p b : ℕ) :
    List (ℕ × (ℕ × ℕ)) :=
  ((rightClosedRepeatsWithNext s p).filter fun r => decide (Nat.log 2 (p - r.1) = b)).map
    fun r => (p - r.1, r)

/-- Maximum-distance repeat `(q, t)` in strictly smaller distance buckets `< b` at position `p`. -/
private def distPrevMax {α : Type} [DecidableEq α] (s : List α) (p b : ℕ) : Option (ℕ × ℕ) :=
  ((rightClosedRepeatsWithNext s p).filter fun r => decide (Nat.log 2 (p - r.1) < b)).getLast?

/-- Length-bucketed items for position `p` and bucket `b`: all `(t, q)` from
`rightClosedRepeatsWithNext s p` with `Nat.log 2 t = b`. -/
private def lenBucketItems {α : Type} [DecidableEq α] (s : List α) (p b : ℕ) : List (ℕ × ℕ) :=
  ((rightClosedRepeatsWithNext s p).filter fun r => decide (Nat.log 2 r.2 = b)).map
    fun r => (r.2, r.1)

/-- Minimum-length repeat `(t, q)` in strictly larger length buckets `> b` at position `p`. -/
private def lenNextMin {α : Type} [DecidableEq α] (s : List α) (p b : ℕ) : Option (ℕ × ℕ) :=
  (((rightClosedRepeatsWithNext s p).filter fun r => decide (b < Nat.log 2 r.2)).head?).map
    fun r => (r.2, r.1)

/-- Static `O(n log n)`-space index supporting `O(z log log ℓ)` rightmost LZ77 substring
compression queries (`main.tex:360-369`). -/
structure SubstringLZ77Index (α : Type) where
  /-- Input text characters. -/
  text : Array α
  /-- Precomputed `logTable[d] = Nat.log 2 d` for `0 ≤ d ≤ n`. -/
  logTable : Array ℕ
  /-- Distance-bucketed Y-fast tries: `distTries[p][b]` stores `(p - q, (q, t))` with
  `Nat.log 2 (p - q) = b`. -/
  distTries : Array (Array (StaticYFast (ℕ × ℕ)))
  /-- Maximum-distance entry across all buckets `< b` at position `p`. -/
  prevMax : Array (Array (Option (ℕ × ℕ)))
  /-- Length-bucketed Y-fast tries: `lenTries[p][b]` stores `(t, q)` with `Nat.log 2 t = b`. -/
  lenTries : Array (Array (StaticYFast ℕ))
  /-- Minimum-length entry across all buckets `> b` at position `p`. -/
  nextMin : Array (Array (Option (ℕ × ℕ)))

namespace SubstringLZ77Index

variable {α : Type}

/-- Word-space accounting for `SubstringLZ77Index`. -/
@[expose] def wordSpace (idx : SubstringLZ77Index α) : ℕ :=
  idx.text.size + idx.logTable.size +
    idx.distTries.size +
    idx.distTries.foldl (fun acc row =>
      acc + row.size + row.foldl (fun s t => s + t.wordSpace (fun _ => 2)) 0) 0 +
    idx.prevMax.size +
    idx.prevMax.foldl (fun acc row => acc + 2 * row.size) 0 +
    idx.lenTries.size +
    idx.lenTries.foldl (fun acc row =>
      acc + row.size + row.foldl (fun s t => s + t.wordSpace (fun _ => 1)) 0) 0 +
    idx.nextMin.size +
    idx.nextMin.foldl (fun acc row => acc + 2 * row.size) 0

/-- Construct the `O(n log n)`-space `SubstringLZ77Index` for a string `s`. -/
noncomputable def build [DecidableEq α] (s : List α) : SubstringLZ77Index α :=
  let n := s.length
  let B := Nat.log 2 n + 1
  { text := s.toArray
    logTable := Array.ofFn fun d : Fin (n + 1) => Nat.log 2 d.1
    distTries := Array.ofFn fun p : Fin n =>
      Array.ofFn fun b : Fin B => StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)
    prevMax := Array.ofFn fun p : Fin n =>
      Array.ofFn fun b : Fin B => distPrevMax s p.1 b.1
    lenTries := Array.ofFn fun p : Fin n =>
      Array.ofFn fun b : Fin B => StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)
    nextMin := Array.ofFn fun p : Fin n =>
      Array.ofFn fun b : Fin B => lenNextMin s p.1 b.1 }

/-- Query `min { q_x | i ≤ q_x }` (equivalently max distance `p - q_x ≤ D = p - i`) at position
`p` in `O(log log (D + 2))` worst-case time. -/
@[expose] def distQuery (idx : SubstringLZ77Index α) (p D : ℕ) : TimeM ℕ (Option (ℕ × ℕ)) := do
  if hD : D < idx.logTable.size then
    let b := idx.logTable[D]'hD
    if hp : p < idx.distTries.size then
      let row := idx.distTries[p]'hp
      if hb : b < row.size then
        let res ← (row[b]'hb).pred D
        match res with
        | some (_, qt) => ⟨some qt, 1⟩
        | none =>
          if hp' : p < idx.prevMax.size then
            let prow := idx.prevMax[p]'hp'
            if hb' : b < prow.size then ⟨prow[b]'hb', 1⟩ else ⟨none, 1⟩
          else ⟨none, 1⟩
      else ⟨none, 1⟩
    else ⟨none, 1⟩
  else ⟨none, 1⟩

/-- Query `min { t_y | rem ≤ t_y }` at position `p` in `O(log log (rem + 2))` worst-case time. -/
@[expose] def lenQuery (idx : SubstringLZ77Index α) (p rem : ℕ) : TimeM ℕ (Option (ℕ × ℕ)) := do
  if hR : rem < idx.logTable.size then
    let b := idx.logTable[rem]'hR
    if hp : p < idx.lenTries.size then
      let row := idx.lenTries[p]'hp
      if hb : b < row.size then
        let res ← (row[b]'hb).succ rem
        match res with
        | some tq => ⟨some tq, 1⟩
        | none =>
          if hp' : p < idx.nextMin.size then
            let nrow := idx.nextMin[p]'hp'
            if hb' : b < nrow.size then ⟨nrow[b]'hb', 1⟩ else ⟨none, 1⟩
          else ⟨none, 1⟩
      else ⟨none, 1⟩
    else ⟨none, 1⟩
  else ⟨none, 1⟩

/-- Compute the single rightmost LZ77 phrase starting at global position `p` in `s[i .. i + ℓ)`
(`main.tex:369`). -/
@[expose] def nextPhrase (idx : SubstringLZ77Index α) (i ℓ p : ℕ) :
    TimeM ℕ (Option (LZ77Phrase α)) := do
  if hp : p < idx.text.size then
    let rem := i + ℓ - p
    if i < p then
      let qxOpt ← idx.distQuery p (p - i)
      match qxOpt with
      | none => ⟨some (.lit (idx.text[p]'hp)), 1⟩
      | some (qx, tx) =>
        if tx ≤ rem then
          ⟨some (.copy tx (qx - i)), 1⟩
        else
          let qyOpt ← idx.lenQuery p rem
          match qyOpt with
          | some (_, qy) => ⟨some (.copy rem (qy - i)), 1⟩
          | none => ⟨some (.copy rem (qx - i)), 1⟩
    else
      ⟨some (.lit (idx.text[p]'hp)), 1⟩
  else
    ⟨none, 1⟩

/-- Left-to-right parsing loop computing the rightmost LZ77 parsing of `s[i .. i + ℓ)` starting
from global position `p` (`main.tex:369`). -/
@[expose] def queryLoop (idx : SubstringLZ77Index α) (i ℓ p : ℕ) :
    TimeM ℕ (List (LZ77Phrase α)) :=
  if _hlt : p < i + ℓ then do
    let phOpt ← idx.nextPhrase i ℓ p
    match phOpt with
    | none => ⟨[], 1⟩
    | some ph =>
      if _hpos : 0 < ph.length then do
        let rest ← idx.queryLoop i ℓ (p + ph.length)
        ⟨ph :: rest, 1⟩
      else
        ⟨[ph], 1⟩
  else
    ⟨[], 1⟩
termination_by i + ℓ - p

/-- Substring compression query: computes the rightmost LZ77 parsing of `s[i .. i + ℓ)` in
`O(z log log ℓ)` worst-case time (`main.tex:360-369`). -/
@[expose] def query (idx : SubstringLZ77Index α) (i ℓ : ℕ) : TimeM ℕ (List (LZ77Phrase α)) :=
  idx.queryLoop i ℓ i

/-! ### `O(n log n)` Word-Space Bound -/

private theorem sum_filter_partition {β : Type} (l : List β) (f : β → ℕ) (B : ℕ)
    (hbd : ∀ x ∈ l, f x < B) :
    ∑ b : Fin B, (l.filter fun x => decide (f x = b.1)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : f a < B := hbd a List.mem_cons_self
    have hrest : ∀ x ∈ rest, f x < B := fun x hx => hbd x (List.mem_cons_of_mem a hx)
    have hstep : ∀ b : Fin B, ((a :: rest).filter fun x => decide (f x = b.1)).length =
        (if f a = b.1 then 1 else 0) + (rest.filter fun x => decide (f x = b.1)).length := by
      intro b
      simp only [List.filter_cons]
      split_ifs with h1 h2 h3 <;> simp_all; omega
    simp_rw [hstep, Finset.sum_add_distrib, ih hrest]
    have h1 : ∑ b : Fin B, (if f a = b.1 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨f a, ha⟩]
      · simp
      · intro b _ hne
        have : f a ≠ b.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, List.length_cons]
    omega

/-- `O(n log n)` word-space bound for `SubstringLZ77Index.build` (`main.tex:361`):
`(build s).wordSpace ≤ 118 * s.length * Nat.log 2 s.length + 14 * s.length + 2`. -/
theorem wordSpace_build_le [DecidableEq α] (s : List α) :
    (build s).wordSpace ≤ 118 * s.length * Nat.log 2 s.length + 14 * s.length + 2 := by
  set n := s.length
  set B := Nat.log 2 n + 1
  unfold wordSpace build
  dsimp only
  have hdist_row : ∀ p : Fin n,
      (Array.ofFn fun b : Fin B =>
        StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).foldl
          (fun acc t => acc + t.wordSpace (fun _ => 2)) 0 ≤
        28 * (rightClosedRepeatsWithNext s p.1).length + B := by
    intro p
    rw [array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn]
    have hle : ∑ b : Fin B,
        (StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).wordSpace (fun _ => 2) ≤
        ∑ b : Fin B, (28 * (distBucketItems s p.1 b.1).length + 1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hws := StaticYFast.wordSpace_build_le (fun _ : ℕ × ℕ => 2)
        (show 1 ≤ b.1 + 1 by omega) (distBucketItems s p.1 b.1)
      have hsum2 : ((distBucketItems s p.1 b.1).map fun _ => 2).sum =
          2 * (distBucketItems s p.1 b.1).length := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      omega
    refine le_trans hle ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have hpart : ∑ b : Fin B, (distBucketItems s p.1 b.1).length =
        (rightClosedRepeatsWithNext s p.1).length := by
      have hlen_eq : ∀ b : Fin B, (distBucketItems s p.1 b.1).length =
          ((rightClosedRepeatsWithNext s p.1).filter fun r : ℕ × ℕ =>
            decide (Nat.log 2 (p.1 - r.1) = b.1)).length := fun _ => List.length_map _
      simp_rw [hlen_eq]
      refine sum_filter_partition _ (fun r : ℕ × ℕ => Nat.log 2 (p.1 - r.1)) B fun r _ => ?_
      have hlog : Nat.log 2 (p.1 - r.1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      omega
    rw [hpart]
  have hlen_row : ∀ p : Fin n,
      (Array.ofFn fun b : Fin B =>
        StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).foldl
          (fun acc t => acc + t.wordSpace (fun _ => 1)) 0 ≤
        27 * (rightClosedRepeatsWithNext s p.1).length + B := by
    intro p
    rw [array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn]
    have hle : ∑ b : Fin B,
        (StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).wordSpace (fun _ => 1) ≤
        ∑ b : Fin B, (27 * (lenBucketItems s p.1 b.1).length + 1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hws := StaticYFast.wordSpace_build_le (fun _ : ℕ => 1)
        (show 1 ≤ b.1 + 1 by omega) (lenBucketItems s p.1 b.1)
      have hsum1 : ((lenBucketItems s p.1 b.1).map fun _ => 1).sum =
          (lenBucketItems s p.1 b.1).length := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
      omega
    refine le_trans hle ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have hpart : ∑ b : Fin B, (lenBucketItems s p.1 b.1).length =
        (rightClosedRepeatsWithNext s p.1).length := by
      have hlen_eq : ∀ b : Fin B, (lenBucketItems s p.1 b.1).length =
          ((rightClosedRepeatsWithNext s p.1).filter fun r : ℕ × ℕ =>
            decide (Nat.log 2 r.2 = b.1)).length := fun _ => List.length_map _
      simp_rw [hlen_eq]
      refine sum_filter_partition _ (fun r : ℕ × ℕ => Nat.log 2 r.2) B fun r hr => ?_
      have hN := ((mem_rightClosedRepeatsWithNext_iff s p.1 r.1 r.2).mp hr).2
      have hlog : Nat.log 2 r.2 ≤ Nat.log 2 n :=
        Nat.log_mono_right (by have := hN.add_le; omega)
      omega
    rw [hpart]
  have hsum_L : ∑ p : Fin n, (rightClosedRepeatsWithNext s p.1).length =
      (rightClosedRepeats s).card := by
    have h := sum_length_rightClosedRepeatsWithNext s
    have hlist : List.ofFn (fun p : Fin n => (rightClosedRepeatsWithNext s p.1).length) =
        (List.range n).map (fun p => (rightClosedRepeatsWithNext s p).length) := by
      apply List.ext_getElem <;> simp
    rw [← List.sum_ofFn, hlist]
    exact h
  have hcard_le : (rightClosedRepeats s).card ≤ 2 * n * Nat.log 2 n := card_rightClosedRepeats_le s
  have hdist_tot :
      (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
        StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).foldl
          (fun acc row => acc + row.size +
            row.foldl (fun s t => s + t.wordSpace (fun _ => 2)) 0) 0 ≤
        28 * (rightClosedRepeats s).card + 2 * n * B := by
    have hassoc : ∀ arr : Array (Array (StaticYFast (ℕ × ℕ))),
        arr.foldl (fun acc row => acc + row.size +
          row.foldl (fun s t => s + t.wordSpace (fun _ => 2)) 0) 0 =
        arr.foldl (fun acc row => acc + (row.size +
          row.foldl (fun s t => s + t.wordSpace (fun _ => 2)) 0)) 0 := fun arr => by
      congr 1; funext acc row; omega
    rw [hassoc, array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn,
      List.sum_ofFn]
    calc ∑ p : Fin n, ((Array.ofFn fun b : Fin B =>
            StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size +
          (Array.ofFn fun b : Fin B =>
            StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).foldl
              (fun s t => s + t.wordSpace (fun _ => 2)) 0)
        ≤ ∑ p : Fin n, (28 * (rightClosedRepeatsWithNext s p.1).length + 2 * B) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hr := hdist_row p
          have hsz : (Array.ofFn fun b : Fin B =>
              StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size = B := Array.size_ofFn
          omega
      _ = 28 * (rightClosedRepeats s).card + 2 * n * B := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_L, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hlen_tot :
      (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
        StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).foldl
          (fun acc row => acc + row.size +
            row.foldl (fun s t => s + t.wordSpace (fun _ => 1)) 0) 0 ≤
        27 * (rightClosedRepeats s).card + 2 * n * B := by
    have hassoc : ∀ arr : Array (Array (StaticYFast ℕ)),
        arr.foldl (fun acc row => acc + row.size +
          row.foldl (fun s t => s + t.wordSpace (fun _ => 1)) 0) 0 =
        arr.foldl (fun acc row => acc + (row.size +
          row.foldl (fun s t => s + t.wordSpace (fun _ => 1)) 0)) 0 := fun arr => by
      congr 1; funext acc row; omega
    rw [hassoc, array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn,
      List.sum_ofFn]
    calc ∑ p : Fin n, ((Array.ofFn fun b : Fin B =>
            StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size +
          (Array.ofFn fun b : Fin B =>
            StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).foldl
              (fun s t => s + t.wordSpace (fun _ => 1)) 0)
        ≤ ∑ p : Fin n, (27 * (rightClosedRepeatsWithNext s p.1).length + 2 * B) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hr := hlen_row p
          have hsz : (Array.ofFn fun b : Fin B =>
              StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size = B := Array.size_ofFn
          omega
      _ = 27 * (rightClosedRepeats s).card + 2 * n * B := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_L, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hprev_tot :
      (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => distPrevMax s p.1 b.1).foldl
        (fun acc row => acc + 2 * row.size) 0 = 2 * n * B := by
    rw [array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn]
    calc ∑ p : Fin n, 2 * (Array.ofFn fun b : Fin B => distPrevMax s p.1 b.1).size
        = ∑ _p : Fin n, 2 * B := Finset.sum_congr rfl fun _ _ => by rw [Array.size_ofFn]
      _ = 2 * n * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hnext_tot :
      (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => lenNextMin s p.1 b.1).foldl
        (fun acc row => acc + 2 * row.size) 0 = 2 * n * B := by
    rw [array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn]
    calc ∑ p : Fin n, 2 * (Array.ofFn fun b : Fin B => lenNextMin s p.1 b.1).size
        = ∑ _p : Fin n, 2 * B := Finset.sum_congr rfl fun _ _ => by rw [Array.size_ofFn]
      _ = 2 * n * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hsz1 : s.toArray.size ≤ n := le_of_eq (by simp [n])
  have hsz2 : (Array.ofFn fun d : Fin (n + 1) => Nat.log 2 d.1).size ≤ n + 1 :=
    le_of_eq Array.size_ofFn
  have hsz3 : (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
      StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size ≤ n :=
    le_of_eq Array.size_ofFn
  have hsz4 : (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
      distPrevMax s p.1 b.1).size ≤ n := le_of_eq Array.size_ofFn
  have hsz5 : (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
      StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size ≤ n :=
    le_of_eq Array.size_ofFn
  have hsz6 : (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
      lenNextMin s p.1 b.1).size ≤ n := le_of_eq Array.size_ofFn
  have hprev_le := le_of_eq hprev_tot
  have hnext_le := le_of_eq hnext_tot
  have hB : 4 * (2 * n * B) = 8 * n * Nat.log 2 n + 8 * n := by simp only [B]; ring
  have h118 : 55 * (2 * n * Nat.log 2 n) + 8 * n * Nat.log 2 n =
      118 * n * Nat.log 2 n := by ring
  calc s.toArray.size + (Array.ofFn fun d : Fin (n + 1) => Nat.log 2 d.1).size +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
          StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
          StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).foldl
            (fun acc row => acc + row.size +
              row.foldl (fun s t => s + t.wordSpace (fun _ => 2)) 0) 0 +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => distPrevMax s p.1 b.1).size +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => distPrevMax s p.1 b.1).foldl
          (fun acc row => acc + 2 * row.size) 0 +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
          StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B =>
          StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).foldl
            (fun acc row => acc + row.size +
              row.foldl (fun s t => s + t.wordSpace (fun _ => 1)) 0) 0 +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => lenNextMin s p.1 b.1).size +
        (Array.ofFn fun p : Fin n => Array.ofFn fun b : Fin B => lenNextMin s p.1 b.1).foldl
          (fun acc row => acc + 2 * row.size) 0
      ≤ n + (n + 1) + n + (28 * (rightClosedRepeats s).card + 2 * n * B) + n + (2 * n * B) +
        n + (27 * (rightClosedRepeats s).card + 2 * n * B) + n + (2 * n * B) := by
          gcongr
    _ ≤ 118 * n * Nat.log 2 n + 14 * n + 2 := by omega

/-! ### Exactness and `O(z log log ℓ)` Time Bound of `SubstringLZ77Index.query` -/

private theorem distBucketItems_sorted [DecidableEq α] (s : List α) (p b : ℕ) :
    ((distBucketItems s p b).map Prod.fst).Pairwise (· < ·) := by
  unfold distBucketItems
  rw [List.map_map, List.pairwise_map]
  have hpw := (rightClosedRepeatsWithNext_order s p).2
  rw [List.pairwise_map] at hpw
  have hfilt := hpw.filter (fun r => decide (Nat.log 2 (p - r.1) = b))
  have hlt : ∀ r ∈ rightClosedRepeatsWithNext s p, r.1 < p := fun r hr =>
    ((mem_rightClosedRepeatsWithNext_iff s p r.1 r.2).mp hr).2.lt
  refine List.Pairwise.imp_of_mem ?_ hfilt
  intro r₁ r₂ hr₁ hr₂ hgt
  have h1 := hlt r₁ (List.mem_filter.mp hr₁).1
  have h2 := hlt r₂ (List.mem_filter.mp hr₂).1
  dsimp only [Function.comp_def]
  omega

private theorem distBucketItems_bound [DecidableEq α] (s : List α) (p b : ℕ) :
    ∀ e ∈ distBucketItems s p b, e.1 < 2 ^ (b + 1) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have hlog : Nat.log 2 (p - r.1) = b := by simpa using (List.mem_filter.mp hr).2
  have hlt : p - r.1 < 2 ^ (Nat.log 2 (p - r.1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
  simpa [hlog] using hlt

private theorem lenBucketItems_sorted [DecidableEq α] (s : List α) (p b : ℕ) :
    ((lenBucketItems s p b).map Prod.fst).Pairwise (· < ·) := by
  unfold lenBucketItems
  rw [List.map_map, List.pairwise_map]
  have hpw := (rightClosedRepeatsWithNext_order s p).1
  rw [List.pairwise_map] at hpw
  exact hpw.filter _

private theorem lenBucketItems_bound [DecidableEq α] (s : List α) (p b : ℕ) :
    ∀ e ∈ lenBucketItems s p b, e.1 < 2 ^ (b + 1) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have hlog : Nat.log 2 r.2 = b := by simpa using (List.mem_filter.mp hr).2
  have hlt : r.2 < 2 ^ (Nat.log 2 r.2 + 1) := Nat.lt_pow_succ_log_self (by omega) _
  simpa [hlog] using hlt

private theorem distQuery_time_le [DecidableEq α] (s : List α) (p D : ℕ) :
    ((build s).distQuery p D).time ≤ 5 * Nat.log 2 (Nat.log 2 D + 2) + 14 := by
  unfold distQuery build
  dsimp only
  by_cases hD : D < (Array.ofFn fun d : Fin (s.length + 1) => Nat.log 2 d.1).size
  · simp only [hD, ↓reduceDIte, Array.getElem_ofFn]
    by_cases hp : p < (Array.ofFn fun p : Fin s.length =>
        Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size
    · simp only [hp, ↓reduceDIte]
      by_cases hb : Nat.log 2 D < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (distBucketItems s p b.1)).size
      · simp only [hb, ↓reduceDIte, TimeM.time_bind]
        have ht := StaticYFast.pred_time_le (show 1 ≤ Nat.log 2 D + 1 by omega)
          (distBucketItems s p (Nat.log 2 D)) D
        rw [show Nat.log 2 D + 1 + 1 = Nat.log 2 D + 2 by omega] at ht
        cases ((StaticYFast.build (Nat.log 2 D + 1)
            (distBucketItems s p (Nat.log 2 D))).pred D).ret with
        | some _ => change _ + 1 ≤ _; omega
        | none => dsimp only; split_ifs <;> (change _ + 1 ≤ _; omega)
      · simp only [hb, ↓reduceDIte]; omega
    · simp only [hp, ↓reduceDIte]; omega
  · simp only [hD, ↓reduceDIte]; omega

private theorem lenQuery_time_le [DecidableEq α] (s : List α) (p rem : ℕ) :
    ((build s).lenQuery p rem).time ≤ 5 * Nat.log 2 (Nat.log 2 rem + 2) + 15 := by
  unfold lenQuery build
  dsimp only
  by_cases hR : rem < (Array.ofFn fun d : Fin (s.length + 1) => Nat.log 2 d.1).size
  · simp only [hR, ↓reduceDIte, Array.getElem_ofFn]
    by_cases hp : p < (Array.ofFn fun p : Fin s.length =>
        Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size
    · simp only [hp, ↓reduceDIte]
      by_cases hb : Nat.log 2 rem < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (lenBucketItems s p b.1)).size
      · simp only [hb, ↓reduceDIte, TimeM.time_bind]
        have ht := StaticYFast.succ_time_le (show 1 ≤ Nat.log 2 rem + 1 by omega)
          (lenBucketItems s p (Nat.log 2 rem)) rem
        rw [show Nat.log 2 rem + 1 + 1 = Nat.log 2 rem + 2 by omega] at ht
        cases ((StaticYFast.build (Nat.log 2 rem + 1)
            (lenBucketItems s p (Nat.log 2 rem))).succ rem).ret with
        | some _ => change _ + 1 ≤ _; omega
        | none => dsimp only; split_ifs <;> (change _ + 1 ≤ _; omega)
      · simp only [hb, ↓reduceDIte]; omega
    · simp only [hp, ↓reduceDIte]; omega
  · simp only [hR, ↓reduceDIte]; omega

private theorem distQuery_spec [DecidableEq α] {s : List α} {i p : ℕ}
    (hip : i < p) (hp : p < s.length) :
    let L := rightClosedRepeatsWithNext s p
    (∀ qt, ((build s).distQuery p (p - i)).ret = some qt ↔
        qt ∈ L ∧ i ≤ qt.1 ∧ ∀ r ∈ L, i ≤ r.1 → qt.1 ≤ r.1) ∧
      (((build s).distQuery p (p - i)).ret = none ↔ ∀ r ∈ L, r.1 < i) := by
  intro L
  set D := p - i
  set b := Nat.log 2 D
  have hD_pos : 1 ≤ D := by omega
  have hD_le : D ≤ s.length := by omega
  have hb_lt : b < Nat.log 2 s.length + 1 := by
    have := Nat.log_mono_right (b := 2) hD_le; omega
  have hlt_p : ∀ r ∈ L, r.1 < p := fun r hr =>
    ((mem_rightClosedRepeatsWithNext_iff s p r.1 r.2).mp hr).2.lt
  have huniq : ∀ r₁ ∈ L, ∀ r₂ ∈ L, r₁.1 = r₂.1 → r₁ = r₂ := fun r₁ h1 r₂ h2 hfst => by
    have hpw := (rightClosedRepeatsWithNext_order s p).2
    rw [List.pairwise_map] at hpw
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ h) hfst
      · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ h) hfst.symm
    subst hi; rfl
  have hdist_lt_b : ∀ r ∈ L, Nat.log 2 (p - r.1) < b → p - r.1 < 2 ^ b ∧ p - r.1 ≤ D := by
    intro r _ hlog
    have h1 : p - r.1 < 2 ^ (Nat.log 2 (p - r.1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : 2 ^ (Nat.log 2 (p - r.1) + 1) ≤ 2 ^ b :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ b ≤ D := Nat.pow_log_le_self 2 (by omega)
    exact ⟨lt_of_lt_of_le h1 h2, le_trans (le_of_lt (lt_of_lt_of_le h1 h2)) h3⟩
  have hdist_ge_b : ∀ r ∈ L, b ≤ Nat.log 2 (p - r.1) → 2 ^ b ≤ p - r.1 := by
    intro r hr hlog
    have hpos : p - r.1 ≠ 0 := by have := hlt_p r hr; omega
    exact le_trans (Nat.pow_le_pow_right (by omega) hlog) (Nat.pow_log_le_self 2 hpos)
  have hret : ((build s).distQuery p D).ret =
      match ((StaticYFast.build (b + 1) (distBucketItems s p b)).pred D).ret with
      | some (_, qt) => some qt
      | none => distPrevMax s p b := by
    unfold distQuery build
    have h1 : D < (Array.ofFn fun d : Fin (s.length + 1) => Nat.log 2 d.1).size := by
      rw [Array.size_ofFn]; omega
    have h2 : p < (Array.ofFn fun p : Fin s.length =>
        Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (distBucketItems s p.1 b.1)).size := by
      rw [Array.size_ofFn]; exact hp
    have h3 : Nat.log 2 D < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
        StaticYFast.build (b.1 + 1) (distBucketItems s p b.1)).size := by
      rw [Array.size_ofFn]; exact hb_lt
    simp only [h1, h2, ↓reduceDIte, Array.getElem_ofFn, h3, TimeM.ret_bind]
    cases ((StaticYFast.build (b + 1) (distBucketItems s p b)).pred D).ret with
    | some _ => rfl
    | none =>
      have h4 : p < (Array.ofFn fun p : Fin s.length =>
          Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) => distPrevMax s p.1 b.1).size := by
        rw [Array.size_ofFn]; exact hp
      have h5 : Nat.log 2 D < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          distPrevMax s p b.1).size := by
        rw [Array.size_ofFn]; exact hb_lt
      simp only [h4, ↓reduceDIte, h5]
      rfl
  rw [hret]
  obtain ⟨hpred_some, hpred_none⟩ := StaticYFast.pred_build_spec (show 1 ≤ b + 1 by omega)
    (distBucketItems_sorted s p b) (distBucketItems_bound s p b) D
  cases hpr : ((StaticYFast.build (b + 1) (distBucketItems s p b)).pred D).ret with
  | some pair =>
    obtain ⟨hmem_b, hle_D, hmax_b⟩ := (hpred_some pair).mp hpr
    obtain ⟨qt, hqt_f, rfl⟩ := List.mem_map.mp hmem_b
    obtain ⟨hqt_L, hqt_log⟩ := List.mem_filter.mp hqt_f
    have hqt_log_eq : Nat.log 2 (p - qt.1) = b := by simpa using hqt_log
    have hqt_ge : i ≤ qt.1 := by have := hlt_p qt hqt_L; dsimp only at hle_D; omega
    have hqt_min : ∀ r ∈ L, i ≤ r.1 → qt.1 ≤ r.1 := by
      intro r hr hri
      have hr_lt := hlt_p r hr
      have hr_le_D : p - r.1 ≤ D := by omega
      have hr_log_le : Nat.log 2 (p - r.1) ≤ b := Nat.log_mono_right hr_le_D
      rcases eq_or_lt_of_le hr_log_le with heq | hlt
      · have hr_in : (p - r.1, r) ∈ distBucketItems s p b :=
          List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [heq]⟩, rfl⟩
        have := hmax_b (p - r.1, r) hr_in hr_le_D
        dsimp only at this; omega
      · have h1 := (hdist_lt_b r hr hlt).1
        have h2 := hdist_ge_b qt hqt_L (le_of_eq hqt_log_eq.symm)
        omega
    constructor
    · intro x
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hqt_L, hqt_ge, hqt_min⟩
      · rintro ⟨hxL, hxi, hxmin⟩
        exact huniq qt hqt_L x hxL (le_antisymm (hqt_min x hxL hxi) (hxmin qt hqt_L hqt_ge))
    · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
      exact ⟨qt, hqt_L, hqt_ge⟩
  | none =>
    have hno_b : ∀ r ∈ L, Nat.log 2 (p - r.1) = b → D < p - r.1 := by
      intro r hr hlog
      have hr_in : (p - r.1, r) ∈ distBucketItems s p b :=
        List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hlog]⟩, rfl⟩
      exact hpred_none.mp hpr (p - r.1, r) hr_in
    set small := L.filter fun r => decide (Nat.log 2 (p - r.1) < b)
    have hsmall_pw : (small.map Prod.fst).Pairwise (· > ·) := by
      have hpw := (rightClosedRepeatsWithNext_order s p).2
      rw [List.pairwise_map] at hpw ⊢
      exact hpw.filter _
    have hsmall_eq_iff : ∀ r ∈ L, i ≤ r.1 ↔ r ∈ small := by
      intro r hr
      have hr_lt := hlt_p r hr
      constructor
      · intro hri
        have hle : p - r.1 ≤ D := by omega
        have hlog : Nat.log 2 (p - r.1) ≤ b := Nat.log_mono_right hle
        rcases eq_or_lt_of_le hlog with heq | hlt
        · exfalso; have := hno_b r hr heq; omega
        · exact List.mem_filter.mpr ⟨hr, by simp [hlt]⟩
      · intro hsm
        have hlog : Nat.log 2 (p - r.1) < b := by simpa using (List.mem_filter.mp hsm).2
        have hle := (hdist_lt_b r hr hlog).2
        omega
    change (∀ qt, small.getLast? = some qt ↔ _) ∧ (small.getLast? = none ↔ _)
    cases hlast : small.getLast? with
    | none =>
      have hempty : small = [] := List.getLast?_eq_none_iff.mp hlast
      have hall : ∀ r ∈ L, r.1 < i := fun r hr => by
        by_contra hge
        have hsm := (hsmall_eq_iff r hr).mp (Nat.le_of_not_lt hge)
        rw [hempty] at hsm; simp at hsm
      constructor
      · intro qt; simp only [reduceCtorEq, false_iff]
        rintro ⟨hqt, hge, _⟩; have := hall qt hqt; omega
      · simp only [true_iff]; exact hall
    | some qt =>
      have hne : small ≠ [] := by intro he; rw [he] at hlast; cases hlast
      have hqt_sm : qt ∈ small := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        obtain rfl := Option.some.inj hlast
        exact List.getLast_mem hne
      have hqt_L : qt ∈ L := (List.mem_filter.mp hqt_sm).1
      have hqt_ge : i ≤ qt.1 := (hsmall_eq_iff qt hqt_L).mpr hqt_sm
      have hqt_min : ∀ r ∈ L, i ≤ r.1 → qt.1 ≤ r.1 := by
        intro r hr hri
        have hr_sm := (hsmall_eq_iff r hr).mp hri
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr_sm
        have hqt_idx : qt = small[small.length - 1]'(by
            cases hsm : small with | nil => exact absurd hsm hne | cons _ _ => simp) := by
          rw [List.getLast?_eq_getElem?] at hlast
          have hlt_len : small.length - 1 < small.length := by
            cases hsm : small with | nil => exact absurd hsm hne | cons _ _ => simp
          rw [List.getElem?_eq_getElem hlt_len] at hlast
          exact (Option.some.inj hlast).symm
        rw [hqt_idx]
        rcases eq_or_lt_of_le (show idx ≤ small.length - 1 by omega) with heq | hlt
        · simp [heq]
        · rw [List.pairwise_map] at hsmall_pw
          exact le_of_lt (List.pairwise_iff_getElem.mp hsmall_pw idx (small.length - 1)
            hidx (by omega) hlt)
      constructor
      · intro x
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨hqt_L, hqt_ge, hqt_min⟩
        · rintro ⟨hxL, hxi, hxmin⟩
          exact huniq qt hqt_L x hxL (le_antisymm (hqt_min x hxL hxi) (hxmin qt hqt_L hqt_ge))
      · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨qt, hqt_L, hqt_ge⟩

private theorem lenQuery_spec [DecidableEq α] {s : List α} {p rem : ℕ}
    (hp : p < s.length) (_hrem_pos : 1 ≤ rem) (hrem_le : rem ≤ s.length) :
    let L := rightClosedRepeatsWithNext s p
    (∀ tq, ((build s).lenQuery p rem).ret = some tq ↔
        (tq.2, tq.1) ∈ L ∧ rem ≤ tq.1 ∧ ∀ r ∈ L, rem ≤ r.2 → tq.1 ≤ r.2) ∧
      (((build s).lenQuery p rem).ret = none ↔ ∀ r ∈ L, r.2 < rem) := by
  intro L
  set b := Nat.log 2 rem
  have hb_lt : b < Nat.log 2 s.length + 1 := by
    have := Nat.log_mono_right (b := 2) hrem_le; omega
  have huniq : ∀ r₁ ∈ L, ∀ r₂ ∈ L, r₁.2 = r₂.2 → r₁ = r₂ := fun r₁ h1 r₂ h2 hsnd => by
    have hpw := (rightClosedRepeatsWithNext_order s p).1
    rw [List.pairwise_map] at hpw
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ h) hsnd
      · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ h) hsnd.symm
    subst hi; rfl
  have hlen_gt_b : ∀ r ∈ L, b < Nat.log 2 r.2 → rem < r.2 ∧ 2 ^ (b + 1) ≤ r.2 := by
    intro r hr hlog
    have hr_pos : 1 ≤ r.2 := ((mem_rightClosedRepeatsWithNext_iff s p r.1 r.2).mp hr).2.pos_len
    have h1 : rem < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) rem
    have h2 : 2 ^ (b + 1) ≤ 2 ^ Nat.log 2 r.2 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ Nat.log 2 r.2 ≤ r.2 := Nat.pow_log_le_self 2 (by omega)
    exact ⟨lt_of_lt_of_le h1 (le_trans h2 h3), le_trans h2 h3⟩
  have hret : ((build s).lenQuery p rem).ret =
      match ((StaticYFast.build (b + 1) (lenBucketItems s p b)).succ rem).ret with
      | some tq => some tq
      | none => lenNextMin s p b := by
    unfold lenQuery build
    have h1 : rem < (Array.ofFn fun d : Fin (s.length + 1) => Nat.log 2 d.1).size := by
      rw [Array.size_ofFn]; omega
    have h2 : p < (Array.ofFn fun p : Fin s.length =>
        Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          StaticYFast.build (b.1 + 1) (lenBucketItems s p.1 b.1)).size := by
      rw [Array.size_ofFn]; exact hp
    have h3 : Nat.log 2 rem < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
        StaticYFast.build (b.1 + 1) (lenBucketItems s p b.1)).size := by
      rw [Array.size_ofFn]; exact hb_lt
    simp only [h1, h2, ↓reduceDIte, Array.getElem_ofFn, h3, TimeM.ret_bind]
    cases ((StaticYFast.build (b + 1) (lenBucketItems s p b)).succ rem).ret with
    | some _ => rfl
    | none =>
      have h4 : p < (Array.ofFn fun p : Fin s.length =>
          Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) => lenNextMin s p.1 b.1).size := by
        rw [Array.size_ofFn]; exact hp
      have h5 : Nat.log 2 rem < (Array.ofFn fun b : Fin (Nat.log 2 s.length + 1) =>
          lenNextMin s p b.1).size := by
        rw [Array.size_ofFn]; exact hb_lt
      simp only [h4, ↓reduceDIte, h5]
      rfl
  rw [hret]
  obtain ⟨hsucc_some, hsucc_none⟩ := StaticYFast.succ_build_spec (show 1 ≤ b + 1 by omega)
    (lenBucketItems_sorted s p b) (lenBucketItems_bound s p b) rem
  cases hsc : ((StaticYFast.build (b + 1) (lenBucketItems s p b)).succ rem).ret with
  | some tq =>
    obtain ⟨hmem_b, hge_rem, hmin_b⟩ := (hsucc_some tq).mp hsc
    obtain ⟨r0, hr0_f, rfl⟩ := List.mem_map.mp hmem_b
    obtain ⟨hr0_L, hr0_log⟩ := List.mem_filter.mp hr0_f
    have hr0_log_eq : Nat.log 2 r0.2 = b := by simpa using hr0_log
    have hr0_lt_pow : r0.2 < 2 ^ (b + 1) := by
      simpa [hr0_log_eq] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) r0.2
    have hr0_min : ∀ r ∈ L, rem ≤ r.2 → r0.2 ≤ r.2 := by
      intro r hr hrem_r
      have hr_log_ge : b ≤ Nat.log 2 r.2 := Nat.log_mono_right hrem_r
      rcases eq_or_lt_of_le hr_log_ge with heq | hlt
      · have hr_in : (r.2, r.1) ∈ lenBucketItems s p b :=
          List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [heq.symm]⟩, rfl⟩
        exact hmin_b (r.2, r.1) hr_in hrem_r
      · exact le_of_lt (lt_of_lt_of_le hr0_lt_pow (hlen_gt_b r hr hlt).2)
    constructor
    · intro x
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hr0_L, hge_rem, hr0_min⟩
      · rintro ⟨hxL, hxrem, hxmin⟩
        have hreq := huniq r0 hr0_L (x.2, x.1) hxL
          (le_antisymm (hr0_min (x.2, x.1) hxL hxrem) (hxmin r0 hr0_L hge_rem))
        cases x; cases r0; simp_all
    · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
      exact ⟨r0, hr0_L, hge_rem⟩
  | none =>
    have hno_b : ∀ r ∈ L, Nat.log 2 r.2 = b → r.2 < rem := by
      intro r hr hlog
      have hr_in : (r.2, r.1) ∈ lenBucketItems s p b :=
        List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hlog]⟩, rfl⟩
      exact hsucc_none.mp hsc (r.2, r.1) hr_in
    set big := L.filter fun r => decide (b < Nat.log 2 r.2)
    have hbig_pw : (big.map Prod.snd).Pairwise (· < ·) := by
      have hpw := (rightClosedRepeatsWithNext_order s p).1
      rw [List.pairwise_map] at hpw ⊢
      exact hpw.filter _
    have hbig_eq_iff : ∀ r ∈ L, rem ≤ r.2 ↔ r ∈ big := by
      intro r hr
      constructor
      · intro hge
        have hlog : b ≤ Nat.log 2 r.2 := Nat.log_mono_right hge
        rcases eq_or_lt_of_le hlog with heq | hlt
        · exfalso; have := hno_b r hr heq.symm; omega
        · exact List.mem_filter.mpr ⟨hr, by simp [hlt]⟩
      · intro hbg
        have hlog : b < Nat.log 2 r.2 := by simpa using (List.mem_filter.mp hbg).2
        exact le_of_lt (hlen_gt_b r hr hlog).1
    change (∀ tq, (big.head?.map fun r => (r.2, r.1)) = some tq ↔ _) ∧
      ((big.head?.map fun r => (r.2, r.1)) = none ↔ _)
    cases hhd : big.head? with
    | none =>
      have hempty : big = [] := List.head?_eq_none_iff.mp hhd
      have hall : ∀ r ∈ L, r.2 < rem := fun r hr => by
        by_contra hge
        have hbg := (hbig_eq_iff r hr).mp (Nat.le_of_not_lt hge)
        rw [hempty] at hbg; simp at hbg
      constructor
      · intro tq; simp only [Option.map_none, reduceCtorEq, false_iff]
        rintro ⟨htq, hge, _⟩; have := hall (tq.2, tq.1) htq; omega
      · simp only [Option.map_none, true_iff]; exact hall
    | some r0 =>
      have hr0_bg : r0 ∈ big := List.mem_of_head? hhd
      have hr0_L : r0 ∈ L := (List.mem_filter.mp hr0_bg).1
      have hr0_ge : rem ≤ r0.2 := (hbig_eq_iff r0 hr0_L).mpr hr0_bg
      have hr0_min : ∀ r ∈ L, rem ≤ r.2 → r0.2 ≤ r.2 := by
        intro r hr hrem_r
        have hr_bg := (hbig_eq_iff r hr).mp hrem_r
        cases hbg_eq : big with
        | nil => rw [hbg_eq] at hhd; cases hhd
        | cons a rest =>
          rw [hbg_eq] at hhd hr_bg hbig_pw
          have ha : a = r0 := Option.some.inj hhd
          subst ha
          rcases List.mem_cons.mp hr_bg with rfl | hrest
          · exact le_rfl
          · rw [List.map_cons, List.pairwise_cons] at hbig_pw
            exact le_of_lt (hbig_pw.1 r.2 (List.mem_map_of_mem hrest))
      constructor
      · intro x
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨hr0_L, hr0_ge, hr0_min⟩
        · rintro ⟨hxL, hxrem, hxmin⟩
          have hreq := huniq r0 hr0_L (x.2, x.1) hxL
            (le_antisymm (hr0_min (x.2, x.1) hxL hxrem) (hxmin r0 hr0_L hr0_ge))
          cases x; cases r0; simp_all
      · simp only [Option.map_some, reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨r0, hr0_L, hr0_ge⟩

private theorem nextPhrase_spec [DecidableEq α] {s : List α} {i ℓ p : ℕ}
    (hsub_le : i + ℓ ≤ s.length) (hip : i ≤ p) (hp : p < i + ℓ) :
    ((build s).nextPhrase i ℓ p).ret =
      some (rightmostLZ77Step (substring s i ℓ) (p - i)
        (by rw [length_substring_of_le hsub_le]; omega)) := by
  have hp_lt : p < (build s).text.size := by simp [build]; omega
  have hstep := rightmostLZ77Step_via_rightClosedRepeatsWithNext hsub_le hip hp
  unfold nextPhrase
  simp only [hp_lt, ↓reduceDIte]
  by_cases hgt : i < p
  · simp only [hgt, ↓reduceIte, TimeM.ret_bind]
    obtain ⟨hd_some, hd_none⟩ := distQuery_spec (s := s) hgt (by omega)
    cases hd : ((build s).distQuery p (p - i)).ret with
    | none =>
      have hall := hd_none.mp hd
      have htext : (build s).text[p]'hp_lt = s[p]'(by omega) := by simp [build]
      rw [htext, hstep.2 hall]
    | some qt =>
      rcases qt with ⟨qx, tx⟩
      have hqx := (hd_some (qx, tx)).mp hd
      by_cases htx : tx ≤ i + ℓ - p
      · simp only [htx, ↓reduceIte]
        rw [(hstep.1 qx tx hqx).1 htx]
      · simp only [htx, ↓reduceIte, TimeM.ret_bind]
        obtain ⟨hl_some, hl_none⟩ := lenQuery_spec (s := s) (p := p) (rem := i + ℓ - p)
          (by omega) (by omega) (by omega)
        cases hl : ((build s).lenQuery p (i + ℓ - p)).ret with
        | none =>
          exfalso
          have hno := hl_none.mp hl (qx, tx) hqx.1
          omega
        | some tq =>
          rcases tq with ⟨ty, qy⟩
          have hqy := (hl_some (ty, qy)).mp hl
          rw [(hstep.1 qx tx hqx).2 (by omega) qy ty hqy]
  · simp only [hgt, ↓reduceIte]
    have hpeq : p = i := by omega
    subst hpeq
    have htext : (build s).text[p]'hp_lt = s[p]'(by omega) := by simp [build]
    rw [htext]
    congr 1
    symm
    rw [rightmostLZ77Step_lit_iff]
    refine ⟨?_, fun q hq => by omega⟩
    simp only [Nat.sub_self, getElem_substring, Nat.add_zero]

private theorem nextPhrase_time_le [DecidableEq α] {s : List α} {i ℓ p : ℕ}
    (_hip : i ≤ p) (hp : p < i + ℓ) :
    ((build s).nextPhrase i ℓ p).time ≤ 10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 30 := by
  unfold nextPhrase
  by_cases hp' : p < (build s).text.size
  · simp only [hp', ↓reduceDIte]
    by_cases hgt : i < p
    · simp only [hgt, ↓reduceIte, TimeM.time_bind]
      have hd := distQuery_time_le s p (p - i)
      have hlogD : Nat.log 2 (Nat.log 2 (p - i) + 2) ≤ Nat.log 2 (Nat.log 2 ℓ + 2) :=
        Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
      cases ((build s).distQuery p (p - i)).ret with
      | none => change _ + 1 ≤ _; omega
      | some qt =>
        dsimp only
        by_cases htx : qt.2 ≤ i + ℓ - p
        · simp only [htx, ↓reduceIte]; change _ + 1 ≤ _; omega
        · simp only [htx, ↓reduceIte, TimeM.time_bind]
          have hl := lenQuery_time_le s p (i + ℓ - p)
          have hlogR : Nat.log 2 (Nat.log 2 (i + ℓ - p) + 2) ≤ Nat.log 2 (Nat.log 2 ℓ + 2) :=
            Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
          cases ((build s).lenQuery p (i + ℓ - p)).ret with
          | some _ => change _ + (_ + 1) ≤ _; omega
          | none => change _ + (_ + 1) ≤ _; omega
    · simp only [hgt, ↓reduceIte]; omega
  · simp only [hp', ↓reduceDIte]; omega

private theorem queryLoop_spec_and_time [DecidableEq α] {s : List α} {i ℓ p : ℕ}
    (hsub_le : i + ℓ ≤ s.length) (hip : i ≤ p) (hp_le : p ≤ i + ℓ) :
    ((build s).queryLoop i ℓ p).ret = rightmostLZ77From (substring s i ℓ) (p - i) ∧
      ((build s).queryLoop i ℓ p).time ≤
        (rightmostLZ77From (substring s i ℓ) (p - i)).length *
          (10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 31) + 1 := by
  have hwlen : (substring s i ℓ).length = ℓ := length_substring_of_le hsub_le
  unfold queryLoop
  by_cases hlt : p < i + ℓ
  · have hpos : p - i < (substring s i ℓ).length := by omega
    rw [rightmostLZ77From_of_lt hpos]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind]
    have hnp_ret := nextPhrase_spec hsub_le hip hlt
    have hnp_time := nextPhrase_time_le (s := s) hip hlt
    set ph := rightmostLZ77Step (substring s i ℓ) (p - i) hpos
    have hph_pos : 0 < ph.length := Nat.lt_of_lt_of_le Nat.zero_lt_one
      (rightmostLZ77Step_length_pos _ _ hpos)
    have hph_add : p + ph.length ≤ i + ℓ := by
      have hle : p - i + ph.length ≤ (substring s i ℓ).length :=
        rightmostLZ77Step_add_le (substring s i ℓ) (p - i) hpos
      omega
    have hsub_eq : p + ph.length - i = p - i + ph.length := by omega
    have ⟨ih_ret, ih_time⟩ :=
      queryLoop_spec_and_time (p := p + ph.length) hsub_le (by omega) hph_add
    rw [hnp_ret]
    simp only [hph_pos, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, ih_ret, hsub_eq,
      List.length_cons]
    refine ⟨trivial, ?_⟩
    rw [hsub_eq] at ih_time
    have hmul : (rightmostLZ77From (substring s i ℓ) (p - i + ph.length)).length *
          (10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 31) +
        (10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 31) =
        ((rightmostLZ77From (substring s i ℓ) (p - i + ph.length)).length + 1) *
          (10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 31) := by ring
    change ((build s).nextPhrase i ℓ p).time +
      (((build s).queryLoop i ℓ (p + ph.length)).time + 1) ≤ _
    omega
  · have hge : (substring s i ℓ).length ≤ p - i := by omega
    rw [rightmostLZ77From_of_ge hge]
    simp only [hlt, ↓reduceDIte, List.length_nil, zero_mul, zero_add]
    exact ⟨trivial, le_rfl⟩
termination_by i + ℓ - p
decreasing_by
  have : 0 < (rightmostLZ77Step (substring s i ℓ) (p - i) hpos).length := hph_pos
  omega

/-- Exact correctness of `SubstringLZ77Index.query`: returns the exact rightmost LZ77 parsing
of `substring s i ℓ` (`main.tex:361, 369`). -/
theorem query_ret_eq_rightmostLZ77 [DecidableEq α] {s : List α} {i ℓ : ℕ}
    (hsub_le : i + ℓ ≤ s.length) :
    ((build s).query i ℓ).ret = rightmostLZ77 (substring s i ℓ) := by
  simpa [query] using (queryLoop_spec_and_time hsub_le le_rfl (by omega)).1

/-- `O(z log log ℓ)` worst-case query time bound for `SubstringLZ77Index.query` (`main.tex:361`),
where `z = (rightmostLZ77 (substring s i ℓ)).length` is the number of phrases in the parsing. -/
theorem query_time_le [DecidableEq α] {s : List α} {i ℓ : ℕ}
    (hsub_le : i + ℓ ≤ s.length) :
    ((build s).query i ℓ).time ≤
      (rightmostLZ77 (substring s i ℓ)).length *
        (10 * Nat.log 2 (Nat.log 2 ℓ + 2) + 31) + 1 := by
  simpa [query] using (queryLoop_spec_and_time hsub_le le_rfl (by omega)).2

end SubstringLZ77Index

/-! ## Non-Degenerate Ground Witness on `"banana"` -/

/-- Ground witness on `bananaWord = "banana"` for substring `s[1..6) = "anana"`: the rightmost
LZ77 parsing is `[.lit 'a', .lit 'n', .copy 3 0]` (demonstrating a self-overlapping copy of
`"ana"` from source `0`), matched identically by `SubstringLZ77Index.query`. -/
theorem banana_substringLZ77_witness :
    let idx := SubstringLZ77Index.build bananaWord
    (idx.query 1 5).ret = [.lit 'a', .lit 'n', .copy 3 0] ∧
      decodeLZ77 (idx.query 1 5).ret = some (substring bananaWord 1 5) := by
  have hsub : 1 + 5 ≤ bananaWord.length := by decide
  have hret := SubstringLZ77Index.query_ret_eq_rightmostLZ77 hsub
  set w := substring bananaWord 1 5
  have hw_eq : w = ['a', 'n', 'a', 'n', 'a'] := by decide
  have h0 : rightmostLZ77Step w 0 (by rw [hw_eq]; decide) = .lit 'a' := by
    rw [rightmostLZ77Step_lit_iff]
    exact ⟨by simp [hw_eq], fun q hq => by omega⟩
  have h1 : rightmostLZ77Step w 1 (by rw [hw_eq]; decide) = .lit 'n' := by
    rw [rightmostLZ77Step_lit_iff]
    refine ⟨by simp [hw_eq], fun q hq => ?_⟩
    have hq0 : q = 0 := by omega
    subst hq0; simp [hw_eq]
  have h2 : rightmostLZ77Step w 2 (by rw [hw_eq]; decide) = .copy 3 0 := by
    rw [rightmostLZ77Step_copy_iff]
    refine ⟨by omega, by simp [hw_eq], by omega, by rw [hw_eq]; decide, ?_, ?_⟩
    · intro t' ht' _; rw [hw_eq] at ht'; simp at ht'; omega
    · intro q' hq' hocc'
      have hq'01 : q' = 0 ∨ q' = 1 := by omega
      rcases hq'01 with rfl | rfl
      · exact le_rfl
      · rw [hw_eq] at hocc'; exact absurd hocc' (by decide)
  have heval : rightmostLZ77 w = [.lit 'a', .lit 'n', .copy 3 0] := by
    rw [← rightmostLZ77From_zero]
    rw [rightmostLZ77From_of_lt (by rw [hw_eq]; decide)]
    simp only [h0, LZ77Phrase.length_lit]
    rw [rightmostLZ77From_of_lt (by rw [hw_eq]; decide)]
    simp only [h1, LZ77Phrase.length_lit]
    rw [rightmostLZ77From_of_lt (by rw [hw_eq]; decide)]
    simp only [h2, LZ77Phrase.length_copy]
    rw [rightmostLZ77From_of_ge (by rw [hw_eq]; decide)]
  refine ⟨hret.trans heval, ?_⟩
  rw [hret]
  exact decodeLZ77_rightmostLZ77 _

end Papers.arxiv_2410_00209
