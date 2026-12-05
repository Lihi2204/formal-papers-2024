module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction Partition (Lemma `lem:reduction-poly`)

This module implements and certifies the polynomial-time constructive reduction partition
(`reductionPartitionFromC`, `reductionPartitionRaw`) of Hannaneh Akrami and Nidhi Rathi,
*Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`), proving
Lemma `lem:reduction-poly` (`main.tex:574-579`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2409_01963.reductionPartitionFromC`: constructive `C⁰`/`C¹` reduction partition
  from a precomputed bin assignment and threshold ratio `(tNum, tDen)`.
* `Papers.arxiv_2409_01963.reductionPartitionRaw`: full polynomial-time reduction partition
  combining `ptasMMSPartition` with `reductionPartitionFromC`.

## Main results

* `Papers.arxiv_2409_01963.reductionPartitionFromC_spec` and
  `Papers.arxiv_2409_01963.computableInPolyTime_reductionPartitionFromC`: correctness and
  multitape polynomial-time certificate for `reductionPartitionFromC`.
* `Papers.arxiv_2409_01963.lemma_reduction_poly`: Lemma `lem:reduction-poly` — for every
  constant `ε > 0`, computes a `(2/3 - ε)`-`MMS` partition of the remaining items in polynomial
  time.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

section ReductionPartitionPolyTime

/-- Fold step for pairing consecutive elements of a list without division. -/
@[expose] def pairConsecutiveStep {α : Type} (st : List (α × α) × Option α) (x : α) :
    List (α × α) × Option α :=
  match st.2 with
  | none => (st.1, some x)
  | some a => ((a, x) :: st.1, none)

/-- Pair consecutive elements of `l` into `l.length / 2` disjoint pairs. -/
@[expose] def pairConsecutive {α : Type} (l : List α) : List (α × α) :=
  (l.foldl pairConsecutiveStep ([], none)).1.reverse

private theorem pairConsecutive_foldl_spec {α : Type} (l : List α) :
    ∀ (acc : List (α × α)) (pend : Option α),
      let r := l.foldl pairConsecutiveStep (acc, pend)
      r.1.length = acc.length + (l.length + if pend.isSome then 1 else 0) / 2 ∧
      ∃ tail : List α,
        r.1.reverse.flatMap (fun p => [p.1, p.2]) ++ tail =
          acc.reverse.flatMap (fun p => [p.1, p.2]) ++
            (match pend with | none => [] | some a => [a]) ++ l := by
  induction l with
  | nil =>
    intro acc pend
    refine ⟨by cases pend <;> simp, match pend with | none => [] | some a => [a], ?_⟩
    cases pend <;> simp
  | cons x l ih =>
    intro acc pend
    simp only [List.foldl_cons]
    cases pend with
    | none =>
      obtain ⟨hlen, tail, hflat⟩ := ih acc (some x)
      refine ⟨by simpa [pairConsecutiveStep] using hlen, tail, ?_⟩
      simpa [pairConsecutiveStep, List.append_assoc] using hflat
    | some a =>
      obtain ⟨hlen, tail, hflat⟩ := ih ((a, x) :: acc) none
      refine ⟨?_, tail, ?_⟩
      · simp only [pairConsecutiveStep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, List.length_cons, Option.isSome_some] at hlen ⊢
        omega
      · simp only [pairConsecutiveStep, List.reverse_cons, List.flatMap_append,
          List.flatMap_singleton, List.append_nil] at hflat ⊢
        simpa [List.append_assoc] using hflat

theorem length_pairConsecutive {α : Type} (l : List α) :
    (pairConsecutive l).length = l.length / 2 := by
  have h := (pairConsecutive_foldl_spec l [] none).1
  simpa [pairConsecutive] using h

theorem pairConsecutive_flatMap_prefix {α : Type} (l : List α) :
    (pairConsecutive l).flatMap (fun p => [p.1, p.2]) <+: l := by
  obtain ⟨tail, hflat⟩ := (pairConsecutive_foldl_spec l [] none).2
  exact ⟨tail, by simpa [pairConsecutive] using hflat⟩

private theorem computableInPolyTime_pairConsecutive {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (pairConsecutive (α := α))
      (encList enc) (encList (encPair enc enc)) := by
  let encSt := encPair (encList (encPair enc enc)) (encOption enc)
  have hstep : ComputableInPolyTime
      (fun q : (Bool × (List (α × α) × Option α)) × α => pairConsecutiveStep q.1.2 q.2)
      (encPair (encPair encBool encSt) enc) encSt := by
    let encStepIn := encPair (encPair encBool encSt) enc
    have hacc := (fst (encPair encBool encSt) enc).snd'.fst'
    have hpend := (fst (encPair encBool encSt) enc).snd'.snd'
    have hx := snd (encPair encBool encSt) enc
    have hnone := hacc.prod ((optionSome enc).comp hx)
    have hsome := ((cons (encPair enc enc)).comp
      (((snd encStepIn enc).prod (hx.comp (fst encStepIn enc))).prod
        (hacc.comp (fst encStepIn enc)))).prod (const (encOut := encOption enc) none)
    have helim := optionElimWithInput
      (value := fun q : (Bool × (List (α × α) × Option α)) × α => q.1.2.2)
      (fallback := fun q => (q.1.2.1, some q.2))
      (body := fun q a => ((a, q.2) :: q.1.2.1, none))
      hpend (hnone.of_enc_eq fun _ => rfl) (hsome.of_enc_eq fun _ => rfl)
    refine helim.of_enc_eq fun q => congrArg encSt ?_
    unfold pairConsecutiveStep
    cases q.1.2.2 <;> rfl
  have hB : PolyBounded (fun l : List α => (encList enc l).length)
      (fun l => 2 * (l.length * (2 * (2 * (encList enc l).length + 1 + (encList enc l).length) +
        1)) + 1 + ((encList enc l).length + 1)) := by
    let sz : List α → ℕ := fun l => (encList enc l).length
    have hlen : PolyBounded sz (fun l => l.length) := (length_list enc).polyBounded
    have hself : PolyBounded sz sz := PolyBounded.self
    have hpair : PolyBounded sz (fun l => 2 * sz l + 1 + sz l) :=
      (((PolyBounded.const 2).mul hself).add (.const 1)).add hself
    have helem : PolyBounded sz (fun l => 2 * (2 * sz l + 1 + sz l) + 1) :=
      ((PolyBounded.const 2).mul hpair).add (.const 1)
    exact (((PolyBounded.const 2).mul (hlen.mul helem)).add (.const 1)).add (hself.add (.const 1))
  have hfold := foldlWith (encP := encBool) (encA := enc) (encL := encList enc) (encB := encSt)
    (par := fun _ : List α => false) (list := id) (init := fun _ => ([], none))
    (step := fun _ => pairConsecutiveStep) (const false) id' (const ([], none)) hstep hB
    fun l i _ => by
      have hinv : ∀ xs : List α, (∀ x ∈ xs, (enc x).length ≤ (encList enc l).length) →
          let r := xs.foldl pairConsecutiveStep ([], none)
          r.1.length ≤ xs.length ∧
            (∀ p ∈ r.1, (enc p.1).length ≤ (encList enc l).length ∧
              (enc p.2).length ≤ (encList enc l).length) ∧
            (∀ a, r.2 = some a → (enc a).length ≤ (encList enc l).length) := by
        intro xs hxs
        have hgen : ∀ (ys : List α) (acc : List (α × α)) (pend : Option α),
            (∀ x ∈ ys, (enc x).length ≤ (encList enc l).length) →
            (∀ p ∈ acc, (enc p.1).length ≤ (encList enc l).length ∧
              (enc p.2).length ≤ (encList enc l).length) →
            (∀ a, pend = some a → (enc a).length ≤ (encList enc l).length) →
            let r := ys.foldl pairConsecutiveStep (acc, pend)
            r.1.length ≤ acc.length + ys.length ∧
              (∀ p ∈ r.1, (enc p.1).length ≤ (encList enc l).length ∧
                (enc p.2).length ≤ (encList enc l).length) ∧
              (∀ a, r.2 = some a → (enc a).length ≤ (encList enc l).length) := by
          intro ys; induction ys with
          | nil => intro acc pend _ ha hp; exact ⟨by simp, ha, hp⟩
          | cons y ys ihy =>
            intro acc pend hys ha hp
            simp only [List.foldl_cons, pairConsecutiveStep]
            have hy := hys y (List.mem_cons_self ..)
            cases pend with
            | none =>
              have hr := ihy acc (some y) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) ha
                (fun a ha' => by injection ha' with h; subst h; exact hy)
              exact ⟨by simp only [List.length_cons]; omega, hr.2.1, hr.2.2⟩
            | some a =>
              have ha0 := hp a rfl
              have hr := ihy ((a, y) :: acc) none (fun z hz => hys z (List.mem_cons_of_mem _ hz))
                (fun p hp' => by
                  rcases List.mem_cons.1 hp' with rfl | hm
                  · exact ⟨ha0, hy⟩
                  · exact ha p hm)
                (fun _ h => by cases h)
              exact ⟨by simp only [List.length_cons] at hr ⊢; omega, hr.2.1, hr.2.2⟩
        simpa using hgen xs [] none hxs (fun _ h => by cases h) (fun _ h => by cases h)
      obtain ⟨hlen1, hbd1, hbd2⟩ := hinv (l.take i) fun x hx =>
        length_le_encList_of_mem enc (List.mem_of_mem_take hx)
      have hlen_le : ((l.take i).foldl pairConsecutiveStep ([], none)).1.length ≤ l.length :=
        hlen1.trans (List.length_take_le' i l)
      have henc1 : (encList (encPair enc enc)
          ((l.take i).foldl pairConsecutiveStep ([], none)).1).length ≤
          l.length * (2 * (2 * (encList enc l).length + 1 + (encList enc l).length) + 1) := by
        refine (length_encList_le (encPair enc enc) _ fun p hp => ?_).trans
          (Nat.mul_le_mul_right _ hlen_le)
        rw [length_encPair]
        have := hbd1 p hp
        omega
      have henc2 : (encOption enc
          ((l.take i).foldl pairConsecutiveStep ([], none)).2).length ≤
          (encList enc l).length + 1 := by
        cases h2 : ((l.take i).foldl pairConsecutiveStep ([], none)).2 with
        | none => simp [encOption_none]
        | some a =>
          simp only [encOption_some, List.length_cons]
          have := hbd2 a h2
          omega
      dsimp only [encSt, id]
      rw [length_encPair]
      omega
  exact (listReverse (encPair enc enc)).comp ((fst (encList (encPair enc enc)) (encOption enc)).comp
    hfold)

/-- Constructive reduction partitioning from a precomputed partition `hatC` (length `m`, values
`< n`) with target half-threshold `tNum / tDen`, given remaining-item mask `rem` (length `m`) and
target count `n'`. Forms `C⁰` (`2 * tNum ≤ tDen * val`) and paired `C¹` (`tNum ≤ tDen * val <
2 * tNum`) bundles, takes `n'` bundles, and places any leftover remaining goods into bundle `0` so
the output is a complete partition of the remaining goods into `n'` bundles. -/
@[expose] def reductionPartitionFromC (tDen n : ℕ) (row hatC : List ℕ) (tNum : ℕ) (rem : List Bool)
    (n' : ℕ) : List (List ℕ) :=
  let cBundle (c : ℕ) : List ℕ :=
    (List.range row.length).filter fun g => rem.getD g false && (hatC.getD g n == c)
  let c0 := (List.range n).filter fun c => decide (2 * tNum ≤ tDen * rawBundleVal row (cBundle c))
  let c1 := (List.range n).filter fun c =>
    decide (tDen * rawBundleVal row (cBundle c) < 2 * tNum) &&
      decide (tNum ≤ tDen * rawBundleVal row (cBundle c))
  let c0B := c0.map cBundle
  let c1B := (pairConsecutive c1).map fun p => cBundle p.1 ++ cBundle p.2
  let chosen := (c0B ++ c1B).take n'
  let padded := chosen ++ List.replicate (n' - chosen.length) []
  let used := padded.flatten
  let leftover := (List.range row.length).filter fun g =>
    rem.getD g false && !(used.any fun x => x == g)
  match padded with
  | [] => []
  | b0 :: rest => (b0 ++ leftover) :: rest

/-- Full polynomial-time reduction partition (Lemma `lem:reduction-poly`): first runs Woeginger's
PTAS `ptasMMSPartition K (n, row)` to compute a `(1 - 1 / K)`-`MMS` partition `hatC` with load
`hatM = minBinLoad n row hatC`, then calls `reductionPartitionFromC (3 * K)` with half-threshold
`(K - 3) * hatM`. -/
@[expose] def reductionPartitionRaw (K n : ℕ) (row : List ℕ) (rem : List Bool) (n' : ℕ) :
    List (List ℕ) :=
  let hatC := ptasMMSPartition K (n, row)
  let hatM := minBinLoad n row hatC
  reductionPartitionFromC (3 * K) n row hatC ((K - 3) * hatM) rem n'

private theorem rawBundleVal_disj_union_le (row : List ℕ) (l : List ℕ) (P : ℕ → Bool) :
    rawBundleVal row (l.filter P) + rawBundleVal row (l.filter fun x => !P x) =
      rawBundleVal row l := by
  induction l with
  | nil => simp [rawBundleVal_nil]
  | cons x l ih =>
    simp only [List.filter_cons, rawBundleVal_cons]
    cases P x <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        rawBundleVal_cons] <;> omega

private theorem rawBundleVal_filter_partition {n : ℕ} (row hatC : List ℕ) (hbd : ∀ c ∈ hatC, c < n)
    (hlen : hatC.length = row.length) (P : ℕ → Bool) :
    ((List.range n).map fun c =>
      rawBundleVal row ((List.range row.length).filter fun g =>
        P g && (hatC.getD g n == c))).sum =
      rawBundleVal row ((List.range row.length).filter P) := by
  have hgen : ∀ (xs : List ℕ), (∀ g ∈ xs, g < row.length) →
      ((List.range n).map fun c =>
        rawBundleVal row (xs.filter fun g => P g && (hatC.getD g n == c))).sum =
        rawBundleVal row (xs.filter P) := by
    intro xs; induction xs with
    | nil => intro _; simp [rawBundleVal_nil]
    | cons g xs ih =>
      intro hxs
      have hg : g < row.length := hxs g (List.mem_cons_self ..)
      have hcg : hatC.getD g n < n := by
        rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hg)]
        exact hbd _ (List.getElem_mem _)
      have hstep : ∀ ys : List ℕ,
          (ys.map fun c =>
            rawBundleVal row (((g :: xs).filter fun x => P x && (hatC.getD x n == c)))).sum =
          (ys.map fun c =>
            if P g && (hatC.getD g n == c) then row.getD g 0 else 0).sum +
          (ys.map fun c =>
            rawBundleVal row (xs.filter fun x => P x && (hatC.getD x n == c))).sum := by
        intro ys; induction ys with
        | nil => simp
        | cons c ys iys =>
          simp only [List.map_cons, List.sum_cons]
          rw [iys, List.filter_cons]
          cases (P g && (hatC.getD g n == c)) <;> simp [rawBundleVal_cons] <;> omega
      rw [hstep (List.range n), ih fun x hx => hxs x (List.mem_cons_of_mem _ hx), List.filter_cons]
      cases hPg : P g with
      | false => simp
      | true =>
        simp only [Bool.true_and, ↓reduceIte, rawBundleVal_cons]
        have h1 : ((List.range n).map fun c =>
            if hatC.getD g n == c then row.getD g 0 else 0).sum = row.getD g 0 := by
          have hgen2 : ∀ m : ℕ, hatC.getD g n < m →
              ((List.range m).map fun c =>
                if hatC.getD g n == c then row.getD g 0 else 0).sum = row.getD g 0 := by
            intro m; induction m with
            | zero => omega
            | succ m ihm =>
              intro hlt
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              by_cases hcm : hatC.getD g n = m
              · subst hcm
                have hz : ((List.range (hatC.getD g n)).map fun c =>
                    if hatC.getD g n == c then row.getD g 0 else 0).sum = 0 := by
                  rw [List.sum_eq_zero_iff]
                  intro y hy
                  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
                  have := List.mem_range.1 hc
                  simp only [beq_false_of_ne (by omega : hatC.getD g n ≠ c),
                    Bool.false_eq_true, ↓reduceIte]
                rw [hz]; simp
              · rw [ihm (by omega)]
                simp only [beq_false_of_ne hcm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hgen2 n hcg
        rw [h1]
  exact hgen (List.range row.length) fun g hg => List.mem_range.1 hg

private theorem rawBundleVal_filter_bin_eq_binLoad {n : ℕ} (row hatC : List ℕ)
    (hlen : hatC.length = row.length) (c : ℕ) :
    rawBundleVal row ((List.range row.length).filter fun g => hatC.getD g n == c) =
      binLoad c row hatC := by
  have hgen : ∀ (r h : List ℕ) (hl : h.length = r.length),
      rawBundleVal r ((List.range r.length).filter fun g => h.getD g n == c) =
        binLoad c r h := by
    intro r; induction r with
    | nil => intro h hl; cases h <;> simp [rawBundleVal_nil, binLoad_nil] at hl ⊢
    | cons a r ihr =>
      intro h hl; cases h with
      | nil => simp at hl
      | cons b h =>
        have hl' : h.length = r.length := by simpa using hl
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have hget0 : (b :: h).getD 0 n = b := rfl
        rw [hget0, binLoad_cons]
        have htail : rawBundleVal (a :: r)
            (((List.range r.length).filter fun g => h.getD g n == c).map Nat.succ) =
            rawBundleVal r ((List.range r.length).filter fun g => h.getD g n == c) :=
          rawBundleVal_map_succ a r _
        have hfilt_eq : (List.range r.length).filter (fun g => (b :: h).getD (g + 1) n == c) =
            (List.range r.length).filter (fun g => h.getD g n == c) := rfl
        cases hbc : (b == c)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          change rawBundleVal (a :: r)
            (((List.range r.length).filter fun g => (b :: h).getD (g + 1) n == c).map Nat.succ) = _
          rw [hfilt_eq, htail, ihr h hl']
        · simp only [↓reduceIte]
          change a + rawBundleVal (a :: r)
            (((List.range r.length).filter fun g => (b :: h).getD (g + 1) n == c).map Nat.succ) = _
          rw [hfilt_eq, htail, ihr h hl']
  exact hgen row hatC hlen

/-- **Correctness of `reductionPartitionFromC`**: given any valid partition `hatC` of `row` into
`n` bins with minimum load `hatM` and target threshold `2 * tNum / tDen` (with
`2 * tNum ≤ tDen * hatM`), under the unified removed-value bound,
`reductionPartitionFromC tDen n row hatC tNum rem n'` produces a valid complete partition of the
remaining goods into `n'` disjoint nodup bundles each satisfying
`2 * tNum ≤ tDen * rawBundleVal row B`. -/
theorem reductionPartitionFromC_spec {tDen n n' : ℕ} (hn' : 0 < n') (hle : n' ≤ n)
    (row hatC : List ℕ) (hClen : hatC.length = row.length) (hCbd : ∀ c ∈ hatC, c < n)
    (hatM tNum : ℕ) (hhatM : ∀ c < n, hatM ≤ binLoad c row hatC)
    (rem : List Bool)
    (hrem_bound :
      (∃ M_unit : ℝ, 0 < M_unit ∧
        M_unit ≤ ((tDen * hatM - 2 * tNum : ℕ) : ℝ) ∧
        2 * M_unit ≤ ((tDen * hatM - tNum : ℕ) : ℝ) ∧
        ((tDen : ℝ) *
            (rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) : ℝ)
            < 2 * ((n - n' : ℕ) : ℝ) * M_unit ∨
          rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) = 0)) ∨
      tNum = 0) :
    let bs := reductionPartitionFromC tDen n row hatC tNum rem n'
    bs.length = n' ∧
      (∀ B ∈ bs, B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true) ∧
      (∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j < bs.length),
        i ≠ j → ∀ g, g ∈ bs[i]'hi → g ∉ bs[j]'hj) ∧
      (∀ g < row.length, rem.getD g false = true → ∃ B ∈ bs, g ∈ B) ∧
      (∀ B ∈ bs, 2 * tNum ≤ tDen * rawBundleVal row B) := by
  intro bs
  let cBundle (c : ℕ) : List ℕ :=
    (List.range row.length).filter fun g => rem.getD g false && (hatC.getD g n == c)
  let c0 := (List.range n).filter fun c => decide (2 * tNum ≤ tDen * rawBundleVal row (cBundle c))
  let c1 := (List.range n).filter fun c =>
    decide (tDen * rawBundleVal row (cBundle c) < 2 * tNum) &&
      decide (tNum ≤ tDen * rawBundleVal row (cBundle c))
  let c2 := (List.range n).filter fun c => decide (tDen * rawBundleVal row (cBundle c) < tNum)
  let c0B := c0.map cBundle
  let c1B := (pairConsecutive c1).map fun p => cBundle p.1 ++ cBundle p.2
  let chosen := (c0B ++ c1B).take n'
  let padded := chosen ++ List.replicate (n' - chosen.length) []
  let used := padded.flatten
  let leftover := (List.range row.length).filter fun g =>
    rem.getD g false && !(used.any fun x => x == g)
  have hrem_c : ∀ c < n,
      rawBundleVal row ((List.range row.length).filter fun g =>
        !(rem.getD g false) && (hatC.getD g n == c)) +
        rawBundleVal row (cBundle c) = binLoad c row hatC := fun c _ => by
    have h1 := rawBundleVal_disj_union_le row
      ((List.range row.length).filter fun g => hatC.getD g n == c)
      (fun g => rem.getD g false)
    rw [List.filter_filter, List.filter_filter] at h1
    rw [rawBundleVal_filter_bin_eq_binLoad row hatC hClen c] at h1
    dsimp only [cBundle]
    omega
  -- Step 1: Counting inequality `n' ≤ c0B.length + c1B.length` (when `tNum > 0`).
  have hcount : n' ≤ c0B.length + c1B.length ∨ tNum = 0 := by
    by_cases hM0 : tNum = 0
    · exact Or.inr hM0
    · left
      have hlen01 : c0B.length + c1B.length = c0.length + c1.length / 2 := by
        simp [c0B, c1B, length_pairConsecutive]
      rw [hlen01]
      have hsum_part : c0.length + c1.length + c2.length = n := by
        have hgen : ∀ l : List ℕ,
            (l.filter fun c => decide (2 * tNum ≤ tDen * rawBundleVal row (cBundle c))).length +
            (l.filter fun c => decide (tDen * rawBundleVal row (cBundle c) < 2 * tNum) &&
              decide (tNum ≤ tDen * rawBundleVal row (cBundle c))).length +
            (l.filter fun c => decide (tDen * rawBundleVal row (cBundle c) < tNum)).length =
              l.length := by
          intro l; induction l with
          | nil => simp
          | cons c l ihl =>
            simp only [List.filter_cons, List.length_cons]
            by_cases h1 : 2 * tNum ≤ tDen * rawBundleVal row (cBundle c)
            · have h2 : ¬ tDen * rawBundleVal row (cBundle c) < 2 * tNum := by omega
              have h3 : ¬ tDen * rawBundleVal row (cBundle c) < tNum := by omega
              simp [h1, h2, h3]; omega
            · by_cases h2 : tNum ≤ tDen * rawBundleVal row (cBundle c)
              · have h1' : tDen * rawBundleVal row (cBundle c) < 2 * tNum := by omega
                have h3 : ¬ tDen * rawBundleVal row (cBundle c) < tNum := by omega
                simp [h1, h1', h2, h3]; omega
              · have h3 : tDen * rawBundleVal row (cBundle c) < tNum := by omega
                simp [h1, h2, h3]; omega
        simpa [c0, c1, c2] using hgen (List.range n)
      rcases hrem_bound with ⟨M_unit, hMpos, hR1, hR2, hrem_case⟩ | h0
      · have hlb : c1.length * (tDen * hatM - 2 * tNum) + c2.length * (tDen * hatM - tNum) ≤
            tDen * rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false))
              := by
          rw [← rawBundleVal_filter_partition row hatC hCbd hClen (fun g => !(rem.getD g false))]
          have hgen : ∀ l : List ℕ, (∀ c ∈ l, c < n) →
              (l.filter fun c => decide (tDen * rawBundleVal row (cBundle c) < 2 * tNum) &&
                decide (tNum ≤ tDen * rawBundleVal row (cBundle c))).length *
                  (tDen * hatM - 2 * tNum) +
              (l.filter fun c => decide (tDen * rawBundleVal row (cBundle c) < tNum)).length *
                  (tDen * hatM - tNum) ≤
              tDen * (l.map fun c => rawBundleVal row ((List.range row.length).filter fun g =>
                !(rem.getD g false) && (hatC.getD g n == c))).sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons c l ihl =>
              intro hl
              have hc : c < n := hl c (List.mem_cons_self ..)
              have ih := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
              have hbin := hhatM c hc
              have hrc := hrem_c c hc
              have htmul : tDen * hatM ≤
                  tDen * rawBundleVal row ((List.range row.length).filter fun g =>
                    !(rem.getD g false) && (hatC.getD g n == c)) +
                  tDen * rawBundleVal row (cBundle c) := by
                rw [← Nat.mul_add, hrc]
                exact Nat.mul_le_mul_left tDen hbin
              simp only [List.filter_cons, List.map_cons, List.sum_cons, Nat.mul_add]
              by_cases h1 : tDen * rawBundleVal row (cBundle c) < 2 * tNum
              · by_cases h2 : tNum ≤ tDen * rawBundleVal row (cBundle c)
                · have h3 : ¬ tDen * rawBundleVal row (cBundle c) < tNum := by omega
                  simp only [h1, h2, h3, decide_true, decide_false, Bool.and_self,
                    Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
                  have : tDen * hatM - 2 * tNum ≤
                      tDen * rawBundleVal row ((List.range row.length).filter fun g =>
                        !(rem.getD g false) && (hatC.getD g n == c)) := by omega
                  omega
                · have h3 : tDen * rawBundleVal row (cBundle c) < tNum := by omega
                  simp only [h1, h2, h3, decide_true, decide_false, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
                  have : tDen * hatM - tNum ≤
                      tDen * rawBundleVal row ((List.range row.length).filter fun g =>
                        !(rem.getD g false) && (hatC.getD g n == c)) := by omega
                  omega
              · have h3 : ¬ tDen * rawBundleVal row (cBundle c) < tNum := by omega
                simp only [h1, h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                omega
          exact hgen (List.range n) fun c hc => List.mem_range.1 hc
        have hlb_real : ((c1.length + 2 * c2.length : ℕ) : ℝ) * M_unit ≤
            (tDen : ℝ) *
              (rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) :
                ℝ) := by
          have hcast : ((c1.length * (tDen * hatM - 2 * tNum) +
              c2.length * (tDen * hatM - tNum) : ℕ) : ℝ) ≤
              (tDen : ℝ) *
                (rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) :
                  ℝ) := by
            exact_mod_cast hlb
          have h1 : (c1.length : ℝ) * M_unit ≤
              (c1.length : ℝ) * ((tDen * hatM - 2 * tNum : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hR1 (Nat.cast_nonneg _)
          have h2 : (c2.length : ℝ) * (2 * M_unit) ≤
              (c2.length : ℝ) * ((tDen * hatM - tNum : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hR2 (Nat.cast_nonneg _)
          push_cast at hcast ⊢
          linarith
        rcases hrem_case with hlt | hzero
        · have hstrict : ((c1.length + 2 * c2.length : ℕ) : ℝ) * M_unit <
              2 * ((n - n' : ℕ) : ℝ) * M_unit := lt_of_le_of_lt hlb_real hlt
          have hdiv_r : ((c1.length + 2 * c2.length : ℕ) : ℝ) < (2 * (n - n') : ℕ) := by
            have h1 : ((c1.length + 2 * c2.length : ℕ) : ℝ) < 2 * ((n - n' : ℕ) : ℝ) := by
              nlinarith
            simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
          have hdiv : c1.length + 2 * c2.length < 2 * (n - n') := by exact_mod_cast hdiv_r
          omega
        · rw [hzero, Nat.cast_zero, mul_zero] at hlb_real
          have hle0 : ((c1.length + 2 * c2.length : ℕ) : ℝ) ≤ 0 := by nlinarith
          have h0_nat : c1.length + 2 * c2.length = 0 := by
            have : ((c1.length + 2 * c2.length : ℕ) : ℝ) = 0 :=
              le_antisymm hle0 (Nat.cast_nonneg _)
            exact_mod_cast this
          omega
      · exact absurd h0 hM0
  -- Step 2: Value, nodup, membership, and pairwise disjointness of `c0B ++ c1B` and `padded`.
  have hcBundle_mem : ∀ c g, g ∈ cBundle c →
      g < row.length ∧ rem.getD g false = true ∧ hatC.getD g n = c := by
    intro c g hg
    obtain ⟨hr, hcond⟩ := List.mem_filter.1 hg
    rw [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨List.mem_range.1 hr, hcond.1, hcond.2⟩
  have hcBundle_nodup : ∀ c, (cBundle c).Nodup := fun c => List.nodup_range.filter _
  have hcBundle_disj : ∀ c a, c ≠ a → ∀ g, g ∈ cBundle c → g ∉ cBundle a := fun c a hne g h1 h2 =>
    hne ((hcBundle_mem c g h1).2.2.symm.trans (hcBundle_mem a g h2).2.2)
  have hc0_nodup : c0.Nodup := List.nodup_range.filter _
  have hc1_nodup : c1.Nodup := List.nodup_range.filter _
  have hc01_disj : ∀ x ∈ c0, x ∉ c1 := by
    intro x hx0 hx1
    have h0 := (List.mem_filter.1 hx0).2
    have h1 := (List.mem_filter.1 hx1).2
    rw [decide_eq_true_eq] at h0
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    omega
  have hpairs_nodup : ((pairConsecutive c1).flatMap fun p => [p.1, p.2]).Nodup :=
    hc1_nodup.sublist (pairConsecutive_flatMap_prefix c1).sublist
  have hlen_flat : ∀ ps : List (ℕ × ℕ),
      (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  have hflat_idx : ∀ (ps : List (ℕ × ℕ)) (i : ℕ) (hi : i < ps.length),
      (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length ∧
      (ps.flatMap fun p => [p.1, p.2])[2 * i]'(by rw [hlen_flat]; omega) = ps[i].1 ∧
      (ps.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by rw [hlen_flat]; omega) = ps[i].2 := by
    intro ps; induction ps with
    | nil => intro i hi; cases hi
    | cons p ps ih =>
      intro i hi
      cases i with
      | zero => exact ⟨hlen_flat (p :: ps), rfl, rfl⟩
      | succ i =>
        have hi' : i < ps.length := by simpa using hi
        obtain ⟨hl, h1, h2⟩ := ih i hi'
        refine ⟨by simp [hl]; omega, ?_, ?_⟩
        · simpa [Nat.mul_succ, Nat.add_assoc] using h1
        · simpa [Nat.mul_succ, Nat.add_assoc] using h2
  have hpairs_ne : ∀ p ∈ pairConsecutive c1, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, h1, h2⟩ := hflat_idx (pairConsecutive c1) i hi
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.1 hpairs_nodup)
      (a₁ := ⟨2 * i, by omega⟩) (a₂ := ⟨2 * i + 1, by omega⟩) (by dsimp only; rw [h1, h2, heq])
    simp only [Fin.mk.injEq] at hinj
    omega
  have hpairs_mem_c1 : ∀ p ∈ pairConsecutive c1, p.1 ∈ c1 ∧ p.2 ∈ c1 := by
    intro p hp
    have hsub := (pairConsecutive_flatMap_prefix c1).subset
    exact ⟨hsub (List.mem_flatMap.2 ⟨p, hp, by simp⟩), hsub (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩
  have hgood_val : ∀ B ∈ c0B ++ c1B, 2 * tNum ≤ tDen * rawBundleVal row B := by
    intro B hB
    rcases List.mem_append.1 hB with h0 | h1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h0
      exact of_decide_eq_true (List.mem_filter.1 hc).2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
      obtain ⟨h1m, h2m⟩ := hpairs_mem_c1 p hp
      have hb1 := (List.mem_filter.1 h1m).2
      have hb2 := (List.mem_filter.1 h2m).2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb1 hb2
      rw [rawBundleVal_append, Nat.mul_add]
      omega
  have hgood_nodup_mem : ∀ B ∈ c0B ++ c1B,
      B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true := by
    intro B hB
    rcases List.mem_append.1 hB with h0 | h1
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h0
      exact ⟨hcBundle_nodup c, fun g hg => ⟨(hcBundle_mem c g hg).1, (hcBundle_mem c g hg).2.1⟩⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
      refine ⟨List.nodup_append.2 ⟨hcBundle_nodup p.1, hcBundle_nodup p.2,
        fun a ha b hb hab => hcBundle_disj p.1 p.2 (hpairs_ne p hp) a ha (hab ▸ hb)⟩,
          fun g hg => ?_⟩
      rcases List.mem_append.1 hg with hm | hm
      · exact ⟨(hcBundle_mem p.1 g hm).1, (hcBundle_mem p.1 g hm).2.1⟩
      · exact ⟨(hcBundle_mem p.2 g hm).1, (hcBundle_mem p.2 g hm).2.1⟩
  have hgood_disj : ∀ (i : ℕ) (hi : i < (c0B ++ c1B).length) (j : ℕ) (hj : j < (c0B ++ c1B).length),
      i ≠ j → ∀ g, g ∈ (c0B ++ c1B)[i]'hi → g ∉ (c0B ++ c1B)[j]'hj := by
    intro i hi j hj hij g hgi hgj
    have hmem_c : ∀ idx (hidx : idx < (c0B ++ c1B).length),
        g ∈ (c0B ++ c1B)[idx] →
        (∃ (hi0 : idx < c0.length), hatC.getD g n = c0[idx]) ∨
        (∃ (hi1 : idx - c0.length < (pairConsecutive c1).length), c0.length ≤ idx ∧
          (hatC.getD g n = (pairConsecutive c1)[idx - c0.length].1 ∨
           hatC.getD g n = (pairConsecutive c1)[idx - c0.length].2)) := by
      intro idx hidx hgidx
      by_cases hlt : idx < c0B.length
      · rw [List.getElem_append_left hlt] at hgidx
        simp only [c0B, List.getElem_map] at hgidx
        exact Or.inl ⟨by simpa [c0B] using hlt, (hcBundle_mem _ g hgidx).2.2⟩
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hgidx
        have hc0l : c0B.length = c0.length := by simp [c0B]
        simp only [c1B, hc0l, List.getElem_map] at hgidx
        have hlt1 : idx - c0.length < (pairConsecutive c1).length := by
          simp only [List.length_append, c0B, c1B, List.length_map] at hidx
          omega
        refine Or.inr ⟨hlt1, by omega, ?_⟩
        rcases List.mem_append.1 hgidx with hm | hm
        · exact Or.inl (hcBundle_mem _ g hm).2.2
        · exact Or.inr (hcBundle_mem _ g hm).2.2
    rcases hmem_c i hi hgi with ⟨hi0, hci⟩ | ⟨hi1, hgei, hci⟩ <;>
      rcases hmem_c j hj hgj with ⟨hj0, hcj⟩ | ⟨hj1, hgej, hcj⟩
    · have := List.nodup_iff_injective_getElem.1 hc0_nodup (a₁ := ⟨i, hi0⟩) (a₂ := ⟨j, hj0⟩)
        (hci.symm.trans hcj)
      exact hij (congrArg Fin.val this)
    · have hmem0 : hatC.getD g n ∈ c0 := hci ▸ List.getElem_mem hi0
      have hmem1 : hatC.getD g n ∈ c1 := by
        have hp := hpairs_mem_c1 _ (List.getElem_mem hj1)
        rcases hcj with h | h <;> rw [h]
        · exact hp.1
        · exact hp.2
      exact hc01_disj _ hmem0 hmem1
    · have hmem0 : hatC.getD g n ∈ c0 := hcj ▸ List.getElem_mem hj0
      have hmem1 : hatC.getD g n ∈ c1 := by
        have hp := hpairs_mem_c1 _ (List.getElem_mem hi1)
        rcases hci with h | h <;> rw [h]
        · exact hp.1
        · exact hp.2
      exact hc01_disj _ hmem0 hmem1
    · have hidx_ne : i - c0.length ≠ j - c0.length := by omega
      obtain ⟨hflen, hfi1, hfi2⟩ := hflat_idx (pairConsecutive c1) (i - c0.length) hi1
      obtain ⟨_, hfj1, hfj2⟩ := hflat_idx (pairConsecutive c1) (j - c0.length) hj1
      have hinj := List.nodup_iff_injective_getElem.1 hpairs_nodup
      rcases hci with h1 | h1 <;> rcases hcj with h2 | h2
      · have := hinj (a₁ := ⟨2 * (i - c0.length), by omega⟩)
          (a₂ := ⟨2 * (j - c0.length), by omega⟩) (by dsimp only; rw [hfi1, hfj1, ← h1, ← h2])
        simp only [Fin.mk.injEq] at this; omega
      · have := hinj (a₁ := ⟨2 * (i - c0.length), by omega⟩)
          (a₂ := ⟨2 * (j - c0.length) + 1, by omega⟩) (by dsimp only; rw [hfi1, hfj2, ← h1, ← h2])
        simp only [Fin.mk.injEq] at this; omega
      · have := hinj (a₁ := ⟨2 * (i - c0.length) + 1, by omega⟩)
          (a₂ := ⟨2 * (j - c0.length), by omega⟩) (by dsimp only; rw [hfi2, hfj1, ← h1, ← h2])
        simp only [Fin.mk.injEq] at this; omega
      · have := hinj (a₁ := ⟨2 * (i - c0.length) + 1, by omega⟩)
          (a₂ := ⟨2 * (j - c0.length) + 1, by omega⟩) (by dsimp only; rw [hfi2, hfj2, ← h1, ← h2])
        simp only [Fin.mk.injEq] at this; omega
  have hpadded_len : padded.length = n' := by
    simp only [padded, chosen, List.length_append, List.length_take, List.length_replicate]
    omega
  have hpadded_nodup_mem : ∀ B ∈ padded,
      B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true := by
    intro B hB
    rcases List.mem_append.1 hB with hch | hrep
    · exact hgood_nodup_mem B (List.mem_of_mem_take hch)
    · rw [(List.mem_replicate.1 hrep).2]
      exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  have hpadded_disj : ∀ (i : ℕ) (hi : i < padded.length) (j : ℕ) (hj : j < padded.length),
      i ≠ j → ∀ g, g ∈ padded[i]'hi → g ∉ padded[j]'hj := by
    intro i hi j hj hij g hgi hgj
    have hch_lt : ∀ idx (hidx : idx < padded.length), g ∈ padded[idx] → idx < chosen.length := by
      intro idx hidx hgm
      by_contra hge
      rw [List.getElem_append_right (Nat.le_of_not_lt hge), List.getElem_replicate] at hgm
      cases hgm
    have hi' := hch_lt i hi hgi
    have hj' := hch_lt j hj hgj
    rw [List.getElem_append_left hi', List.getElem_take] at hgi
    rw [List.getElem_append_left hj', List.getElem_take] at hgj
    have hi_len : i < (c0B ++ c1B).length := by
      have : chosen.length ≤ (c0B ++ c1B).length := List.length_take_le' n' _
      omega
    have hj_len : j < (c0B ++ c1B).length := by
      have : chosen.length ≤ (c0B ++ c1B).length := List.length_take_le' n' _
      omega
    exact hgood_disj i hi_len j hj_len hij g hgi hgj
  have hpadded_val : ∀ B ∈ padded, 2 * tNum ≤ tDen * rawBundleVal row B := by
    intro B hB
    rcases hcount with hge | hM0
    · have hch_len : chosen.length = n' := by
        simp only [chosen, List.length_take, List.length_append]
        exact Nat.min_eq_left hge
      have hpad_eq : padded = chosen := by simp [padded, hch_len]
      rw [hpad_eq] at hB
      exact hgood_val B (List.mem_of_mem_take hB)
    · rw [hM0]; exact Nat.zero_le _
  have hleft_nodup : leftover.Nodup := List.nodup_range.filter _
  have hleft_mem : ∀ g ∈ leftover,
      g < row.length ∧ rem.getD g false = true ∧ g ∉ used := by
    intro g hg
    obtain ⟨hr, hcond⟩ := List.mem_filter.1 hg
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    refine ⟨List.mem_range.1 hr, hcond.1, fun hgu => ?_⟩
    have htrue : used.any (fun x => x == g) = true := List.any_eq_true.2 ⟨g, hgu, by simp⟩
    rw [htrue] at hcond
    exact Bool.noConfusion hcond.2
  cases hpad : padded with
  | nil =>
    have : padded.length = 0 := by rw [hpad]; rfl
    omega
  | cons b0 rest =>
    have hbs_eq : bs = (b0 ++ leftover) :: rest := by
      change (match padded with | [] => [] | b0 :: rest => (b0 ++ leftover) :: rest) = _
      rw [hpad]
    have hgoal : ∀ L : List (List ℕ), L = (b0 ++ leftover) :: rest →
        L.length = n' ∧
          (∀ B ∈ L, B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true) ∧
          (∀ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < L.length),
            i ≠ j → ∀ g, g ∈ L[i]'hi → g ∉ L[j]'hj) ∧
          (∀ g < row.length, rem.getD g false = true → ∃ B ∈ L, g ∈ B) ∧
          (∀ B ∈ L, 2 * tNum ≤ tDen * rawBundleVal row B) := by
      rintro _ rfl
      have hrest_len : rest.length + 1 = n' := by simpa [hpad] using hpadded_len
      refine ⟨by simp [hrest_len], ?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.1 hB with rfl | hrest
        · obtain ⟨hb0_nd, hb0_m⟩ := hpadded_nodup_mem b0 (hpad ▸ List.mem_cons_self ..)
          refine ⟨List.nodup_append.2 ⟨hb0_nd, hleft_nodup, fun a ha b hb hab =>
            (hleft_mem b hb).2.2 (hab ▸ List.mem_flatten.2 ⟨b0, hpad ▸ List.mem_cons_self .., ha⟩)⟩,
            fun g hg => ?_⟩
          rcases List.mem_append.1 hg with hm | hm
          · exact hb0_m g hm
          · exact ⟨(hleft_mem g hm).1, (hleft_mem g hm).2.1⟩
        · exact hpadded_nodup_mem B (hpad ▸ List.mem_cons_of_mem _ hrest)
      · intro i hi j hj hij g hgi hgj
        have hi' : i < padded.length := by simpa [hpad] using hi
        have hj' : j < padded.length := by simpa [hpad] using hj
        cases i with
        | zero =>
          cases j with
          | zero => exact hij rfl
          | succ j =>
            simp only [List.getElem_cons_zero] at hgi
            simp only [List.getElem_cons_succ] at hgj
            rcases List.mem_append.1 hgi with hg0 | hgl
            · exact hpadded_disj 0 hi' (j + 1) hj' (by omega) g
                (by simpa [hpad] using hg0) (by simpa [hpad] using hgj)
            · exact (hleft_mem g hgl).2.2
                (List.mem_flatten.2 ⟨rest[j], hpad ▸ List.mem_cons_of_mem _ (List.getElem_mem _),
                  hgj⟩)
        | succ i =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_succ] at hgi
            simp only [List.getElem_cons_zero] at hgj
            rcases List.mem_append.1 hgj with hg0 | hgl
            · exact hpadded_disj (i + 1) hi' 0 hj' (by omega) g
                (by simpa [hpad] using hgi) (by simpa [hpad] using hg0)
            · exact (hleft_mem g hgl).2.2
                (List.mem_flatten.2 ⟨rest[i], hpad ▸ List.mem_cons_of_mem _ (List.getElem_mem _),
                  hgi⟩)
          | succ j =>
            simp only [List.getElem_cons_succ] at hgi hgj
            exact hpadded_disj (i + 1) hi' (j + 1) hj' hij g
              (by simpa [hpad] using hgi) (by simpa [hpad] using hgj)
      · intro g hglt hrem
        by_cases hgu : g ∈ used
        · obtain ⟨B, hBpad, hgB⟩ := List.mem_flatten.1 hgu
          rw [hpad] at hBpad
          rcases List.mem_cons.1 hBpad with rfl | hBrest
          · exact ⟨B ++ leftover, List.mem_cons_self .., List.mem_append_left _ hgB⟩
          · exact ⟨B, List.mem_cons_of_mem _ hBrest, hgB⟩
        · refine ⟨b0 ++ leftover, List.mem_cons_self .., List.mem_append_right _ ?_⟩
          rw [List.mem_filter]
          refine ⟨List.mem_range.2 hglt, ?_⟩
          rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
          exact ⟨hrem, fun x hxu heq => hgu (beq_iff_eq.1 heq ▸ hxu)⟩
      · intro B hB
        rcases List.mem_cons.1 hB with rfl | hrest
        · have h0 := hpadded_val b0 (hpad ▸ List.mem_cons_self ..)
          rw [rawBundleVal_append, Nat.mul_add]; omega
        · exact hpadded_val B (hpad ▸ List.mem_cons_of_mem _ hrest)
    exact hgoal bs hbs_eq

/-- Convenient specialization of `reductionPartitionFromC_spec` to exact `(2/3) * hatM`
(`tDen = 3, tNum = hatM`), used directly in the polynomial-time Algorithm 2 loop. -/
theorem reductionPartitionFromC_two_thirds {n n' : ℕ} (hn' : 0 < n') (hle : n' ≤ n)
    (row hatC : List ℕ) (hClen : hatC.length = row.length) (hCbd : ∀ c ∈ hatC, c < n)
    (hatM : ℕ) (hhatM : ∀ c < n, hatM ≤ binLoad c row hatC) (rem : List Bool)
    (hrem_bound : 3 * rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false))
        < 2 * (n - n') * hatM ∨
      rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) = 0 ∨
      hatM = 0) :
    let bs := reductionPartitionFromC 3 n row hatC hatM rem n'
    bs.length = n' ∧
      (∀ B ∈ bs, B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true) ∧
      (∀ (i : ℕ) (hi : i < bs.length) (j : ℕ) (hj : j < bs.length),
        i ≠ j → ∀ g, g ∈ bs[i]'hi → g ∉ bs[j]'hj) ∧
      (∀ g < row.length, rem.getD g false = true → ∃ B ∈ bs, g ∈ B) ∧
      (∀ B ∈ bs, 2 * hatM ≤ 3 * rawBundleVal row B) := by
  refine reductionPartitionFromC_spec (tDen := 3) hn' hle row hatC hClen hCbd hatM hatM hhatM rem ?_
  by_cases hM0 : hatM = 0
  · exact Or.inr hM0
  · left
    refine ⟨(hatM : ℝ), by exact_mod_cast (Nat.pos_of_ne_zero hM0), ?_, ?_, ?_⟩
    · have : 3 * hatM - 2 * hatM = hatM := by omega
      rw [this]
    · have : 3 * hatM - hatM = 2 * hatM := by omega
      rw [this]; push_cast; linarith
    · rcases hrem_bound with hlt | hzero | h0
      · left
        have hcast : ((3 * rawBundleVal row ((List.range row.length).filter fun g =>
            !(rem.getD g false)) : ℕ) : ℝ) < ((2 * (n - n') * hatM : ℕ) : ℝ) := by
          exact_mod_cast hlt
        simpa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcast
      · exact Or.inr hzero
      · exact absurd h0 hM0

/-- Input encoding for `reductionPartitionFromC`:
`(((((n, row), hatC), tNum), rem), n')`. -/
abbrev encRedFromCIn :
    ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ ↪ List Bool :=
  encPair (encPair (encPair (encPair (encPair encUnary (encList encNat)) (encList encNat))
    encNat) encBits) encUnary

private abbrev encRedFromCL :
    (((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary (encList encNat)) (encList encNat)) encNat) encBits

private abbrev encRedFromCPC :
    (((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↪ List Bool :=
  encPair encRedFromCIn encUnary

/-- **Polynomial-time certificate for `reductionPartitionFromC tDen`**. -/
theorem computableInPolyTime_reductionPartitionFromC (tDen : ℕ) :
    ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ =>
        reductionPartitionFromC tDen p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encRedFromCIn (encList (encList encUnary)) := by
  have hn := (fst encRedFromCL encUnary).fst'.fst'.fst'.fst'
  have hrow := (fst encRedFromCL encUnary).fst'.fst'.fst'.snd'
  have hhatC := (fst encRedFromCL encUnary).fst'.fst'.snd'
  have htNum := (fst encRedFromCL encUnary).fst'.snd'
  have hrem := (fst encRedFromCL encUnary).snd'
  have hn' := snd encRedFromCL encUnary
  have hcBundle : ComputableInPolyTime
      (fun q : (((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.1.2.length).filter fun g =>
          q.1.1.2.getD g false && (q.1.1.1.1.2.getD g q.1.1.1.1.1.1 == q.2))
      encRedFromCPC (encList encUnary) := by
    have hrange := range.comp ((length_list encNat).comp (hrow.comp (fst encRedFromCIn encUnary)))
    apply filterWithInput hrange
    have hrem_g := bitsGetDWithInput
      (hrem.comp ((fst encRedFromCIn encUnary).comp (fst encRedFromCPC encUnary)))
      (snd encRedFromCPC encUnary) false
    have hhatC_g := listGetDWithInput
      (hhatC.comp ((fst encRedFromCIn encUnary).comp (fst encRedFromCPC encUnary)))
      (snd encRedFromCPC encUnary) 0
    have hlenC := (length_list encNat).comp
      (hhatC.comp ((fst encRedFromCIn encUnary).comp (fst encRedFromCPC encUnary)))
    have hlt := unary_lt.comp ((snd encRedFromCPC encUnary).prod hlenC)
    have hhatC_gn_raw := hlt.ite hhatC_g
      (unary_to_binary.comp (hn.comp ((fst encRedFromCIn encUnary).comp
        (fst encRedFromCPC encUnary))))
    have hhatC_gn : ComputableInPolyTime
        (fun r : ((((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
          r.1.1.1.1.1.2.getD r.2 r.1.1.1.1.1.1.1)
        (encPair encRedFromCPC encUnary) encNat := by
      refine hhatC_gn_raw.of_enc_eq fun r => congrArg encNat ?_
      dsimp only [Function.comp_apply]
      by_cases hglt : r.2 < r.1.1.1.1.1.2.length
      · simp only [hglt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hglt]
      · simp only [hglt, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt hglt)]
    have hc_bin := unary_to_binary.comp ((snd encRedFromCIn encUnary).comp
      (fst encRedFromCPC encUnary))
    exact bool_and' hrem_g (hhatC_gn.beq hc_bin)
  have hcVal : ComputableInPolyTime
      (fun q : (((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
        rawBundleVal q.1.1.1.1.1.2
          ((List.range q.1.1.1.1.1.2.length).filter fun g =>
            q.1.1.2.getD g false && (q.1.1.1.1.2.getD g q.1.1.1.1.1.1 == q.2)))
      encRedFromCPC encNat :=
    computableInPolyTime_rawBundleVal.comp ((hrow.comp (fst encRedFromCIn encUnary)).prod hcBundle)
  have h2M := binary_mul' (const 2) (htNum.comp (fst encRedFromCIn encUnary))
  have hM' := htNum.comp (fst encRedFromCIn encUnary)
  have hdV := binary_mul' (const tDen) hcVal
  have hc0 : ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ =>
        (List.range p.1.1.1.1.1).filter fun c =>
          decide (2 * p.1.1.2 ≤ tDen * rawBundleVal p.1.1.1.1.2
            ((List.range p.1.1.1.1.2.length).filter fun g =>
              p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == c))))
      encRedFromCIn (encList encUnary) :=
    filterWithInput (range.comp hn) (binary_le' h2M hdV)
  have hc1 : ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ =>
        (List.range p.1.1.1.1.1).filter fun c =>
          decide (tDen * rawBundleVal p.1.1.1.1.2
            ((List.range p.1.1.1.1.2.length).filter fun g =>
              p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == c)) < 2 * p.1.1.2) &&
          decide (p.1.1.2 ≤ tDen * rawBundleVal p.1.1.1.1.2
            ((List.range p.1.1.1.1.2.length).filter fun g =>
              p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == c))))
      encRedFromCIn (encList encUnary) :=
    filterWithInput (range.comp hn) (bool_and' (binary_lt' hdV h2M) (binary_le' hM' hdV))
  have hc0B := mapWithInput
    (f := fun (p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) (c : ℕ) =>
      (List.range p.1.1.1.1.2.length).filter fun g =>
        p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == c))
    hc0 hcBundle
  have hc1Pairs := (computableInPolyTime_pairConsecutive encUnary).comp hc1
  have hc1B := mapWithInput
    (f := fun (p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) (q : ℕ × ℕ) =>
      ((List.range p.1.1.1.1.2.length).filter fun g =>
        p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == q.1)) ++
      ((List.range p.1.1.1.1.2.length).filter fun g =>
        p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == q.2)))
    hc1Pairs
    ((listAppend encUnary).comp
      ((hcBundle.comp ((fst encRedFromCIn (encPair encUnary encUnary)).prod
        ((snd encRedFromCIn (encPair encUnary encUnary)).fst'))).prod
      (hcBundle.comp ((fst encRedFromCIn (encPair encUnary encUnary)).prod
        ((snd encRedFromCIn (encPair encUnary encUnary)).snd')))))
  have hboth := (listAppend (encList encUnary)).comp (hc0B.prod hc1B)
  have hchosen := listTakeWithInput hboth hn'
  have hpad_cnt := unary_sub.comp (hn'.prod ((length_list (encList encUnary)).comp hchosen))
  have hpadded := (listAppend (encList encUnary)).comp
    (hchosen.prod (replicate hpad_cnt (const (encOut := encList encUnary) [])))
  have hused := (flatten encUnary).comp hpadded
  have hleftover : ComputableInPolyTime
      (fun p : ((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ =>
        let cBundle (c : ℕ) : List ℕ :=
          (List.range p.1.1.1.1.2.length).filter fun g =>
            p.1.2.getD g false && (p.1.1.1.2.getD g p.1.1.1.1.1 == c)
        let c0 := (List.range p.1.1.1.1.1).filter fun c =>
          decide (2 * p.1.1.2 ≤ tDen * rawBundleVal p.1.1.1.1.2 (cBundle c))
        let c1 := (List.range p.1.1.1.1.1).filter fun c =>
          decide (tDen * rawBundleVal p.1.1.1.1.2 (cBundle c) < 2 * p.1.1.2) &&
            decide (p.1.1.2 ≤ tDen * rawBundleVal p.1.1.1.1.2 (cBundle c))
        let chosen := (c0.map cBundle ++ (pairConsecutive c1).map fun q =>
          cBundle q.1 ++ cBundle q.2).take p.2
        let padded := chosen ++ List.replicate (p.2 - chosen.length) []
        let used := padded.flatten
        (List.range p.1.1.1.1.2.length).filter fun g =>
          p.1.2.getD g false && !(used.any fun x => x == g))
      encRedFromCIn (encList encUnary) := by
    apply filterWithInput (range.comp ((length_list encNat).comp hrow))
    have hrem_g := bitsGetDWithInput (hrem.comp (fst encRedFromCIn encUnary))
      (snd encRedFromCIn encUnary) false
    have hany_g := anyWithInput
      (test := fun (q : (((((ℕ × List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ) (x : ℕ) =>
        x == q.2)
      (hused.comp (fst encRedFromCIn encUnary))
      ((snd encRedFromCPC encUnary).beq ((snd encRedFromCIn encUnary).comp
        (fst encRedFromCPC encUnary)))
    exact bool_and' hrem_g (bool_not.comp hany_g)
  have hemp := (listIsEmpty' (encList encUnary)).comp hpadded
  have hhd := (headD (encA := encList encUnary) (encL :=
    encList (encList encUnary)) []).comp hpadded
  have htl := (listTail (encList encUnary)).comp hpadded
  have hcons := (cons (encList encUnary)).comp
    (((listAppend encUnary).comp (hhd.prod hleftover)).prod htl)
  refine (hemp.ite (const (encOut := encList (encList encUnary)) []) hcons).of_enc_eq fun p =>
    congrArg (encList (encList encUnary)) ?_
  unfold reductionPartitionFromC
  dsimp only [Function.comp_apply]
  suffices ∀ (L : List (List ℕ)) (lf : List ℕ),
      (match L with | [] => [] | b0 :: rest => (b0 ++ lf) :: rest) =
      if L.isEmpty = true then [] else (L.headD [] ++ lf) :: L.tail by
    exact this _ _
  intro L lf; cases L <;> rfl

private abbrev encRedRawL : (ℕ × List ℕ) × List Bool ↪ List Bool :=
  encPair (encPair encUnary (encList encNat)) encBits

/-- Input encoding for `reductionPartitionRaw`: `(((n, row), rem), n')`. -/
abbrev encRedRawIn : ((ℕ × List ℕ) × List Bool) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList encNat)) encBits) encUnary

/-- **Polynomial-time certificate for `reductionPartitionRaw K`** (for every fixed accuracy
parameter `K : ℕ`). -/
theorem computableInPolyTime_reductionPartitionRaw (K : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List Bool) × ℕ =>
        reductionPartitionRaw K p.1.1.1 p.1.1.2 p.1.2 p.2)
      encRedRawIn (encList (encList encUnary)) := by
  have hnU := (fst encRedRawL encUnary).fst'.fst'
  have hnB := unary_to_binary.comp hnU
  have hrow := (fst encRedRawL encUnary).fst'.snd'
  have hrem := (fst encRedRawL encUnary).snd'
  have hn' := snd encRedRawL encUnary
  have hhatC := (computableInPolyTime_ptasMMSPartition K).comp (hnB.prod hrow)
  have hhatM := computableInPolyTime_minBinLoad.comp ((hnB.prod hrow).prod hhatC)
  have htNum := binary_mul' (const (K - 3)) hhatM
  have hcomp := (computableInPolyTime_reductionPartitionFromC (3 * K)).comp
    (((((hnU.prod hrow).prod hhatC).prod htNum).prod hrem).prod hn')
  exact hcomp.of_enc_eq fun _ => congrArg (encList (encList encUnary)) rfl

/-- **Lemma `lem:reduction-poly` (`main.tex:574-579`)**: for every constant `ε > 0`, there exists a
polynomial-time algorithm (in `ComputableInPolyTime`) that, given `n` agents, an integer additive
valuation row `row` for agent `i`, a remaining-item mask `rem` whose removed items come from
`k = n - n'` bundles each valued `< (2/3) * mms_i` (in particular total removed value
`< (2/3) * k * mms_i`, or `k = 0`), computes a complete partition of the remaining items into
`n' = n - k` disjoint bundles each of value at least `(2/3 - ε) * mms_i`. -/
theorem lemma_reduction_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ((ℕ × List ℕ) × List Bool) × ℕ → List (List ℕ),
      ComputableInPolyTime f encRedRawIn (encList (encList encUnary)) ∧
      ∀ {n k : ℕ} (hn : 0 < n), k < n → ∀ (row : List ℕ)
        (W : AdditiveValuation n row.length ℝ) (i : Fin n),
        (∀ g : Fin row.length, W.weight i g = (row[g.val] : ℝ)) →
        ∀ (rem : List Bool),
        ((rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) : ℝ) <
            (2 / 3 : ℝ) * (k : ℝ) * mmsValue W hn i ∨
          rawBundleVal row ((List.range row.length).filter fun g => !(rem.getD g false)) = 0) →
        let bs := f (((n, row), rem), n - k)
        bs.length = n - k ∧
          (∀ B ∈ bs, B.Nodup ∧ ∀ g ∈ B, g < row.length ∧ rem.getD g false = true) ∧
          (∀ (a : ℕ) (ha : a < bs.length) (b : ℕ) (hb : b < bs.length),
            a ≠ b → ∀ g, g ∈ bs[a]'ha → g ∉ bs[b]'hb) ∧
          (∀ g < row.length, rem.getD g false = true → ∃ B ∈ bs, g ∈ B) ∧
          (∀ B ∈ bs, (2 / 3 - ε) * mmsValue W hn i ≤ (rawBundleVal row B : ℝ)) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 / ε)
  let K_ptas : ℕ := max 4 (K₀ + 1)
  have hK4 : 4 ≤ K_ptas := le_max_left ..
  have hK_pos : 0 < K_ptas := by omega
  have hK_gt : (3 : ℝ) / ε < (K_ptas : ℝ) := by
    have h1 : (K₀ : ℝ) < (K_ptas : ℝ) := by
      have : K₀ < K_ptas := by omega
      exact_mod_cast this
    linarith
  refine ⟨fun p => reductionPartitionRaw K_ptas p.1.1.1 p.1.1.2 p.1.2 p.2,
    computableInPolyTime_reductionPartitionRaw K_ptas, ?_⟩
  intro n k hn hk row W i hW rem hrem_lt
  obtain ⟨hClen, hCbd, happrox⟩ := ptasMMSPartition_mms_guarantee hn hK_pos row W i hW
  set hatC := ptasMMSPartition K_ptas (n, row)
  set hatM := minBinLoad n row hatC
  have hhatM_le : ∀ c < n, hatM ≤ binLoad c row hatC := fun c hc => minBinLoad_le hn row hatC hc
  have hhatM_ge_mms : (1 - 1 / (K_ptas : ℝ)) * mmsValue W hn i ≤ (hatM : ℝ) := by
    by_cases hM_lt : row.length < n
    · have hmms0 : mmsValue W hn i = 0 := by
        obtain ⟨P, hP⟩ := exists_isMMSPartition W hn i
        obtain ⟨hPcomp, hPmms⟩ := (isMMSPartition_iff W hn i P).1 hP
        have hex : ∃ r : Fin n, P.bundle r = ∅ := by
          by_contra hall
          push Not at hall
          have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
              P.bundle :=
            fun a _ b _ hab => P.pairwiseDisjoint hab
          have hsum : ∑ r : Fin n, (P.bundle r).card = row.length := by
            rw [← Finset.card_biUnion hdisj]
            have huniv := BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hPcomp
            simpa [BundleAllocation.allocatedGoods] using congrArg Finset.card huniv
          have hge : n ≤ ∑ r : Fin n, (P.bundle r).card := by
            calc
              n = ∑ _r : Fin n, 1 := by simp
              _ ≤ ∑ r : Fin n, (P.bundle r).card :=
                Finset.sum_le_sum fun r _ => Finset.card_pos.2 (hall r)
          omega
        obtain ⟨r₀, hr₀⟩ := hex
        have h1 := hPmms r₀
        rw [hr₀, W.bundleVal_empty] at h1
        exact le_antisymm h1 (mmsValue_nonneg W hn i)
      rw [hmms0, mul_zero]; exact Nat.cast_nonneg _
    · obtain ⟨r, hrlt, hhatM_eq⟩ := minBinLoad_exists_bin hn (by omega : n ≤ row.length) hatC
      change (1 - 1 / (K_ptas : ℝ)) * mmsValue W hn i ≤ (minBinLoad n row hatC : ℝ)
      rw [hhatM_eq, ← bundleVal_ofAssignment_eq_binLoad row hatC hClen hCbd W i hW ⟨r, hrlt⟩]
      exact ((isApproxMMSPartition_iff W hn (1 - 1 / (K_ptas : ℝ)) i _).1 happrox).2 ⟨r, hrlt⟩
  have hK_real_pos : (0 : ℝ) < (K_ptas : ℝ) := by exact_mod_cast hK_pos
  have hK_real_ge4 : (4 : ℝ) ≤ (K_ptas : ℝ) := by exact_mod_cast hK4
  have hK_hatM : ((K_ptas : ℝ) - 1) * mmsValue W hn i ≤ (K_ptas : ℝ) * (hatM : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hhatM_ge_mms (le_of_lt hK_real_pos)
    have h2 : (K_ptas : ℝ) * (1 - 1 / (K_ptas : ℝ)) = (K_ptas : ℝ) - 1 := by
      field_simp [hK_real_pos.ne']
    rw [← mul_assoc, h2] at h1
    exact h1
  have hspec := reductionPartitionFromC_spec (tDen := 3 * K_ptas) (n := n) (n' := n - k)
    (by omega) (Nat.sub_le n k) row hatC hClen hCbd hatM ((K_ptas - 3) * hatM) hhatM_le rem (by
      by_cases hmms0 : mmsValue W hn i = 0
      · by_cases hM0 : hatM = 0
        · exact Or.inr (by simp [hM0])
        · left
          refine ⟨(hatM : ℝ), by exact_mod_cast (Nat.pos_of_ne_zero hM0), ?_, ?_, ?_⟩
          · have hsub : 3 * K_ptas * hatM - 2 * ((K_ptas - 3) * hatM) = (K_ptas + 6) * hatM := by
              have : 3 * K_ptas = 2 * (K_ptas - 3) + (K_ptas + 6) := by omega
              rw [this, Nat.add_mul, Nat.mul_assoc, Nat.add_sub_cancel_left]
            rw [hsub]; push_cast; nlinarith
          · have hsub : 3 * K_ptas * hatM - (K_ptas - 3) * hatM = (2 * K_ptas + 3) * hatM := by
              have : 3 * K_ptas = (K_ptas - 3) + (2 * K_ptas + 3) := by omega
              rw [this, Nat.add_mul, Nat.add_sub_cancel_left]
            rw [hsub]; push_cast; nlinarith
          · rcases hrem_lt with hlt | hzero
            · rw [hmms0, mul_zero] at hlt
              have : (0 : ℝ) ≤ (rawBundleVal row ((List.range row.length).filter fun g =>
                  !(rem.getD g false)) : ℝ) := Nat.cast_nonneg _
              linarith
            · exact Or.inr hzero
      · have hmms_pos : 0 < mmsValue W hn i :=
          lt_of_le_of_ne (mmsValue_nonneg W hn i) (Ne.symm hmms0)
        left
        refine ⟨(K_ptas : ℝ) * mmsValue W hn i, mul_pos hK_real_pos hmms_pos, ?_, ?_, ?_⟩
        · have hsub : 3 * K_ptas * hatM - 2 * ((K_ptas - 3) * hatM) = (K_ptas + 6) * hatM := by
            have : 3 * K_ptas = 2 * (K_ptas - 3) + (K_ptas + 6) := by omega
            rw [this, Nat.add_mul, Nat.mul_assoc, Nat.add_sub_cancel_left]
          rw [hsub]; push_cast
          have hmul : ((K_ptas : ℝ) + 6) * ((K_ptas : ℝ) - 1) * mmsValue W hn i ≤
              ((K_ptas : ℝ) + 6) * ((K_ptas : ℝ) * (hatM : ℝ)) := by nlinarith
          have hquad : (K_ptas : ℝ) * (K_ptas : ℝ) ≤ ((K_ptas : ℝ) + 6) * ((K_ptas : ℝ) - 1) := by
            nlinarith
          have h1 : (K_ptas : ℝ) * ((K_ptas : ℝ) * mmsValue W hn i) ≤
              (K_ptas : ℝ) * (((K_ptas : ℝ) + 6) * (hatM : ℝ)) := by nlinarith
          nlinarith
        · have hsub : 3 * K_ptas * hatM - (K_ptas - 3) * hatM = (2 * K_ptas + 3) * hatM := by
            have : 3 * K_ptas = (K_ptas - 3) + (2 * K_ptas + 3) := by omega
            rw [this, Nat.add_mul, Nat.add_sub_cancel_left]
          rw [hsub]; push_cast
          have hmul : (2 * (K_ptas : ℝ) + 3) * ((K_ptas : ℝ) - 1) * mmsValue W hn i ≤
              (2 * (K_ptas : ℝ) + 3) * ((K_ptas : ℝ) * (hatM : ℝ)) := by nlinarith
          have hquad : 2 * (K_ptas : ℝ) * (K_ptas : ℝ) ≤
              (2 * (K_ptas : ℝ) + 3) * ((K_ptas : ℝ) - 1) := by nlinarith
          have h1 : (K_ptas : ℝ) * (2 * ((K_ptas : ℝ) * mmsValue W hn i)) ≤
              (K_ptas : ℝ) * ((2 * (K_ptas : ℝ) + 3) * (hatM : ℝ)) := by nlinarith
          nlinarith
        · rcases hrem_lt with hlt | hzero
          · left
            have hsub_nk : n - (n - k) = k := by omega
            rw [hsub_nk]; push_cast
            have h1 : (3 * (K_ptas : ℝ)) *
                (rawBundleVal row ((List.range row.length).filter fun g =>
                  !(rem.getD g false)) : ℝ) <
                (3 * (K_ptas : ℝ)) * ((2 / 3 : ℝ) * (k : ℝ) * mmsValue W hn i) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
            linarith
          · exact Or.inr hzero)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun B hB => ?_⟩
  have hBval := hspec.2.2.2.2 B hB
  have hcast : ((2 * ((K_ptas - 3) * hatM) : ℕ) : ℝ) ≤
      ((3 * K_ptas * rawBundleVal row B : ℕ) : ℝ) := by exact_mod_cast hBval
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ K_ptas)] at hcast
  push_cast at hcast
  have hmms_nn := mmsValue_nonneg W hn i
  have h1 : 2 * ((K_ptas : ℝ) - 3) * ((K_ptas : ℝ) - 1) * mmsValue W hn i ≤
      3 * (K_ptas : ℝ) * (K_ptas : ℝ) * (rawBundleVal row B : ℝ) := by
    have ha : 2 * ((K_ptas : ℝ) - 3) * (((K_ptas : ℝ) - 1) * mmsValue W hn i) ≤
        2 * ((K_ptas : ℝ) - 3) * ((K_ptas : ℝ) * (hatM : ℝ)) :=
      mul_le_mul_of_nonneg_left hK_hatM (by linarith)
    nlinarith
  have heps_mul : 3 < (K_ptas : ℝ) * ε := (div_lt_iff₀ hε).1 hK_gt
  have hcoef : (2 / 3 - ε) * (3 * (K_ptas : ℝ) * (K_ptas : ℝ)) ≤
      2 * ((K_ptas : ℝ) - 3) * ((K_ptas : ℝ) - 1) := by nlinarith
  have h2 : (2 / 3 - ε) * (3 * (K_ptas : ℝ) * (K_ptas : ℝ)) * mmsValue W hn i ≤
      3 * (K_ptas : ℝ) * (K_ptas : ℝ) * (rawBundleVal row B : ℝ) :=
    (mul_le_mul_of_nonneg_right hcoef hmms_nn).trans h1
  have h3K2 : (0 : ℝ) < 3 * (K_ptas : ℝ) * (K_ptas : ℝ) := by positivity
  nlinarith

end ReductionPartitionPolyTime

end Papers.arxiv_2409_01963

