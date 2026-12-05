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

public import Papers.arxiv_2409_01963.Defs
public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Max-Min Fair Allocation Optimization Problem and Item Rounding

This module defines the max-min fair allocation (identical machine covering) problem as a
`Cslib.Complexity.NPOptimizationProblem` (`maxMinPartitionProblem`), establishes its exact
`binLoad` / `minBinLoad` properties and polynomial-time evaluation, and defines the geometric
rounding classification `itemClass` used by Woeginger's PTAS (`WoegingerDP.lean` and
`WoegingerPTAS.lean`) for Proposition `prop:ptas` (`main.tex:486-491`) of Hannaneh Akrami and
Nidhi Rathi (`arXiv:2409.01963`).

## Main definitions

* `Papers.arxiv_2409_01963.binLoad`, `minBinLoad`: executable bin load and minimum bin load.
* `Papers.arxiv_2409_01963.maxMinPartitionProblem`: max-min fair allocation as a
  `Cslib.Complexity.NPOptimizationProblem`.
* `Papers.arxiv_2409_01963.classCount`, `itemClass`: rounding classification of large items.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

/-- Binary encoding of a single-agent MMS partitioning instance `(n, w) : ℕ × List ℕ`. -/
abbrev encMMSInput : (ℕ × List ℕ) ↪ List Bool := encPair encNat (encList encNat)

/-- Binary encoding of a partition assignment `s : List ℕ` mapping item index to bin index. -/
abbrev encMMSOutput : List ℕ ↪ List Bool := encList encNat

/-- Total weight assigned to bin `j` by assignment `s` on weights `w`. -/
@[expose] def binLoad (j : ℕ) (w s : List ℕ) : ℕ :=
  (((w.zip s).filter fun p => p.2 == j).map Prod.fst).sum

/-- Minimum bin load across bins `0, ..., n - 1` (zero if `n = 0` or `w.length < n`, since by
pigeonhole at least one bin is empty when `w.length < n`). -/
@[expose] def minBinLoad (n : ℕ) (w s : List ℕ) : ℕ :=
  if n == 0 || decide (w.length < n) then 0
  else ((List.range (min n w.length)).map fun j => binLoad j w s).foldl min w.sum

section BinLoadLemmas

theorem binLoad_nil (j : ℕ) (s : List ℕ) : binLoad j [] s = 0 := rfl

theorem binLoad_eq_filter_sum (j : ℕ) (w s : List ℕ) :
    binLoad j w s = (((w.zip s).filter fun p => p.2 == j).map Prod.fst).sum := rfl

theorem binLoad_cons (j a b : ℕ) (w s : List ℕ) :
    binLoad j (a :: w) (b :: s) = (if b == j then a else 0) + binLoad j w s := by
  unfold binLoad
  simp only [List.zip_cons_cons, List.filter_cons]
  cases h : (b == j) <;> simp

theorem binLoad_le_sum (j : ℕ) (w s : List ℕ) : binLoad j w s ≤ w.sum := by
  induction w generalizing s with
  | nil => simp [binLoad]
  | cons a w ih =>
    cases s with
    | nil => simp [binLoad]
    | cons b s =>
      rw [binLoad_cons, List.sum_cons]
      have := ih s
      split_ifs <;> omega

private theorem binLoad_eq_zero_of_not_mem (j : ℕ) (w s : List ℕ)
    (hnot : j ∉ (w.zip s).map Prod.snd) : binLoad j w s = 0 := by
  induction w generalizing s with
  | nil => simp [binLoad]
  | cons a w ih =>
    cases s with
    | nil => simp [binLoad]
    | cons b s =>
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons, not_or] at hnot
      rw [binLoad_cons]
      have hne : (b == j) = false := beq_false_of_ne (Ne.symm hnot.1)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih s hnot.2

private theorem sum_range_ite_eq (n b a : ℕ) (hb : b < n) :
    ((List.range n).map fun j => if b == j then a else 0).sum = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hbn : b = n
    · subst hbn
      have hzero : ((List.range b).map fun j => if b == j then a else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have hlt : j < b := List.mem_range.1 hj
        simp [beq_false_of_ne (by omega : b ≠ j)]
      rw [hzero]; simp
    · have hne : (b == n) = false := beq_false_of_ne hbn
      rw [ih (by omega)]; simp [hne]

theorem sum_binLoad_range {n : ℕ} (w s : List ℕ) (hbound : ∀ b ∈ s, b < n) :
    ((List.range n).map fun j => binLoad j w s).sum = (w.take s.length).sum := by
  induction w generalizing s with
  | nil =>
    simp only [List.take_nil, List.sum_nil]
    rw [List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    rfl
  | cons a w ih =>
    cases s with
    | nil =>
      simp only [List.length_nil, List.take_zero, List.sum_nil]
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      rfl
    | cons b s =>
      have hb : b < n := hbound b (List.mem_cons_self ..)
      have hs : ∀ x ∈ s, x < n := fun x hx => hbound x (List.mem_cons_of_mem _ hx)
      have hstep : ((List.range n).map fun j => binLoad j (a :: w) (b :: s)).sum =
          ((List.range n).map fun j => if b == j then a else 0).sum +
            ((List.range n).map fun j => binLoad j w s).sum := by
        have hadd : ∀ l : List ℕ, (l.map fun j => binLoad j (a :: w) (b :: s)).sum =
            (l.map fun j => if b == j then a else 0).sum + (l.map fun j => binLoad j w s).sum := by
          intro l
          induction l with
          | nil => simp
          | cons j l ihl =>
            simp only [List.map_cons, List.sum_cons]
            rw [binLoad_cons, ihl]
            omega
        exact hadd (List.range n)
      rw [hstep, sum_range_ite_eq n b a hb, ih s hs]
      simp [List.sum_cons]

private theorem foldl_min_le_init (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (ih (min init a)).trans (Nat.min_le_left init a)

private theorem foldl_min_le_mem (l : List ℕ) (init : ℕ) {x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hxl
    · exact (foldl_min_le_init l (min init x)).trans (Nat.min_le_right init x)
    · exact ih (min init a) hxl

private theorem le_foldl_min (l : List ℕ) (init t : ℕ) (hinit : t ≤ init)
    (hl : ∀ x ∈ l, t ≤ x) : t ≤ l.foldl min init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (min init a) (Nat.le_min.2 ⟨hinit, hl a (List.mem_cons_self ..)⟩)
      fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem minBinLoad_le {n : ℕ} (hn : 0 < n) (w s : List ℕ) {j : ℕ} (hj : j < n) :
    minBinLoad n w s ≤ binLoad j w s := by
  unfold minBinLoad
  by_cases hlt : w.length < n
  · have hcond : (n == 0 || decide (w.length < n)) = true := by simp [hlt]
    simp only [hcond, ↓reduceIte]
    exact Nat.zero_le _
  · have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hcond : (n == 0 || decide (w.length < n)) = false := by simp [hne0, hlt]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hmin : min n w.length = n := Nat.min_eq_left (by omega)
    rw [hmin]
    exact foldl_min_le_mem _ w.sum (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

theorem le_minBinLoad {n : ℕ} (hn : 0 < n) (w s : List ℕ) {t : ℕ}
    (hall : ∀ j < n, t ≤ binLoad j w s) : t ≤ minBinLoad n w s := by
  unfold minBinLoad
  by_cases hlt : w.length < n
  · have hcond : (n == 0 || decide (w.length < n)) = true := by simp [hlt]
    simp only [hcond, ↓reduceIte]
    let used : Finset ℕ := ((w.zip s).map Prod.snd).toFinset
    have hcard_used : used.card < n := by
      calc
        used.card ≤ ((w.zip s).map Prod.snd).length := List.toFinset_card_le _
        _ = (w.zip s).length := List.length_map ..
        _ = min w.length s.length := List.length_zip ..
        _ ≤ w.length := Nat.min_le_left _ _
        _ < n := hlt
    have hne : (Finset.range n \ used).Nonempty := by
      apply Finset.card_pos.1
      have hle : (Finset.range n ∩ used).card ≤ used.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hsplit := Finset.card_sdiff_add_card_inter (Finset.range n) used
      rw [Finset.card_range] at hsplit
      omega
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨hj₀r, hj₀not⟩ := Finset.mem_sdiff.1 hj₀
    have hj₀lt : j₀ < n := Finset.mem_range.1 hj₀r
    have hnotmem : j₀ ∉ (w.zip s).map Prod.snd := fun hmem =>
      hj₀not (List.mem_toFinset.2 hmem)
    have hzero : binLoad j₀ w s = 0 := binLoad_eq_zero_of_not_mem j₀ w s hnotmem
    have := hall j₀ hj₀lt
    omega
  · have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hcond : (n == 0 || decide (w.length < n)) = false := by simp [hne0, hlt]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hmin : min n w.length = n := Nat.min_eq_left (by omega)
    rw [hmin]
    refine le_foldl_min _ w.sum t ((hall 0 hn).trans (binLoad_le_sum 0 w s)) ?_
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hall j (List.mem_range.1 hj)

theorem minBinLoad_le_sum (n : ℕ) (w s : List ℕ) : minBinLoad n w s ≤ w.sum := by
  unfold minBinLoad
  split_ifs
  · exact Nat.zero_le _
  · exact foldl_min_le_init _ w.sum

theorem minBinLoad_zero (w s : List ℕ) : minBinLoad 0 w s = 0 := by
  simp [minBinLoad]

theorem minBinLoad_of_length_lt {n : ℕ} {w : List ℕ} (hlt : w.length < n) (s : List ℕ) :
    minBinLoad n w s = 0 := by
  simp [minBinLoad, hlt]

theorem minBinLoad_exists_bin {n : ℕ} (hn : 0 < n) {w : List ℕ} (hge : n ≤ w.length) (s : List ℕ) :
    ∃ r < n, minBinLoad n w s = binLoad r w s := by
  have hmin_mem : ∀ (l : List ℕ) (init : ℕ), l ≠ [] →
      (∀ x ∈ l, x ≤ init) → l.foldl min init ∈ l := by
    intro l; induction l with
    | nil => intro _ hne _; exact absurd rfl hne
    | cons a l _ =>
      intro init _ hle
      simp only [List.foldl_cons]
      rw [Nat.min_eq_right (hle a (List.mem_cons_self ..))]
      cases l with
      | nil => simp
      | cons b l =>
        have hstep : ∀ (xs : List ℕ) (acc : ℕ),
            xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs := by
          intro xs; induction xs with
          | nil => intro acc; exact Or.inl rfl
          | cons y ys ihy =>
            intro acc; simp only [List.foldl_cons]
            rcases ihy (min acc y) with heq | hmem
            · rw [heq]
              rcases le_total acc y with h | h
              · exact Or.inl (Nat.min_eq_left h)
              · exact Or.inr (by rw [Nat.min_eq_right h]; exact List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ hmem)
        rcases hstep (b :: l) a with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ h
  have hne_map : ((List.range (min n w.length)).map fun r => binLoad r w s) ≠ [] := by
    intro hnil
    have hlen0 := congrArg List.length hnil
    simp only [List.length_map, List.length_range, List.length_nil] at hlen0
    omega
  have hmem := hmin_mem _ w.sum hne_map fun x hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    exact binLoad_le_sum r w s
  obtain ⟨r, hr, heq⟩ := List.mem_map.1 hmem
  have hrlt : r < n := by have := List.mem_range.1 hr; omega
  refine ⟨r, hrlt, ?_⟩
  unfold minBinLoad
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hnotlt : ¬ w.length < n := by omega
  simp only [hne0, hnotlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact heq.symm

theorem bundleVal_ofAssignment_eq_binLoad {n : ℕ} (w s : List ℕ)
    (hs_len : s.length = w.length) (hs_bd : ∀ b ∈ s, b < n)
    (W : AdditiveValuation n w.length ℝ) (i : Fin n)
    (hW : ∀ g : Fin w.length, W.weight i g = (w[g.val] : ℝ)) (j : Fin n) :
    let assign : Fin w.length → Fin n := fun g =>
      ⟨s[g.val]'(hs_len.symm ▸ g.isLt), hs_bd _ (List.getElem_mem _)⟩
    W.bundleVal i ((BundleAllocation.ofAssignment assign).bundle j) = (binLoad j.val w s : ℝ) := by
  intro assign
  rw [binLoad_eq_filter_sum]
  change ∑ g ∈ (BundleAllocation.ofAssignment assign).bundle j, W.weight i g = _
  have hsum_fin : ∑ g ∈ (BundleAllocation.ofAssignment assign).bundle j, W.weight i g =
      ∑ g : Fin w.length, if s[g.val]'(hs_len.symm ▸ g.isLt) =
        j.val then (w[g.val] : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun g : Fin w.length =>
        s[g.val]'(hs_len.symm ▸ g.isLt) = j.val) =
        (BundleAllocation.ofAssignment assign).bundle j := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BundleAllocation.mem_ofAssignment,
        assign, Fin.ext_iff]
    rw [hfilt]
    exact Finset.sum_congr rfl fun g _ => hW g
  rw [hsum_fin]
  have hgen : ∀ (w' s' : List ℕ) (h : s'.length = w'.length),
      (∑ g : Fin w'.length, if s'[g.val]'(h.symm ▸ g.isLt) = j.val then w'[g.val] else 0) =
        (((w'.zip s').filter fun p => p.2 == j.val).map Prod.fst).sum := by
    intro w'; induction w' with
    | nil => intro s' h; cases s' <;> simp at h ⊢
    | cons a w' ih =>
      intro s' h; cases s' with
      | nil => simp at h
      | cons b s' =>
        simp only [List.length_cons, List.zip_cons_cons, List.filter_cons, Fin.sum_univ_succ,
          Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ih s' (by simpa using h)]
        by_cases hbj : b = j.val
        · subst hbj; simp
        · simp [hbj, beq_false_of_ne hbj]
  rw [← hgen w s hs_len, Nat.cast_sum]
  exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

end BinLoadLemmas

section OptimizationProblem

theorem length_encNat_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size hab

theorem computableInPolyTime_binLoad :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => binLoad p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) (encList encNat)) encNat := by
  let encP := encPair (encPair encNat (encList encNat)) (encList encNat)
  unfold binLoad
  have hw : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2)
      encP (encList encNat) := (fst (encPair encNat (encList encNat)) (encList encNat)).snd'
  have hs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2)
      encP (encList encNat) := snd (encPair encNat (encList encNat)) (encList encNat)
  have hzip : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.zip p.2)
      encP (encList (encPair encNat encNat)) := (zip encNat encNat).comp (hw.prod hs)
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => (p.1.2.zip p.2).filter fun q => q.2 == p.1.1)
      encP (encList (encPair encNat encNat)) := by
    apply filterWithInput hzip
    have hq2 := (snd encP (encPair encNat encNat)).snd'
    have hj := (fst encP (encPair encNat encNat)).fst'.fst'
    exact hq2.beq hj
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        ((p.1.2.zip p.2).filter fun q => q.2 == p.1.1).map Prod.fst)
      encP (encList encNat) :=
    mapWithInput hfilt (snd encP (encPair encNat encNat)).fst'
  exact binary_sum.comp hmap

theorem computableInPolyTime_minBinLoad :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => minBinLoad p.1.1 p.1.2 p.2)
      (encPair encMMSInput encMMSOutput) encNat := by
  let encP := encPair encMMSInput encMMSOutput
  have hn : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1)
      encP encNat := (fst encMMSInput encMMSOutput).fst'
  have hw : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2)
      encP (encList encNat) := (fst encMMSInput encMMSOutput).snd'
  have hlen : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.length)
      encP encUnary := (length_list encNat).comp hw
  have hlenBin : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.length)
      encP encNat := unary_to_binary.comp hlen
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => p.1.1 == 0 || decide (p.1.2.length < p.1.1))
      encP encBool := bool_or' (hn.beq (const 0)) (binary_lt' hlenBin hn)
  have hminU : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => min p.1.1 p.1.2.length)
      encP encUnary := by
    have h := binary_min_unary' hlen hn
    exact h.of_enc_eq fun p => congrArg encUnary (Nat.min_comm _ _)
  have hrng : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => List.range (min p.1.1 p.1.2.length))
      encP (encList encUnary) := range.comp hminU
  have hloads : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        (List.range (min p.1.1 p.1.2.length)).map fun j => binLoad j p.1.2 p.2)
      encP (encList encNat) := by
    apply mapWithInput hrng
    have hjBin := unary_to_binary.comp (snd encP encUnary)
    have hw' := (fst encP encUnary).fst'.snd'
    have hs' := (fst encP encUnary).snd'
    exact computableInPolyTime_binLoad.comp ((hjBin.prod hw').prod hs')
  have hsum : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.sum) encP encNat :=
    binary_sum.comp hw
  have hminStep : ComputableInPolyTime (fun q : ℕ × ℕ => min q.1 q.2)
      (encPair encNat encNat) encNat := by
    simpa only [min_def, decide_eq_true_eq] using
      ite (binary_le' (fst encNat encNat) (snd encNat encNat))
        (fst encNat encNat) (snd encNat encNat)
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        ((List.range (min p.1.1 p.1.2.length)).map fun j => binLoad j p.1.2 p.2).foldl
          min p.1.2.sum) encP encNat :=
    foldl_of_bounded_growth hloads hsum hminStep (growth := 0) fun acc x => by
      simpa using length_encNat_le_of_le (Nat.min_le_left acc x)
  unfold minBinLoad
  exact hcond.ite (const 0) hfold

/-- Max-min fair allocation (identical machine covering) as a `Cslib` NP optimization problem. -/
@[expose] def maxMinPartitionProblem : NPOptimizationProblem encMMSInput encMMSOutput where
  Feasible a s := (a.1 = 0 ∧ s = []) ∨ (0 < a.1 ∧ s.length = a.2.length ∧ ∀ b ∈ s, b < a.1)
  exists_feasible a := by
    by_cases h0 : a.1 = 0
    · exact ⟨[], Or.inl ⟨h0, rfl⟩⟩
    · refine ⟨List.replicate a.2.length 0, Or.inr ⟨by omega, List.length_replicate, fun b hb => ?_⟩⟩
      rw [(List.mem_replicate.1 hb).2]
      omega
  feasible_mem_P := by
    let encP := encPair encMMSInput encMMSOutput
    let check : (ℕ × List ℕ) × List ℕ → Bool := fun p =>
      (p.1.1 == 0 && p.2.isEmpty) ||
        (decide (0 < p.1.1) && (p.2.length == p.1.2.length) && p.2.all fun b => decide (b < p.1.1))
    refine mem_P.mpr ⟨check, ?_, fun p => ?_⟩
    · have hn := (fst encMMSInput encMMSOutput).fst'
      have hw := (fst encMMSInput encMMSOutput).snd'
      have hs := snd encMMSInput encMMSOutput
      have hlen1 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2.length)
          encP encUnary := (length_list encNat).comp hs
      have hlen2 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.length)
          encP encUnary := (length_list encNat).comp hw
      have hall : ComputableInPolyTime
          (fun p : (ℕ × List ℕ) × List ℕ => p.2.all fun b => decide (b < p.1.1))
          encP encBool :=
        allWith (encA := encNat) (encP := encNat) (par := fun p => p.1.1) (list := Prod.snd)
          (test := fun q => decide (q.2 < q.1))
          (binary_lt' (snd encNat encNat) (fst encNat encNat)) hn hs
      have h1 := bool_and' (hn.beq (const 0)) ((listIsEmpty' encNat).comp hs)
      have h2 := bool_and' (bool_and' (binary_lt' (const 0) hn) (hlen1.beq hlen2)) hall
      exact bool_or' h1 h2
    · simp only [Set.mem_ofPred_eq, check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true]
      tauto
  solution_length_bound := by
    refine ⟨Polynomial.X * (2 * Polynomial.X + 1), fun a s hs => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    rcases hs with ⟨_, rfl⟩ | ⟨_, hlen, hlt⟩
    · simp
    · have hb : ∀ b ∈ s, (encNat b).length ≤ (encMMSInput a).length := fun b hb =>
        (length_encNat_le_of_le (Nat.le_of_lt (hlt b hb))).trans
          (length_le_encPair_left encNat (encList encNat) a)
      have hle := length_encList_le encNat s hb
      have hlen_le : s.length ≤ (encMMSInput a).length := by
        rw [hlen]
        exact (length_le_length_encList encNat a.2).trans
          (length_le_encPair_right encNat (encList encNat) a)
      exact hle.trans (Nat.mul_le_mul_right _ hlen_le)
  value p := minBinLoad p.1.1 p.1.2 p.2
  computableInPolyTime_value := computableInPolyTime_minBinLoad
  goal := .maximize

end OptimizationProblem

section ItemRounding

/-- Number of large item classes for rounding parameter `K`: rounded sizes `K, ..., K^2`. -/
@[expose] def classCount (K : ℕ) : ℕ := K * K - K + 1

/-- Rounding classification of item weight `wg` relative to threshold `T` and granularity `K`.
Returns `none` if `wg` is small (`K * wg < T`, or `T = 0`), and `some c` with `c < classCount K`
if `wg` is large (`T ≤ K * wg`), where `c + K = ⌊K^2 * min(wg, T) / T⌋`. -/
@[expose] def itemClass (K T wg : ℕ) : Option ℕ :=
  if T == 0 then none
  else
    let wc := min wg T
    if K * wc < T then none
    else some ((K * K * wc) / T - K)

theorem itemClass_lt {K T wg c : ℕ} (hc : itemClass K T wg = some c) :
    c < classCount K := by
  unfold itemClass at hc
  by_cases hT : T = 0
  · simp [hT] at hc
  · have hTne : (T == 0) = false := beq_false_of_ne hT
    simp only [hTne, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hlt : K * min wg T < T
    · rw [ite_eq_left hlt] at hc; cases hc
    · rw [ite_eq_right hlt] at hc
      injection hc with heq
      rw [← heq]
      have hle : min wg T ≤ T := Nat.min_le_right wg T
      have hq_le : (K * K * min wg T) / T ≤ K * K := by
        apply Nat.div_le_of_le_mul
        have hmul : K * K * min wg T ≤ K * K * T := Nat.mul_le_mul_left _ hle
        linarith
      unfold classCount
      have hKK : K ≤ K * K := Nat.le_mul_self K
      omega

theorem itemClass_bounds {K T wg c : ℕ} (hc : itemClass K T wg = some c) :
    0 < T ∧ (c + K) * T ≤ K * K * min wg T ∧ K * K * min wg T < (c + K + 1) * T := by
  unfold itemClass at hc
  by_cases hT : T = 0
  · simp [hT] at hc
  · have hTpos : 0 < T := by omega
    have hTne : (T == 0) = false := beq_false_of_ne hT
    simp only [hTne, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hlt : K * min wg T < T
    · rw [ite_eq_left hlt] at hc; cases hc
    · rw [ite_eq_right hlt] at hc
      injection hc with heq
      have hge : T ≤ K * min wg T := by omega
      have hKge : K * T ≤ K * K * min wg T := by
        calc
          K * T ≤ K * (K * min wg T) := Nat.mul_le_mul_left K hge
          _ = K * K * min wg T := by ring
      have hq_ge : K ≤ (K * K * min wg T) / T := by
        have := Nat.div_le_div_right (c := T) hKge
        rwa [Nat.mul_div_cancel K hTpos] at this
      have hdm := Nat.div_add_mod (K * K * min wg T) T
      have hmod := Nat.mod_lt (K * K * min wg T) hTpos
      have hq_eq : c + K = (K * K * min wg T) / T := by omega
      rw [hq_eq]
      rw [Nat.mul_comm T] at hdm
      refine ⟨hTpos, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem itemClass_none_small {K T wg : ℕ} (hT : 0 < T) (hK : 4 ≤ K)
    (hnone : itemClass K T wg = none) : K * wg < T := by
  unfold itemClass at hnone
  have hTne : (T == 0) = false := beq_false_of_ne (by omega)
  simp only [hTne, Bool.false_eq_true, ↓reduceIte] at hnone
  by_cases hlt : K * min wg T < T
  · by_cases hwg : wg ≤ T
    · rwa [Nat.min_eq_left hwg] at hlt
    · rw [Nat.min_eq_right (by omega)] at hlt
      nlinarith
  · rw [ite_eq_right hlt] at hnone; cases hnone

theorem itemClass_of_large {K T wg : ℕ} (hT : 0 < T) (hge : T ≤ K * wg) :
    ∃ c, itemClass K T wg = some c := by
  unfold itemClass
  have hTne : (T == 0) = false := beq_false_of_ne (by omega)
  simp only [hTne, Bool.false_eq_true, ↓reduceIte]
  have hmin : T ≤ K * min wg T := by
    by_cases hwg : wg ≤ T
    · rwa [Nat.min_eq_left hwg]
    · rw [Nat.min_eq_right (by omega)]
      have hK1 : 1 ≤ K := by
        by_contra hk0
        have : K = 0 := by omega
        subst this; simp at hge; omega
      nlinarith
  have hnot : ¬ K * min wg T < T := by omega
  simp [hnot]

theorem itemClass_of_ge_threshold {K T wg : ℕ} (hT : 0 < T) (hK : 4 ≤ K) (hge : T ≤ wg) :
    itemClass K T wg = some (K * K - K) := by
  unfold itemClass
  have hTne : (T == 0) = false := beq_false_of_ne (by omega)
  simp only [hTne, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hge]
  have hnot : ¬ K * T < T := by nlinarith
  rw [ite_eq_right hnot, Nat.mul_div_cancel (K * K) hT]

theorem computableInPolyTime_itemClass (K : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => itemClass K p.1 p.2)
      (encPair encNat encNat) (encOption encUnary) := by
  have hwc : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 p.1)
      (encPair encNat encNat) encNat := by
    simpa only [min_def, decide_eq_true_eq] using
      ite (binary_le' (snd encNat encNat) (fst encNat encNat))
        (snd encNat encNat) (fst encNat encNat)
  have hdivBin : ComputableInPolyTime (fun p : ℕ × ℕ => (K * K * min p.2 p.1) / p.1)
      (encPair encNat encNat) encNat :=
    binary_div.comp ((binary_mul' (const (K * K)) hwc).prod (fst encNat encNat))
  have hdivU : ComputableInPolyTime (fun p : ℕ × ℕ => min (K * K) ((K * K * min p.2 p.1) / p.1))
      (encPair encNat encNat) encUnary :=
    binary_min_unary' (const (K * K)) hdivBin
  have hcls : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if p.1 == 0 then none
        else if decide (K * min p.2 p.1 < p.1) then none
        else some (min (K * K) ((K * K * min p.2 p.1) / p.1) - K))
      (encPair encNat encNat) (encOption encUnary) := by
    have h0 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == 0) (encPair encNat encNat) encBool :=
      (fst encNat encNat).beq (const 0)
    have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (K * min p.2 p.1 < p.1))
        (encPair encNat encNat) encBool :=
      binary_lt' (binary_mul' (const K) hwc) (fst encNat encNat)
    have hsome : ComputableInPolyTime
        (fun p : ℕ × ℕ => some (min (K * K) ((K * K * min p.2 p.1) / p.1) - K))
        (encPair encNat encNat) (encOption encUnary) :=
      (optionSome encUnary).comp (unary_sub.comp (hdivU.prod (const K)))
    exact h0.ite (const none) (hlt.ite (const none) hsome)
  refine hcls.of_enc_eq fun p => congrArg (encOption encUnary) ?_
  unfold itemClass
  by_cases hT : p.1 = 0
  · simp [hT]
  · have hTne : (p.1 == 0) = false := beq_false_of_ne hT
    simp only [hTne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    split_ifs with hlt
    · rfl
    · have hle : (K * K * min p.2 p.1) / p.1 ≤ K * K := by
        apply Nat.div_le_of_le_mul
        have h1 : K * K * min p.2 p.1 ≤ K * K * p.1 :=
          Nat.mul_le_mul_left (K * K) (Nat.min_le_right p.2 p.1)
        linarith
      rw [Nat.min_eq_right hle]

end ItemRounding

end Papers.arxiv_2409_01963
