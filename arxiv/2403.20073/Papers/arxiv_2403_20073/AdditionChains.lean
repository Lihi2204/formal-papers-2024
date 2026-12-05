module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A binary version of the
   Mahler-Popken complexity function", arXiv:2403.20073, https://arxiv.org/abs/2403.20073.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Finset.Sort

/-!
# Addition Chains and Explicit Binary Bounds

This module formalizes tuple-based addition chains (`IsAdditionChain`), strict addition chains
(`IsStrictAdditionChain`), the shortest addition chain length `ℓ(n)` (`additionChainLength` and
its `ℕ∞`-valued counterpart `additionChainLengthENat`) from Section 2 of John M. Campbell,
*"A binary version of the Mahler–Popken complexity function"* (`arXiv:2403.20073`), together with
the cited classical logarithmic and binary-method bounds (`\eqref{boundsl}`):
`log₂(n) ≤ ℓ(n) ≤ ⌊log₂(n)⌋ + ν₂(n) - 1`.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `IsAdditionChain`, `IsStrictAdditionChain`, `exists_isStrictAdditionChain_of_isAdditionChain`:
  addition chains on `List ℕ`, strictly increasing addition chains, and sorting/deduplication
  reduction without increasing length.
- `binaryMethodChain`, `isAdditionChain_binaryMethodChain`, `length_binaryMethodChain`:
  canonical binary-method addition chain of length `Nat.log 2 n + n.popcount - 1`.
- `additionChainLength`, `additionChainLengthENat`, `additionChainLength_mul_le`: shortest addition
  chain length in `ℕ` and `ℕ∞`, attainment by strict chains, and subadditivity under
  multiplication.
- `le_two_pow_additionChainLength`, `logb_two_le_additionChainLength`,
  `natLog_two_le_additionChainLength`, `additionChainLength_two_pow`,
  `additionChainLength_le_natLog_add_popcount_sub_one`, `natLog_two_eq_floor_logb_two`,
  `additionChainLength_le_floor_logb_add_popcount_sub_one`: explicit binary bounds
  (`\eqref{boundsl}`) and exact evaluation on powers of `2`.
-/

public section

namespace Papers.arxiv_2403_20073

open Nat

/-! ### 1. Addition Chains, Strict Reduction, and the Binary Method -/

/-- An **addition chain** for `n : ℕ` is a nonempty list `l : List ℕ` starting at `l[0] = 1`,
ending at `l.getLast = n`, in which every entry `l[k]` with `1 ≤ k` equals `l[i] + l[j]` for some
earlier indices `i < k` and `j < k`. Its chain length is `l.length - 1`. -/
def IsAdditionChain (l : List ℕ) (n : ℕ) : Prop :=
  ∃ hne : l ≠ [], l[0]'(List.length_pos_iff.mpr hne) = 1 ∧ l.getLast hne = n ∧
    ∀ k (hk : k < l.length), 1 ≤ k →
      ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
        l[k]'hk = l[i]'(Nat.lt_trans hi hk) + l[j]'(Nat.lt_trans hj hk)

/-- Definitional equality for `IsAdditionChain`. -/
theorem isAdditionChain_def (l : List ℕ) (n : ℕ) :
    IsAdditionChain l n =
      (∃ hne : l ≠ [], l[0]'(List.length_pos_iff.mpr hne) = 1 ∧ l.getLast hne = n ∧
        ∀ k (hk : k < l.length), 1 ≤ k →
          ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
            l[k]'hk = l[i]'(Nat.lt_trans hi hk) + l[j]'(Nat.lt_trans hj hk)) := by
  rfl

/-- Characterization of `IsAdditionChain`. -/
theorem isAdditionChain_iff {l : List ℕ} {n : ℕ} :
    IsAdditionChain l n ↔
      ∃ hne : l ≠ [], l[0]'(List.length_pos_iff.mpr hne) = 1 ∧ l.getLast hne = n ∧
        ∀ k (hk : k < l.length), 1 ≤ k →
          ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
            l[k]'hk = l[i]'(Nat.lt_trans hi hk) + l[j]'(Nat.lt_trans hj hk) :=
  Iff.rfl

/-- Every addition chain is nonempty. -/
theorem IsAdditionChain.ne_nil {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) : l ≠ [] :=
  h.1

/-- Every addition chain has positive list length. -/
theorem IsAdditionChain.length_pos {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    0 < l.length :=
  List.length_pos_iff.mpr h.ne_nil

/-- The initial entry of every addition chain is `1`. -/
theorem IsAdditionChain.head_eq_one {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    l[0]'h.length_pos = 1 :=
  h.2.1

/-- The final entry of an addition chain for `n` equals `n`. -/
theorem IsAdditionChain.getLast_eq {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    l.getLast h.ne_nil = n :=
  h.2.2.1

/-- Every entry after index `0` in an addition chain is the sum of two earlier entries. -/
theorem IsAdditionChain.step {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) {k : ℕ}
    (hk : k < l.length) (hk1 : 1 ≤ k) :
    ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
      l[k]'hk = l[i]'(Nat.lt_trans hi hk) + l[j]'(Nat.lt_trans hj hk) :=
  h.2.2.2 k hk hk1

/-- Every entry of an addition chain is at least `1`. -/
theorem IsAdditionChain.one_le_getElem {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    ∀ {k : ℕ} (hk : k < l.length), 1 ≤ l[k]'hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [h.head_eq_one]
    · obtain ⟨i, hi, j, hj, heq⟩ := h.step hk hkpos
      have h1 := ih i hi (Nat.lt_trans hi hk)
      have h2 := ih j hj (Nat.lt_trans hj hk)
      omega

/-- Every member of an addition chain is at least `1`. -/
theorem IsAdditionChain.one_le_mem {l : List ℕ} {n x : ℕ} (h : IsAdditionChain l n)
    (hx : x ∈ l) : 1 ≤ x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  exact h.one_le_getElem hk

/-- The target `n` of any addition chain satisfies `1 ≤ n`. -/
theorem IsAdditionChain.one_le_target {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) : 1 ≤ n := by
  have hmem : n ∈ l := h.getLast_eq ▸ List.getLast_mem h.ne_nil
  exact h.one_le_mem hmem

/-- The singleton list `[1]` is an addition chain for `1`. -/
theorem IsAdditionChain.singleton_one : IsAdditionChain [1] 1 := by
  refine ⟨by simp, rfl, rfl, ?_⟩
  intro k hk hk1
  simp only [List.length_singleton] at hk
  omega

/-- Appending the sum `a + b` of two existing entries extends an addition chain to `a + b`. -/
theorem IsAdditionChain.concat_add {l : List ℕ} {n a b : ℕ} (h : IsAdditionChain l n)
    (ha : a ∈ l) (hb : b ∈ l) :
    IsAdditionChain (l ++ [a + b]) (a + b) := by
  refine ⟨by simp, ?_, by simp, ?_⟩
  · rw [List.getElem_append_left h.length_pos, h.head_eq_one]
  · intro k hk hk1
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkl : k < l.length
    · obtain ⟨i, hi, j, hj, heq⟩ := h.step hkl hk1
      refine ⟨i, hi, j, hj, ?_⟩
      rw [List.getElem_append_left hkl, List.getElem_append_left (Nat.lt_trans hi hkl),
        List.getElem_append_left (Nat.lt_trans hj hkl), heq]
    · have hkeq : k = l.length := by omega
      subst hkeq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨i, hi, j, hj, ?_⟩
      rw [List.getElem_append_right (le_refl _), List.getElem_append_left hi,
        List.getElem_append_left hj]
      simp

/-- Appending `2 * n` to an addition chain for `n` produces an addition chain for `2 * n`. -/
theorem IsAdditionChain.concat_double {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    IsAdditionChain (l ++ [2 * n]) (2 * n) := by
  have hn : n ∈ l := h.getLast_eq ▸ List.getLast_mem h.ne_nil
  simpa [two_mul] using h.concat_add hn hn

/-- Appending `n + 1` to an addition chain for `n` produces an addition chain for `n + 1`. -/
theorem IsAdditionChain.concat_add_one {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    IsAdditionChain (l ++ [n + 1]) (n + 1) := by
  have hn : n ∈ l := h.getLast_eq ▸ List.getLast_mem h.ne_nil
  have h1 : 1 ∈ l := h.head_eq_one ▸ List.getElem_mem h.length_pos
  exact h.concat_add hn h1

/-- A **strict addition chain** for `n : ℕ` is an addition chain `l` for `n` whose entries are
strictly increasing. -/
def IsStrictAdditionChain (l : List ℕ) (n : ℕ) : Prop :=
  IsAdditionChain l n ∧ l.Pairwise (· < ·)

/-- Definitional equality for `IsStrictAdditionChain`. -/
theorem isStrictAdditionChain_def (l : List ℕ) (n : ℕ) :
    IsStrictAdditionChain l n = (IsAdditionChain l n ∧ l.Pairwise (· < ·)) := by
  rfl

/-- Characterization of `IsStrictAdditionChain`. -/
theorem isStrictAdditionChain_iff {l : List ℕ} {n : ℕ} :
    IsStrictAdditionChain l n ↔ IsAdditionChain l n ∧ l.Pairwise (· < ·) :=
  Iff.rfl

/-- Every strict addition chain is an addition chain. -/
theorem IsStrictAdditionChain.isAdditionChain {l : List ℕ} {n : ℕ}
    (h : IsStrictAdditionChain l n) : IsAdditionChain l n :=
  h.1

/-- Entries of a strict addition chain strictly increase with index. -/
theorem IsStrictAdditionChain.getElem_lt_getElem {l : List ℕ} {n : ℕ}
    (h : IsStrictAdditionChain l n) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i < j) : l[i]'hi < l[j]'hj :=
  List.pairwise_iff_getElem.mp h.2 i j hi hj hij

/-- The indexing function `Fin l.length → ℕ` of a strict addition chain is strictly monotone. -/
theorem IsStrictAdditionChain.strictMono {l : List ℕ} {n : ℕ}
    (h : IsStrictAdditionChain l n) : StrictMono (fun i : Fin l.length ↦ l[i]) :=
  fun _ _ hij ↦ h.getElem_lt_getElem _ _ hij

/-- Any addition chain `l` for `n` can be filtered to entries `≤ n`, deduplicated, and sorted to
yield a strict addition chain `l'` for `n` with `l'.length ≤ l.length`. -/
theorem exists_isStrictAdditionChain_of_isAdditionChain {l : List ℕ} {n : ℕ}
    (h : IsAdditionChain l n) :
    ∃ l' : List ℕ, IsStrictAdditionChain l' n ∧ l'.length ≤ l.length := by
  let s : Finset ℕ := l.toFinset.filter (· ≤ n)
  let l' : List ℕ := s.sort (· ≤ ·)
  have hmem : ∀ x : ℕ, x ∈ l' ↔ x ∈ l ∧ x ≤ n := by
    intro x
    simp [l', s, Finset.mem_sort, Finset.mem_filter, List.mem_toFinset]
  have h1mem : 1 ∈ l' :=
    (hmem 1).mpr ⟨h.head_eq_one ▸ List.getElem_mem h.length_pos, h.one_le_target⟩
  have hnmem : n ∈ l' :=
    (hmem n).mpr ⟨h.getLast_eq ▸ List.getLast_mem h.ne_nil, le_rfl⟩
  have hne' : l' ≠ [] := List.ne_nil_of_mem h1mem
  have hlen' : l'.length ≤ l.length := by
    calc l'.length = s.card := Finset.length_sort _
      _ ≤ l.toFinset.card := Finset.card_filter_le _ _
      _ ≤ l.length := List.toFinset_card_le l
  have hpw : l'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle : l'[i] ≤ l'[j] :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) i j hi hj hij
    have hne : l'[i] ≠ l'[j] := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup s (· ≤ ·))
      have hfin : (⟨i, hi⟩ : Fin l'.length) = ⟨j, hj⟩ := hinj heq
      have hij_eq : i = j := congrArg Fin.val hfin
      omega
    omega
  have hmono : ∀ {i j : ℕ} (hi : i < l'.length) (hj : j < l'.length),
      i ≤ j → l'[i] ≤ l'[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw i j hi hj hlt)
  have hpos' : 0 < l'.length := List.length_pos_iff.mpr hne'
  have hhead' : l'[0]'hpos' = 1 := by
    have hge : 1 ≤ l'[0]'hpos' := h.one_le_mem ((hmem _).mp (List.getElem_mem hpos')).1
    obtain ⟨i, hi, hi1⟩ := List.mem_iff_getElem.mp h1mem
    have hle : l'[0]'hpos' ≤ 1 := hi1 ▸ hmono hpos' hi (Nat.zero_le i)
    omega
  have hlast' : l'.getLast hne' = n := by
    have hle : l'.getLast hne' ≤ n := ((hmem _).mp (List.getLast_mem hne')).2
    obtain ⟨i, hi, hin⟩ := List.mem_iff_getElem.mp hnmem
    have hge : n ≤ l'.getLast hne' := by
      rw [List.getLast_eq_getElem]
      exact hin ▸ hmono hi (by omega) (by omega)
    omega
  refine ⟨l', ⟨⟨hne', hhead', hlast', ?_⟩, hpw⟩, hlen'⟩
  intro k hk hk1
  have hxk_gt : 1 < l'[k]'hk := by
    have := List.pairwise_iff_getElem.mp hpw 0 k hpos' hk (by omega)
    omega
  have hx_mem : l'[k]'hk ∈ l ∧ l'[k]'hk ≤ n := (hmem _).mp (List.getElem_mem hk)
  obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp hx_mem.1
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    subst hmz
    have := h.head_eq_one
    omega
  obtain ⟨p, hp, q, hq, hsum⟩ := h.step hm hm1
  have hp1 : 1 ≤ l[p]'(Nat.lt_trans hp hm) := h.one_le_getElem (Nat.lt_trans hp hm)
  have hq1 : 1 ≤ l[q]'(Nat.lt_trans hq hm) := h.one_le_getElem (Nat.lt_trans hq hm)
  have hp_mem : l[p]'(Nat.lt_trans hp hm) ∈ l' :=
    (hmem _).mpr ⟨List.getElem_mem (Nat.lt_trans hp hm), by omega⟩
  have hq_mem : l[q]'(Nat.lt_trans hq hm) ∈ l' :=
    (hmem _).mpr ⟨List.getElem_mem (Nat.lt_trans hq hm), by omega⟩
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp_mem
  obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp hq_mem
  have hik : i < k := by
    by_contra hki
    have := hmono hk hi (by omega)
    omega
  have hjk : j < k := by
    by_contra hkj
    have := hmono hk hj (by omega)
    omega
  refine ⟨i, hik, j, hjk, ?_⟩
  omega

/-- The canonical **binary-method addition chain** for `n : ℕ`, built recursively from `n / 2` by
doubling and (when `n` is odd) adding `1`. For `1 ≤ n`, its chain length is
`Nat.log 2 n + n.popcount - 1`. -/
def binaryMethodChain (n : ℕ) : List ℕ :=
  if n ≤ 1 then [1]
  else if n % 2 = 0 then
    binaryMethodChain (n / 2) ++ [n]
  else
    binaryMethodChain (n / 2) ++ [2 * (n / 2), n]
termination_by n
decreasing_by all_goals omega

/-- For every `1 ≤ n`, `binaryMethodChain n` is an addition chain for `n`. -/
theorem isAdditionChain_binaryMethodChain :
    ∀ {n : ℕ}, 1 ≤ n → IsAdditionChain (binaryMethodChain n) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [binaryMethodChain]
    split_ifs with h1 h2
    · have hn1 : n = 1 := by omega
      subst hn1
      exact IsAdditionChain.singleton_one
    · have hk : IsAdditionChain (binaryMethodChain (n / 2)) (n / 2) :=
        ih (n / 2) (by omega) (by omega)
      have heq : 2 * (n / 2) = n := by omega
      simpa only [heq] using hk.concat_double
    · have hk : IsAdditionChain (binaryMethodChain (n / 2)) (n / 2) :=
        ih (n / 2) (by omega) (by omega)
      have heq : 2 * (n / 2) + 1 = n := by omega
      have hstep := hk.concat_double.concat_add_one
      simpa only [List.append_assoc, List.cons_append, List.nil_append, heq] using hstep

/-- For every `1 ≤ n`, the list length of `binaryMethodChain n` equals
`Nat.log 2 n + n.popcount`. -/
theorem length_binaryMethodChain :
    ∀ {n : ℕ}, 1 ≤ n → (binaryMethodChain n).length = Nat.log 2 n + n.popcount := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [binaryMethodChain]
    split_ifs with h1 h2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · have hk : (binaryMethodChain (n / 2)).length = Nat.log 2 (n / 2) + (n / 2).popcount :=
        ih (n / 2) (by omega) (by omega)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      have hpop : n.popcount = (n / 2).popcount := by
        have heq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [heq, popcount_two_mul]
      simp only [List.length_append, List.length_singleton, hk, hlog, hpop]
      omega
    · have hk : (binaryMethodChain (n / 2)).length = Nat.log 2 (n / 2) + (n / 2).popcount :=
        ih (n / 2) (by omega) (by omega)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      have hpop : n.popcount = (n / 2).popcount + 1 := by
        have heq : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [heq, popcount_two_mul_add_one]
      simp only [List.length_append, List.length_cons, List.length_nil, hk, hlog, hpop]
      omega

/-! ### 2. Shortest Addition Chain Length (`additionChainLength`) -/

/-- The **shortest addition chain length** `ℓ(n)` of a natural number `n`: for `1 ≤ n`, the
minimum number of steps `l.length - 1` among all addition chains `l` for `n`, and `0` at `n = 0`. -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ l : List ℕ, IsAdditionChain l n ∧ l.length - 1 = r}

/-- Definitional equality for `additionChainLength`. -/
theorem additionChainLength_def (n : ℕ) :
    additionChainLength n =
      sInf {r : ℕ | ∃ l : List ℕ, IsAdditionChain l n ∧ l.length - 1 = r} := by
  rfl

/-- The extended shortest addition chain length valued in `ℕ∞`, equal to `⊤` at `0` and
`(additionChainLength n : ℕ∞)` for `1 ≤ n`. -/
noncomputable def additionChainLengthENat (n : ℕ) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ l : List ℕ, IsAdditionChain l n ∧ ((l.length - 1 : ℕ) : ℕ∞) = r}

/-- Definitional equality for `additionChainLengthENat`. -/
theorem additionChainLengthENat_def (n : ℕ) :
    additionChainLengthENat n =
      sInf {r : ℕ∞ | ∃ l : List ℕ, IsAdditionChain l n ∧ ((l.length - 1 : ℕ) : ℕ∞) = r} := by
  rfl

/-- Every addition chain `l` for `n` bounds `additionChainLength n` above by `l.length - 1`. -/
theorem additionChainLength_le_of_isAdditionChain {l : List ℕ} {n : ℕ}
    (h : IsAdditionChain l n) :
    additionChainLength n ≤ l.length - 1 := by
  rw [additionChainLength_def]
  exact Nat.sInf_le ⟨l, h, rfl⟩

/-- Every positive integer `1 ≤ n` admits an addition chain attaining `additionChainLength n`. -/
theorem exists_isAdditionChain_length_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ l : List ℕ, IsAdditionChain l n ∧ l.length - 1 = additionChainLength n := by
  have hne : ({r : ℕ | ∃ l : List ℕ, IsAdditionChain l n ∧ l.length - 1 = r}).Nonempty :=
    ⟨(binaryMethodChain n).length - 1, binaryMethodChain n,
      isAdditionChain_binaryMethodChain hn, rfl⟩
  simpa only [Set.mem_ofPred_eq, ← additionChainLength_def] using Nat.sInf_mem hne

/-- Every positive integer `1 ≤ n` admits a strict addition chain attaining
`additionChainLength n`. -/
theorem exists_isStrictAdditionChain_length_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ l : List ℕ, IsStrictAdditionChain l n ∧ l.length - 1 = additionChainLength n := by
  obtain ⟨l, hl, hlen⟩ := exists_isAdditionChain_length_eq hn
  obtain ⟨l', hl', hle⟩ := exists_isStrictAdditionChain_of_isAdditionChain hl
  have hlow : additionChainLength n ≤ l'.length - 1 :=
    additionChainLength_le_of_isAdditionChain hl'.isAdditionChain
  exact ⟨l', hl', by omega⟩

/-- By totalization of `sInf` on `ℕ`, `additionChainLength 0 = 0`. -/
@[simp, grind =]
theorem additionChainLength_zero : additionChainLength 0 = 0 := by
  rw [additionChainLength_def]
  have hempty : {r : ℕ | ∃ l : List ℕ, IsAdditionChain l 0 ∧ l.length - 1 = r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro l hl _
    have := hl.one_le_target
    omega
  rw [hempty, Nat.sInf_empty]

/-- The shortest addition chain length of `1` is `0`. -/
@[simp, grind =]
theorem additionChainLength_one : additionChainLength 1 = 0 := by
  have hle := additionChainLength_le_of_isAdditionChain IsAdditionChain.singleton_one
  simp only [List.length_singleton, Nat.sub_self] at hle
  omega

/-- The shortest addition chain length of `2` is `1`. -/
@[simp, grind =]
theorem additionChainLength_two : additionChainLength 2 = 1 := by
  have hup : additionChainLength 2 ≤ 1 := by
    have h2 : IsAdditionChain [1, 2] 2 := IsAdditionChain.singleton_one.concat_double
    simpa using additionChainLength_le_of_isAdditionChain h2
  have hlo : 1 ≤ additionChainLength 2 := by
    obtain ⟨l, hl, hlen⟩ := exists_isAdditionChain_length_eq (n := 2) (by omega)
    by_contra hlt
    have hl1 : l.length = 1 := by have := hl.length_pos; omega
    have hlast := hl.getLast_eq
    have hhead := hl.head_eq_one
    rw [List.getLast_eq_getElem] at hlast
    have : l[l.length - 1]'(by omega) = l[0]'hl.length_pos := by congr 1; omega
    omega
  omega

/-- `additionChainLengthENat n = ⊤` if and only if `n = 0`. -/
theorem additionChainLengthENat_eq_top_iff {n : ℕ} :
    additionChainLengthENat n = ⊤ ↔ n = 0 := by
  rw [additionChainLengthENat_def, sInf_eq_top]
  constructor
  · intro h
    by_contra hn
    have hn1 : 1 ≤ n := by omega
    have hmem : (((binaryMethodChain n).length - 1 : ℕ) : ℕ∞) ∈
        {r : ℕ∞ | ∃ l : List ℕ, IsAdditionChain l n ∧ ((l.length - 1 : ℕ) : ℕ∞) = r} :=
      ⟨binaryMethodChain n, isAdditionChain_binaryMethodChain hn1, rfl⟩
    exact ENat.natCast_ne_top _ (h _ hmem)
  · rintro rfl _ ⟨l, hl, _⟩
    have := hl.one_le_target
    omega

/-- At `0`, the extended addition chain length is `⊤`. -/
@[simp, grind =]
theorem additionChainLengthENat_zero : additionChainLengthENat 0 = ⊤ :=
  additionChainLengthENat_eq_top_iff.mpr rfl

/-- For every `1 ≤ n`, `additionChainLengthENat n` agrees with `(additionChainLength n : ℕ∞)`. -/
theorem additionChainLengthENat_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    additionChainLengthENat n = (additionChainLength n : ℕ∞) := by
  rw [additionChainLengthENat_def]
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_isAdditionChain_length_eq hn
    exact sInf_le ⟨l, hl, congrArg Nat.cast hlen⟩
  · refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨l, hl, rfl⟩
    exact Nat.cast_le.mpr (additionChainLength_le_of_isAdditionChain hl)

/-- Shortest addition chain length is subadditive under multiplication:
`ℓ(a * b) ≤ ℓ(a) + ℓ(b)` for all `1 ≤ a` and `1 ≤ b`. -/
theorem additionChainLength_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    additionChainLength (a * b) ≤ additionChainLength a + additionChainLength b := by
  obtain ⟨la, hla, hlena⟩ := exists_isAdditionChain_length_eq ha
  obtain ⟨lb, hlb, hlenb⟩ := exists_isAdditionChain_length_eq hb
  let l : List ℕ := la ++ lb.tail.map (a * ·)
  have hlen : l.length = la.length + (lb.length - 1) := by
    simp [l]
  have hne : l ≠ [] := List.append_ne_nil_of_left_ne_nil hla.ne_nil _
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  have hhead : l[0]'hpos = 1 := by
    simp only [l]
    rw [List.getElem_append_left hla.length_pos, hla.head_eq_one]
  have hlast : l.getLast hne = a * b := by
    rcases lb with _ | ⟨b0, tb⟩
    · exact absurd rfl hlb.ne_nil
    · cases tb with
      | nil =>
        have hb1 : b = 1 := by
          have h1 := hlb.head_eq_one
          have h2 := hlb.getLast_eq
          simp only [List.getElem_cons_zero] at h1
          simp only [List.getLast_singleton] at h2
          omega
        simp only [l, List.tail_cons, List.map_nil, List.append_nil, hla.getLast_eq, hb1, mul_one]
      | cons b1 tb' =>
        have htail_ne : (b1 :: tb').map (a * ·) ≠ [] := by simp
        simp only [l, List.tail_cons]
        rw [List.getLast_append_of_ne_nil _ htail_ne, List.getLast_map htail_ne]
        have hlb_last : (b1 :: tb').getLast (by simp) = b := by
          have := hlb.getLast_eq
          simpa [List.getLast_cons] using this
        rw [hlb_last]
  have hidx_lt : ∀ t : ℕ, t < lb.length →
      (if t = 0 then la.length - 1 else la.length + t - 1) < l.length := by
    intro t ht
    split_ifs <;> have := hla.length_pos <;> omega
  have hidx_eq : ∀ (t : ℕ) (ht : t < lb.length),
      l[if t = 0 then la.length - 1 else la.length + t - 1]'(hidx_lt t ht) = a * lb[t]'ht := by
    intro t ht
    split_ifs with ht0
    · subst ht0
      simp only [l]
      rw [List.getElem_append_left (by have := hla.length_pos; omega),
        ← List.getLast_eq_getElem hla.ne_nil, hla.getLast_eq, hlb.head_eq_one, mul_one]
    · simp only [l]
      rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_tail]
      congr 2
      omega
  have hl : IsAdditionChain l (a * b) := by
    refine ⟨hne, hhead, hlast, ?_⟩
    intro k hk hk1
    by_cases hka : k < la.length
    · obtain ⟨i, hi, j, hj, heq⟩ := hla.step hka hk1
      refine ⟨i, hi, j, hj, ?_⟩
      simp only [l]
      rw [List.getElem_append_left hka, List.getElem_append_left (Nat.lt_trans hi hka),
        List.getElem_append_left (Nat.lt_trans hj hka), heq]
    · let m : ℕ := k - la.length + 1
      have hm1 : 1 ≤ m := by omega
      have hml : m < lb.length := by omega
      obtain ⟨p, hp, q, hq, heq⟩ := hlb.step hml hm1
      let i := if p = 0 then la.length - 1 else la.length + p - 1
      let j := if q = 0 then la.length - 1 else la.length + q - 1
      have hik : i < k := by dsimp [i]; split_ifs <;> have := hla.length_pos <;> omega
      have hjk : j < k := by dsimp [j]; split_ifs <;> have := hla.length_pos <;> omega
      refine ⟨i, hik, j, hjk, ?_⟩
      have hkeq : (if m = 0 then la.length - 1 else la.length + m - 1) = k := by
        dsimp [m]
        omega
      have hlk : l[k]'hk = a * lb[m]'hml := by
        simpa only [hkeq] using hidx_eq m hml
      rw [hlk, hidx_eq p (Nat.lt_trans hp hml), hidx_eq q (Nat.lt_trans hq hml), heq, mul_add]
  have hbound := additionChainLength_le_of_isAdditionChain hl
  have := hla.length_pos
  omega

/-! ### 3. Explicit Binary Lower and Upper Bounds -/

/-- Every entry `l[k]` of an addition chain satisfies `l[k] ≤ 2 ^ k`. -/
theorem IsAdditionChain.getElem_le_two_pow {l : List ℕ} {n : ℕ} (h : IsAdditionChain l n) :
    ∀ {k : ℕ} (hk : k < l.length), l[k]'hk ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [h.head_eq_one]
    · obtain ⟨i, hi, j, hj, heq⟩ := h.step hk hkpos
      have hi_le : l[i]'(Nat.lt_trans hi hk) ≤ 2 ^ (k - 1) :=
        (ih i hi (Nat.lt_trans hi hk)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hj_le : l[j]'(Nat.lt_trans hj hk) ≤ 2 ^ (k - 1) :=
        (ih j hj (Nat.lt_trans hj hk)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        rw [← two_mul, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hkpos]
      omega

/-- Exponential lower bound: `n ≤ 2 ^ additionChainLength n` for every `1 ≤ n`. -/
theorem le_two_pow_additionChainLength {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ additionChainLength n := by
  obtain ⟨l, hl, hlen⟩ := exists_isAdditionChain_length_eq hn
  have hlast : n = l[l.length - 1]'(by have := hl.length_pos; omega) := by
    rw [← List.getLast_eq_getElem hl.ne_nil, hl.getLast_eq]
  calc n = l[l.length - 1]'(by have := hl.length_pos; omega) := hlast
    _ ≤ 2 ^ (l.length - 1) := hl.getElem_le_two_pow _
    _ = 2 ^ additionChainLength n := by rw [hlen]

/-- Real logarithmic lower bound: `Real.logb 2 n ≤ additionChainLength n` for every `1 ≤ n`. -/
theorem logb_two_le_additionChainLength {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (additionChainLength n : ℝ) := by
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (additionChainLength n) := by
    exact_mod_cast le_two_pow_additionChainLength hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (n : ℝ)) hle
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

/-- Discrete logarithmic lower bound: `Nat.log 2 n ≤ additionChainLength n` for every `1 ≤ n`. -/
theorem natLog_two_le_additionChainLength {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n ≤ additionChainLength n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n ≤ 2 ^ additionChainLength n := le_two_pow_additionChainLength hn
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (h1.trans h2)

/-- Binary-method upper bound: `additionChainLength n ≤ Nat.log 2 n + n.popcount - 1` for
every `1 ≤ n`. -/
theorem additionChainLength_le_natLog_add_popcount_sub_one {n : ℕ} (hn : 1 ≤ n) :
    additionChainLength n ≤ Nat.log 2 n + n.popcount - 1 := by
  have h := additionChainLength_le_of_isAdditionChain (isAdditionChain_binaryMethodChain hn)
  rwa [length_binaryMethodChain hn] at h

/-- Exact addition chain length of every power of `2`: `ℓ(2 ^ k) = k`. -/
@[simp, grind =]
theorem additionChainLength_two_pow (k : ℕ) : additionChainLength (2 ^ k) = k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hlo : k ≤ additionChainLength (2 ^ k) := by
    simpa [Nat.log_pow (by omega : 1 < 2)] using natLog_two_le_additionChainLength hpos
  have hup : additionChainLength (2 ^ k) ≤ k := by
    simpa [Nat.log_pow (by omega : 1 < 2), popcount_two_pow] using
      additionChainLength_le_natLog_add_popcount_sub_one hpos
  omega

/-- For every `1 ≤ n`, the discrete base-`2` logarithm `Nat.log 2 n` equals
`⌊Real.logb 2 n⌋₊`. -/
theorem natLog_two_eq_floor_logb_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n = ⌊Real.logb 2 (n : ℝ)⌋₊ := by
  symm
  have hnonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
  rw [Nat.floor_eq_iff hnonneg]
  constructor
  · have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      using hlog
  · have h2 : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (n : ℝ)) h2
    simpa [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      using hlog

/-- Binary-method upper bound written with the real base-`2` logarithm floor:
`additionChainLength n ≤ ⌊Real.logb 2 n⌋₊ + n.popcount - 1` for every `1 ≤ n`. -/
theorem additionChainLength_le_floor_logb_add_popcount_sub_one {n : ℕ} (hn : 1 ≤ n) :
    additionChainLength n ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ + n.popcount - 1 := by
  rw [← natLog_two_eq_floor_logb_two hn]
  exact additionChainLength_le_natLog_add_popcount_sub_one hn

end Papers.arxiv_2403_20073

end
