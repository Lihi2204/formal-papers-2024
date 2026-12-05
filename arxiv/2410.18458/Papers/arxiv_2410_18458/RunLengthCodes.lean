module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2410_18458.CyclicRunLength
public import Papers.arxiv_2410_18458.FimmelPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Run-Length Restricted Non-Overlapping Codes

Formalizes the second part of Section 4 (`\label{sec:rll}`, L427–L488) of Lidija Stanovnik, Miha
Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping
codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_18458.card_primitiveCyclicRLLWords_repaired`,
  `Papers.arxiv_2410_18458.card_primitiveCyclicRLLWords_of_two_le`: Möbius inversion count of
  primitive cyclically `l`-run-restricted words of length `n`.
- `Papers.arxiv_2410_18458.card_le_rll_upperBound_repaired`,
  `Papers.arxiv_2410_18458.maxRLLNonOverlappingCard_le_rll_upperBound_repaired`: cyclic-shift
  upper bound on $n \cdot S_l(q, n)$ for $n \ge 2$.
- `Papers.arxiv_2410_18458.rll_sub_two_lowerBound_nat`,
  `Papers.arxiv_2410_18458.rll_sub_two_lowerBound`,
  `Papers.arxiv_2410_18458.rll_lowerBound_repaired`: pruning lower bound
  $S_{n-2}(q, n) \ge S(q, n) - q^2 / 4$ and explicit prefix-separated lower bound
  $(q - 1)^{(l - 1) m + 1 + r} (q - 2)^m \le S_l(q, n)$ for $q > 2$, $n \ge 3$, $l \ge 1$.
- `Papers.arxiv_2410_18458.rllLeftStep`, `Papers.arxiv_2410_18458.rllRightStep`,
  `Papers.arxiv_2410_18458.rllLevelUnion`, `Papers.arxiv_2410_18458.RLLPartition`,
  `Papers.arxiv_2410_18458.RLLPartition.code_isNonOverlapping`,
  `Papers.arxiv_2410_18458.RLLPartition.code_hasMaxRun`,
  `Papers.arxiv_2410_18458.FimmelPartition.toRLLPartition`,
  `Papers.arxiv_2410_18458.FimmelPartition.toRLLPartition_code_eq_filter`,
  `Papers.arxiv_2410_18458.FimmelPartition.subset_toRLLPartition_code`,
  `Papers.arxiv_2410_18458.rllPartitionBoolWitness`,
  `Papers.arxiv_2410_18458.rllPartitionBoolWitness_spec`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:rll}`, L427–L488):
- Section 4 Lemma (L428–L433): `card_primitiveCyclicRLLWords_repaired`,
  `card_primitiveCyclicRLLWords_of_two_le`.
- Section 4 Corollary (L435–L439): `card_le_rll_upperBound_repaired`,
  `maxRLLNonOverlappingCard_le_rll_upperBound_repaired`.
- Section 4 display inequality (L441–L447) and second proposition (L449–L464):
  `rll_sub_two_lowerBound_nat`, `rll_sub_two_lowerBound`, `rll_lowerBound_repaired`.
- Construction 5 (`\label{construction:rll}`, L466–L487): `rllLeftStep`, `rllRightStep`,
  `rllLevelUnion`, `RLLPartition`, `RLLPartition.code_isNonOverlapping`,
  `RLLPartition.code_hasMaxRun`, `FimmelPartition.toRLLPartition`,
  `FimmelPartition.toRLLPartition_code_eq_filter`, `FimmelPartition.subset_toRLLPartition_code`.

## Formalization Notes

- Section 4 Lemma (L428–L433) and Corollary (L435–L439): in `arXiv:2410.18458v1`, the Möbius
  factor is written $\mu(d)$ instead of $\mu(n / d)$, and repeating monochromatic roots $a^d$
  ($d = 1 \le l < n$) produces $a^n \notin L_{q,l}^n$, so Möbius inversion applies to the
  non-monochromatic counts $|L_{q,l}^d| - [d \le l] q$; see `README.md#formalization-notes`.
- Section 4 second proposition (L449–L464): the statement prints exponent $l m + 1 + r$ on
  $(q - 1)$, whereas the proof at L461 derives the true count
  $|P| |S|^{1 + (l - 1) m} (|S| - 1)^m |S|^r = (q - 1)^{(l - 1) m + 1 + r} (q - 2)^m$; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Möbius enumeration of primitive cyclic RLL words and code-size upper bound -/

private def nonMonoCyclicRLLWords (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    Finset (List α) :=
  (cyclicRLLWords α l n).filter fun w ↦ 2 ≤ w.collapse.length

private noncomputable def primitiveNonMonoCyclicRLLWords (α : Type*) [Fintype α]
    [DecidableEq α] (l n : ℕ) : Finset (List α) := by
  classical
  exact (nonMonoCyclicRLLWords α l n).filter List.IsPrimitive

private lemma mem_primitiveNonMonoCyclicRLLWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {l n : ℕ} {w : List α} :
    w ∈ primitiveNonMonoCyclicRLLWords α l n ↔
      w ∈ nonMonoCyclicRLLWords α l n ∧ w.IsPrimitive := by
  classical
  change w ∈ (nonMonoCyclicRLLWords α l n).filter List.IsPrimitive ↔ _
  exact Finset.mem_filter

private def repeatRoot {α : Type*} (m : ℕ) (u : List α) : List α :=
  if hu : 0 < u.length then
    List.ofFn fun i : Fin m ↦ u[i.1 % u.length]'(Nat.mod_lt _ hu)
  else []

private lemma length_repeatRoot {α : Type*} {m : ℕ} {u : List α} (hu : 0 < u.length) :
    (repeatRoot m u).length = m := by simp [repeatRoot, hu]

private lemma getElem?_repeatRoot {α : Type*} {m : ℕ} {u : List α} (hu : 0 < u.length)
    {i : ℕ} (hi : i < m) : (repeatRoot m u)[i]? = u[i % u.length]? := by
  simp [repeatRoot, hu, hi, List.getElem?_eq_getElem (Nat.mod_lt i hu)]

private lemma getElem_eq_of_getElem?_eq {α : Type*} {xs ys : List α} {i : ℕ}
    (hx : i < xs.length) (hy : i < ys.length) (h : xs[i]? = ys[i]?) : xs[i] = ys[i] := by
  rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.some.injEq] at h; exact h

private lemma take_repeatRoot {α : Type*} {m : ℕ} {u : List α} (hu : 0 < u.length)
    (hdm : u.length ≤ m) : (repeatRoot m u).take u.length = u := by
  refine List.ext_getElem
    (by rw [List.length_take_of_le (by rw [length_repeatRoot hu]; exact hdm)])
    fun i hi1 hi2 ↦ ?_
  rw [List.getElem_take]
  exact getElem_eq_of_getElem?_eq (by rw [length_repeatRoot hu]; exact hi2.trans_le hdm) hi2
    (by rw [getElem?_repeatRoot hu (hi2.trans_le hdm), Nat.mod_eq_of_lt hi2])

private lemma rotate_repeatRoot {α : Type*} {m : ℕ} {u : List α} (hu : 0 < u.length)
    (hdvd : u.length ∣ m) (r : ℕ) :
    (repeatRoot m u).rotate r = repeatRoot m (u.rotate r) := by
  have hu' : 0 < (u.rotate r).length := by simpa using hu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [repeatRoot, hu]
  · refine List.ext_getElem (by simp [length_repeatRoot hu, length_repeatRoot hu'])
      fun i hi1 hi2 ↦ getElem_eq_of_getElem?_eq hi1 hi2 ?_
    have him : i < m := by simpa [length_repeatRoot hu] using hi1
    have hrot_lhs : ((repeatRoot m u).rotate r)[i]? = (repeatRoot m u)[(i + r) % m]? := by
      rw [List.getElem?_eq_getElem hi1, List.getElem_rotate,
        List.getElem?_eq_getElem (by rw [length_repeatRoot hu]; exact Nat.mod_lt _ hm)]
      simp [length_repeatRoot hu]
    have hilt : i % u.length < (u.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ hu
    have hrot_rhs : (u.rotate r)[i % u.length]? = u[(i % u.length + r) % u.length]? := by
      rw [List.getElem?_eq_getElem hilt, List.getElem_rotate,
        List.getElem?_eq_getElem (Nat.mod_lt _ hu)]
    rw [hrot_lhs, getElem?_repeatRoot hu (Nat.mod_lt _ hm), getElem?_repeatRoot hu' him,
      List.length_rotate, hrot_rhs, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]

private lemma repeatRoot_mul_eq_flatten {α : Type*} {u : List α} (hu : 0 < u.length) :
    ∀ q : ℕ, repeatRoot (q * u.length) u = (List.replicate q u).flatten
  | 0 => by simp [repeatRoot, hu]
  | q + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← repeatRoot_mul_eq_flatten hu q]
    refine List.ext_getElem (by simp [length_repeatRoot hu]; ring)
      fun i hi1 hi2 ↦ getElem_eq_of_getElem?_eq hi1 hi2 ?_
    have him : i < (q + 1) * u.length := by simpa [length_repeatRoot hu] using hi1
    rw [getElem?_repeatRoot hu him]
    rcases lt_or_ge i u.length with hilt | hige
    · rw [List.getElem?_append_left hilt, Nat.mod_eq_of_lt hilt]
    · rw [List.getElem?_append_right hige,
        getElem?_repeatRoot hu (by rw [add_mul, one_mul] at him; omega)]
      congr 1; conv_lhs => rw [show i = (i - u.length) + u.length by omega, Nat.add_mod_right]

private lemma eq_repeatRoot_of_rotate_eq {α : Type*} {w : List α} {d : ℕ} (hd : 0 < d)
    (hdw : d ≤ w.length) (hrot : w.rotate d = w) :
    w = repeatRoot w.length (w.take d) := by
  have htake_pos : 0 < (w.take d).length := by rw [List.length_take_of_le hdw]; exact hd
  have hper : ∀ i : ℕ, i < w.length → w[i]? = w[i % d]? := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rcases lt_or_ge i d with hilt | hige
      · rw [Nat.mod_eq_of_lt hilt]
      · have h1 : (w.rotate d)[i - d]? = w[i - d]? := congrArg (fun xs : List α ↦ xs[i - d]?) hrot
        have hilt' : i - d < (w.rotate d).length := by rw [List.length_rotate]; omega
        have h2 : (w.rotate d)[i - d]? = w[i]? := by
          rw [List.getElem?_eq_getElem hilt', List.getElem_rotate, List.getElem?_eq_getElem hi]
          congr 2; rw [show i - d + d = i by omega, Nat.mod_eq_of_lt hi]
        rw [← h2, h1, ih (i - d) (by omega) (by omega)]
        congr 1; conv_rhs => rw [show i = (i - d) + d by omega, Nat.add_mod_right]
  refine List.ext_getElem (by rw [length_repeatRoot htake_pos])
    fun i hi1 hi2 ↦ getElem_eq_of_getElem?_eq hi1 hi2 ?_
  rw [getElem?_repeatRoot htake_pos hi1, List.length_take_of_le hdw, hper i hi1,
    List.getElem?_take_of_lt (Nat.mod_lt _ hd)]

private lemma hasCyclicMaxRun_repeatRoot_iff {α : Type*} [DecidableEq α] {l m : ℕ}
    (hm : 1 ≤ m) {u : List α} (hu : 0 < u.length) (hdvd : u.length ∣ m)
    (hc2 : 2 ≤ u.collapse.length) :
    hasCyclicMaxRun l (repeatRoot m u) ↔ hasCyclicMaxRun l u := by
  constructor
  · intro hcyc; rw [hasCyclicMaxRun_iff]; intro r hr a; rw [List.hasMaxRun_def]
    have hu' : 0 < (u.rotate r).length := by simpa using hu
    have hdm' : (u.rotate r).length ≤ m := by
      rw [List.length_rotate]; exact Nat.le_of_dvd hm hdvd
    have htake : ((repeatRoot m u).rotate r).take u.length = u.rotate r := by
      rw [rotate_repeatRoot hu hdvd r, ← List.length_rotate u r]; exact take_repeatRoot hu' hdm'
    have hle1 : (u.rotate r).longestRun a ≤ ((repeatRoot m u).rotate r).longestRun a := by
      rw [← htake]
      conv_rhs => rw [← List.take_append_drop u.length ((repeatRoot m u).rotate r)]
      exact longestRun_le_append_left a _ _
    exact hle1.trans ((List.hasMaxRun_def a l ((repeatRoot m u).rotate r)).mp
      ((hasCyclicMaxRun_iff.mp hcyc) r
        (by rw [length_repeatRoot hu]; exact hr.trans_le (Nat.le_of_dvd hm hdvd)) a))
  · intro hcyc
    have hcard2 := two_le_card_alignedRotations_of_two_le_collapse hc2
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (zero_lt_two.trans_le hcard2)
    rw [alignedRotations_def, Finset.mem_filter, Finset.mem_range] at hr
    set u₀ := u.rotate r
    have hu₀_ends : u₀.head? ≠ u₀.getLast? := hr.2
    have hu₀_len : u₀.length = u.length := List.length_rotate u r
    have hu₀_pos : 0 < u₀.length := hu₀_len ▸ hu
    rw [← hasCyclicMaxRun_rotate_iff r, rotate_repeatRoot hu hdvd r]
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp only [mul_zero] at hq; omega
      · exact hqp
    have hrep_flat : repeatRoot m u₀ = (List.replicate q u₀).flatten := by
      have hm_eq : m = q * u₀.length := by rw [hq, hu₀_len, mul_comm]
      subst hm_eq; exact repeatRoot_mul_eq_flatten hu₀_pos q
    rw [hrep_flat]
    have hflat_props : ∀ t : ℕ, 1 ≤ t →
        ((List.replicate t u₀).flatten).head? = u₀.head? ∧
          ((List.replicate t u₀).flatten).getLast? = u₀.getLast? ∧
          ∀ a : α, List.HasMaxRun a l ((List.replicate t u₀).flatten) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rw [List.replicate_succ, List.flatten_cons]
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
          exact ⟨trivial, trivial, fun a ↦ (hasCyclicMaxRun_iff.mp hcyc) r hr.1 a⟩
        · obtain ⟨ih_head, ih_last, ih_rll⟩ := ih ht_pos
          have hu₀_ne : u₀ ≠ [] := List.ne_nil_of_length_pos hu₀_pos
          have hfl_ne : (List.replicate t u₀).flatten ≠ [] := by
            intro hnil; rw [hnil] at ih_head
            cases heq : u₀ with
            | nil => exact hu₀_ne heq
            | cons _ _ => rw [heq] at ih_head; simp at ih_head
          have hh : (u₀ ++ (List.replicate t u₀).flatten).head? = u₀.head? := by
            cases heq : u₀ with
            | nil => exact absurd heq hu₀_ne
            | cons _ _ => rfl
          refine ⟨hh, (List.getLast?_append_of_ne_nil u₀ hfl_ne).trans ih_last, fun a ↦ ?_⟩
          rw [List.hasMaxRun_def]
          have hor : u₀.getLast? ≠ some a ∨ ((List.replicate t u₀).flatten).head? ≠ some a := by
            rw [ih_head]; by_contra hboth; push Not at hboth
            exact hu₀_ends (hboth.2.trans hboth.1.symm)
          rw [longestRun_append_of_getLast?_ne_or_head?_ne hor]
          exact max_le ((List.hasMaxRun_def a l u₀).mp ((hasCyclicMaxRun_iff.mp hcyc) r hr.1 a))
            ((List.hasMaxRun_def a l _).mp (ih_rll a))
    obtain ⟨fh, fl, frll⟩ := hflat_props q hq_pos
    exact hasCyclicMaxRun_of_head?_ne_getLast? (by rw [fh, fl]; exact hu₀_ends) frll

/-- Exact count of `q`-ary primitive words of length `n ≥ 1` whose cyclic shifts all have maximum
run length at most `l`, obtained by Möbius inversion on the non-monochromatic cyclic RLL word
counts `#(cyclicRLLWords α l d) - [d ≤ l] q` together with the `n = 1` monochromatic term. -/
theorem card_primitiveCyclicRLLWords_repaired (α : Type*) [Fintype α] [DecidableEq α]
    {l n : ℕ} (hn : 1 ≤ n) :
    (#(primitiveCyclicRLLWords α l n) : ℤ) =
      (if n = 1 ∧ 1 ≤ l then (Fintype.card α : ℤ) else 0) +
        ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius (n / d) : ℤ) *
            ((#(cyclicRLLWords α l d) : ℤ) - if d ≤ l then (Fintype.card α : ℤ) else 0) := by
  let f : ℕ → ℤ := fun d ↦ (#(primitiveNonMonoCyclicRLLWords α l d) : ℤ)
  let g : ℕ → ℤ := fun m ↦
    (#(cyclicRLLWords α l m) : ℤ) - if m ≤ l then (Fintype.card α : ℤ) else 0
  have hg_eq : ∀ {m : ℕ}, 1 ≤ m → g m = (#(nonMonoCyclicRLLWords α l m) : ℤ) := by
    intro m hm
    let L := cyclicRLLWords α l m
    let mono := L.filter fun w ↦ w.collapse.length = 1
    have hpart : mono.card + (nonMonoCyclicRLLWords α l m).card = L.card := by
      have h1 : nonMonoCyclicRLLWords α l m = L.filter fun w ↦ ¬ (w.collapse.length = 1) := by
        ext w
        simp only [nonMonoCyclicRLLWords, L, Finset.mem_filter, mem_cyclicRLLWords_iff]
        refine ⟨fun ⟨h, hc2⟩ ↦ ⟨h, by omega⟩, fun ⟨⟨hlen, hcyc⟩, hne1⟩ ↦ ?_⟩
        have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hcol_pos : 1 ≤ w.collapse.length :=
          List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_ne])
        exact ⟨⟨hlen, hcyc⟩, by omega⟩
      rw [h1]; exact Finset.card_filter_add_card_filter_not _
    have hmono := card_mono_cyclicRLLWords α (l := l) hm
    zify at hpart; dsimp only [g, L]; linarith
  have hsum_div : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    rw [hg_eq hm]; dsimp only [f]; norm_cast
    have hex_per : ∀ w : List α, w ≠ [] → ∃ d, 1 ≤ d ∧ d ≤ w.length ∧ w.rotate d = w :=
      fun w hw ↦ ⟨w.length, List.length_pos_of_ne_nil hw, le_rfl, List.rotate_length w⟩
    have hu_len_of : ∀ {d : ℕ} {u : List α}, u ∈ primitiveNonMonoCyclicRLLWords α l d →
        u.length = d ∧ 2 ≤ u.collapse.length ∧ u.IsPrimitive := by
      intro d u hu; rw [mem_primitiveNonMonoCyclicRLLWords_iff] at hu
      simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff] at hu
      exact ⟨hu.1.1.1, hu.1.2, hu.2⟩
    have hbij : nonMonoCyclicRLLWords α l m =
        m.divisors.biUnion fun d ↦
          (primitiveNonMonoCyclicRLLWords α l d).image (repeatRoot m) := by
      ext w
      simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_image]
      constructor
      · intro hw
        simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff] at hw
        rcases hw with ⟨⟨hw_len, hw_cyc⟩, hw_col2⟩
        have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        classical
        let d₀ := Nat.find (hex_per w hw_ne)
        have hd₀_spec := Nat.find_spec (hex_per w hw_ne)
        have hd₀_min : ∀ d, 1 ≤ d → d < d₀ → w.rotate d ≠ w := fun d hd1 hdlt hrot ↦
          Nat.find_min (hex_per w hw_ne) hdlt ⟨hd1, hdlt.le.trans hd₀_spec.2.1, hrot⟩
        have hd₀_dvd : ∀ a : ℕ, w.rotate a = w → d₀ ∣ a := by
          intro a
          induction a using Nat.strongRecOn with
          | ind a ih =>
            intro hrot
            rcases Nat.eq_zero_or_pos a with rfl | ha_pos
            · exact dvd_zero d₀
            · have hd₀_le : d₀ ≤ a := by by_contra hlt; exact hd₀_min a ha_pos (by omega) hrot
              have h1 : (w.rotate d₀).rotate (a - d₀) = w.rotate a := by
                rw [List.rotate_rotate, Nat.add_sub_of_le hd₀_le]
              rw [hd₀_spec.2.2, hrot] at h1
              rw [← Nat.sub_add_cancel hd₀_le]
              exact dvd_add (ih (a - d₀) (by omega) h1) (dvd_refl d₀)
        have hd₀_m : d₀ ∣ m := hw_len ▸ hd₀_dvd w.length (List.rotate_length w)
        let u := w.take d₀
        have hu_len : u.length = d₀ := List.length_take_of_le hd₀_spec.2.1
        have hu_pos : 0 < u.length := by omega
        have hw_rep : w = repeatRoot m u := by
          have h1 := eq_repeatRoot_of_rotate_eq hd₀_spec.1 hd₀_spec.2.1 hd₀_spec.2.2
          subst hw_len; exact h1
        have hu_prim : u.IsPrimitive :=
          ⟨List.ne_nil_of_length_pos hu_pos, fun r hr0 hrlt hurot ↦
            hd₀_min r hr0 (hu_len ▸ hrlt)
              (by rw [hw_rep, rotate_repeatRoot hu_pos (hu_len ▸ hd₀_m) r, hurot])⟩
        have hu_col2 : 2 ≤ u.collapse.length := by
          by_contra hlt2
          have hu_ne : u ≠ [] := List.ne_nil_of_length_pos hu_pos
          have hcol_pos : 1 ≤ u.collapse.length :=
            List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hu_ne])
          obtain ⟨a, hu_rep⟩ := (collapse_length_eq_one_iff hu_len (by omega)).mp (by omega)
          have hw_rep_a : w = List.replicate m a := by
            rw [hw_rep]
            refine List.ext_getElem (by simp [length_repeatRoot hu_pos])
              fun i hi1 hi2 ↦ getElem_eq_of_getElem?_eq hi1 hi2 ?_
            have him : i < m := by simpa [length_repeatRoot hu_pos] using hi1
            have hd₀_pos : 0 < d₀ := by omega
            have hm_lt : i % d₀ < (List.replicate d₀ a).length := by
              rw [List.length_replicate]; exact Nat.mod_lt i hd₀_pos
            rw [getElem?_repeatRoot hu_pos him, List.getElem?_eq_getElem hi2,
              List.getElem_replicate, hu_rep, List.length_replicate,
              List.getElem?_eq_getElem hm_lt, List.getElem_replicate]
          have hcol1 := (collapse_length_eq_one_iff hw_len hm).mpr ⟨a, hw_rep_a⟩
          omega
        have hu_cyc : hasCyclicMaxRun l u :=
          (hasCyclicMaxRun_repeatRoot_iff hm hu_pos (hu_len ▸ hd₀_m) hu_col2).mp (hw_rep ▸ hw_cyc)
        have hu_mem : u ∈ primitiveNonMonoCyclicRLLWords α l d₀ := by
          rw [mem_primitiveNonMonoCyclicRLLWords_iff]
          simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff]
          exact ⟨⟨⟨hu_len, hu_cyc⟩, hu_col2⟩, hu_prim⟩
        exact ⟨d₀, ⟨hd₀_m, by omega⟩, u, hu_mem, hw_rep.symm⟩
      · rintro ⟨d, ⟨hdvd, _⟩, u, hu_mem, rfl⟩
        obtain ⟨hu_len, hu_col2, _⟩ := hu_len_of hu_mem
        have hu_cyc : hasCyclicMaxRun l u := by
          rw [mem_primitiveNonMonoCyclicRLLWords_iff] at hu_mem
          simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff] at hu_mem
          exact hu_mem.1.1.2
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hu_col2)
        simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff]
        refine ⟨⟨length_repeatRoot hu_pos,
          (hasCyclicMaxRun_repeatRoot_iff hm hu_pos (hu_len ▸ hdvd) hu_col2).mpr hu_cyc⟩, ?_⟩
        by_contra hlt2
        have hw_ne : repeatRoot m u ≠ [] :=
          List.ne_nil_of_length_pos (by rw [length_repeatRoot hu_pos]; omega)
        have hcol_pos : 1 ≤ (repeatRoot m u).collapse.length :=
          List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_ne])
        obtain ⟨a, hw_rep⟩ :=
          (collapse_length_eq_one_iff (length_repeatRoot hu_pos) hm).mp (by omega)
        have ht := congrArg (List.take u.length) hw_rep
        rw [take_repeatRoot hu_pos (hu_len ▸ Nat.le_of_dvd hm hdvd), List.take_replicate,
          Nat.min_eq_left (hu_len ▸ Nat.le_of_dvd hm hdvd), hu_len] at ht
        have hcol1 := (collapse_length_eq_one_iff hu_len (by omega)).mpr ⟨a, ht⟩
        omega
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d hd ↦
        (Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_).symm
      rw [Finset.mem_coe] at hu₁ hu₂
      obtain ⟨hlen₁, hc2₁, _⟩ := hu_len_of hu₁
      obtain ⟨hlen₂, hc2₂, _⟩ := hu_len_of hu₂
      have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hc2₁)
      have hu₂_pos : 0 < u₂.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hc2₂)
      have hdm : d ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1
      have ht := congrArg (List.take d) heq
      have h1 : (repeatRoot m u₁).take d = u₁ := hlen₁ ▸ take_repeatRoot hu₁_pos (hlen₁ ▸ hdm)
      have h2 : (repeatRoot m u₂).take d = u₂ := hlen₂ ▸ take_repeatRoot hu₂_pos (hlen₂ ▸ hdm)
      rwa [h1, h2] at ht
    · have hlt_absurd : ∀ {d₁ d₂ : ℕ} {u₁ u₂ : List α},
          d₁ ∈ m.divisors → d₂ ∈ m.divisors →
          u₁ ∈ primitiveNonMonoCyclicRLLWords α l d₁ →
          u₂ ∈ primitiveNonMonoCyclicRLLWords α l d₂ →
          d₁ < d₂ → repeatRoot m u₁ = repeatRoot m u₂ → False := by
        intro d₁ d₂ u₁ u₂ hd₁ hd₂ hu₁ hu₂ hlt heq
        obtain ⟨hlen₁, hc2₁, _⟩ := hu_len_of hu₁
        obtain ⟨hlen₂, hc2₂, hprim₂⟩ := hu_len_of hu₂
        have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hc2₁)
        have hu₂_pos : 0 < u₂.length := List.length_pos_of_ne_nil (by rintro rfl; simp at hc2₂)
        have hdm₂ : d₂ ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hd₂).1
        have hdvd₁ : u₁.length ∣ m := hlen₁ ▸ (Nat.mem_divisors.mp hd₁).1
        have hdvd₂ : u₂.length ∣ m := hlen₂ ▸ (Nat.mem_divisors.mp hd₂).1
        have hr1 : (repeatRoot m u₁).rotate d₁ = repeatRoot m u₁ := by
          rw [← hlen₁, rotate_repeatRoot hu₁_pos hdvd₁ u₁.length, List.rotate_length]
        rw [heq] at hr1
        have ht := congrArg (List.take d₂) hr1
        have hu₂_rot_len : (u₂.rotate d₁).length = d₂ := by rw [List.length_rotate, hlen₂]
        have htake_rot : (repeatRoot m (u₂.rotate d₁)).take d₂ = u₂.rotate d₁ :=
          hu₂_rot_len ▸ take_repeatRoot (by simpa using hu₂_pos) (hu₂_rot_len ▸ hdm₂)
        have htake₂ : (repeatRoot m u₂).take d₂ = u₂ :=
          hlen₂ ▸ take_repeatRoot hu₂_pos (hlen₂ ▸ hdm₂)
        rw [rotate_repeatRoot hu₂_pos hdvd₂ d₁, htake_rot, htake₂] at ht
        exact hprim₂.2 d₁ (by omega) (hlen₂ ▸ hlt) ht
      intro d₁ hd₁ d₂ hd₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, heq⟩
      rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
      · exact hlt_absurd hd₁ hd₂ hu₁ hu₂ hlt heq.symm
      · exact hne rfl
      · exact hlt_absurd hd₂ hd₁ hu₂ hu₁ hgt heq
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp hsum_div n hn
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ArithmeticFunction.moebius x * g y)] at hinv
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have heq : primitiveCyclicRLLWords α l 1 = cyclicRLLWords α l 1 := by
      ext w
      simp only [mem_primitiveCyclicRLLWords_iff, mem_cyclicRLLWords_iff]
      refine and_iff_left_of_imp fun ⟨hlen, _⟩ ↦ ?_
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨List.cons_ne_nil a [], fun d hd0 hdlt _ ↦ by simp at hdlt; omega⟩
    have hcyc1 : (#(cyclicRLLWords α l 1) : ℤ) = if 1 ≤ l then (Fintype.card α : ℤ) else 0 := by
      have hall1 : cyclicRLLWords α l 1 =
          (cyclicRLLWords α l 1).filter fun w ↦ w.collapse.length = 1 := by
        ext w; simp only [Finset.mem_filter, mem_cyclicRLLWords_iff]
        exact ⟨fun h ↦ ⟨h, by obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h.1; rfl⟩, And.left⟩
      rw [hall1]; exact card_mono_cyclicRLLWords α le_rfl
    simp only [Nat.div_self zero_lt_one, Nat.divisors_one, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, one_mul, true_and, heq, hcyc1]
    split_ifs <;> ring
  · have hne1 : n ≠ 1 := by omega
    simp only [hne1, false_and, ↓reduceIte, zero_add]
    have heq_prim : primitiveCyclicRLLWords α l n = primitiveNonMonoCyclicRLLWords α l n := by
      ext w
      rw [mem_primitiveCyclicRLLWords_iff, mem_primitiveNonMonoCyclicRLLWords_iff]
      simp only [nonMonoCyclicRLLWords, Finset.mem_filter, mem_cyclicRLLWords_iff]
      refine ⟨fun ⟨⟨hlen, hcyc⟩, hprim⟩ ↦ ⟨⟨⟨hlen, hcyc⟩, ?_⟩, hprim⟩,
        fun ⟨⟨⟨hlen, hcyc⟩, _⟩, hprim⟩ ↦ ⟨⟨hlen, hcyc⟩, hprim⟩⟩
      by_contra hlt2
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hcol_pos : 1 ≤ w.collapse.length :=
        List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_ne])
      obtain ⟨a, hw_rep⟩ := (collapse_length_eq_one_iff hlen hn).mp (by omega)
      exact hprim.2 1 zero_lt_one (hlen ▸ hn2) (by rw [hw_rep, List.rotate_replicate])
    rw [heq_prim]; exact hinv.symm

/-- Exact Möbius count of `primitiveCyclicRLLWords α l n` for block lengths `n ≥ 2`. -/
theorem card_primitiveCyclicRLLWords_of_two_le (α : Type*) [Fintype α] [DecidableEq α]
    {l n : ℕ} (hn : 2 ≤ n) :
    (#(primitiveCyclicRLLWords α l n) : ℤ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : ℤ) *
          ((#(cyclicRLLWords α l d) : ℤ) - if d ≤ l then (Fintype.card α : ℤ) else 0) := by
  rw [card_primitiveCyclicRLLWords_repaired α (by omega)]
  have hne1 : n ≠ 1 := by omega
  simp [hne1]

/-- Upper bound on the size of any `q`-ary non-overlapping code `C` of block length `n ≥ 2`
whose codewords have maximum run length at most `l`. -/
theorem card_le_rll_upperBound_repaired {α : Type*} [Fintype α] [DecidableEq α]
    {l n : ℕ} (hn : 2 ≤ n) {C : Finset (List α)} (hC : IsNonOverlapping n C)
    (hl : ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w) :
    (n : ℤ) * (C.card : ℤ) ≤
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : ℤ) *
          ((#(cyclicRLLWords α l d) : ℤ) - if d ≤ l then (Fintype.card α : ℤ) else 0) := by
  rw [← card_primitiveCyclicRLLWords_of_two_le α hn]; norm_cast
  conv_lhs => rw [← Finset.card_range n, mul_comm, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.1.rotate p.2) ?_ ?_
  · intro ⟨w, k⟩ hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨hwC, hk⟩
    have hw_len : w.length = n := hC.length_eq hwC
    rw [Finset.mem_coe, mem_primitiveCyclicRLLWords_iff, mem_cyclicRLLWords_iff]
    refine ⟨⟨by simp [hw_len],
      (hasCyclicMaxRun_rotate_iff k).mpr
        (hasCyclicMaxRun_of_nonOverlapping hn hC hwC (hl w hwC))⟩, ?_⟩
    have hprim := hC.isPrimitive hn hwC
    refine ⟨List.ne_nil_of_length_pos (by rw [List.length_rotate, hw_len]; omega),
      fun d hd0 hdlt hrot ↦ ?_⟩
    rw [List.length_rotate, hw_len] at hdlt
    have h1 := congrArg (·.rotate (n - k % n)) hrot
    have hmod : (k + (n - k % n)) % n = 0 := by
      have hkm : k % n = k := Nat.mod_eq_of_lt hk
      rw [hkm]; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [Nat.add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show n - k < n by omega),
          show k + (n - k) = n by omega, Nat.mod_self]
    have hcomm : ((w.rotate k).rotate d).rotate (n - k % n) = w.rotate d := by
      rw [List.rotate_rotate, List.rotate_rotate, ← hw_len, ← List.rotate_mod, hw_len]
      congr 1
      rw [Nat.add_comm d (n - k % n), ← Nat.add_assoc, Nat.add_mod, hmod,
        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hdlt]
    rw [hcomm, rotate_sub_mod_eq_self hw_len (by omega) k] at h1
    exact hprim.2 d hd0 (hw_len ▸ hdlt) h1
  · have hlt_absurd : ∀ {w₁ w₂ : List α} {k₁ k₂ : ℕ},
        w₁ ∈ C → w₂ ∈ C → k₁ < k₂ → k₂ < n → w₁.rotate k₁ = w₂.rotate k₂ → False := by
      intro w₁ w₂ k₁ k₂ hw₁ hw₂ hlt hk₂ heq
      have hlen₁ : w₁.length = n := hC.length_eq hw₁
      have hlen₂ : w₂.length = n := hC.length_eq hw₂
      have h1 := congrArg (·.rotate (n - k₁)) heq
      rw [List.rotate_rotate, ← hlen₁, ← List.rotate_mod, hlen₁,
        show (k₁ + (n - k₁)) % n = 0 by rw [show k₁ + (n - k₁) = n by omega, Nat.mod_self],
        List.rotate_zero, List.rotate_rotate, ← hlen₂, ← List.rotate_mod, hlen₂,
        show (k₂ + (n - k₁)) % n = k₂ - k₁ by
          rw [show k₂ + (n - k₁) = (k₂ - k₁) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at h1
      exact hC.rotate_notMem hw₂ (by omega) (by omega) (h1 ▸ hw₁)
    intro ⟨w₁, k₁⟩ hp₁ ⟨w₂, k₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hlt_absurd hp₁.1 hp₂.1 hlt hp₂.2 heq)
    · have hlen₁ : w₁.length = n := hC.length_eq hp₁.1
      have hlen₂ : w₂.length = n := hC.length_eq hp₂.1
      have h1 := congrArg (·.rotate (n - k₁ % n)) heq
      rw [rotate_sub_mod_eq_self hlen₁ (by omega) k₁,
        rotate_sub_mod_eq_self hlen₂ (by omega) k₁] at h1
      exact Prod.ext h1 rfl
    · exact False.elim (hlt_absurd hp₂.1 hp₁.1 hgt hp₁.2 heq.symm)

/-- Upper bound on `n * maxRLLNonOverlappingCard q l n` for all `n ≥ 2` in terms of the Möbius
count of primitive cyclically `l`-run-restricted words. -/
theorem maxRLLNonOverlappingCard_le_rll_upperBound_repaired {q l n : ℕ} (hn : 2 ≤ n) :
    (n : ℤ) * (maxRLLNonOverlappingCard q l n : ℤ) ≤
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : ℤ) *
          ((#(cyclicRLLWords (Fin q) l d) : ℤ) - if d ≤ l then (q : ℤ) else 0) := by
  obtain ⟨C, hC, hl, hC_card⟩ := exists_maxRLLNonOverlappingCode q l n
  have h := card_le_rll_upperBound_repaired hn hC hl
  simpa [Fintype.card_fin, hC_card] using h

/-! ### Lower bounds on `maxRLLNonOverlappingCard` -/

/-- Removing at most one codeword among `x^{n-1} y` and `x y^{n-1}` for each endpoint pair
`(x, y)` in `L_1 × R_1` eliminates all runs of length `n - 1`, yielding
`4 * S(q, n) ≤ 4 * S_{n-2}(q, n) + q ^ 2` for `n ≥ 3`. -/
theorem rll_sub_two_lowerBound_nat {q n : ℕ} (hn : 3 ≤ n) :
    4 * maxNonOverlappingCard q n ≤ 4 * maxRLLNonOverlappingCard q (n - 2) n + q ^ 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨C, hC, hC_card⟩ := exists_maxNonOverlappingCode 0 n
    have hC_empty : C = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
      have hlen := hC.length_eq hw
      exact Fin.elim0 (w.head (List.ne_nil_of_length_pos (by omega)))
    rw [← hC_card, hC_empty, Finset.card_empty]; omega
  · obtain ⟨C, hC, hC_card⟩ := exists_maxNonOverlappingCode q n
    have hC_len : ∀ w ∈ C, w.length = n := hC.forall_length
    let good : Finset (List (Fin q)) := C.filter fun w ↦ ∀ a : Fin q, List.HasMaxRun a (n - 2) w
    let bad : Finset (List (Fin q)) := C.filter fun w ↦ ¬ ∀ a : Fin q, List.HasMaxRun a (n - 2) w
    have hgood_le : good.card ≤ maxRLLNonOverlappingCard q (n - 2) n := by
      simpa [Fintype.card_fin] using card_le_maxRLLNonOverlappingCard (l := n - 2)
        (hC.subset (Finset.filter_subset _ C)) (fun w hw ↦ (Finset.mem_filter.mp hw).2)
    have hpart : good.card + bad.card = C.card := Finset.card_filter_add_card_filter_not _
    let z₀ : Fin q := ⟨0, hq⟩
    let L₁ : Finset (Fin q) := Finset.univ.filter fun x ↦ ∃ w ∈ C, w.head? = some x
    let R₁ : Finset (Fin q) := Finset.univ.filter fun y ↦ ∃ w ∈ C, w.getLast? = some y
    have hdisj : Disjoint L₁ R₁ := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      rcases (Finset.mem_filter.mp hxL).2 with ⟨u, hu, hux⟩
      rcases (Finset.mem_filter.mp hxR).2 with ⟨v, hv, hvx⟩
      exact hC.first_ne_last (by omega) hu hv (hux.trans hvx.symm)
    have hsum_le : L₁.card + R₁.card ≤ q := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hbad_form : ∀ w ∈ bad,
        ∃ x ∈ L₁, ∃ y ∈ R₁, w.headD z₀ = x ∧ w.getLastD z₀ = y ∧
          (w = List.replicate (n - 1) x ++ [y] ∨ w = [x] ++ List.replicate (n - 1) y) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwC, hnot⟩
      push Not at hnot; rcases hnot with ⟨a, hna⟩
      rw [List.hasMaxRun_def, not_le] at hna
      have hw_len : w.length = n := hC_len w hwC
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      let x := w.head hw_ne; let y := w.getLast hw_ne
      have hhead : w.head? = some x := List.head?_eq_some_head hw_ne
      have hlast : w.getLast? = some y := List.getLast?_eq_some_getLast hw_ne
      have hx_hd : w.headD z₀ = x := by
        cases w with | nil => exact absurd rfl hw_ne | cons _ _ => rfl
      have hinf : List.replicate (n - 1) a <:+: w :=
        (by omega : n - 2 + 1 = n - 1) ▸ replicate_infix_of_lt_longestRun hna
      rcases hinf with ⟨u, v, huv⟩
      have hlen_uv : u.length + v.length = 1 := by
        have := congrArg List.length huv
        simp only [List.length_append, List.length_replicate, hw_len] at this; omega
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hwC, hhead⟩,
        y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, w, hwC, hlast⟩,
        hx_hd, (getLast_eq_getLastD hw_ne).symm, ?_⟩
      rcases Nat.eq_zero_or_pos u.length with hu0 | hu_pos
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : v.length = 1)
        rcases List.length_eq_zero_iff.mp hu0 with rfl
        simp only [List.nil_append] at huv
        have hax : a = x := Option.some.inj ((by
          rw [← huv]
          cases hnm1 : n - 1 with
          | zero => omega
          | succ m => simp [List.replicate_succ] : w.head? = some a).symm.trans hhead)
        have hby : b = y := Option.some.inj
          ((by simp [← huv] : w.getLast? = some b).symm.trans hlast)
        subst hax hby; exact Or.inl huv.symm
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : u.length = 1)
        rcases List.length_eq_zero_iff.mp (by omega : v.length = 0) with rfl
        simp only [List.append_nil] at huv
        have hbx : b = x := Option.some.inj
          ((by simp [← huv] : w.head? = some b).symm.trans hhead)
        have hay : a = y := Option.some.inj ((by
          rw [← huv]
          cases hnm1 : n - 1 with
          | zero => omega
          | succ m =>
            rw [List.getLast?_append_of_ne_nil [b] (by simp), ← List.reverse_replicate,
              List.getLast?_reverse]
            simp [List.replicate_succ] : w.getLast? = some a).symm.trans hlast)
        subst hbx hay; exact Or.inr huv.symm
    let endpoints (w : List (Fin q)) : Fin q × Fin q := (w.headD z₀, w.getLastD z₀)
    have hbad_le_prod : bad.card ≤ (L₁ ×ˢ R₁).card := by
      refine Finset.card_le_card_of_injOn endpoints ?_ ?_
      · intro w hw
        obtain ⟨x, hxL, y, hyR, hx_eq, hy_eq, _⟩ := hbad_form w hw
        exact Finset.mem_product.mpr ⟨by change w.headD z₀ ∈ L₁; rwa [hx_eq],
          by change w.getLastD z₀ ∈ R₁; rwa [hy_eq]⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe] at hw₁ hw₂
        obtain ⟨x₁, _, y₁, _, hx₁, hy₁, hform₁⟩ := hbad_form w₁ hw₁
        obtain ⟨x₂, _, y₂, _, hx₂, hy₂, hform₂⟩ := hbad_form w₂ hw₂
        have hpair : w₁.headD z₀ = w₂.headD z₀ ∧ w₁.getLastD z₀ = w₂.getLastD z₀ :=
          Prod.mk.inj heq
        rcases hx₁.symm.trans (hpair.1.trans hx₂) with rfl
        rcases hy₁.symm.trans (hpair.2.trans hy₂) with rfl
        have hw₁C : w₁ ∈ C := (Finset.mem_filter.mp hw₁).1
        have hw₂C : w₂ ∈ C := (Finset.mem_filter.mp hw₂).1
        have hno_both : ¬ (List.replicate (n - 1) x₁ ++ [y₁] ∈ C ∧
            [x₁] ++ List.replicate (n - 1) y₁ ∈ C) := by
          rintro ⟨huC, hvC⟩
          have hpref : [x₁, y₁] <+: [x₁] ++ List.replicate (n - 1) y₁ := by
            rw [show n - 1 = 1 + (n - 2) by omega, List.replicate_add]
            exact ⟨List.replicate (n - 2) y₁, by simp⟩
          have hsuff : [x₁, y₁] <:+ List.replicate (n - 1) x₁ ++ [y₁] := by
            rw [show n - 1 = (n - 2) + 1 by omega, List.replicate_add]
            exact ⟨List.replicate (n - 2) x₁, by simp [List.append_assoc]⟩
          rw [isNonOverlapping_iff] at hC
          exact hC.2 _ hvC _ huC [x₁, y₁] (by simp) (by simp; omega) hpref hsuff
        rcases hform₁ with rfl | rfl <;> rcases hform₂ with rfl | rfl
        · rfl
        · exact False.elim (hno_both ⟨hw₁C, hw₂C⟩)
        · exact False.elim (hno_both ⟨hw₂C, hw₁C⟩)
        · rfl
    rw [Finset.card_product] at hbad_le_prod
    have hamgm : 4 * (L₁.card * R₁.card) ≤ (L₁.card + R₁.card) ^ 2 := by
      zify; have := sq_nonneg ((L₁.card : ℤ) - (R₁.card : ℤ)); linarith
    have hbad4 : 4 * bad.card ≤ q ^ 2 :=
      (Nat.mul_le_mul_left 4 hbad_le_prod).trans (hamgm.trans (Nat.pow_le_pow_left hsum_le 2))
    omega

/-- Real-valued lower bound `S(q, n) - q^2 / 4 ≤ S_{n-2}(q, n)` for `n ≥ 3`. -/
theorem rll_sub_two_lowerBound {q n : ℕ} (hn : 3 ≤ n) :
    (maxNonOverlappingCard q n : ℝ) - (q : ℝ) ^ 2 / 4 ≤
      (maxRLLNonOverlappingCard q (n - 2) n : ℝ) := by
  have h : (4 : ℝ) * (maxNonOverlappingCard q n : ℝ) ≤
      (4 : ℝ) * (maxRLLNonOverlappingCard q (n - 2) n : ℝ) + (q : ℝ) ^ 2 := by
    exact_mod_cast rll_sub_two_lowerBound_nat (q := q) hn
  linarith

private def rllLowerBoundTails (q l : ℕ) (hq : 2 < q) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | 1 => ((Finset.univ : Finset (Fin q)).erase ⟨0, by omega⟩).image fun x ↦ [x]
  | t + 2 =>
      let z₀ : Fin q := ⟨0, by omega⟩
      let S : Finset (Fin q) := Finset.univ.erase z₀
      (rllLowerBoundTails q l hq (t + 1)).biUnion fun u ↦
        (if l ∣ (t + 1) then S.erase (u.getLastD z₀) else S).image fun x ↦ u ++ [x]

private lemma mem_rllLowerBoundTails_props {q l : ℕ} (hq : 2 < q) :
    ∀ m : ℕ, ∀ u ∈ rllLowerBoundTails q l hq m,
      u.length = m ∧ (∀ x ∈ u, x ≠ ⟨0, by omega⟩) ∧
        ∀ i : ℕ, 1 ≤ i → (hi : i < u.length) → l ∣ i → u[i] ≠ u[i - 1]'(by omega)
  | 0, u, hu => by
    simp only [rllLowerBoundTails, Finset.mem_singleton] at hu; subst hu
    exact ⟨rfl, by simp, fun i _ hi ↦ by simp at hi⟩
  | 1, u, hu => by
    simp only [rllLowerBoundTails, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true] at hu
    rcases hu with ⟨x, hx, rfl⟩
    exact ⟨rfl, fun y hy ↦ (List.mem_singleton.mp hy) ▸ hx, fun i _ hi ↦ by simp at hi; omega⟩
  | t + 2, w, hw => by
    simp only [rllLowerBoundTails, Finset.mem_biUnion, Finset.mem_image] at hw
    rcases hw with ⟨u, hu, x, hx, rfl⟩
    obtain ⟨hu_len, hu_nz, hu_sep⟩ := mem_rllLowerBoundTails_props hq (t + 1) u hu
    have hx_nz : x ≠ ⟨0, by omega⟩ := by
      split_ifs at hx
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      · exact (Finset.mem_erase.mp hx).1
    refine ⟨by simp [hu_len], fun y hy ↦ ?_, fun i hi1 hi hdvd ↦ ?_⟩
    · rcases List.mem_append.mp hy with hyu | hyx
      · exact hu_nz y hyu
      · exact (List.mem_singleton.mp hyx) ▸ hx_nz
    · rw [List.length_append, List.length_singleton, hu_len] at hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hilt | rfl
      · rw [List.getElem_append_left (hu_len ▸ hilt), List.getElem_append_left (by omega)]
        exact hu_sep i hi1 (hu_len ▸ hilt) hdvd
      · simp only [hdvd, ↓reduceIte, Finset.mem_erase] at hx
        have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_idx : u[t]'(by omega) = u.getLastD ⟨0, by omega⟩ := by
          have ht_eq : t = u.length - 1 := by omega
          simpa [ht_eq] using (getElem_length_sub_one_eq_getLast hu_ne).trans
            (getLast_eq_getLastD hu_ne)
        have hget_x : (u ++ [x])[t + 1]'(by simp [hu_len]) = x := by
          have : t + 1 = u.length := hu_len.symm; simp [this]
        have hget_t : (u ++ [x])[t + 1 - 1]'(by simp [hu_len]) = u[t]'(by omega) :=
          List.getElem_append_left (by omega : t < u.length)
        rw [hget_x, hget_t, hlast_idx]; exact hx.1

private lemma card_rllLowerBoundTails {q l : ℕ} (hq : 2 < q) (hl : 1 ≤ l) :
    ∀ t : ℕ,
      (rllLowerBoundTails q l hq (t + 1)).card =
        (q - 1) ^ ((l - 1) * (t / l) + 1 + t % l) * (q - 2) ^ (t / l)
  | 0 => by
    simp only [rllLowerBoundTails, Nat.zero_div, Nat.zero_mod, mul_zero, zero_add, add_zero,
      pow_one, pow_zero, mul_one]
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  | t + 1 => by
    let z₀ : Fin q := ⟨0, by omega⟩
    let S : Finset (Fin q) := Finset.univ.erase z₀
    have hS_card : S.card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    change ((rllLowerBoundTails q l hq (t + 1)).biUnion fun u ↦
      (if l ∣ (t + 1) then S.erase (u.getLastD z₀) else S).image fun x ↦ u ++ [x]).card = _
    rw [Finset.card_biUnion]
    · have hterm : ∀ u ∈ rllLowerBoundTails q l hq (t + 1),
          ((if l ∣ (t + 1) then S.erase (u.getLastD z₀) else S).image (fun x ↦ u ++ [x])).card =
            if l ∣ (t + 1) then q - 2 else q - 1 := by
        intro u hu
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          have := List.append_cancel_left h; simpa using this)]
        obtain ⟨hu_len, hu_nz, _⟩ := mem_rllLowerBoundTails_props hq (t + 1) u hu
        have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_mem : u.getLastD z₀ ∈ S :=
          Finset.mem_erase.mpr ⟨(getLast_eq_getLastD hu_ne).symm ▸
            hu_nz _ (List.getLast_mem hu_ne), Finset.mem_univ _⟩
        split_ifs with hdvd
        · rw [Finset.card_erase_of_mem hlast_mem, hS_card]; omega
        · exact hS_card
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        card_rllLowerBoundTails hq hl t]
      have hdiv_eq : t + 1 = l * (t / l) + (t % l + 1) := by have := Nat.div_add_mod t l; omega
      have hmod_lt : t % l < l := Nat.mod_lt t hl
      split_ifs with hdvd
      · have hmod_l : t % l + 1 = l := by
          rcases hdvd with ⟨k, hk⟩
          have hk_gt : t / l < k := by
            by_contra hle; push Not at hle
            have : l * k ≤ l * (t / l) := Nat.mul_le_mul_left l hle; omega
          have : l * (t / l + 1) ≤ l * k := Nat.mul_le_mul_left l hk_gt
          rw [mul_add, mul_one] at this; omega
        have hdiv1 : (t + 1) / l = t / l + 1 := by
          rw [show t + 1 = (t / l + 1) * l by rw [add_mul, one_mul, mul_comm]; omega,
            Nat.mul_div_cancel _ hl]
        have hexp : (l - 1) * ((t + 1) / l) + 1 + (t + 1) % l =
            (l - 1) * (t / l) + 1 + t % l := by
          rw [hdiv1, Nat.mod_eq_zero_of_dvd hdvd, mul_add, mul_one]; omega
        rw [hexp, hdiv1, pow_succ]; ring
      · have hmod_lt' : t % l + 1 < l := by
          by_contra hge; exact hdvd ⟨t / l + 1, by rw [mul_add, mul_one]; omega⟩
        have hdiv1 : (t + 1) / l = t / l := by
          rw [hdiv_eq, Nat.mul_add_div hl (t / l) (t % l + 1),
            Nat.div_eq_zero_iff.mpr (Or.inr hmod_lt'), add_zero]
        have hexp : (l - 1) * ((t + 1) / l) + 1 + (t + 1) % l =
            ((l - 1) * (t / l) + 1 + t % l) + 1 := by
          rw [hdiv1, hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt']; omega
        rw [hexp, hdiv1, pow_succ]; ring
    · intro u₁ hu₁ u₂ hu₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, heq⟩
      obtain ⟨hlen₁, _, _⟩ := mem_rllLowerBoundTails_props hq (t + 1) u₁ hu₁
      obtain ⟨hlen₂, _, _⟩ := mem_rllLowerBoundTails_props hq (t + 1) u₂ hu₂
      have htake := congrArg (List.take (t + 1)) heq.symm
      rw [← hlen₁, List.take_left, hlen₁, ← hlen₂, List.take_left] at htake
      exact hne htake

/-- Explicit prefix-separated lower bound on `maxRLLNonOverlappingCard q l n` for `q > 2`,
`n ≥ 3`, and `l ≥ 1`, with exponent `(l - 1) * m + 1 + r` on `(q - 1)` where `m = (n - 2) / l`
and `r = (n - 2) % l`. -/
theorem rll_lowerBound_repaired {q n l : ℕ} (hq : 2 < q) (hn : 3 ≤ n) (hl : 1 ≤ l) :
    (q - 1) ^ ((l - 1) * ((n - 2) / l) + 1 + (n - 2) % l) * (q - 2) ^ ((n - 2) / l) ≤
      maxRLLNonOverlappingCard q l n := by
  let z₀ : Fin q := ⟨0, by omega⟩
  let T := rllLowerBoundTails q l hq ((n - 2) + 1)
  let C : Finset (List (Fin q)) := T.image (z₀ :: ·)
  have hC_no : IsNonOverlapping n C := by
    rw [isNonOverlapping_iff]
    refine ⟨fun w hw ↦ ?_, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
      obtain ⟨hs_len, _, _⟩ := mem_rllLowerBoundTails_props hq ((n - 2) + 1) s hs
      simp [hs_len]; omega
    · rcases Finset.mem_image.mp hu with ⟨su, hsu, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨sv, hsv, rfl⟩
      obtain ⟨hsu_len, _, _⟩ := mem_rllLowerBoundTails_props hq ((n - 2) + 1) su hsu
      obtain ⟨hsv_len, hsv_nz, _⟩ := mem_rllLowerBoundTails_props hq ((n - 2) + 1) sv hsv
      cases p with
      | nil => exact hp_ne rfl
      | cons c ps =>
        rcases hp_pref with ⟨r, hr⟩; rcases (List.cons.inj hr).1 with rfl
        rcases hp_suff with ⟨pref, hpref⟩
        cases pref with
        | nil =>
          simp only [List.nil_append] at hpref
          have hlen_eq := congrArg List.length hpref
          simp only [List.length_cons, hsv_len, hsu_len] at hlen_eq hp_lt; omega
        | cons d ds =>
          simp only [List.cons_append] at hpref
          exact hsv_nz z₀ ((List.cons.inj hpref).2 ▸ by simp) rfl
  have hC_rll : ∀ w ∈ C, ∀ a : Fin q, List.HasMaxRun a l w := by
    intro w hw a; rw [List.hasMaxRun_def]; by_contra hgt; rw [not_le] at hgt
    rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
    obtain ⟨_, hs_nz, hs_sep⟩ := mem_rllLowerBoundTails_props hq ((n - 2) + 1) s hs
    rcases replicate_infix_of_lt_longestRun hgt with ⟨u, v, huv⟩
    cases u with
    | nil =>
      simp only [List.nil_append] at huv
      cases l with
      | zero => omega
      | succ l' =>
        simp only [List.replicate_succ, List.cons_append] at huv
        exact hs_nz a ((List.cons.inj huv).2 ▸ by simp) (List.cons.inj huv).1
    | cons c u' =>
      simp only [List.cons_append] at huv
      have hs_eq : u' ++ (List.replicate (l + 1) a ++ v) = s := by
        simpa [List.append_assoc] using (List.cons.inj huv).2
      let idx := (u'.length / l + 1) * l
      have hidx_gt : u'.length < idx := by
        dsimp only [idx]; rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ u'.length hl
      have hidx_le : idx ≤ u'.length + l := by
        dsimp only [idx]; rw [add_mul, one_mul, mul_comm]
        exact Nat.add_le_add_right (Nat.mul_div_le u'.length l) l
      have hlen_s_eq : u'.length + (l + 1) + v.length = s.length := by
        have := congrArg List.length hs_eq
        simpa [List.length_append, List.length_replicate, add_assoc] using this
      have hget_at : ∀ j : ℕ, u'.length ≤ j → j ≤ u'.length + l → (hj : j < s.length) →
          s[j] = a := by
        intro j hj1 hj2 hj
        have h1 : s[j] =
            (u' ++ (List.replicate (l + 1) a ++ v))[j]'(by rw [hs_eq]; exact hj) := by
          congr 1; exact hs_eq.symm
        rw [h1, List.getElem_append_right hj1,
          List.getElem_append_left (by simp only [List.length_replicate]; omega)]
        exact List.getElem_replicate _
      exact hs_sep idx (by omega) (by omega) ⟨u'.length / l + 1, mul_comm _ _⟩
        ((hget_at idx (by omega) hidx_le (by omega)).trans
          (hget_at (idx - 1) (by omega) (by omega) (by omega)).symm)
  have hle := card_le_maxRLLNonOverlappingCard hC_no hC_rll
  rw [Fintype.card_fin, Finset.card_image_of_injective T List.cons_injective] at hle
  dsimp only [T] at hle; rwa [card_rllLowerBoundTails hq hl (n - 2)] at hle

/-! ### Recursive run-length-limited partition construction and maximal subcode extraction -/

/-- Filtered prefix-concatenation set `X_i` consisting of words `[x] ++ y` with `[x] ∈ left 1`
and `y ∈ right (i - 1)` starting with at most `l - 1` consecutive copies of `x`. -/
def rllLeftStep {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    Finset (List α) :=
  ((left 1 ×ˢ right (i - 1)).filter fun p ↦
    if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
    else True).image fun p ↦ p.1 ++ p.2

lemma rllLeftStep_def {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    rllLeftStep left right l i =
      ((left 1 ×ˢ right (i - 1)).filter fun p ↦
        if h : p.1.length = 1 then List.leadingRun (p.1[0]'(by omega)) p.2 ≤ l - 1
        else True).image fun p ↦ p.1 ++ p.2 := by rfl

@[simp, grind =] lemma mem_rllLeftStep_iff {α : Type*} [DecidableEq α]
    {left right : ℕ → Finset (List α)} {l i : ℕ} {w : List α} :
    w ∈ rllLeftStep left right l i ↔
      ∃ u ∈ left 1, ∃ y ∈ right (i - 1),
        (∀ x : α, u = [x] → List.leadingRun x y ≤ l - 1) ∧ u ++ y = w := by
  simp only [rllLeftStep_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  refine ⟨fun ⟨u, y, ⟨⟨hu, hy⟩, hrun⟩, h⟩ ↦
      ⟨u, hu, y, hy, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
    fun ⟨u, hu, y, hy, hrun, h⟩ ↦ ⟨u, y, ⟨⟨hu, hy⟩, ?_⟩, h⟩⟩
  split_ifs with hlen
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl

/-- Filtered suffix-concatenation set `Y_i` consisting of words `y ++ [x]` with `y ∈ left (i - 1)`
ending with at most `l - 1` consecutive copies of `x` and `[x] ∈ right 1`. -/
def rllRightStep {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    Finset (List α) :=
  ((left (i - 1) ×ˢ right 1).filter fun p ↦
    if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
    else True).image fun p ↦ p.1 ++ p.2

lemma rllRightStep_def {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    rllRightStep left right l i =
      ((left (i - 1) ×ˢ right 1).filter fun p ↦
        if h : p.2.length = 1 then List.leadingRun (p.2[0]'(by omega)) p.1.reverse ≤ l - 1
        else True).image fun p ↦ p.1 ++ p.2 := by rfl

@[simp, grind =] lemma mem_rllRightStep_iff {α : Type*} [DecidableEq α]
    {left right : ℕ → Finset (List α)} {l i : ℕ} {w : List α} :
    w ∈ rllRightStep left right l i ↔
      ∃ y ∈ left (i - 1), ∃ v ∈ right 1,
        (∀ x : α, v = [x] → List.leadingRun x y.reverse ≤ l - 1) ∧ y ++ v = w := by
  simp only [rllRightStep_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  refine ⟨fun ⟨y, v, ⟨⟨hy, hv⟩, hrun⟩, h⟩ ↦
      ⟨y, hy, v, hv, fun x hx ↦ by subst hx; simpa using hrun, h⟩,
    fun ⟨y, hy, v, hv, hrun, h⟩ ↦ ⟨y, v, ⟨⟨hy, hv⟩, ?_⟩, h⟩⟩
  split_ifs with hlen
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen; exact hrun x rfl

/-- Level union in the run-length restricted recursive partition construction: unconstrained
concatenation `⋃_{j=1}^{i-1} L_j R_{i-j}` for `i ≤ l + 1`, and
`X_i ∪ Y_i ∪ ⋃_{j=2}^{i-2} L_j R_{i-j}` for `i ≥ l + 2`. -/
def rllLevelUnion {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    Finset (List α) :=
  if i ≤ l + 1 then
    (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (left j) (right (i - j))
  else
    rllLeftStep left right l i ∪ rllRightStep left right l i ∪
      (Finset.Icc 2 (i - 2)).biUnion fun j ↦ wordMul (left j) (right (i - j))

lemma rllLevelUnion_def {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α)) (l i : ℕ) :
    rllLevelUnion left right l i =
      if i ≤ l + 1 then
        (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (left j) (right (i - j))
      else
        rllLeftStep left right l i ∪ rllRightStep left right l i ∪
          (Finset.Icc 2 (i - 2)).biUnion fun j ↦ wordMul (left j) (right (i - j)) := by rfl

lemma rllLevelUnion_of_le {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α))
    {l i : ℕ} (hi : i ≤ l + 1) :
    rllLevelUnion left right l i =
      (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (left j) (right (i - j)) := by
  rw [rllLevelUnion_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

lemma rllLevelUnion_of_gt {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α))
    {l i : ℕ} (hi : l + 2 ≤ i) :
    rllLevelUnion left right l i =
      rllLeftStep left right l i ∪ rllRightStep left right l i ∪
        (Finset.Icc 2 (i - 2)).biUnion fun j ↦ wordMul (left j) (right (i - j)) := by
  rw [rllLevelUnion_def, ite_eq_right_iff.mpr fun h ↦ by omega]

lemma rllLevelUnion_subset_full {α : Type*} [DecidableEq α] (left right : ℕ → Finset (List α))
    (l : ℕ) {i : ℕ} (hi2 : 2 ≤ i) :
    rllLevelUnion left right l i ⊆
      (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (left j) (right (i - j)) := by
  rw [rllLevelUnion_def]; split_ifs with hle
  · exact Finset.Subset.refl _
  · intro w hw
    rcases Finset.mem_union.mp hw with hxy | hmid
    · rcases Finset.mem_union.mp hxy with hx | hy
      · rcases mem_rllLeftStep_iff.mp hx with ⟨u, hu, y, hyR, _, rfl⟩
        exact Finset.mem_biUnion.mpr
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_wordMul.mpr ⟨u, hu, y, hyR, rfl⟩⟩
      · rcases mem_rllRightStep_iff.mp hy with ⟨y, hyL, v, hvR, _, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        rw [show i - (i - 1) = 1 by omega]; exact mem_wordMul.mpr ⟨y, hyL, v, hvR, rfl⟩
    · rcases Finset.mem_biUnion.mp hmid with ⟨j, hj, hmul⟩
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmul⟩

/-- Helper lemma: every word of length `≥ 2` in `F.left k ∪ F.right k` begins with a symbol from
`F.left 1` and ends with a symbol from `F.right 1`. -/
private lemma fimmel_ends_and_starts {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (F : FimmelPartition α n) :
    ∀ k : ℕ, 2 ≤ k → k < n → ∀ w ∈ F.left k ∪ F.right k,
      (∃ x : α, [x] ∈ F.left 1 ∧ w.head? = some x) ∧
        (∃ y : α, [y] ∈ F.right 1 ∧ w.getLast? = some y) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk2 hkn w hw
    rw [F.union_step hk2 hkn, Finset.mem_biUnion] at hw
    rcases hw with ⟨j, hj, hmul⟩
    rw [Finset.mem_Icc] at hj
    rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
    have hu_len : u.length = j := F.length_of_mem_left hu
    have hv_len : v.length = k - j := F.length_of_mem_right hv
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhead_uv : (u ++ v).head? = u.head? := by
      cases u with | nil => exact absurd rfl hu_ne | cons _ _ => rfl
    have hlast_uv : (u ++ v).getLast? = v.getLast? := List.getLast?_append_of_ne_nil u hv_ne
    refine ⟨?_, ?_⟩
    · by_cases hj1 : j = 1
      · subst hj1; obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu_len; exact ⟨x, hu, hhead_uv⟩
      · obtain ⟨⟨x, hx, uh⟩, _⟩ :=
          ih j (by omega) (by omega) (by omega) u (Finset.mem_union_left _ hu)
        exact ⟨x, hx, hhead_uv.trans uh⟩
    · by_cases hkj1 : k - j = 1
      · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (hv_len.trans hkj1)
        exact ⟨y, hkj1 ▸ hv, by simp [hlast_uv]⟩
      · obtain ⟨_, ⟨y, hy, vl⟩⟩ :=
          ih (k - j) (by omega) (by omega) (by omega) v (Finset.mem_union_right _ hv)
        exact ⟨y, hy, hlast_uv.trans vl⟩

private lemma fimmel_head_of_mem_left {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ}
    (F : FimmelPartition α n) (hk1 : 1 ≤ k) (hkn : k < n) {u : List α} (hu : u ∈ F.left k) :
    ∃ x : α, [x] ∈ F.left 1 ∧ u.head? = some x := by
  by_cases hk : k = 1
  · subst hk; obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (F.length_of_mem_left hu)
    exact ⟨x, hu, rfl⟩
  · exact (fimmel_ends_and_starts F k (by omega) hkn u (Finset.mem_union_left _ hu)).1

private lemma fimmel_last_of_mem_right {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ}
    (F : FimmelPartition α n) (hk1 : 1 ≤ k) (hkn : k < n) {v : List α} (hv : v ∈ F.right k) :
    ∃ y : α, [y] ∈ F.right 1 ∧ v.getLast? = some y := by
  by_cases hk : k = 1
  · subst hk; obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (F.length_of_mem_right hv)
    exact ⟨y, hv, rfl⟩
  · exact (fimmel_ends_and_starts F k (by omega) hkn v (Finset.mem_union_right _ hv)).2

/-- Recursive run-length-limited partition data over finite alphabet `α` with block length
`n ≥ 3` and maximum run length `1 ≤ l < n - 1`. -/
@[ext]
structure RLLPartition (α : Type*) [Fintype α] [DecidableEq α] (n l : ℕ) where
  /-- Block length is at least `3`. -/
  three_le_n : 3 ≤ n
  /-- Run-length bound is at least `1`. -/
  one_le_l : 1 ≤ l
  /-- Run-length bound satisfies `l < n - 1`. -/
  l_lt_sub_one : l < n - 1
  /-- Left prefix set `L_i` at length `i`. -/
  left : ℕ → Finset (List α)
  /-- Right suffix set `R_i` at length `i`. -/
  right : ℕ → Finset (List α)
  /-- `L_1` is nonempty. -/
  left_one_nonempty : (left 1).Nonempty
  /-- `R_1` is nonempty. -/
  right_one_nonempty : (right 1).Nonempty
  /-- `(L_1, R_1)` is disjoint. -/
  disjoint_one : Disjoint (left 1) (right 1)
  /-- `L_1 ∪ R_1` equals all length-1 words over `α`. -/
  union_one : left 1 ∪ right 1 = List.wordsOfLength α 1
  /-- For `2 ≤ i < n`, `(L_i, R_i)` is disjoint. -/
  disjoint_step : ∀ {i : ℕ}, 2 ≤ i → i < n → Disjoint (left i) (right i)
  /-- For `2 ≤ i < n`, `L_i ∪ R_i` equals `rllLevelUnion left right l i`. -/
  union_step : ∀ {i : ℕ}, 2 ≤ i → i < n → left i ∪ right i = rllLevelUnion left right l i
  /-- Outside `[1, n - 1]`, both `L_i` and `R_i` are empty. -/
  outside_empty : ∀ {i : ℕ}, (i = 0 ∨ n ≤ i) → left i = ∅ ∧ right i = ∅

namespace RLLPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ} (P : RLLPartition α n l)

/-- The run-length restricted code `C = X_n ∪ Y_n ∪ ⋃_{j=2}^{n-2} L_j R_{n-j}` generated by
`P`. -/
def code : Finset (List α) :=
  rllLeftStep P.left P.right l n ∪ rllRightStep P.left P.right l n ∪
    (Finset.Icc 2 (n - 2)).biUnion fun j ↦ wordMul (P.left j) (P.right (n - j))

lemma code_def :
    P.code =
      rllLeftStep P.left P.right l n ∪ rllRightStep P.left P.right l n ∪
        (Finset.Icc 2 (n - 2)).biUnion fun j ↦ wordMul (P.left j) (P.right (n - j)) := by rfl

lemma code_eq_rllLevelUnion : P.code = rllLevelUnion P.left P.right l n := by
  have := P.l_lt_sub_one
  rw [code_def, rllLevelUnion_of_gt P.left P.right (by omega)]

private def extRight : ℕ → Finset (List α)
  | 0 => ∅
  | 1 => P.right 1
  | k + 2 =>
      if n ≤ k + 2 then ∅
      else ((Finset.Icc 1 (k + 1)).attach.biUnion fun j ↦
        wordMul (P.left j.1) (extRight (k + 2 - j.1))) \ P.left (k + 2)
termination_by i => i
decreasing_by
  have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1; omega

private lemma extRight_zero : P.extRight 0 = ∅ := by simp [extRight]
private lemma extRight_one : P.extRight 1 = P.right 1 := by simp [extRight]

private lemma extRight_of_ge {i : ℕ} (hi : n ≤ i) : P.extRight i = ∅ := by
  have hn3 := P.three_le_n
  match i with | 0 | 1 => omega | k + 2 => simp [extRight, hi]

private lemma extRight_step {i : ℕ} (hi2 : 2 ≤ i) (hin : i < n) :
    P.extRight i =
      ((Finset.Icc 1 (i - 1)).biUnion fun j ↦
        wordMul (P.left j) (P.extRight (i - j))) \ P.left i := by
  match i with
  | 0 | 1 => omega
  | k + 2 =>
    have hnot : ¬ (n ≤ k + 2) := by omega
    simp only [extRight, hnot, ↓reduceIte]; congr 1; ext w; simp

private lemma right_subset_extRight_and_left_subset :
    ∀ i : ℕ, P.right i ⊆ P.extRight i ∧
      (2 ≤ i → i < n →
        P.left i ⊆ (Finset.Icc 1 (i - 1)).biUnion fun j ↦
          wordMul (P.left j) (P.extRight (i - j))) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi0 : i = 0 ∨ n ≤ i
    · have hem := P.outside_empty hi0
      exact ⟨by simp [hem.2], fun h2 hlt ↦ by omega⟩
    · push Not at hi0; rcases hi0 with ⟨hi_pos, hi_lt⟩
      by_cases hi1 : i = 1
      · subst hi1; exact ⟨by simp [extRight_one], fun h2 _ ↦ by omega⟩
      · have hi2 : 2 ≤ i := by omega
        have hsub_union : P.left i ∪ P.right i ⊆
            (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (P.left j) (P.extRight (i - j)) := by
          rw [P.union_step hi2 hi_lt]
          refine (rllLevelUnion_subset_full P.left P.right l hi2).trans fun w hw ↦ ?_
          rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hmul⟩
          have hj_bounds := Finset.mem_Icc.mp hj
          exact Finset.mem_biUnion.mpr ⟨j, hj,
            wordMul_mono (Finset.Subset.refl _) (ih (i - j) (by omega)).1 hmul⟩
        refine ⟨?_, fun _ _ ↦ Finset.subset_union_left.trans hsub_union⟩
        rw [P.extRight_step hi2 hi_lt]
        exact fun w hw ↦ Finset.mem_sdiff.mpr ⟨hsub_union (Finset.mem_union_right _ hw),
          Finset.disjoint_right.mp (P.disjoint_step hi2 hi_lt) hw⟩

/-- Canonical completion of an `RLLPartition` to an unconstrained `FimmelPartition` containing
all prefix/suffix sets of `P`. -/
def toFimmelPartition : FimmelPartition α n where
  left := P.left
  right := P.extRight
  left_one_nonempty := P.left_one_nonempty
  right_one_nonempty := P.extRight_one.symm ▸ P.right_one_nonempty
  disjoint_one := P.extRight_one.symm ▸ P.disjoint_one
  union_one := P.extRight_one.symm ▸ P.union_one
  disjoint_step := fun hi2 hin ↦ by
    rw [P.extRight_step hi2 hin, Finset.disjoint_left]
    exact fun w hw hsd ↦ (Finset.mem_sdiff.mp hsd).2 hw
  union_step := fun hi2 hin ↦ by
    rw [P.extRight_step hi2 hin]
    exact Finset.union_sdiff_of_subset ((P.right_subset_extRight_and_left_subset _).2 hi2 hin)
  outside_empty := fun hi0 ↦ ⟨(P.outside_empty hi0).1,
    hi0.elim (fun h ↦ h ▸ P.extRight_zero) P.extRight_of_ge⟩

lemma length_of_mem_left {i : ℕ} {w : List α} (hw : w ∈ P.left i) : w.length = i :=
  P.toFimmelPartition.length_of_mem_left hw

lemma length_of_mem_right {i : ℕ} {w : List α} (hw : w ∈ P.right i) : w.length = i :=
  P.toFimmelPartition.length_of_mem_right ((P.right_subset_extRight_and_left_subset i).1 hw)

lemma code_subset_toFimmelPartition : P.code ⊆ P.toFimmelPartition.code := by
  have hn2 : 2 ≤ n := by have := P.three_le_n; omega
  rw [P.code_eq_rllLevelUnion]
  intro w hw
  rcases Finset.mem_biUnion.mp (rllLevelUnion_subset_full P.left P.right l hn2 hw)
    with ⟨j, hj, hmul⟩
  exact P.toFimmelPartition.mem_code_iff.mpr
    ⟨j, hj, wordMul_mono (Finset.Subset.refl _)
      (P.right_subset_extRight_and_left_subset (n - j)).1 hmul⟩

/-- Every code generated by `RLLPartition` is non-overlapping of block length `n`. -/
theorem code_isNonOverlapping : IsNonOverlapping n P.code :=
  P.toFimmelPartition.code_isNonOverlapping.subset P.code_subset_toFimmelPartition

end RLLPartition

lemma rllLevelUnion_mono {α : Type*} [DecidableEq α]
    {L₁ L₂ R₁ R₂ : ℕ → Finset (List α)} {l i : ℕ}
    (hL : ∀ j < i, L₁ j ⊆ L₂ j) (hR : ∀ j < i, R₁ j ⊆ R₂ j) :
    rllLevelUnion L₁ R₁ l i ⊆ rllLevelUnion L₂ R₂ l i := by
  rw [rllLevelUnion_def, rllLevelUnion_def]
  split_ifs with hle
  · intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hmul⟩
    have hjb := Finset.mem_Icc.mp hj
    exact Finset.mem_biUnion.mpr
      ⟨j, hj, wordMul_mono (hL j (by omega)) (hR (i - j) (by omega)) hmul⟩
  · have hi2 : 2 ≤ i := by omega
    intro w hw
    rcases Finset.mem_union.mp hw with hxy | hmid
    · rcases Finset.mem_union.mp hxy with hx | hy
      · rcases mem_rllLeftStep_iff.mp hx with ⟨u, hu, y, hyR, hrun, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_rllLeftStep_iff.mpr ⟨u, hL 1 (by omega) hu, y, hR (i - 1) (by omega) hyR,
            hrun, rfl⟩))
      · rcases mem_rllRightStep_iff.mp hy with ⟨y, hyL, v, hvR, hrun, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_rllRightStep_iff.mpr ⟨y, hL (i - 1) (by omega) hyL, v, hR 1 (by omega) hvR,
            hrun, rfl⟩))
    · rcases Finset.mem_biUnion.mp hmid with ⟨j, hj, hmul⟩
      have hjb := Finset.mem_Icc.mp hj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, hj, wordMul_mono (hL j (by omega)) (hR (i - j) (by omega)) hmul⟩)

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ}

private lemma filter_levelUnion_eq_rllLevelUnion (F : FimmelPartition α n) (hl : 1 ≤ l)
    {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (F.levelUnion m).filter (fun w ↦ ∀ a : α, List.HasMaxRun a l w) =
      rllLevelUnion
        (fun i ↦ (F.left i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w)
        (fun i ↦ (F.right i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w) l m := by
  let L' (i : ℕ) := (F.left i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w
  let R' (i : ℕ) := (F.right i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w
  change (F.levelUnion m).filter (fun w ↦ ∀ a : α, List.HasMaxRun a l w) = rllLevelUnion L' R' l m
  by_cases hml : m ≤ l + 1
  · rw [rllLevelUnion_of_le L' R' hml]; ext w
    simp only [Finset.mem_filter, F.mem_levelUnion_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_wordMul, L', R']
    constructor
    · rintro ⟨⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩, hrun⟩
      refine ⟨j, ⟨hj1, hj2⟩, u, ⟨hu, fun a ↦ (List.hasMaxRun_def a l u).mpr
        ((longestRun_le_append_left a u v).trans ((List.hasMaxRun_def a l _).mp (hrun a)))⟩,
        v, ⟨hv, fun a ↦ (List.hasMaxRun_def a l v).mpr
          ((longestRun_le_append_right a u v).trans ((List.hasMaxRun_def a l _).mp (hrun a)))⟩,
        rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, u, ⟨hu, _⟩, v, ⟨hv, _⟩, rfl⟩
      refine ⟨⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩, fun a ↦ ?_⟩
      rw [List.hasMaxRun_def]
      have hu_len : u.length = j := F.length_of_mem_left hu
      have hv_len : v.length = m - j := F.length_of_mem_right hv
      have hw_len : (u ++ v).length = m := by simp [hu_len, hv_len]; omega
      rcases lt_or_eq_of_le hml with hlt | heq
      · exact (List.longestRun_le_length a (u ++ v)).trans (by omega)
      · obtain ⟨x, hxL, uh⟩ := fimmel_head_of_mem_left F hj1 (by omega) hu
        obtain ⟨y, hyR, vl⟩ := fimmel_last_of_mem_right F (by omega) (by omega) hv
        have hxy : x ≠ y := fun hEq ↦ F.not_mem_left_and_right hxL (hEq ▸ hyR)
        have hle : (u ++ v).longestRun a ≤ l + 1 :=
          heq ▸ hw_len ▸ List.longestRun_le_length a (u ++ v)
        have hne : (u ++ v).longestRun a ≠ l + 1 := by
          intro hrun_eq
          have hrep : u ++ v = List.replicate (l + 1) a :=
            heq ▸ hw_len ▸ (longestRun_eq_length_iff a (u ++ v)).mp
              (hw_len.symm ▸ heq.symm ▸ hrun_eq)
          have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hh : (u ++ v).head? = some x := by
            cases u with | nil => exact absurd rfl hu_ne | cons _ _ => exact uh
          have hl_uv : (u ++ v).getLast? = some y :=
            (List.getLast?_append_of_ne_nil u hv_ne).trans vl
          have hh_rep : (u ++ v).head? = some a := by rw [hrep]; simp [List.replicate_succ]
          have hl_rep : (u ++ v).getLast? = some a := by
            rw [hrep, ← List.reverse_replicate, List.getLast?_reverse]; simp [List.replicate_succ]
          exact hxy (Option.some.inj (hh.symm.trans (hh_rep.trans (hl_rep.symm.trans hl_uv))))
        omega
  · have hm_ge : l + 2 ≤ m := by omega
    rw [rllLevelUnion_of_gt L' R' hm_ge]; ext w
    constructor
    · intro hw
      rcases Finset.mem_filter.mp hw with ⟨hwU, hrun⟩
      rcases F.mem_levelUnion_iff.mp hwU with ⟨j, hj, hmul⟩
      rw [Finset.mem_Icc] at hj
      rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
      have huL' : u ∈ L' j := Finset.mem_filter.mpr
        ⟨hu, fun a ↦ (List.hasMaxRun_def a l u).mpr
          ((longestRun_le_append_left a u v).trans ((List.hasMaxRun_def a l _).mp (hrun a)))⟩
      have hvR' : v ∈ R' (m - j) := Finset.mem_filter.mpr
        ⟨hv, fun a ↦ (List.hasMaxRun_def a l v).mpr
          ((longestRun_le_append_right a u v).trans ((List.hasMaxRun_def a l _).mp (hrun a)))⟩
      by_cases hj1 : j = 1
      · subst hj1
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_rllLeftStep_iff.mpr ⟨u, huL', v, hvR', fun x hx ↦ ?_, rfl⟩))
        subst hx
        have hrx := (List.hasMaxRun_def x l ([x] ++ v)).mp (hrun x)
        simp only [List.singleton_append, List.longestRun_cons, List.leadingRun_cons_self] at hrx
        omega
      · by_cases hjm1 : j = m - 1
        · subst hjm1
          have hsub1 : m - (m - 1) = 1 := by omega
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_rllRightStep_iff.mpr ⟨u, huL', v, hsub1 ▸ hvR', fun x hx ↦ ?_, rfl⟩))
          subst hx
          have hrx := (List.hasMaxRun_def x l (u ++ [x])).mp (hrun x)
          rw [longestRun_append] at hrx
          simp only [List.leadingRun_cons_self, List.leadingRun_nil] at hrx; omega
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mem_wordMul.mpr ⟨u, huL', v, hvR', rfl⟩⟩)
    · intro hw
      refine Finset.mem_filter.mpr ?_
      rcases Finset.mem_union.mp hw with hxy | hmid
      · rcases Finset.mem_union.mp hxy with hleft | hright
        · rcases mem_rllLeftStep_iff.mp hleft with ⟨u, huL', y, hyR', hlead, rfl⟩
          rcases Finset.mem_filter.mp huL' with ⟨hu, _⟩
          rcases Finset.mem_filter.mp hyR' with ⟨hyF, hy_rll⟩
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (F.length_of_mem_left hu)
          refine ⟨F.mem_levelUnion_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
            mem_wordMul.mpr ⟨[x], hu, y, hyF, rfl⟩⟩, fun a ↦ ?_⟩
          rw [List.hasMaxRun_def]
          have hy_a := (List.hasMaxRun_def a l y).mp (hy_rll a)
          by_cases hax : x = a
          · subst hax; have hlx := hlead x rfl
            simp only [List.singleton_append, List.longestRun_cons, List.leadingRun_cons_self]
            omega
          · simp only [List.singleton_append, List.longestRun_cons_of_ne hax]; exact hy_a
        · rcases mem_rllRightStep_iff.mp hright with ⟨y, hyL', v, hvR', htrail, rfl⟩
          rcases Finset.mem_filter.mp hyL' with ⟨hyF, hy_rll⟩
          rcases Finset.mem_filter.mp hvR' with ⟨hvF, _⟩
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (F.length_of_mem_right hvF)
          have hsub1 : m - (m - 1) = 1 := by omega
          refine ⟨F.mem_levelUnion_iff.mpr ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
            mem_wordMul.mpr ⟨y, hyF, [x], hsub1.symm ▸ hvF, rfl⟩⟩, fun a ↦ ?_⟩
          rw [List.hasMaxRun_def]
          have hy_a := (List.hasMaxRun_def a l y).mp (hy_rll a)
          by_cases hax : x = a
          · subst hax; have htx := htrail x rfl; rw [longestRun_append]
            simp only [List.longestRun_cons, List.longestRun_nil, List.leadingRun_cons_self,
              List.leadingRun_nil]; omega
          · rw [longestRun_append_of_head?_ne y (by simp [hax])]
            have hv0 : List.longestRun a [x] = 0 := by simp [List.longestRun_cons_of_ne hax]
            omega
      · rcases Finset.mem_biUnion.mp hmid with ⟨j, hj, hmul⟩
        rw [Finset.mem_Icc] at hj
        rcases mem_wordMul.mp hmul with ⟨u, huL', v, hvR', rfl⟩
        rcases Finset.mem_filter.mp huL' with ⟨hu, hu_rll⟩
        rcases Finset.mem_filter.mp hvR' with ⟨hv, hv_rll⟩
        obtain ⟨_, ⟨y, hyR, hulast⟩⟩ :=
          fimmel_ends_and_starts F j hj.1 (by omega) u (Finset.mem_union_left _ hu)
        obtain ⟨⟨x, hxL, vh⟩, _⟩ :=
          fimmel_ends_and_starts F (m - j) (by omega) (by omega) v (Finset.mem_union_right _ hv)
        have hxy : y ≠ x := fun hEq ↦ F.not_mem_left_and_right (hEq ▸ hxL) hyR
        refine ⟨F.mem_levelUnion_iff.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          mem_wordMul.mpr ⟨u, hu, v, hv, rfl⟩⟩, fun a ↦ ?_⟩
        rw [List.hasMaxRun_def]
        have hor' : u.getLast? ≠ some a ∨ v.head? ≠ some a := by
          rw [hulast, vh]; by_contra hboth; push Not at hboth
          exact hxy (Option.some.inj (hboth.1.trans hboth.2.symm))
        rw [longestRun_append_of_getLast?_ne_or_head?_ne hor']
        exact max_le ((List.hasMaxRun_def a l u).mp (hu_rll a))
          ((List.hasMaxRun_def a l v).mp (hv_rll a))

/-- Restricting every partition set `(F.left i, F.right i)` of a `FimmelPartition` to words with
maximum run length at most `l` yields a valid `RLLPartition α n l`. -/
def toRLLPartition (F : FimmelPartition α n) (hn : 3 ≤ n) (hl : 1 ≤ l) (hln : l < n - 1) :
    RLLPartition α n l where
  three_le_n := hn
  one_le_l := hl
  l_lt_sub_one := hln
  left i := (F.left i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w
  right i := (F.right i).filter fun w ↦ ∀ a : α, List.HasMaxRun a l w
  left_one_nonempty := by
    obtain ⟨w, hw⟩ := F.left_one_nonempty
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, fun a ↦ (List.hasMaxRun_def a l w).mpr
      ((List.longestRun_le_length a w).trans ((F.length_of_mem_left hw).trans_le hl))⟩⟩
  right_one_nonempty := by
    obtain ⟨w, hw⟩ := F.right_one_nonempty
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, fun a ↦ (List.hasMaxRun_def a l w).mpr
      ((List.longestRun_le_length a w).trans ((F.length_of_mem_right hw).trans_le hl))⟩⟩
  disjoint_one :=
    F.disjoint_one.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  union_one := by
    rw [Finset.filter_true_of_mem (fun w hw a ↦ (List.hasMaxRun_def a l w).mpr
          ((List.longestRun_le_length a w).trans ((F.length_of_mem_left hw).trans_le hl))),
      Finset.filter_true_of_mem (fun w hw a ↦ (List.hasMaxRun_def a l w).mpr
          ((List.longestRun_le_length a w).trans ((F.length_of_mem_right hw).trans_le hl))),
      F.union_one]
  disjoint_step := fun hi2 hin ↦
    (F.disjoint_step hi2 hin).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  union_step := fun hi2 hin ↦ by
    rw [← Finset.filter_union, F.union_step hi2 hin, ← F.levelUnion_def]
    exact F.filter_levelUnion_eq_rllLevelUnion hl hi2 hin.le
  outside_empty := fun hi0 ↦ by obtain ⟨hL, hR⟩ := F.outside_empty hi0; simp [hL, hR]

/-- The code generated by `F.toRLLPartition` equals the exact set of codewords in `F.code` whose
maximum run length does not exceed `l`. -/
theorem toRLLPartition_code_eq_filter (F : FimmelPartition α n) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (hln : l < n - 1) :
    (F.toRLLPartition hn hl hln).code =
      F.code.filter fun w ↦ ∀ a : α, List.HasMaxRun a l w := by
  rw [(F.toRLLPartition hn hl hln).code_eq_rllLevelUnion, F.code_def]
  exact (F.filter_levelUnion_eq_rllLevelUnion hl (by omega) le_rfl).symm

/-- Every `l`-run-restricted subcode `D ⊆ F.code` is contained in `(F.toRLLPartition ...).code`,
showing that the recursive partition construction extracts the largest `l`-run-restricted subcode
of `F.code`. -/
theorem subset_toRLLPartition_code (F : FimmelPartition α n) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (hln : l < n - 1) {D : Finset (List α)} (hsub : D ⊆ F.code)
    (hrun : ∀ w ∈ D, ∀ a : α, List.HasMaxRun a l w) :
    D ⊆ (F.toRLLPartition hn hl hln).code := by
  rw [F.toRLLPartition_code_eq_filter hn hl hln]
  exact fun w hw ↦ Finset.mem_filter.mpr ⟨hsub hw, hrun w hw⟩

end FimmelPartition

namespace RLLPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n l : ℕ} (P : RLLPartition α n l)

private lemma left_and_right_subset_toFimmel_toRLL :
    ∀ k < n,
      let Q := P.toFimmelPartition.toRLLPartition P.three_le_n P.one_le_l P.l_lt_sub_one
      P.left k ⊆ Q.left k ∧ P.right k ⊆ Q.right k := by
  let Q := P.toFimmelPartition.toRLLPartition P.three_le_n P.one_le_l P.l_lt_sub_one
  change ∀ k < n, P.left k ⊆ Q.left k ∧ P.right k ⊆ Q.right k
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkn
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · obtain ⟨hL0, hR0⟩ := P.outside_empty (Or.inl rfl); exact ⟨by simp [hL0], by simp [hR0]⟩
    · by_cases hk_eq1 : k = 1
      · subst hk_eq1
        exact ⟨fun w hw ↦ Finset.mem_filter.mpr ⟨hw, fun a ↦ (List.hasMaxRun_def a l w).mpr
            ((List.longestRun_le_length a w).trans
              ((P.length_of_mem_left hw).trans_le P.one_le_l))⟩,
          fun w hw ↦ Finset.mem_filter.mpr ⟨(P.right_subset_extRight_and_left_subset 1).1 hw,
            fun a ↦ (List.hasMaxRun_def a l w).mpr ((List.longestRun_le_length a w).trans
              ((P.length_of_mem_right hw).trans_le P.one_le_l))⟩⟩
      · have hk2 : 2 ≤ k := by omega
        have hsub_u : P.left k ∪ P.right k ⊆ Q.left k ∪ Q.right k := by
          rw [P.union_step hk2 hkn, Q.union_step hk2 hkn]
          exact rllLevelUnion_mono (fun j hj ↦ (ih j hj (by omega)).1)
            (fun j hj ↦ (ih j hj (by omega)).2)
        have hrun_of : ∀ {w : List α}, w ∈ Q.left k ∪ Q.right k →
            ∀ a : α, List.HasMaxRun a l w := fun hw ↦ (Finset.mem_union.mp hw).elim
          (fun h ↦ (Finset.mem_filter.mp h).2) (fun h ↦ (Finset.mem_filter.mp h).2)
        exact ⟨fun w hw ↦ Finset.mem_filter.mpr
            ⟨hw, hrun_of (hsub_u (Finset.mem_union_left _ hw))⟩,
          fun w hw ↦ Finset.mem_filter.mpr ⟨(P.right_subset_extRight_and_left_subset k).1 hw,
            hrun_of (hsub_u (Finset.mem_union_right _ hw))⟩⟩

/-- Every codeword in `P.code` satisfies `List.HasMaxRun a l w` for every symbol `a : α`. -/
theorem code_hasMaxRun : ∀ w ∈ P.code, ∀ a : α, List.HasMaxRun a l w := by
  let Q := P.toFimmelPartition.toRLLPartition P.three_le_n P.one_le_l P.l_lt_sub_one
  have hsub : P.code ⊆ Q.code := by
    rw [P.code_eq_rllLevelUnion, Q.code_eq_rllLevelUnion]
    exact rllLevelUnion_mono (fun j hj ↦ (P.left_and_right_subset_toFimmel_toRLL j hj).1)
      (fun j hj ↦ (P.left_and_right_subset_toFimmel_toRLL j hj).2)
  intro w hw; have hwQ := hsub hw
  rw [P.toFimmelPartition.toRLLPartition_code_eq_filter] at hwQ
  exact (Finset.mem_filter.mp hwQ).2

end RLLPartition

/-! ### Non-vacuity witness for `RLLPartition` -/

/-- Explicit `FimmelPartition` over `Bool` of block length `5` whose `2`-run-restricted pruning
retains `[false, true, false, true, true]` while discarding `[false, false, true, true, true]`. -/
def fimmelBoolFive : FimmelPartition Bool 5 where
  left | 1 => {[false]} | 2 => {[false, true]} | 4 => {[false, false, true, true]} | _ => ∅
  right | 1 => {[true]} | 3 => {[false, true, true]} | _ => ∅
  left_one_nonempty := ⟨[false], by simp⟩
  right_one_nonempty := ⟨[true], by simp⟩
  disjoint_one := by decide
  union_one := by
    ext w; simp only [Finset.mem_union, Finset.mem_singleton, List.mem_wordsOfLength]
    refine ⟨by rintro (rfl | rfl) <;> rfl, fun hw ↦ ?_⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw; cases b <;> simp
  disjoint_step := by intro i hi2 hin; interval_cases i <;> decide
  union_step := by intro i hi2 hin; interval_cases i <;> simp only [wordMul_def] <;> decide
  outside_empty := by rintro (_ | _ | _ | _ | _ | i) h <;> simp at h ⊢

theorem fimmelBoolFive_code_eq :
    fimmelBoolFive.code =
      {[false, true, false, true, true], [false, false, true, true, true]} := by
  simp only [FimmelPartition.code_def, FimmelPartition.levelUnion_def, fimmelBoolFive,
    wordMul_def]; decide

/-- Concrete `RLLPartition Bool 5 2` witness demonstrating non-vacuous `2`-run-restricted code
generation and strict pruning relative to `fimmelBoolFive`. -/
def rllPartitionBoolWitness : RLLPartition Bool 5 2 :=
  fimmelBoolFive.toRLLPartition (by decide) (by decide) (by decide)

/-- Verification that `rllPartitionBoolWitness` generates the nonempty non-overlapping `2`-RLL
code `{[false, true, false, true, true]}` as a strict subset of `fimmelBoolFive.code`. -/
theorem rllPartitionBoolWitness_spec :
    rllPartitionBoolWitness.code = {[false, true, false, true, true]} ∧
      fimmelBoolFive.code =
        {[false, true, false, true, true], [false, false, true, true, true]} ∧
      IsNonOverlapping 5 rllPartitionBoolWitness.code ∧
      (∀ w ∈ rllPartitionBoolWitness.code, ∀ a : Bool, List.HasMaxRun a 2 w) := by
  have hf := fimmelBoolFive_code_eq
  have hrll : rllPartitionBoolWitness.code = {[false, true, false, true, true]} := by
    rw [rllPartitionBoolWitness, fimmelBoolFive.toRLLPartition_code_eq_filter, hf]; decide
  exact ⟨hrll, hf, rllPartitionBoolWitness.code_isNonOverlapping,
    rllPartitionBoolWitness.code_hasMaxRun⟩

end Papers.arxiv_2410_18458
