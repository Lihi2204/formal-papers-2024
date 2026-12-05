module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.Combinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rightmost LZ77 Parsing and Reverse-Indexed Right Closed Repeats

This module defines the greedy rightmost LZ77 parsing (`main.tex:357`) and establishes the
combinatorial reduction of substring rightmost LZ77 queries to reverse-indexed lists of right closed
repeats (`main.tex:367-369`), used by `Papers.arxiv_2410_00209.SubstringLZ77`.

## Main definitions

* `Papers.arxiv_2410_00209.LZ77Phrase`: a phrase of an LZ77 parsing (`.lit c` or `.copy len src`).
* `Papers.arxiv_2410_00209.decodeLZ77`: decodes a list of LZ77 phrases (handling self-overlapping
  copies).
* `Papers.arxiv_2410_00209.rightmostLZ77Step`, `Papers.arxiv_2410_00209.rightmostLZ77`: the
  canonical greedy rightmost LZ77 parsing of a string (`main.tex:357`).
* `Papers.arxiv_2410_00209.rightClosedRepeatsWithNext`: for each position `p`, the list of all
  right closed repeats `(q, t)` whose next occurrence is `p`, ordered by increasing length `t` and
  strictly decreasing starting position `q` (`main.tex:367`).

## Main results

* `Papers.arxiv_2410_00209.decodeLZ77_rightmostLZ77`: decoding `rightmostLZ77 w` recovers `w`.
* `Papers.arxiv_2410_00209.rightClosedRepeatsWithNext_order`: for each `p`, `t₁ < ⋯ < t_k` and
  `q₁ > ⋯ > q_k` (`main.tex:367`).
* `Papers.arxiv_2410_00209.sum_length_rightClosedRepeatsWithNext`: total size across all `p`
  equals `(rightClosedRepeats s).card ≤ 2 * n * Nat.log 2 n`.
* `Papers.arxiv_2410_00209.rightmostLZ77Step_via_rightClosedRepeatsWithNext`: exact reduction of
  each rightmost LZ77 phrase of `substring s i ℓ` to `rightClosedRepeatsWithNext s p`
  (`main.tex:369`).
-/

public section

namespace Papers.arxiv_2410_00209

open scoped BigOperators

/-! ## Rightmost LZ77 Parsing (`main.tex:357`) -/

/-- A phrase in an LZ77 parsing (`main.tex:357`): either a fresh letter `.lit c` (length `1`) or
a copy `.copy len src` of length `len ≥ 1` referring to a previous starting position `src`. -/
inductive LZ77Phrase (α : Type) where
  | lit (c : α)
  | copy (len src : ℕ)
  deriving DecidableEq, Repr

namespace LZ77Phrase

/-- Length (number of characters emitted) of an LZ77 phrase. -/
@[expose] def length {α : Type} : LZ77Phrase α → ℕ
  | .lit _ => 1
  | .copy len _ => len

@[simp] theorem length_lit {α : Type} (c : α) : (LZ77Phrase.lit c).length = 1 := rfl

@[simp] theorem length_copy {α : Type} (len src : ℕ) :
    (LZ77Phrase.copy len src : LZ77Phrase α).length = len := rfl

end LZ77Phrase

/-- Decode a possibly self-overlapping copy of length `k` starting from `src` into accumulator
`acc`. -/
@[expose] def decodeCopy {α : Type} : List α → ℕ → ℕ → Option (List α)
  | acc, _, 0 => some acc
  | acc, src, k + 1 =>
    match acc[src]? with
    | some c => decodeCopy (acc ++ [c]) (src + 1) k
    | none => none

/-- Decode a list of LZ77 phrases starting from already-decoded prefix `acc`. -/
@[expose] def decodeLZ77Aux {α : Type} : List α → List (LZ77Phrase α) → Option (List α)
  | acc, [] => some acc
  | acc, .lit c :: rest => decodeLZ77Aux (acc ++ [c]) rest
  | acc, .copy len src :: rest =>
    if 1 ≤ len ∧ src < acc.length then
      match decodeCopy acc src len with
      | some acc' => decodeLZ77Aux acc' rest
      | none => none
    else
      none

/-- Decode an LZ77 parsing into its represented string. -/
@[expose] def decodeLZ77 {α : Type} (phrases : List (LZ77Phrase α)) : Option (List α) :=
  decodeLZ77Aux [] phrases

theorem occursAt_substring_self_iff {α : Type} {s : List α} {pos t q : ℕ}
    (hpos : pos + t ≤ s.length) :
    OccursAt s (substring s pos t) q ↔ q + t ≤ s.length ∧ substring s q t = substring s pos t := by
  rw [occursAt_iff, length_substring_of_le hpos]

/-- One greedy rightmost LZ77 phrase starting at offset `pos < w.length` in `w` (`main.tex:357`).
-/
@[expose] def rightmostLZ77Step {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos < w.length) : LZ77Phrase α :=
  let lens := (Finset.Icc 1 (w.length - pos)).filter fun t =>
    ∃ q ∈ Finset.range pos, OccursAt w (substring w pos t) q
  if hne : lens.Nonempty then
    let t := lens.max' hne
    let srcs := (Finset.range pos).filter fun q => OccursAt w (substring w pos t) q
    have hsrcs : srcs.Nonempty := by
      have ht := Finset.max'_mem lens hne
      obtain ⟨q, hq, hocc⟩ := (Finset.mem_filter.mp ht).2
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hocc⟩⟩
    .copy t (srcs.max' hsrcs)
  else
    .lit (w[pos]'hpos)

theorem rightmostLZ77Step_length_pos {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos < w.length) :
    1 ≤ (rightmostLZ77Step w pos hpos).length := by
  unfold rightmostLZ77Step
  dsimp only
  split_ifs with hne
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).1
  · exact le_rfl

theorem rightmostLZ77Step_add_le {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos < w.length) :
    pos + (rightmostLZ77Step w pos hpos).length ≤ w.length := by
  unfold rightmostLZ77Step
  dsimp only
  split_ifs with hne
  · have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).2
    simp only [LZ77Phrase.length]; omega
  · simp [LZ77Phrase.length]; omega

/-- Characterization of when `rightmostLZ77Step` emits a literal `.lit c`. -/
theorem rightmostLZ77Step_lit_iff {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos < w.length) (c : α) :
    rightmostLZ77Step w pos hpos = .lit c ↔
      c = w[pos]'hpos ∧ ∀ q (hq : q < pos), w[q]'(lt_trans hq hpos) ≠ w[pos]'hpos := by
  unfold rightmostLZ77Step
  dsimp only
  split_ifs with hne
  · constructor
    · intro h; cases h
    · rintro ⟨_, hno⟩
      exfalso
      obtain ⟨t, ht⟩ := hne
      obtain ⟨htIcc, q, hq, hocc⟩ := Finset.mem_filter.mp ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htIcc).1
      have htle : pos + t ≤ w.length := by have := (Finset.mem_Icc.mp htIcc).2; omega
      have hqlt : q < pos := Finset.mem_range.mp hq
      obtain ⟨hqle, hsub⟩ := (occursAt_substring_self_iff htle).mp hocc
      rw [substring_eq_iff hqle htle] at hsub
      exact hno q hqlt (by simpa using hsub 0 (by omega))
  · constructor
    · intro h
      have hc : c = w[pos]'hpos := by injection h with heq; exact heq.symm
      refine ⟨hc, fun q hq heq => hne ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_rfl, by omega⟩, q, Finset.mem_range.mpr hq, ?_⟩⟩⟩
      rw [occursAt_substring_self_iff (by omega)]
      refine ⟨by omega, ?_⟩
      rw [substring_eq_iff (by omega) (by omega)]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simpa using heq
    · rintro ⟨rfl, _⟩; rfl

/-- Characterization of when `rightmostLZ77Step` emits a rightmost copy `.copy t q`. -/
theorem rightmostLZ77Step_copy_iff {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos < w.length) (t q : ℕ) :
    rightmostLZ77Step w pos hpos = .copy t q ↔
      1 ≤ t ∧ pos + t ≤ w.length ∧ q < pos ∧ OccursAt w (substring w pos t) q ∧
        (∀ t', pos + t' ≤ w.length → (∃ q' < pos, OccursAt w (substring w pos t') q') → t' ≤ t) ∧
        (∀ q' < pos, OccursAt w (substring w pos t) q' → q' ≤ q) := by
  unfold rightmostLZ77Step
  dsimp only
  set lens := (Finset.Icc 1 (w.length - pos)).filter fun t' =>
    ∃ q' ∈ Finset.range pos, OccursAt w (substring w pos t') q'
  split_ifs with hne
  · set tMax := lens.max' hne
    set srcs := (Finset.range pos).filter fun q' => OccursAt w (substring w pos tMax) q'
    have hsrcs : srcs.Nonempty := by
      obtain ⟨q', hq', hocc⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens hne)).2
      exact ⟨q', Finset.mem_filter.mpr ⟨hq', hocc⟩⟩
    set qMax := srcs.max' hsrcs
    have htIcc := (Finset.mem_filter.mp (Finset.max'_mem lens hne)).1
    have hqMem := Finset.mem_filter.mp (Finset.max'_mem srcs hsrcs)
    constructor
    · intro h
      have hteq : tMax = t := by injection h
      have hqeq : qMax = q := by injection h
      rw [← hteq, ← hqeq]
      refine ⟨(Finset.mem_Icc.mp htIcc).1, by have := (Finset.mem_Icc.mp htIcc).2; omega,
        Finset.mem_range.mp hqMem.1, hqMem.2, ?_, ?_⟩
      · intro t' ht' ⟨q', hq', hocc'⟩
        rcases Nat.eq_zero_or_pos t' with rfl | ht'pos
        · exact Nat.zero_le _
        · exact Finset.le_max' lens t' (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨ht'pos, by omega⟩, q', Finset.mem_range.mpr hq', hocc'⟩)
      · intro q' hq' hocc'
        exact Finset.le_max' srcs q' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq', hocc'⟩)
    · rintro ⟨ht1, htle, hqlt, hocc, hmaxT, hmaxQ⟩
      have ht_mem : t ∈ lens := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩, q, Finset.mem_range.mpr hqlt, hocc⟩
      have hteq : tMax = t := le_antisymm
        (hmaxT tMax (by have := (Finset.mem_Icc.mp htIcc).2; omega)
          ⟨qMax, Finset.mem_range.mp hqMem.1, hqMem.2⟩)
        (Finset.le_max' lens t ht_mem)
      have hqeq : qMax = q := by
        have hq_mem : q ∈ srcs := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hqlt, hteq ▸ hocc⟩
        exact le_antisymm
          (hmaxQ qMax (Finset.mem_range.mp hqMem.1) (hteq ▸ hqMem.2))
          (Finset.le_max' srcs q hq_mem)
      exact congrArg₂ LZ77Phrase.copy hteq hqeq
  · constructor
    · intro h; cases h
    · rintro ⟨ht1, htle, hqlt, hocc, _, _⟩
      exact absurd ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩, q, Finset.mem_range.mpr hqlt, hocc⟩⟩ hne

/-- Rightmost LZ77 parsing of the suffix of `w` starting at `pos` (`main.tex:357`). -/
@[expose] def rightmostLZ77From {α : Type} [DecidableEq α] (w : List α) (pos : ℕ) :
    List (LZ77Phrase α) :=
  if h : pos < w.length then
    let ph := rightmostLZ77Step w pos h
    ph :: rightmostLZ77From w (pos + ph.length)
  else
    []
termination_by w.length - pos
decreasing_by
  have := rightmostLZ77Step_length_pos w pos h
  omega

/-- The rightmost LZ77 parsing of a string `w` (`main.tex:357`). -/
@[expose] def rightmostLZ77 {α : Type} [DecidableEq α] (w : List α) : List (LZ77Phrase α) :=
  rightmostLZ77From w 0

/-- Recurrence for `rightmostLZ77From` at an in-bounds position `pos < w.length`. -/
theorem rightmostLZ77From_of_lt {α : Type} [DecidableEq α] {w : List α} {pos : ℕ}
    (h : pos < w.length) :
    rightmostLZ77From w pos =
      let ph := rightmostLZ77Step w pos h
      ph :: rightmostLZ77From w (pos + ph.length) := by
  rw [rightmostLZ77From]
  simp only [h, ↓reduceDIte]

/-- Base case of `rightmostLZ77From` once `pos` reaches the end of `w`. -/
theorem rightmostLZ77From_of_ge {α : Type} [DecidableEq α] {w : List α} {pos : ℕ}
    (h : w.length ≤ pos) :
    rightmostLZ77From w pos = [] := by
  rw [rightmostLZ77From]
  have hnot : ¬ (pos < w.length) := Nat.not_lt.mpr h
  simp only [hnot, ↓reduceDIte]

/-- Starting `rightmostLZ77From` at position `0` gives `rightmostLZ77`. -/
@[simp] theorem rightmostLZ77From_zero {α : Type} [DecidableEq α] (w : List α) :
    rightmostLZ77From w 0 = rightmostLZ77 w := rfl

private theorem decodeCopy_take_eq {α : Type} {w : List α} {pos src t : ℕ}
    (ht : pos + t ≤ w.length) (hsrc : src < pos)
    (hocc : OccursAt w (substring w pos t) src) :
    decodeCopy (w.take pos) src t = some (w.take (pos + t)) := by
  induction t generalizing pos src with
  | zero => simp [decodeCopy]
  | succ k ih =>
    have hpos : pos < w.length := by omega
    have hsrclt : src < (w.take pos).length := by rw [List.length_take]; omega
    obtain ⟨hsrc_le, hsub⟩ := (occursAt_substring_self_iff ht).mp hocc
    rw [substring_eq_iff hsrc_le ht] at hsub
    have hget : (w.take pos)[src]? = some (w[pos]'hpos) := by
      rw [List.getElem?_eq_getElem hsrclt, List.getElem_take]
      have h0 := hsub 0 (by omega)
      simpa using congrArg some h0
    simp only [decodeCopy, hget]
    have htake : w.take pos ++ [w[pos]'hpos] = w.take (pos + 1) := by
      rw [List.take_succ_eq_append_getElem hpos]
    rw [htake]
    have hocc' : OccursAt w (substring w (pos + 1) k) (src + 1) := by
      rw [occursAt_substring_self_iff (by omega)]
      refine ⟨by omega, ?_⟩
      rw [substring_eq_iff (by omega) (by omega)]
      intro j hj
      have := hsub (j + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have := ih (pos := pos + 1) (src := src + 1) (by omega) (by omega) hocc'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Decoding `rightmostLZ77From w pos` starting from `w.take pos` recovers `w`. -/
theorem decodeLZ77Aux_rightmostLZ77From {α : Type} [DecidableEq α] (w : List α) (pos : ℕ)
    (hpos : pos ≤ w.length) :
    decodeLZ77Aux (w.take pos) (rightmostLZ77From w pos) = some w := by
  unfold rightmostLZ77From
  split_ifs with hlt
  · set ph := rightmostLZ77Step w pos hlt
    have hlen_pos := rightmostLZ77Step_length_pos w pos hlt
    have hadd_le := rightmostLZ77Step_add_le w pos hlt
    cases hph : ph with
    | lit c =>
      have hc : c = w[pos]'hlt := ((rightmostLZ77Step_lit_iff w pos hlt c).mp hph).1
      subst hc
      simp only [decodeLZ77Aux, LZ77Phrase.length]
      rw [← List.take_succ_eq_append_getElem hlt]
      exact decodeLZ77Aux_rightmostLZ77From w (pos + 1) (by omega)
    | copy t q =>
      obtain ⟨ht1, htle, hqlt, hocc, _, _⟩ := (rightmostLZ77Step_copy_iff w pos hlt t q).mp hph
      have hcond : 1 ≤ t ∧ q < (w.take pos).length := by rw [List.length_take]; omega
      simp only [decodeLZ77Aux, hcond, and_self, ↓reduceIte, LZ77Phrase.length]
      rw [decodeCopy_take_eq htle hqlt hocc]
      exact decodeLZ77Aux_rightmostLZ77From w (pos + t) htle
  · have heq : pos = w.length := by omega
    subst heq
    simp [decodeLZ77Aux]
termination_by w.length - pos

/-- Decoding `rightmostLZ77 w` recovers the exact string `w` (`main.tex:357`). -/
theorem decodeLZ77_rightmostLZ77 {α : Type} [DecidableEq α] (w : List α) :
    decodeLZ77 (rightmostLZ77 w) = some w := by
  simpa [decodeLZ77] using decodeLZ77Aux_rightmostLZ77From w 0 (Nat.zero_le _)

/-! ## Reverse-Indexed Right Closed Repeats at Next Occurrence `p` (`main.tex:367`) -/

/-- Uniqueness of starting position `q` for a fixed next occurrence `p` and length `t`: two
distinct occurrences before `p` cannot both have next occurrence `p`. -/
theorem isNextOcc_unique_left {α : Type} {s : List α} {q₁ q₂ t p : ℕ}
    (h₁ : IsNextOcc s q₁ t p) (h₂ : IsNextOcc s q₂ t p) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exfalso
    exact h₁.minimal hlt h₂.lt (h₂.sub_eq.symm.trans h₁.sub_eq)
  · exact heq
  · exfalso
    exact h₂.minimal hgt h₁.lt (h₁.sub_eq.symm.trans h₂.sub_eq)

/-- Anti-monotonicity of starting positions for right closed repeats sharing next occurrence `p`
(`main.tex:367`): if `t₁ < t₂` then `q₂ < q₁`. -/
theorem rightClosedRepeat_sameNext_anti {α : Type} {s : List α} {q₁ q₂ t₁ t₂ p : ℕ}
    (hR₁ : IsRightClosedRepeat s q₁ t₁) (hN₁ : IsNextOcc s q₁ t₁ p)
    (hN₂ : IsNextOcc s q₂ t₂ p) (ht : t₁ < t₂) : q₂ < q₁ := by
  have hsub_t₁ : substring s q₂ t₁ = substring s q₁ t₁ := by
    have h2 : substring s p t₁ = substring s q₂ t₁ :=
      substring_eq_of_le (le_of_lt ht) hN₂.sub_eq
    exact h2.symm.trans hN₁.sub_eq
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
  · obtain ⟨p', hp', hneq⟩ := hR₁
    obtain rfl := hN₁.unique hp'
    have hq2_lt : q₁ + t₁ < s.length := by have := hN₂.left_add_lt; omega
    have hp_lt : p + t₁ < s.length := by have := hN₂.add_le; omega
    have hchar := (substring_eq_iff (by have := hN₂.add_le; omega)
      (by have := hN₂.left_add_lt; omega)).mp hN₂.sub_eq t₁ ht
    apply hneq
    rw [List.getElem?_eq_getElem hq2_lt, List.getElem?_eq_getElem hp_lt]
    exact congrArg some hchar.symm
  · exact hN₁.minimal hlt hN₂.lt hsub_t₁

private theorem nextOcc?_rightClosed_iff {α : Type} [DecidableEq α] {s : List α} {q t p : ℕ} :
    (nextOcc? s q t = some p ∧ s[q + t]? ≠ s[p + t]?) ↔
      IsRightClosedRepeat s q t ∧ IsNextOcc s q t p := by
  rw [nextOcc?_eq_some_iff]
  constructor
  · rintro ⟨hN, hne⟩; exact ⟨⟨p, hN, hne⟩, hN⟩
  · rintro ⟨⟨p', hp', hne⟩, hN⟩
    obtain rfl := hN.unique hp'
    exact ⟨hN, hne⟩

/-- List of all right closed repeats `(q, t)` whose next occurrence is `p`, sorted by increasing
length `t₁ < ⋯ < t_k` (`main.tex:367`). -/
def rightClosedRepeatsWithNext {α : Type} [DecidableEq α] (s : List α) (p : ℕ) :
    List (ℕ × ℕ) :=
  (List.range' 1 (s.length - p)).filterMap fun t =>
    let qs := (List.range p).filter fun q =>
      decide (nextOcc? s q t = some p ∧ s[q + t]? ≠ s[p + t]?)
    match qs.head? with
    | some q => some (q, t)
    | none => none

/-- Exact membership characterization of `rightClosedRepeatsWithNext s p`. -/
theorem mem_rightClosedRepeatsWithNext_iff {α : Type} [DecidableEq α] (s : List α) (p q t : ℕ) :
    (q, t) ∈ rightClosedRepeatsWithNext s p ↔
      IsRightClosedRepeat s q t ∧ IsNextOcc s q t p := by
  unfold rightClosedRepeatsWithNext
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t', _, hopt⟩
    dsimp only at hopt
    cases hhead : ((List.range p).filter fun q' =>
        decide (nextOcc? s q' t' = some p ∧ s[q' + t']? ≠ s[p + t']?)).head? with
    | none => rw [hhead] at hopt; cases hopt
    | some q' =>
      rw [hhead] at hopt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hopt)
      have hmem := List.mem_of_head? hhead
      exact nextOcc?_rightClosed_iff.mp (by simpa using (List.mem_filter.mp hmem).2)
  · rintro ⟨hR, hN⟩
    have ht_mem : t ∈ List.range' 1 (s.length - p) := by
      have := hN.pos_len; have := hN.add_le
      exact List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩
    refine ⟨t, ht_mem, ?_⟩
    dsimp only
    set qs := (List.range p).filter fun q' =>
      decide (nextOcc? s q' t = some p ∧ s[q' + t]? ≠ s[p + t]?)
    have hcond := nextOcc?_rightClosed_iff.mpr ⟨hR, hN⟩
    have hq_mem : q ∈ qs :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hN.lt, decide_eq_true hcond⟩
    cases hhead : qs.head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hq_mem)
    | some q' =>
      have hq'_mem := List.mem_of_head? hhead
      have hq'_prop : IsRightClosedRepeat s q' t ∧ IsNextOcc s q' t p :=
        nextOcc?_rightClosed_iff.mp (by simpa using (List.mem_filter.mp hq'_mem).2)
      have heq : q' = q := isNextOcc_unique_left hq'_prop.2 hN
      subst heq
      rfl

/-- Strict monotonicity of lengths (`t₁ < ⋯ < t_k`) and strict anti-monotonicity of starting
positions (`q₁ > ⋯ > q_k`) in `rightClosedRepeatsWithNext s p` (`main.tex:367`). -/
theorem rightClosedRepeatsWithNext_order {α : Type} [DecidableEq α] (s : List α) (p : ℕ) :
    ((rightClosedRepeatsWithNext s p).map Prod.snd).Pairwise (· < ·) ∧
      ((rightClosedRepeatsWithNext s p).map Prod.fst).Pairwise (· > ·) := by
  have hpw_pair : (rightClosedRepeatsWithNext s p).Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) := by
    have haux : ∀ (l : List ℕ), l.Pairwise (· < ·) →
        (l.filterMap fun t =>
          let qs := (List.range p).filter fun q =>
            decide (nextOcc? s q t = some p ∧ s[q + t]? ≠ s[p + t]?)
          match qs.head? with
          | some q => some (q, t)
          | none => none).Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.filterMap_cons]
        cases hhead : ((List.range p).filter fun q =>
            decide (nextOcc? s q t = some p ∧ s[q + t]? ≠ s[p + t]?)).head? with
        | none => exact ih hl.2
        | some q =>
          rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih hl.2⟩
          obtain ⟨t', ht', hopt⟩ := List.mem_filterMap.mp hb
          cases hhead' : ((List.range p).filter fun q' =>
              decide (nextOcc? s q' t' = some p ∧ s[q' + t']? ≠ s[p + t']?)).head? with
          | none => rw [hhead'] at hopt; cases hopt
          | some q' =>
            rw [hhead'] at hopt
            obtain rfl := Option.some.inj hopt
            have hlt : t < t' := hl.1 t' ht'
            have h1 := nextOcc?_rightClosed_iff.mp
              (by simpa using (List.mem_filter.mp (List.mem_of_head? hhead)).2)
            have h2 := nextOcc?_rightClosed_iff.mp
              (by simpa using (List.mem_filter.mp (List.mem_of_head? hhead')).2)
            exact ⟨hlt, rightClosedRepeat_sameNext_anti h1.1 h1.2 h2.2 hlt⟩
    exact haux _ (List.pairwise_lt_range' (s := 1) (n := s.length - p))
  constructor
  · rw [List.pairwise_map]
    exact hpw_pair.imp fun h => h.1
  · rw [List.pairwise_map]
    exact hpw_pair.imp fun h => h.2

/-- Total length of `rightClosedRepeatsWithNext s p` across all `p < s.length` equals
`(rightClosedRepeats s).card` (`≤ 2 * n * Nat.log 2 n` by Theorem 1). -/
theorem sum_length_rightClosedRepeatsWithNext {α : Type} [DecidableEq α] (s : List α) :
    ((List.range s.length).map fun p => (rightClosedRepeatsWithNext s p).length).sum =
      (rightClosedRepeats s).card := by
  have hsum_finset :
      ((List.range s.length).map fun p => (rightClosedRepeatsWithNext s p).length).sum =
      ∑ p ∈ Finset.range s.length, (rightClosedRepeatsWithNext s p).length := by
    rw [Finset.sum_range]
    have haux : ∀ m, ((List.range m).map fun p => (rightClosedRepeatsWithNext s p).length).sum =
        ∑ p : Fin m, (rightClosedRepeatsWithNext s p.1).length := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Fin.sum_univ_castSucc, ih]
        rfl
    exact haux s.length
  rw [hsum_finset]
  have hlen_card : ∀ p ∈ Finset.range s.length,
      (rightClosedRepeatsWithNext s p).length =
        ((rightClosedRepeats s).filter fun x => nextOcc s x.1 x.2 = p).card := by
    intro p _
    have hnodup : (rightClosedRepeatsWithNext s p).Nodup := by
      have hpw := (rightClosedRepeatsWithNext_order s p).1
      rw [List.pairwise_map] at hpw
      exact hpw.imp fun h heq => ne_of_lt h (congrArg Prod.snd heq)
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext ⟨q, t⟩
    simp only [List.mem_toFinset, mem_rightClosedRepeatsWithNext_iff, Finset.mem_filter,
      mem_rightClosedRepeats_iff]
    constructor
    · rintro ⟨hR, hN⟩
      exact ⟨hR, nextOcc_eq_of_isNextOcc hN⟩
    · rintro ⟨hR, hnext⟩
      have ⟨p', hp', _⟩ := hR
      have hp'eq : p' = p := by rw [← nextOcc_eq_of_isNextOcc hp']; exact hnext
      subst hp'eq
      exact ⟨hR, hp'⟩
  rw [Finset.sum_congr rfl hlen_card, ← Finset.card_biUnion]
  · congr 1
    ext ⟨q, t⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hmem, _⟩; exact hmem
    · intro hmem
      have hR := mem_rightClosedRepeats_iff.mp hmem
      obtain ⟨p, hp, _⟩ := hR
      have hplt : p < s.length := by have := hp.pos_len; have := hp.add_le; omega
      exact ⟨p, hplt, hmem, nextOcc_eq_of_isNextOcc hp⟩
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-! ## Key Combinatorial Reduction for Substring Rightmost LZ77 (`main.tex:369`) -/

private theorem occursAt_substring_iff {α : Type} {s : List α} {i ℓ pos t q₀ : ℕ}
    (hsub_le : i + ℓ ≤ s.length) (ht : pos + t ≤ ℓ) (hq₀ : q₀ + t ≤ ℓ) :
    OccursAt (substring s i ℓ) (substring (substring s i ℓ) pos t) q₀ ↔
      OccursAt s (substring s (i + pos) t) (i + q₀) := by
  have hlen : (substring s i ℓ).length = ℓ := length_substring_of_le hsub_le
  have hss : ∀ a b, a + b ≤ ℓ → substring (substring s i ℓ) a b = substring s (i + a) b := by
    intro a b hab
    apply List.ext_getElem
    · rw [length_substring_of_le (by rw [hlen]; omega), length_substring_of_le (by omega)]
    · intro k h1 h2
      rw [getElem_substring h1, getElem_substring, getElem_substring h2]
      congr 1; omega
  rw [occursAt_substring_self_iff (by rw [hlen]; omega),
    occursAt_substring_self_iff (by omega), hlen, hss pos t ht, hss q₀ t hq₀]
  constructor
  · rintro ⟨_, heq⟩; exact ⟨by omega, heq⟩
  · rintro ⟨_, heq⟩; exact ⟨by omega, heq⟩

/-- Exact characterization of one rightmost LZ77 phrase of `w = substring s i ℓ` at global
position `p` (`i ≤ p < i + ℓ`) via `rightClosedRepeatsWithNext s p` (`main.tex:369`). -/
theorem rightmostLZ77Step_via_rightClosedRepeatsWithNext {α : Type} [DecidableEq α]
    {s : List α} {i ℓ p : ℕ} (hsub_le : i + ℓ ≤ s.length) (hip : i ≤ p) (hp : p < i + ℓ) :
    let w := substring s i ℓ
    have hpos : p - i < w.length := by rw [length_substring_of_le hsub_le]; omega
    let ph := rightmostLZ77Step w (p - i) hpos
    let L := rightClosedRepeatsWithNext s p
    let rem := i + ℓ - p
    (∀ (qx tx : ℕ),
      (qx, tx) ∈ L ∧ i ≤ qx ∧ (∀ r ∈ L, i ≤ r.1 → qx ≤ r.1) →
      (tx ≤ rem → ph = .copy tx (qx - i)) ∧
      (rem < tx → ∀ (qy ty : ℕ),
        (qy, ty) ∈ L ∧ rem ≤ ty ∧ (∀ r ∈ L, rem ≤ r.2 → ty ≤ r.2) →
        ph = .copy rem (qy - i))) ∧
    ((∀ r ∈ L, r.1 < i) → ph = .lit (s[p]'(by omega))) := by
  intro w hpos ph L rem
  have hwlen : w.length = ℓ := length_substring_of_le hsub_le
  have hwp : w[p - i]'hpos = s[p]'(by omega) := by
    rw [getElem_substring]
    congr 1; omega
  have hanti : ∀ r₁ ∈ L, ∀ r₂ ∈ L, r₁.2 < r₂.2 → r₂.1 < r₁.1 := fun r₁ hr₁ r₂ hr₂ hlt => by
    have h1 := (mem_rightClosedRepeatsWithNext_iff s p r₁.1 r₁.2).mp hr₁
    have h2 := (mem_rightClosedRepeatsWithNext_iff s p r₂.1 r₂.2).mp hr₂
    exact rightClosedRepeat_sameNext_anti h1.1 h1.2 h2.2 hlt
  have hanti_le : ∀ r₁ ∈ L, ∀ r₂ ∈ L, r₁.1 ≤ r₂.1 → r₂.2 ≤ r₁.2 := fun r₁ hr₁ r₂ hr₂ hle => by
    by_contra hgt
    have := hanti r₁ hr₁ r₂ hr₂ (Nat.lt_of_not_le hgt)
    omega
  have hmono_q : ∀ r₁ ∈ L, ∀ r₂ ∈ L, r₁.2 ≤ r₂.2 → r₂.1 ≤ r₁.1 := fun r₁ hr₁ r₂ hr₂ hle => by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h1 := (mem_rightClosedRepeatsWithNext_iff s p r₁.1 r₁.2).mp hr₁
      have h2 := (mem_rightClosedRepeatsWithNext_iff s p r₂.1 r₂.2).mp hr₂
      rw [heq] at h1
      exact le_of_eq (isNextOcc_unique_left h2.2 h1.2)
    · exact le_of_lt (hanti r₁ hr₁ r₂ hr₂ hlt)
  have hex_max_occ : ∀ t₀ (ht₀ : 1 ≤ t₀) (ht₀_le : p - i + t₀ ≤ ℓ) (q₀ : ℕ),
      q₀ < p - i → OccursAt w (substring w (p - i) t₀) q₀ →
      ∃ qStar tStar, (qStar, tStar) ∈ L ∧ i + q₀ ≤ qStar ∧ t₀ ≤ tStar ∧
        IsNextOcc s qStar t₀ p ∧
        (∀ q' < p - i, OccursAt w (substring w (p - i) t₀) q' → i + q' ≤ qStar) := by
    intro t₀ ht₀ ht₀_le q₀ hq₀ hocc₀
    have hocc_s : OccursAt s (substring s p t₀) (i + q₀) := by
      have := (occursAt_substring_iff hsub_le ht₀_le (by omega)).mp hocc₀
      rwa [show i + (p - i) = p by omega] at this
    set S := (Finset.range p).filter fun q => OccursAt s (substring s p t₀) q
    have hS : S.Nonempty :=
      ⟨i + q₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hocc_s⟩⟩
    set qStar := S.max' hS
    have hqStar_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hqStar_lt : qStar < p := Finset.mem_range.mp hqStar_mem.1
    have hqStar_ge : i + q₀ ≤ qStar :=
      Finset.le_max' S (i + q₀) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hocc_s⟩)
    obtain ⟨hqStar_le, hqStar_eq⟩ := (occursAt_substring_self_iff (by omega)).mp hqStar_mem.2
    have hnext : IsNextOcc s qStar t₀ p := by
      refine ⟨ht₀, hqStar_lt, by omega, hqStar_eq.symm, fun k hk1 hk2 hkeq => ?_⟩
      have hk_occ : OccursAt s (substring s p t₀) k := by
        rw [occursAt_substring_self_iff (by omega)]
        exact ⟨by omega, hkeq.trans hqStar_eq⟩
      have hk_le : k ≤ qStar :=
        Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, hk_occ⟩)
      omega
    obtain ⟨r, hnext_r, hR_r⟩ := exists_rightClosedRepeat_of_nextOcc hnext
    refine ⟨qStar, t₀ + r, (mem_rightClosedRepeatsWithNext_iff s p qStar (t₀ + r)).mpr
      ⟨hR_r, hnext_r⟩, hqStar_ge, Nat.le_add_right t₀ r, hnext, fun q' hq' hocc' => ?_⟩
    have hocc'_s : OccursAt s (substring s p t₀) (i + q') := by
      have := (occursAt_substring_iff hsub_le ht₀_le (by omega)).mp hocc'
      rwa [show i + (p - i) = p by omega] at this
    exact Finset.le_max' S (i + q')
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hocc'_s⟩)
  constructor
  · rintro qx tx ⟨hqx_mem, hqx_ge, hqx_min⟩
    have ⟨_, hNx⟩ := (mem_rightClosedRepeatsWithNext_iff s p qx tx).mp hqx_mem
    have htx_pos : 1 ≤ tx := hNx.pos_len
    have hqx_lt : qx < p := hNx.lt
    have hmax_len : ∀ t', p - i + t' ≤ w.length →
        (∃ q' < p - i, OccursAt w (substring w (p - i) t') q') → t' ≤ min tx rem := by
      intro t' ht' ⟨q', hq', hocc'⟩
      rcases Nat.eq_zero_or_pos t' with rfl | ht'pos
      · exact Nat.zero_le _
      · obtain ⟨qStar, tStar, hmemStar, hqStar_ge, ht'le, _, _⟩ :=
          hex_max_occ t' ht'pos (by omega) q' hq' hocc'
        have hqx_le : qx ≤ qStar := hqx_min (qStar, tStar) hmemStar (by omega)
        have htStar_le : tStar ≤ tx := hanti_le (qx, tx) hqx_mem (qStar, tStar) hmemStar hqx_le
        exact le_min (le_trans ht'le htStar_le) (by omega)
    constructor
    · intro htx_le
      rw [rightmostLZ77Step_copy_iff]
      have hocc_w : OccursAt w (substring w (p - i) tx) (qx - i) := by
        rw [occursAt_substring_iff hsub_le (by omega) (by omega)]
        rw [show i + (p - i) = p by omega, show i + (qx - i) = qx by omega,
          occursAt_substring_self_iff (by omega)]
        exact ⟨by omega, hNx.sub_eq.symm⟩
      refine ⟨htx_pos, by omega, by omega, hocc_w, fun t' ht' hex => ?_, fun q' hq' hocc' => ?_⟩
      · have := hmax_len t' ht' hex; omega
      · by_contra hgt
        have hocc'_s : OccursAt s (substring s p tx) (i + q') := by
          have := (occursAt_substring_iff hsub_le (by omega) (by omega)).mp hocc'
          rwa [show i + (p - i) = p by omega] at this
        have hsub' := ((occursAt_substring_self_iff (by omega)).mp hocc'_s).2
        exact hNx.minimal (by omega) (by omega) (hsub'.trans hNx.sub_eq)
    · intro hrem_lt qy ty ⟨hqy_mem, hty_ge, hty_min⟩
      have ⟨_, hNy⟩ := (mem_rightClosedRepeatsWithNext_iff s p qy ty).mp hqy_mem
      have hty_le_tx : ty ≤ tx := hty_min (qx, tx) hqx_mem (le_of_lt hrem_lt)
      have hqx_le_qy : qx ≤ qy := hmono_q (qy, ty) hqy_mem (qx, tx) hqx_mem hty_le_tx
      have hqy_lt : qy < p := hNy.lt
      have hocc_w : OccursAt w (substring w (p - i) rem) (qy - i) := by
        rw [occursAt_substring_iff hsub_le (by omega) (by omega)]
        rw [show i + (p - i) = p by omega, show i + (qy - i) = qy by omega,
          occursAt_substring_self_iff (by omega)]
        exact ⟨by omega, (substring_eq_of_le hty_ge hNy.sub_eq).symm⟩
      rw [rightmostLZ77Step_copy_iff]
      refine ⟨by omega, by omega, by omega, hocc_w, fun t' ht' hex => ?_, fun q' hq' hocc' => ?_⟩
      · have := hmax_len t' ht' hex; omega
      · obtain ⟨qStar, tStar, hmemStar, hqStar_ge, htStar_ge, _, _⟩ :=
          hex_max_occ rem (by omega) (by omega) q' hq' hocc'
        have hty_le : ty ≤ tStar := hty_min (qStar, tStar) hmemStar htStar_ge
        have hqStar_le : qStar ≤ qy := hmono_q (qy, ty) hqy_mem (qStar, tStar) hmemStar hty_le
        omega
  · intro hall_lt
    rw [rightmostLZ77Step_lit_iff]
    refine ⟨hwp.symm, fun q₀ hq₀ heq => ?_⟩
    have hocc1 : OccursAt w (substring w (p - i) 1) q₀ := by
      rw [occursAt_substring_self_iff (by omega)]
      refine ⟨by omega, ?_⟩
      rw [substring_eq_iff (by omega) (by omega)]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simpa using heq
    obtain ⟨qStar, tStar, hmemStar, hqStar_ge, _, _, _⟩ :=
      hex_max_occ 1 le_rfl (by omega) q₀ hq₀ hocc1
    have := hall_lt (qStar, tStar) hmemStar
    omega

end Papers.arxiv_2410_00209
