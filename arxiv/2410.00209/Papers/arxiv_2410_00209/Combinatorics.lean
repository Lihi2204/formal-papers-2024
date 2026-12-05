module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_00209.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorics of Closed Repeats

This module formalizes Section 3 (`sec:combinatorics`, `main.tex:167-218`) of Dmitry Kosolobov,
"Closed Repeats" (`arXiv:2410.00209`).

## Main definitions

* `Papers.arxiv_2410_00209.expectedClosedRepeats`: expected number of closed repeats in a
  uniformly random binary string of length `n`.

## Main results

* `Papers.arxiv_2410_00209.card_rightClosedRepeats_le`,
  `Papers.arxiv_2410_00209.card_leftClosedRepeats_le`,
  `Papers.arxiv_2410_00209.card_closedRepeats_le`: Theorem 1 (`\label{thm:upper}`,
  `main.tex:172-184`), proving the exact upper bound `≤ 2 * |s| * Nat.log 2 |s|` (hence
  `O(n log n)`) via light-edge charging and reversal duality.
* `Papers.arxiv_2410_00209.prob_closedRepeat_gt_one_eighth`,
  `Papers.arxiv_2410_00209.expectedClosedRepeats_ge`,
  `Papers.arxiv_2410_00209.expectedClosedRepeats_omega`: Theorem 2 (`\label{thm:lower}`,
  `main.tex:188-202`), proving `Ω(n log n)` expected closed repeats in uniformly random binary
  strings.
* `Papers.arxiv_2410_00209.rightClosedRepeat_nextOcc_strictMono`,
  `Papers.arxiv_2410_00209.rightClosedRepeats_list_strictMono`,
  `Papers.arxiv_2410_00209.closedRepeats_list_strictMono`: Lemma 1 (`\label{lem:occ-increase}`,
  `main.tex:206-208`) for right closed and closed repeats.
* `Papers.arxiv_2410_00209.not_leftClosedRepeat_nextOcc_strictMono`,
  `Papers.arxiv_2410_00209.leftClosedRepeat_nextOcc_mono`,
  `Papers.arxiv_2410_00209.leftClosedRepeat_end_nextOcc_strictMono`: counterexample (`banana`)
  refuting strict monotonicity of next occurrences for left closed repeats starting at a fixed
  position, together with the sharp repairs (weak monotonicity when starting at `i` and strict
  monotonicity of end positions when ending at `j`).
* `Papers.arxiv_2410_00209.rightClosedRepeat_nextOcc_gap`,
  `Papers.arxiv_2410_00209.rightClosedRepeats_list_gap`: Lemma 2 (`\label{lem:next-occ}`,
  `main.tex:212-217`), proving `q_{x+2} > q_x + t_x`.
-/

public section

namespace Papers.arxiv_2410_00209

/-! ## Theorem 1: `O(n log n)` Upper Bound (`\label{thm:upper}`, `main.tex:172-184`) -/

section UpperBound

variable {α : Type*} [DecidableEq α]

/-- Positions in `s` whose prefix of length `ℓ` agrees with `s[z .. z + ℓ)`. -/
private def prefixSet (s : List α) (z ℓ : ℕ) : Finset ℕ :=
  (Finset.range s.length).filter fun k => k + ℓ ≤ s.length ∧ substring s k ℓ = substring s z ℓ

/-- Positions in `prefixSet s z ℓ` whose next character (or end-of-string sentinel) agrees with
`s[z + ℓ]?`. -/
private def extSet (s : List α) (z ℓ : ℕ) : Finset ℕ :=
  (prefixSet s z ℓ).filter fun k => s[k + ℓ]? = s[z + ℓ]?

private theorem extSet_subset_prefixSet (s : List α) (z ℓ : ℕ) :
    extSet s z ℓ ⊆ prefixSet s z ℓ :=
  Finset.filter_subset _ _

private theorem mem_prefixSet_self {s : List α} {z ℓ : ℕ} (hz : z < s.length)
    (hzl : z + ℓ ≤ s.length) : z ∈ prefixSet s z ℓ :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hzl, rfl⟩

private theorem mem_extSet_self {s : List α} {z ℓ : ℕ} (hz : z < s.length)
    (hzl : z + ℓ ≤ s.length) : z ∈ extSet s z ℓ :=
  Finset.mem_filter.mpr ⟨mem_prefixSet_self hz hzl, rfl⟩

private theorem extSet_eq_prefixSet_succ {s : List α} {z ℓ : ℕ} (hzl : z + ℓ < s.length) :
    extSet s z ℓ = prefixSet s z (ℓ + 1) := by
  ext k
  simp only [extSet, prefixSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hk, hkl, hsub⟩, hch⟩
    have hklt : k + ℓ < s.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge), List.getElem?_eq_getElem hzl] at hch
      simp at hch
    refine ⟨hk, by omega, ?_⟩
    rw [substring_eq_iff (by omega) (by omega)]
    intro r hr
    by_cases hrℓ : r < ℓ
    · exact (substring_eq_iff hkl (by omega)).mp hsub r hrℓ
    · have hreq : r = ℓ := by omega
      subst hreq
      rw [List.getElem?_eq_getElem hklt, List.getElem?_eq_getElem hzl] at hch
      exact Option.some.inj hch
  · rintro ⟨hk, hkl, hsub⟩
    refine ⟨⟨hk, by omega, substring_eq_of_le (Nat.le_succ ℓ) hsub⟩, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hzl]
    congr 1
    exact (substring_eq_iff hkl (by omega)).mp hsub ℓ (Nat.lt_succ_self ℓ)

private theorem extSet_end_eq_singleton {s : List α} {z : ℕ} (hz : z < s.length) :
    extSet s z (s.length - z) = {z} := by
  ext k
  simp only [extSet, prefixSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hk, hkl, _⟩, hch⟩
    have hnone : s[z + (s.length - z)]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hch
    have hge : s.length ≤ k + (s.length - z) := by
      by_contra hlt
      rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt)] at hch
      simp at hch
    omega
  · rintro rfl
    exact ⟨⟨hz, by omega, rfl⟩, rfl⟩

/-- Light-step counting along a non-increasing chain of positive integers: if `f 0 ≥ f 1 ≥ ... ≥
f M ≥ 1`, then at most `Nat.log 2 (f 0)` indices `ℓ < M` satisfy `2 * f (ℓ + 1) ≤ f ℓ`. -/
private theorem pow_card_light_steps_le {f : ℕ → ℕ} {M : ℕ}
    (hmono : ∀ ℓ < M, f (ℓ + 1) ≤ f ℓ) :
    2 ^ ((Finset.range M).filter fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ).card * f M ≤ f 0 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hmono' : ∀ ℓ < m, f (ℓ + 1) ≤ f ℓ := fun ℓ hℓ => hmono ℓ (Nat.lt_succ_of_lt hℓ)
    have hih := ih hmono'
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnm : m ∉ (Finset.range m).filter (fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ) := by
      simp
    by_cases hlight : 2 * f (m + 1) ≤ f m
    · simp only [hlight, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnm, pow_succ]
      calc 2 ^ ((Finset.range m).filter fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ).card * 2 * f (m + 1)
          = 2 ^ ((Finset.range m).filter fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ).card * (2 * f (m + 1)) := by
            ring
        _ ≤ 2 ^ ((Finset.range m).filter fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ).card * f m :=
            Nat.mul_le_mul_left _ hlight
        _ ≤ f 0 := hih
    · simp only [hlight, ↓reduceIte]
      exact (Nat.mul_le_mul_left _ (hmono m (Nat.lt_succ_self m))).trans hih

private theorem card_light_lengths_le_log {s : List α} {z : ℕ} (hz : z < s.length) :
    ((Finset.Icc 1 (s.length - z)).filter fun ℓ =>
      2 * (extSet s z ℓ).card ≤ (prefixSet s z ℓ).card).card ≤ Nat.log 2 s.length := by
  let M := s.length - z + 1
  let f : ℕ → ℕ := fun m =>
    if m ≤ s.length - z then (prefixSet s z m).card else 1
  have hf0 : f 0 = s.length := by
    simp only [f, Nat.zero_le, ↓reduceIte, prefixSet, substring_zero, and_true, Nat.add_zero]
    have hsub : ((Finset.range s.length).filter fun k => k ≤ s.length) = Finset.range s.length := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
    rw [hsub, Finset.card_range]
  have hfM : f M = 1 := by
    simp only [f, M, show ¬(s.length - z + 1 ≤ s.length - z) by omega, ↓reduceIte]
  have hf_succ : ∀ ℓ ≤ s.length - z, f (ℓ + 1) = (extSet s z ℓ).card := by
    intro ℓ hℓ
    by_cases hlt : ℓ < s.length - z
    · simp only [f, show ℓ + 1 ≤ s.length - z by omega, ↓reduceIte]
      rw [extSet_eq_prefixSet_succ (by omega)]
    · have hℓeq : ℓ = s.length - z := by omega
      subst hℓeq
      simp only [f, show ¬(s.length - z + 1 ≤ s.length - z) by omega, ↓reduceIte]
      rw [extSet_end_eq_singleton hz, Finset.card_singleton]
  have hmono : ∀ ℓ < M, f (ℓ + 1) ≤ f ℓ := by
    intro ℓ hℓ
    have hle : ℓ ≤ s.length - z := by omega
    rw [hf_succ ℓ hle]
    simp only [f, hle, ↓reduceIte]
    exact Finset.card_le_card (extSet_subset_prefixSet s z ℓ)
  have hpow := pow_card_light_steps_le hmono
  rw [hf0, hfM, Nat.mul_one] at hpow
  have hsub :
      (Finset.Icc 1 (s.length - z)).filter
        (fun ℓ => 2 * (extSet s z ℓ).card ≤ (prefixSet s z ℓ).card) ⊆
      (Finset.range M).filter (fun ℓ => 2 * f (ℓ + 1) ≤ f ℓ) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
    refine ⟨by omega, ?_⟩
    rw [hf_succ ℓ hℓ.1.2]
    simpa only [f, hℓ.1.2, ↓reduceIte] using hℓ.2
  have hcard_le := Finset.card_le_card hsub
  have hpow' : 2 ^ ((Finset.Icc 1 (s.length - z)).filter
      fun ℓ => 2 * (extSet s z ℓ).card ≤ (prefixSet s z ℓ).card).card ≤ s.length :=
    (Nat.pow_le_pow_right (by omega) hcard_le).trans hpow
  exact Nat.le_log_of_pow_le (by omega) hpow'

/-- Theorem 1 (`\label{thm:upper}`, `main.tex:172-184`): any string `s` of length `n` contains
at most `2 * n * Nat.log 2 n` right closed repeats. -/
theorem card_rightClosedRepeats_le (s : List α) :
    (rightClosedRepeats s).card ≤ 2 * s.length * Nat.log 2 s.length := by
  let lightAt : ℕ → Finset (ℕ × ℕ) := fun z =>
    ((Finset.Icc 1 (s.length - z)).filter fun ℓ =>
      2 * (extSet s z ℓ).card ≤ (prefixSet s z ℓ).card).image (z, ·)
  let target : Finset ((ℕ × ℕ) × Bool) :=
    ((Finset.range s.length).biUnion lightAt) ×ˢ Finset.univ
  have htarget_card : target.card ≤ 2 * s.length * Nat.log 2 s.length := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have hbi : ((Finset.range s.length).biUnion lightAt).card ≤ s.length * Nat.log 2 s.length := by
      calc ((Finset.range s.length).biUnion lightAt).card
          ≤ ∑ z ∈ Finset.range s.length, (lightAt z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Finset.range s.length, Nat.log 2 s.length := by
            apply Finset.sum_le_sum
            intro z hz
            have hzlt := Finset.mem_range.mp hz
            exact (Finset.card_image_le).trans (card_light_lengths_le_log hzlt)
        _ = s.length * Nat.log 2 s.length := by simp
    linarith
  -- Charging map: send `(i, t)` to `((i, t), false)` if `i`'s outgoing edge is light,
  -- otherwise to `((q, t), true)` where `q` is the next occurrence of `(i, t)`.
  let charge : ℕ × ℕ → (ℕ × ℕ) × Bool := fun p =>
    if 2 * (extSet s p.1 p.2).card ≤ (prefixSet s p.1 p.2).card then
      ((p.1, p.2), false)
    else
      ((nextOcc s p.1 p.2, p.2), true)
  have hmaps : ∀ p ∈ rightClosedRepeats s, charge p ∈ target := by
    intro p hp
    have hR := mem_rightClosedRepeats_iff.mp hp
    obtain ⟨q, hnext, hne⟩ := hR
    have hqeq : nextOcc s p.1 p.2 = q := nextOcc_eq_of_isNextOcc hnext
    have hpref_eq : prefixSet s p.1 p.2 = prefixSet s q p.2 := by
      ext k
      simp only [prefixSet, Finset.mem_filter, Finset.mem_range]
      rw [hnext.sub_eq]
    have hdisj : Disjoint (extSet s p.1 p.2) (extSet s q p.2) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      exact hne (h1.symm.trans h2)
    have hunion : extSet s p.1 p.2 ∪ extSet s q p.2 ⊆ prefixSet s p.1 p.2 :=
      Finset.union_subset (extSet_subset_prefixSet s p.1 p.2)
        (hpref_eq ▸ extSet_subset_prefixSet s q p.2)
    have hsum : (extSet s p.1 p.2).card + (extSet s q p.2).card ≤ (prefixSet s p.1 p.2).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    have hp1lt : p.1 < s.length := by have := hnext.pos_len; have := hnext.left_add_lt; omega
    have hqlt : q < s.length := by have := hnext.pos_len; have := hnext.add_le; omega
    dsimp only [charge]
    by_cases hlight : 2 * (extSet s p.1 p.2).card ≤ (prefixSet s p.1 p.2).card
    · simp only [hlight, ↓reduceIte]
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr hp1lt, ?_⟩,
        Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hnext.pos_len, by have := hnext.left_add_lt; omega⟩, hlight⟩, rfl⟩
    · simp only [hlight, ↓reduceIte, hqeq]
      have hlight_q : 2 * (extSet s q p.2).card ≤ (prefixSet s q p.2).card := by
        rw [← hpref_eq]; omega
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hqlt, ?_⟩,
        Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hnext.pos_len, by have := hnext.add_le; omega⟩, hlight_q⟩, rfl⟩
  have hinj : Set.InjOn charge (rightClosedRepeats s : Set (ℕ × ℕ)) := by
    rintro ⟨i₁, t₁⟩ hp₁ ⟨i₂, t₂⟩ hp₂ heq
    have hR₁ := mem_rightClosedRepeats_iff.mp hp₁
    have hR₂ := mem_rightClosedRepeats_iff.mp hp₂
    obtain ⟨q₁, hnext₁, _⟩ := hR₁
    obtain ⟨q₂, hnext₂, _⟩ := hR₂
    dsimp only [charge] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).1 (Prod.mk.inj (Prod.mk.inj heq).1).2
    · exact absurd (Prod.mk.inj heq).2 (by decide)
    · exact absurd (Prod.mk.inj heq).2 (by decide)
    · have hpair := Prod.mk.inj (Prod.mk.inj heq).1
      have ht : t₁ = t₂ := hpair.2
      rw [nextOcc_eq_of_isNextOcc hnext₁, nextOcc_eq_of_isNextOcc hnext₂] at hpair
      have hqeq : q₁ = q₂ := hpair.1
      subst ht
      subst hqeq
      have hsub_eq : substring s i₁ t₁ = substring s i₂ t₁ :=
        hnext₁.sub_eq.symm.trans hnext₂.sub_eq
      have hi_eq : i₁ = i₂ := by
        rcases lt_trichotomy i₁ i₂ with hlt | heqi | hgt
        · exact absurd hsub_eq.symm (hnext₁.minimal hlt hnext₂.lt)
        · exact heqi
        · exact absurd hsub_eq (hnext₂.minimal hgt hnext₁.lt)
      exact Prod.ext hi_eq rfl
  exact (Finset.card_le_card_of_injOn charge hmaps hinj).trans htarget_card

/-- Theorem 1 (`\label{thm:upper}`, `main.tex:172-184`): any string `s` of length `n` contains
at most `2 * n * Nat.log 2 n` left closed repeats. -/
theorem card_leftClosedRepeats_le (s : List α) :
    (leftClosedRepeats s).card ≤ 2 * s.length * Nat.log 2 s.length := by
  rw [card_leftClosedRepeats_eq_reverse]
  simpa only [List.length_reverse] using card_rightClosedRepeats_le s.reverse

/-- Corollary of Theorem 1 (`main.tex:186`): any string `s` of length `n` contains at most
`2 * n * Nat.log 2 n` closed repeats. -/
theorem card_closedRepeats_le (s : List α) :
    (closedRepeats s).card ≤ 2 * s.length * Nat.log 2 s.length :=
  (Finset.card_le_card (closedRepeats_subset_rightClosedRepeats s)).trans
    (card_rightClosedRepeats_le s)

end UpperBound

/-! ## Theorem 2: `Ω(n log n)` Expected Lower Bound (`\label{thm:lower}`, `main.tex:188-202`) -/

section LowerBound

/-- Expected number of closed repeats in a uniformly random binary string `s : Cslib.BitString n`
(`main.tex:189`). -/
noncomputable def expectedClosedRepeats (n : ℕ) : ℝ :=
  (∑ s : Cslib.BitString n, ((closedRepeats (List.ofFn s)).card : ℝ)) / (2 : ℝ) ^ n

/-- Equivalence between `expectedClosedRepeats n` and expectation under
`Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)`. -/
theorem expectedClosedRepeats_eq_pmf_expectation (n : ℕ) :
    expectedClosedRepeats n =
      ∑ s : Cslib.BitString n,
        (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n) s).toReal *
          ((closedRepeats (List.ofFn s)).card : ℝ) := by
  unfold expectedClosedRepeats
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

/-- Helper: counting bitstrings whose `m` disjoint `b`-bit blocks after `s[i .. i + b)` all
differ from `s[i .. i + b)`. -/
private theorem card_no_disjoint_block_match {n i b m : ℕ} (hb : 0 < b)
    (hbound : i + (m + 1) * b ≤ n) :
    (Finset.univ.filter fun s : Cslib.BitString n =>
      ∀ r : Fin m, substring (List.ofFn s) (i + (r.1 + 1) * b) b ≠
        substring (List.ofFn s) i b).card =
      2 ^ (n - (m + 1) * b) * 2 ^ b * (2 ^ b - 1) ^ m := by
  classical
  have hbound1 : i + b ≤ n := by nlinarith
  -- Decompose `Fin n` into coordinates outside `[i, i + (m+1)*b)` and the `m+1` disjoint blocks
  let Outside := { k : Fin n // ¬ (i ≤ k.1 ∧ k.1 < i + (m + 1) * b) }
  let NonZeroBlock := { u : Fin b → Bool // ∃ k : Fin b, u k = true }
  -- Bijection between filtered bitstrings and
  -- `(Outside → Bool) × (Fin b → Bool) × (Fin m → NonZeroBlock)`
  let toProd : { s : Cslib.BitString n //
      ∀ r : Fin m, substring (List.ofFn s) (i + (r.1 + 1) * b) b ≠
        substring (List.ofFn s) i b } ≃
      (Outside → Bool) × (Fin b → Bool) × (Fin m → NonZeroBlock) :=
    { toFun := fun ⟨s, hs⟩ =>
        (fun x => s x.1,
         fun k => s ⟨i + k.1, by have := k.2; omega⟩,
         fun r =>
          ⟨fun k => Bool.xor (s ⟨i + (r.1 + 1) * b + k.1, by
              have hr := r.2; have hk := k.2; nlinarith⟩)
            (s ⟨i + k.1, by have := k.2; omega⟩), by
            by_contra hall
            push Not at hall
            apply hs r
            rw [substring_eq_iff (by simp; have := r.2; nlinarith) (by simp; omega)]
            intro k hk
            simp only [List.getElem_ofFn]
            have hxor := hall ⟨k, hk⟩
            cases h1 : s ⟨i + (r.1 + 1) * b + k, by have := r.2; nlinarith⟩ <;>
              cases h2 : s ⟨i + k, by omega⟩ <;> simp [h1, h2] at hxor ⊢⟩)
      invFun := fun ⟨out, blk0, diffs⟩ =>
        ⟨fun k =>
          if h : i ≤ k.1 ∧ k.1 < i + (m + 1) * b then
            let q := (k.1 - i) / b
            let rem : Fin b := ⟨(k.1 - i) % b, Nat.mod_lt _ hb⟩
            if hq : q = 0 then blk0 rem
            else Bool.xor ((diffs ⟨q - 1, by
              have hdiv_lt : (k.1 - i) / b < m + 1 :=
                Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
              have hq_lt : q < m + 1 := hdiv_lt
              omega⟩).1 rem) (blk0 rem)
          else out ⟨k, h⟩, by
          intro r heq
          obtain ⟨k₀, hk₀⟩ := (diffs r).2
          have hget := (substring_eq_iff (by simp; have := r.2; nlinarith)
            (by simp; omega)).mp heq k₀.1 k₀.2
          simp only [List.getElem_ofFn] at hget
          have h1in : i ≤ i + (r.1 + 1) * b + k₀.1 ∧
              i + (r.1 + 1) * b + k₀.1 < i + (m + 1) * b := by
            have := r.2; have := k₀.2; constructor <;> nlinarith
          have h0in : i ≤ i + k₀.1 ∧ i + k₀.1 < i + (m + 1) * b := by
            have := k₀.2; constructor <;> nlinarith
          have hdiv1 : (i + (r.1 + 1) * b + k₀.1 - i) / b = r.1 + 1 := by
            rw [show i + (r.1 + 1) * b + k₀.1 - i = k₀.1 + (r.1 + 1) * b by omega,
              Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt k₀.2, Nat.zero_add]
          have hmod1 : (i + (r.1 + 1) * b + k₀.1 - i) % b = k₀.1 := by
            rw [show i + (r.1 + 1) * b + k₀.1 - i = k₀.1 + (r.1 + 1) * b by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k₀.2]
          have hdiv0 : (i + k₀.1 - i) / b = 0 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt k₀.2
          have hmod0 : (i + k₀.1 - i) % b = k₀.1 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt k₀.2
          simp only [h1in, h0in, and_self, ↓reduceDIte, hdiv1, hdiv0, Nat.add_eq_zero_iff,
            Nat.one_ne_zero, and_false] at hget
          have hr_eq : (⟨r.1 + 1 - 1, by omega⟩ : Fin m) = r := by ext; simp
          have hrem1 : (⟨(i + (r.1 + 1) * b + k₀.1 - i) % b, Nat.mod_lt _ hb⟩ : Fin b) = k₀ := by
            ext; exact hmod1
          have hrem0 : (⟨(i + k₀.1 - i) % b, Nat.mod_lt _ hb⟩ : Fin b) = k₀ := by
            ext; exact hmod0
          rw [hr_eq, hrem1, hrem0, hk₀] at hget
          cases hb0 : blk0 k₀ <;> simp [hb0] at hget⟩
      left_inv := fun ⟨s, hs⟩ => by
        ext k
        by_cases h : i ≤ k.1 ∧ k.1 < i + (m + 1) * b
        · simp only [h, and_self, ↓reduceDIte]
          by_cases hq : (k.1 - i) / b = 0
          · simp only [hq, ↓reduceDIte]
            congr 1; apply Fin.ext
            have hlt : k.1 - i < b := by
              by_contra hge
              have : 1 ≤ (k.1 - i) / b := Nat.div_pos (Nat.le_of_not_lt hge) hb
              omega
            simp only [Nat.mod_eq_of_lt hlt]; omega
          · simp only [hq, ↓reduceDIte]
            have hxor_cancel : ∀ a c : Bool, Bool.xor (Bool.xor a c) c = a := by decide
            rw [hxor_cancel]
            congr 1; apply Fin.ext
            have hdm := Nat.div_add_mod (k.1 - i) b
            have hq_pos : 0 < (k.1 - i) / b := Nat.pos_of_ne_zero hq
            have hq1 : (k.1 - i) / b - 1 + 1 = (k.1 - i) / b := by omega
            simp only [hq1]
            rw [Nat.mul_comm]
            omega
        · simp [h]
      right_inv := fun ⟨out, blk0, diffs⟩ => by
        refine Prod.ext (funext fun x => by simp [x.2])
          (Prod.ext (funext fun k => ?_) (funext fun r => ?_))
        · have h0in : i ≤ i + k.1 ∧ i + k.1 < i + (m + 1) * b := by
            have := k.2; constructor <;> nlinarith
          have hdiv0 : (i + k.1 - i) / b = 0 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt k.2
          have hmod0 : (i + k.1 - i) % b = k.1 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt k.2
          simp only [h0in, and_self, ↓reduceDIte, hdiv0]
          congr 1; apply Fin.ext; exact hmod0
        · ext k
          have h1in : i ≤ i + (r.1 + 1) * b + k.1 ∧
              i + (r.1 + 1) * b + k.1 < i + (m + 1) * b := by
            have := r.2; have := k.2; constructor <;> nlinarith
          have h0in : i ≤ i + k.1 ∧ i + k.1 < i + (m + 1) * b := by
            have := k.2; constructor <;> nlinarith
          have hdiv1 : (i + (r.1 + 1) * b + k.1 - i) / b = r.1 + 1 := by
            rw [show i + (r.1 + 1) * b + k.1 - i = k.1 + (r.1 + 1) * b by omega,
              Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt k.2, Nat.zero_add]
          have hmod1 : (i + (r.1 + 1) * b + k.1 - i) % b = k.1 := by
            rw [show i + (r.1 + 1) * b + k.1 - i = k.1 + (r.1 + 1) * b by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
          have hdiv0 : (i + k.1 - i) / b = 0 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt k.2
          have hmod0 : (i + k.1 - i) % b = k.1 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt k.2
          simp only [h1in, h0in, and_self, ↓reduceDIte, hdiv1, hdiv0, Nat.add_eq_zero_iff,
            Nat.one_ne_zero, and_false]
          have hr_eq : (⟨r.1 + 1 - 1, by omega⟩ : Fin m) = r := by ext; simp
          have hrem1 : (⟨(i + (r.1 + 1) * b + k.1 - i) % b, Nat.mod_lt _ hb⟩ : Fin b) = k := by
            ext; exact hmod1
          have hrem0 : (⟨(i + k.1 - i) % b, Nat.mod_lt _ hb⟩ : Fin b) = k := by
            ext; exact hmod0
          rw [hr_eq, hrem1, hrem0]
          have hxor_cancel : ∀ a c : Bool, Bool.xor (Bool.xor a c) c = a := by decide
          exact hxor_cancel _ _ }
  have hcard_filter :
      (Finset.univ.filter fun s : Cslib.BitString n =>
        ∀ r : Fin m, substring (List.ofFn s) (i + (r.1 + 1) * b) b ≠
          substring (List.ofFn s) i b).card =
      Fintype.card ((Outside → Bool) × (Fin b → Bool) × (Fin m → NonZeroBlock)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr toProd
  rw [hcard_filter, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  have hout_card : Fintype.card Outside = n - (m + 1) * b := by
    rw [Fintype.card_subtype]
    have hcomp :
        (Finset.univ.filter fun k : Fin n => ¬ (i ≤ k.1 ∧ k.1 < i + (m + 1) * b)).card +
        (Finset.univ.filter fun k : Fin n => i ≤ k.1 ∧ k.1 < i + (m + 1) * b).card = n := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun k : Fin n => i ≤ k.1 ∧ k.1 < i + (m + 1) * b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hin_card :
        (Finset.univ.filter fun k : Fin n => i ≤ k.1 ∧ k.1 < i + (m + 1) * b).card =
          (m + 1) * b := by
      have hcard_eq :
          (Finset.univ.filter fun k : Fin n => i ≤ k.1 ∧ k.1 < i + (m + 1) * b).card =
            (Finset.range ((m + 1) * b)).card := by
        apply Finset.card_bij (fun (k : Fin n) _ => k.1 - i)
        · intro k hk
          have h := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          ext; omega
        · intro d hd
          have hdlt := Finset.mem_range.mp hd
          refine ⟨⟨i + d, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, by simp⟩
      simpa only [Finset.card_range] using hcard_eq
    omega
  have hnz_card : Fintype.card NonZeroBlock = 2 ^ b - 1 := by
    rw [Fintype.card_subtype]
    have hcomp :
        (Finset.univ.filter fun u : Fin b → Bool => ∃ k : Fin b, u k = true).card +
        (Finset.univ.filter fun u : Fin b → Bool => ¬ ∃ k : Fin b, u k = true).card = 2 ^ b := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin b → Bool))) (p := fun u => ∃ k : Fin b, u k = true)
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
    have hzero :
        (Finset.univ.filter fun u : Fin b → Bool => ¬ ∃ k : Fin b, u k = true) =
          {fun _ => false} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_exists]
      constructor
      · intro h; ext k; cases hu : u k with | true => exact absurd hu (h k) | false => rfl
      · rintro rfl k; simp
    rw [hzero, Finset.card_singleton] at hcomp
    omega
  rw [hout_card, hnz_card, Nat.mul_assoc]

/-- Helper: an involution on a `Finset` that maps `A` bijectively to `S \ A` implies
`2 * A.card = S.card`. -/
private theorem two_mul_card_filter_eq_of_involution {β : Type*}
    {S : Finset β} {P : β → Prop} [DecidablePred P] (f : β → β)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hflip : ∀ x ∈ S, P (f x) ↔ ¬ P x) :
    2 * (S.filter P).card = S.card := by
  have hcomp := Finset.card_filter_add_card_filter_not (s := S) (p := P)
  have heq : (S.filter fun x => ¬ P x).card = (S.filter P).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hnx⟩
      exact Finset.mem_filter.mpr ⟨hmem x hxS, (hflip x hxS).mpr hnx⟩
    · intro x₁ hx₁ x₂ hx₂ hf
      have hx₁S := (Finset.mem_filter.mp hx₁).1
      have hx₂S := (Finset.mem_filter.mp hx₂).1
      rw [← hinv x₁ hx₁S, ← hinv x₂ hx₂S, hf]
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hpy⟩
      refine ⟨f y, Finset.mem_filter.mpr ⟨hmem y hyS, ?_⟩, hinv y hyS⟩
      intro hpfy
      exact ((hflip y hyS).mp hpfy) hpy
  omega

private theorem two_mul_le_two_pow {b : ℕ} (hb : 2 ≤ b) : 2 * b ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
    · norm_num
    · have hk := ih hk2
      rw [pow_succ]
      omega

/-- Key arithmetic lemma for Theorem 2: if `1 ≤ b ≤ Nat.log 2 n / 3` and `1 ≤ i ≤ n / 2` with
`n ≥ 8`, then at least `2 ^ b` disjoint blocks of length `b` fit after `s[i .. i + b)`. -/
private theorem two_pow_le_disjoint_blocks {n i b : ℕ} (hn : 8 ≤ n)
    (hi2 : i ≤ n / 2) (hb1 : 1 ≤ b) (hblog : b ≤ Nat.log 2 n / 3) :
    2 ^ b ≤ (n - i) / b - 1 := by
  have h3b : 3 * b ≤ Nat.log 2 n := by omega
  have hpow3 : (2 ^ b) ^ 3 ≤ n := by
    calc (2 ^ b) ^ 3 = 2 ^ (3 * b) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) h3b
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hstep : 2 * b * (2 ^ b + 1) ≤ (2 ^ b) ^ 3 := by
    rcases eq_or_lt_of_le hb1 with rfl | hb2
    · norm_num
    · have h2ble : 2 * b ≤ 2 ^ b := two_mul_le_two_pow hb2
      have hx2 : 2 ^ b + 1 ≤ (2 ^ b) ^ 2 := by
        have h4 : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
        nlinarith
      calc 2 * b * (2 ^ b + 1) ≤ 2 ^ b * (2 ^ b) ^ 2 := Nat.mul_le_mul h2ble hx2
        _ = (2 ^ b) ^ 3 := by ring
  have hmul : b * (2 ^ b + 1) ≤ n - i := by
    have hni : n ≤ 2 * (n - i) := by omega
    nlinarith
  have hdiv : 2 ^ b + 1 ≤ (n - i) / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  omega

/-- Indicator lower bound from the proof of Theorem 2 (`main.tex:192-201`): for `n ≥ 8`,
`1 ≤ i ≤ n / 2`, and `1 ≤ b ≤ Nat.log 2 n / 3`, the probability that `s[i .. i + b)` is a closed
repeat in a uniformly random binary string of length `n` strictly exceeds `1 / 8`. -/
theorem prob_closedRepeat_gt_one_eighth {n i b : ℕ} (hn : 8 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2) (hb1 : 1 ≤ b) (hblog : b ≤ Nat.log 2 n / 3) :
    (1 : ℝ) / 8 <
      ((Finset.univ.filter fun s : Cslib.BitString n =>
        IsClosedRepeat (List.ofFn s) i b).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  set C := Finset.univ.filter fun s : Cslib.BitString n => IsClosedRepeat (List.ofFn s) i b
  set m := (n - i) / b - 1
  have hm_ge : 2 ^ b ≤ m := two_pow_le_disjoint_blocks hn hi2 hb1 hblog
  have hbound_m : i + (m + 1) * b ≤ n := by
    have h1 : 1 ≤ (n - i) / b := by
      have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
      omega
    have h2 : (m + 1) * b = ((n - i) / b) * b := by rw [Nat.sub_add_cancel h1]
    rw [h2]
    have := Nat.div_mul_le_self (n - i) b
    omega
  -- Step 1: for each `j ∈ (i, n - b]`, `4 * (E_j ∩ C).card ≥ E_j.card` by bit-flip involutions
  let E : ℕ → Finset (Cslib.BitString n) := fun j =>
    Finset.univ.filter fun s => IsNextOcc (List.ofFn s) i b j
  have hEj_bound : ∀ j ∈ Finset.Icc (i + 1) (n - b),
      (E j).card ≤ 4 * ((E j).filter fun s => IsClosedRepeat (List.ofFn s) i b).card := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hij : i < j := by omega
    have hjb : j + b ≤ n := by omega
    -- Substring equality on `[i, j + b)` is invariant under modifying coordinates outside
    -- `[i, j + b)`
    have hnext_congr : ∀ (s s' : Cslib.BitString n),
        (∀ k : Fin n, i ≤ k.1 → k.1 < j + b → s k = s' k) →
        (IsNextOcc (List.ofFn s) i b j ↔ IsNextOcc (List.ofFn s') i b j) := by
      intro s s' hagree
      have hsub_eq : ∀ p, i ≤ p → p + b ≤ j + b →
          substring (List.ofFn s) p b = substring (List.ofFn s') p b := by
        intro p hp1 hp2
        apply List.ext_getElem
        · rw [length_substring_of_le (by simp; omega), length_substring_of_le (by simp; omega)]
        · intro k h1 h2
          have hk : k < b := by rw [length_substring_of_le (by simp; omega)] at h1; exact h1
          rw [getElem_substring h1, getElem_substring h2, List.getElem_ofFn, List.getElem_ofFn]
          exact hagree ⟨p + k, by omega⟩ (by simp; omega) (by simp; omega)
      exact isNextOcc_congr (by simp) fun p hp1 hp2 => hsub_eq p hp1 (by omega)
    -- Flip coordinate `i - 1` to show `2 * |E_j ∩ LeftClosed| = |E_j|`
    let idxL : Fin n := ⟨i - 1, by omega⟩
    let flipL : Cslib.BitString n → Cslib.BitString n := fun s =>
      Function.update s idxL (!s idxL)
    have hflipL_mem : ∀ s ∈ E j, flipL s ∈ E j := by
      intro s hs
      have hnext := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hnext_congr s (flipL s) fun k hk1 _ => ?_).mp hnext⟩
      have hne : k ≠ idxL := fun h => by subst h; simp [idxL] at hk1; omega
      simp [flipL, hne]
    have hflipL_inv : ∀ s ∈ E j, flipL (flipL s) = s := by
      intro s _; ext k
      by_cases hk : k = idxL
      · subst hk; simp [flipL]
      · simp [flipL, hk]
    have hleft_iff : ∀ s ∈ E j,
        IsLeftClosedRepeat (List.ofFn s) i b ↔ s idxL ≠ s ⟨j - 1, by omega⟩ := by
      intro s hs
      have hnext := (Finset.mem_filter.mp hs).2
      constructor
      · rintro ⟨q, hq, hL⟩
        obtain rfl := hnext.unique hq
        rcases hL with h0 | hne
        · omega
        · intro heq
          apply hne
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg some heq
      · intro hne
        refine ⟨j, hnext, Or.inr ?_⟩
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
          List.getElem_ofFn, List.getElem_ofFn]
        exact fun h => hne (Option.some.inj h)
    have hflipL_pred : ∀ s ∈ E j,
        IsLeftClosedRepeat (List.ofFn (flipL s)) i b ↔ ¬ IsLeftClosedRepeat (List.ofFn s) i b := by
      intro s hs
      rw [hleft_iff (flipL s) (hflipL_mem s hs), hleft_iff s hs]
      have hne : (⟨j - 1, by omega⟩ : Fin n) ≠ idxL := by
        intro h; have := congrArg Fin.val h; simp [idxL] at this; omega
      simp only [flipL, Function.update_self, Function.update_of_ne hne]
      cases s idxL <;> cases s ⟨j - 1, by omega⟩ <;> decide
    have hcardL : 2 * ((E j).filter fun s => IsLeftClosedRepeat (List.ofFn s) i b).card =
        (E j).card :=
      two_mul_card_filter_eq_of_involution flipL hflipL_mem hflipL_inv hflipL_pred
    by_cases hjend : j + b = n
    · -- At the right end `j + b = n`, every `s ∈ E j` is automatically right closed
      have hsub : (E j).filter (fun s => IsLeftClosedRepeat (List.ofFn s) i b) ⊆
          (E j).filter (fun s => IsClosedRepeat (List.ofFn s) i b) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsE, hL⟩
        have hnext := (Finset.mem_filter.mp hsE).2
        refine Finset.mem_filter.mpr ⟨hsE, hL, j, hnext, ?_⟩
        rw [List.getElem?_eq_getElem hnext.left_add_lt,
          List.getElem?_eq_none (by simp; omega)]
        simp
      have hle := Finset.card_le_card hsub
      omega
    · -- Otherwise `j + b < n`: flip coordinate `j + b` inside `E_j ∩ LeftClosed`
      have hjblt : j + b < n := by omega
      let EL := (E j).filter fun s => IsLeftClosedRepeat (List.ofFn s) i b
      let idxR : Fin n := ⟨j + b, hjblt⟩
      let flipR : Cslib.BitString n → Cslib.BitString n := fun s =>
        Function.update s idxR (!s idxR)
      have hflipR_mem : ∀ s ∈ EL, flipR s ∈ EL := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsE, hL⟩
        have hnext := (Finset.mem_filter.mp hsE).2
        have hE' : flipR s ∈ E j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hnext_congr s (flipR s) fun k _ hk2 => ?_).mp hnext⟩
          have hne : k ≠ idxR := fun h => by subst h; simp [idxR] at hk2
          simp [flipR, hne]
        refine Finset.mem_filter.mpr ⟨hE', ?_⟩
        rw [hleft_iff (flipR s) hE']
        have hne1 : idxL ≠ idxR := fun h => by
          have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
        have hne2 : (⟨j - 1, by omega⟩ : Fin n) ≠ idxR := fun h => by
          have := congrArg Fin.val h; simp [idxR] at this; omega
        simp only [flipR, Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact (hleft_iff s hsE).mp hL
      have hflipR_inv : ∀ s ∈ EL, flipR (flipR s) = s := by
        intro s _; ext k
        by_cases hk : k = idxR
        · subst hk; simp [flipR]
        · simp [flipR, hk]
      have hright_iff : ∀ s ∈ EL,
          IsRightClosedRepeat (List.ofFn s) i b ↔ s ⟨i + b, by omega⟩ ≠ s idxR := by
        intro s hs
        have hsE := (Finset.mem_filter.mp hs).1
        have hnext := (Finset.mem_filter.mp hsE).2
        constructor
        · rintro ⟨q, hq, hR⟩
          obtain rfl := hnext.unique hq
          intro heq
          apply hR
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg some heq
        · intro hne
          refine ⟨j, hnext, ?_⟩
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_ofFn, List.getElem_ofFn]
          exact fun h => hne (Option.some.inj h)
      have hflipR_pred : ∀ s ∈ EL,
          IsRightClosedRepeat (List.ofFn (flipR s)) i b ↔
            ¬ IsRightClosedRepeat (List.ofFn s) i b := by
        intro s hs
        rw [hright_iff (flipR s) (hflipR_mem s hs), hright_iff s hs]
        have hne : (⟨i + b, by omega⟩ : Fin n) ≠ idxR := fun h => by
          have := congrArg Fin.val h; simp [idxR] at this; omega
        simp only [flipR, Function.update_self, Function.update_of_ne hne]
        cases s ⟨i + b, by omega⟩ <;> cases s idxR <;> decide
      have hcardR : 2 * (EL.filter fun s => IsRightClosedRepeat (List.ofFn s) i b).card =
          EL.card :=
        two_mul_card_filter_eq_of_involution flipR hflipR_mem hflipR_inv hflipR_pred
      have heq_filter : EL.filter (fun s => IsRightClosedRepeat (List.ofFn s) i b) =
          (E j).filter (fun s => IsClosedRepeat (List.ofFn s) i b) := by
        dsimp only [EL]
        rw [Finset.filter_filter]
        rfl
      rw [heq_filter] at hcardR
      dsimp only [EL] at hcardR
      omega
  -- Step 2: sum over disjoint `E j`
  let J := Finset.Icc (i + 1) (n - b)
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) E := by
    intro j₁ _ j₂ _ hne
    change Disjoint (E j₁) (E j₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne (((Finset.mem_filter.mp hs₁).2).unique ((Finset.mem_filter.mp hs₂).2))
  have hsum_C : (J.biUnion E).card ≤ 4 * C.card := by
    rw [Finset.card_biUnion hdisj]
    have hdisjC : Set.PairwiseDisjoint (J : Set ℕ)
        (fun j => (E j).filter fun s => IsClosedRepeat (List.ofFn s) i b) := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact (hdisj hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsubC :
        J.biUnion (fun j => (E j).filter fun s => IsClosedRepeat (List.ofFn s) i b) ⊆ C := by
      intro s hs
      obtain ⟨j, _, hsj⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsj).2⟩
    calc ∑ j ∈ J, (E j).card
        ≤ ∑ j ∈ J, 4 * ((E j).filter fun s => IsClosedRepeat (List.ofFn s) i b).card :=
          Finset.sum_le_sum hEj_bound
      _ = 4 * ∑ j ∈ J, ((E j).filter fun s => IsClosedRepeat (List.ofFn s) i b).card := by
          rw [← Finset.mul_sum]
      _ = 4 * (J.biUnion fun j => (E j).filter fun s => IsClosedRepeat (List.ofFn s) i b).card := by
          rw [Finset.card_biUnion hdisjC]
      _ ≤ 4 * C.card := Nat.mul_le_mul_left 4 (Finset.card_le_card hsubC)
  -- Step 3: every string outside `J.biUnion E` avoids all `m` disjoint block matches
  let NoMatch := Finset.univ.filter fun s : Cslib.BitString n =>
    ∀ r : Fin m, substring (List.ofFn s) (i + (r.1 + 1) * b) b ≠ substring (List.ofFn s) i b
  have hcover : (Finset.univ : Finset (Cslib.BitString n)) ⊆ J.biUnion E ∪ NoMatch := by
    intro s _
    rw [Finset.mem_union]
    by_cases hex : ∃ r : Fin m,
        substring (List.ofFn s) (i + (r.1 + 1) * b) b = substring (List.ofFn s) i b
    · left
      obtain ⟨r, hr⟩ := hex
      have hrle : i + (r.1 + 1) * b + b ≤ (List.ofFn s).length := by
        rw [List.length_ofFn]; have := r.2; nlinarith
      obtain ⟨q, hqnext, hqle⟩ := exists_isNextOcc_of_occ (by omega)
        (by have hpos : 1 ≤ (r.1 + 1) * b := Nat.mul_pos (Nat.succ_pos r.1) (by omega); omega)
        hrle hr
      have hqJ : q ∈ J := by
        rw [Finset.mem_Icc]
        have := hqnext.lt
        have := hqnext.add_le
        rw [List.length_ofFn] at this
        omega
      exact Finset.mem_biUnion.mpr ⟨q, hqJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqnext⟩⟩
    · right
      push Not at hex
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
  have hcard_cover : 2 ^ n ≤ (J.biUnion E).card + NoMatch.card := by
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1.trans (Finset.card_union_le _ _)
  -- Step 4: bound `NoMatch.card / 2^n = (1 - 1/2^b)^m ≤ exp(-1) < 1/2`
  have hnomatch_card : NoMatch.card = 2 ^ (n - (m + 1) * b) * 2 ^ b * (2 ^ b - 1) ^ m :=
    card_no_disjoint_block_match (by omega) hbound_m
  have hnomatch_ratio : (NoMatch.card : ℝ) / (2 : ℝ) ^ n = (1 - 1 / (2 : ℝ) ^ b) ^ m := by
    rw [hnomatch_card]
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h1le : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hcast : ((2 ^ b - 1 : ℕ) : ℝ) = (2 : ℝ) ^ b - 1 := by
      rw [Nat.cast_sub h1le]; simp
    have hpow_split :
        (2 : ℝ) ^ n = (2 : ℝ) ^ (n - (m + 1) * b) * (2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ m := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have : (m + 1) * b = b + b * m := by ring
      omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      hcast, hpow_split]
    have hne1 : (2 : ℝ) ^ (n - (m + 1) * b) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ b ≠ 0 := by positivity
    rw [show (1 - 1 / (2 : ℝ) ^ b) = ((2 : ℝ) ^ b - 1) / (2 : ℝ) ^ b by field_simp]
    rw [div_pow]
    field_simp
  have hnomatch_lt_half : (NoMatch.card : ℝ) / (2 : ℝ) ^ n < 1 / 2 := by
    rw [hnomatch_ratio]
    have hbase_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ b := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.one_le_pow b 2 (by omega)
      have : 1 / (2 : ℝ) ^ b ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith
    have hbase_le : 1 - 1 / (2 : ℝ) ^ b ≤ Real.exp (-(1 / (2 : ℝ) ^ b)) := by
      have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ b))
      linarith
    have hpow_le : (1 - 1 / (2 : ℝ) ^ b) ^ m ≤ (Real.exp (-(1 / (2 : ℝ) ^ b))) ^ m :=
      pow_le_pow_left₀ hbase_nn hbase_le m
    have hexp_eq : (Real.exp (-(1 / (2 : ℝ) ^ b))) ^ m = Real.exp (-((m : ℝ) / (2 : ℝ) ^ b)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hm_ratio : (1 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ b := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hm_ge
    have hexp_le : Real.exp (-((m : ℝ) / (2 : ℝ) ^ b)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    linarith
  have hcov_real : (2 : ℝ) ^ n ≤ ((J.biUnion E).card : ℝ) + (NoMatch.card : ℝ) := by
    exact_mod_cast hcard_cover
  have hsum_real : ((J.biUnion E).card : ℝ) ≤ 4 * (C.card : ℝ) := by
    exact_mod_cast hsum_C
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hstep : 1 ≤ ((J.biUnion E).card : ℝ) / (2 : ℝ) ^ n + (NoMatch.card : ℝ) / (2 : ℝ) ^ n := by
    rw [← add_div, one_le_div h2n_pos]
    exact hcov_real
  have hE_gt : 1 / 2 < ((J.biUnion E).card : ℝ) / (2 : ℝ) ^ n := by linarith
  have hC_ge : ((J.biUnion E).card : ℝ) / (2 : ℝ) ^ n ≤ 4 * ((C.card : ℝ) / (2 : ℝ) ^ n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_real h2n_pos.le
  linarith

/-- Explicit quantitative lower bound for Theorem 2 (`\label{thm:lower}`, `main.tex:188-202`):
for every `n ≥ 8`, the expected number of closed repeats in a uniformly random binary string of
length `n` exceeds `((n / 2) * (Nat.log 2 n / 3)) / 8`. -/
theorem expectedClosedRepeats_ge {n : ℕ} (hn : 8 ≤ n) :
    (((n / 2 : ℕ) * (Nat.log 2 n / 3 : ℕ) : ℕ) : ℝ) / 8 < expectedClosedRepeats n := by
  classical
  let R := Finset.Icc 1 (n / 2) ×ˢ Finset.Icc 1 (Nat.log 2 n / 3)
  have hR_card : R.card = (n / 2) * (Nat.log 2 n / 3) := by
    simp [R, Finset.card_product, Nat.card_Icc]
  have hR_ne : R.Nonempty := by
    have hlog : 3 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
    exact ⟨(1, 1), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hle_sum :
      ∑ p ∈ R, ((Finset.univ.filter fun s : Cslib.BitString n =>
          IsClosedRepeat (List.ofFn s) p.1 p.2).card : ℝ) ≤
      ∑ s : Cslib.BitString n, ((closedRepeats (List.ofFn s)).card : ℝ) := by
    have hswap :
        ∑ p ∈ R, ((Finset.univ.filter fun s : Cslib.BitString n =>
            IsClosedRepeat (List.ofFn s) p.1 p.2).card : ℝ) =
        ∑ s : Cslib.BitString n,
          ((R.filter fun p => IsClosedRepeat (List.ofFn s) p.1 p.2).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_le_sum
    intro s _
    exact_mod_cast Finset.card_le_card fun p hp =>
      mem_closedRepeats_iff.mpr (Finset.mem_filter.mp hp).2
  have hstrict :
      (R.card : ℝ) / 8 <
      ∑ p ∈ R, ((Finset.univ.filter fun s : Cslib.BitString n =>
          IsClosedRepeat (List.ofFn s) p.1 p.2).card : ℝ) / (2 : ℝ) ^ n := by
    have hconst : (R.card : ℝ) / 8 = ∑ _p ∈ R, (1 : ℝ) / 8 := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hconst]
    apply Finset.sum_lt_sum_of_nonempty hR_ne
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, hb⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    exact prob_closedRepeat_gt_one_eighth hn hi1 hi2 hb1 hb2
  rw [hR_card] at hstrict
  rw [← Finset.sum_div] at hstrict
  have hdiv_le :
      (∑ p ∈ R, ((Finset.univ.filter fun s : Cslib.BitString n =>
          IsClosedRepeat (List.ofFn s) p.1 p.2).card : ℝ)) / (2 : ℝ) ^ n ≤
      expectedClosedRepeats n :=
    div_le_div_of_nonneg_right hle_sum (by positivity)
  linarith

/-- Theorem 2 (`\label{thm:lower}`, `main.tex:188-202`): the uniformly random binary string of
length `n` has `Ω(n log₂ n)` closed repeats in expectation (with explicit constant `1 / 128` for
all `n ≥ 8`). -/
theorem expectedClosedRepeats_omega :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 8 ≤ n → c * (n : ℝ) * Real.logb 2 n ≤ expectedClosedRepeats n := by
  refine ⟨1 / 128, by norm_num, fun n hn => ?_⟩
  have hge := expectedClosedRepeats_ge hn
  have hhalf : (7 : ℝ) / 16 * (n : ℝ) ≤ (n / 2 : ℕ) := by
    have h1 : n ≤ 2 * (n / 2) + 1 := by omega
    have h1r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have hnr : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_lt : Real.logb 2 n < (Nat.log 2 n : ℝ) + 1 := by
    have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega) n
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    calc Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
          Real.log_lt_log (by positivity) hlt_pow
      _ = ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hlog3 : Real.logb 2 n / 6 ≤ (Nat.log 2 n / 3 : ℕ) := by
    set L := Nat.log 2 n
    have hL3 : 3 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
    have hLbound : L + 1 ≤ 6 * (L / 3) := by omega
    have hLboundR : (L : ℝ) + 1 ≤ 6 * ((L / 3 : ℕ) : ℝ) := by exact_mod_cast hLbound
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hprod :
      (7 : ℝ) / 16 * (n : ℝ) * (Real.logb 2 n / 6) ≤
        ((n / 2 : ℕ) : ℝ) * ((Nat.log 2 n / 3 : ℕ) : ℝ) :=
    mul_le_mul hhalf hlog3 (by positivity) (by positivity)
  have hcast :
      (((n / 2 : ℕ) * (Nat.log 2 n / 3 : ℕ) : ℕ) : ℝ) =
        ((n / 2 : ℕ) : ℝ) * ((Nat.log 2 n / 3 : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast] at hge
  have hstep : (1 : ℝ) / 128 * (n : ℝ) * Real.logb 2 n ≤
      ((7 : ℝ) / 16 * (n : ℝ) * (Real.logb 2 n / 6)) / 8 := by
    have : 0 ≤ (n : ℝ) * Real.logb 2 n := mul_nonneg (by positivity) hlog_nn
    linarith
  linarith

end LowerBound

/-! ## Lemma 1: Monotonicity of Next Occurrences (`\label{lem:occ-increase}`, `main.tex:206-208`) -/

section Monotonicity

variable {α : Type*}

/-- Lemma 1 (`\label{lem:occ-increase}`, `main.tex:206-208`) for right closed repeats: if
`s[i .. i + t₁)` and `s[i .. i + t₂)` are right closed repeats at `i` with `t₁ < t₂` and next
occurrences `q₁, q₂`, then `q₁ < q₂`. -/
theorem rightClosedRepeat_nextOcc_strictMono {s : List α} {i t₁ t₂ q₁ q₂ : ℕ}
    (hR₁ : IsRightClosedRepeat s i t₁) (hnext₁ : IsNextOcc s i t₁ q₁)
    (hnext₂ : IsNextOcc s i t₂ q₂) (hlt : t₁ < t₂) : q₁ < q₂ := by
  have hsub₁ : substring s q₂ t₁ = substring s i t₁ :=
    substring_eq_of_le (Nat.le_of_lt hlt) hnext₂.sub_eq
  have hle : q₁ ≤ q₂ := hnext₁.le_of_occ hnext₂.lt hsub₁
  apply lt_of_le_of_ne hle
  intro hqeq
  subst hqeq
  obtain ⟨q', hq', hne⟩ := hR₁
  obtain rfl := hnext₁.unique hq'
  apply hne
  have hchar := (substring_eq_iff hnext₂.add_le (by have := hnext₂.left_add_lt; omega)).mp
    hnext₂.sub_eq t₁ hlt
  rw [List.getElem?_eq_getElem hnext₁.left_add_lt,
    List.getElem?_eq_getElem (by have := hnext₂.add_le; omega)]
  exact congrArg some hchar.symm

/-- Lemma 1 (`\label{lem:occ-increase}`, `main.tex:206-208`) for closed repeats: since every
closed repeat is right closed, next occurrences are strictly increasing in length. -/
theorem closedRepeat_nextOcc_strictMono {s : List α} {i t₁ t₂ q₁ q₂ : ℕ}
    (hC₁ : IsClosedRepeat s i t₁) (hnext₁ : IsNextOcc s i t₁ q₁)
    (hnext₂ : IsNextOcc s i t₂ q₂) (hlt : t₁ < t₂) : q₁ < q₂ :=
  rightClosedRepeat_nextOcc_strictMono hC₁.2 hnext₁ hnext₂ hlt

/-- List formulation of Lemma 1 (`\label{lem:occ-increase}`, `main.tex:206-208`) for right closed
repeats: any duplicate-free list `ts` of lengths of right closed repeats at `i` sorted with `≤`
is strictly increasing (`t₁ < ⋯ < t_k`), and its next occurrences are strictly increasing
(`q₁ < ⋯ < q_k`). -/
theorem rightClosedRepeats_list_strictMono [DecidableEq α] {s : List α} {i : ℕ} {ts : List ℕ}
    (hnodup : ts.Nodup) (hsorted : ts.Pairwise (· ≤ ·))
    (hall : ∀ t ∈ ts, IsRightClosedRepeat s i t) :
    ts.Pairwise (· < ·) ∧ (ts.map (nextOcc s i)).Pairwise (· < ·) := by
  have hstrict : ts.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro a b ha hb hab
    have hle := hsorted a b ha hb hab
    have hne : ts[a] ≠ ts[b] := by
      intro h
      have hfin : (⟨a, ha⟩ : Fin ts.length) = ⟨b, hb⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup h
      exact (ne_of_lt hab) (congrArg Fin.val hfin)
    exact lt_of_le_of_ne hle hne
  refine ⟨hstrict, ?_⟩
  rw [List.pairwise_map]
  have hrel : ∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁ < t₂ → nextOcc s i t₁ < nextOcc s i t₂ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hR₁ := hall t₁ ht₁
    have hR₂ := hall t₂ ht₂
    have ⟨q₁, hnext₁, _⟩ := hR₁
    have ⟨q₂, hnext₂, _⟩ := hR₂
    rw [nextOcc_eq_of_isNextOcc hnext₁, nextOcc_eq_of_isNextOcc hnext₂]
    exact rightClosedRepeat_nextOcc_strictMono hR₁ hnext₁ hnext₂ hlt
  exact hstrict.imp_of_mem fun {t₁ t₂} ht₁ ht₂ hlt => hrel t₁ ht₁ t₂ ht₂ hlt

/-- List formulation of Lemma 1 (`\label{lem:occ-increase}`, `main.tex:206-208`) for closed
repeats. -/
theorem closedRepeats_list_strictMono [DecidableEq α] {s : List α} {i : ℕ} {ts : List ℕ}
    (hnodup : ts.Nodup) (hsorted : ts.Pairwise (· ≤ ·))
    (hall : ∀ t ∈ ts, IsClosedRepeat s i t) :
    ts.Pairwise (· < ·) ∧ (ts.map (nextOcc s i)).Pairwise (· < ·) :=
  rightClosedRepeats_list_strictMono hnodup hsorted fun t ht => (hall t ht).2

/-- Counterexample to the left-closed variant of Lemma 1 (`main.tex:206-208`): in `s = "banana"`,
the substrings at position `i = 1` (1-based `i = 2`) of lengths `t₁ = 1, t₂ = 2, t₃ = 3` are all
left closed repeats, yet all three share the *same* next occurrence `q₁ = q₂ = q₃ = 3` (1-based
`4`), refuting `q₁ < q₂ < q₃`. -/
theorem not_leftClosedRepeat_nextOcc_strictMono :
    ¬ (∀ (s : List Char) (i t₁ t₂ q₁ q₂ : ℕ),
        IsLeftClosedRepeat s i t₁ → IsLeftClosedRepeat s i t₂ →
        IsNextOcc s i t₁ q₁ → IsNextOcc s i t₂ q₂ → t₁ < t₂ → q₁ < q₂) := by
  intro hall
  have hL₁ : IsLeftClosedRepeat bananaWord 1 1 := by decide
  have hL₂ : IsLeftClosedRepeat bananaWord 1 2 := by decide
  have hnext₁ : IsNextOcc bananaWord 1 1 3 := nextOcc?_eq_some_iff.mp (by decide)
  have hnext₂ : IsNextOcc bananaWord 1 2 3 := nextOcc?_eq_some_iff.mp (by decide)
  have hlt := hall bananaWord 1 1 2 3 3 hL₁ hL₂ hnext₁ hnext₂ (by omega)
  omega

/-- Sharp repair (weak monotonicity) of Lemma 1 for left closed repeats starting at `i`:
if `t₁ ≤ t₂`, then `q₁ ≤ q₂`. -/
theorem leftClosedRepeat_nextOcc_mono {s : List α} {i t₁ t₂ q₁ q₂ : ℕ}
    (hnext₁ : IsNextOcc s i t₁ q₁) (hnext₂ : IsNextOcc s i t₂ q₂) (hle : t₁ ≤ t₂) :
    q₁ ≤ q₂ :=
  hnext₁.le_of_occ hnext₂.lt (substring_eq_of_le hle hnext₂.sub_eq)

/-- Sharp symmetric repair of Lemma 1 for left closed repeats *ending* at the same position `j`:
if `s[j - t₁ .. j)` and `s[j - t₂ .. j)` are left closed repeats with `t₁ < t₂` and next
occurrences `q₁, q₂`, then their next occurrences' end positions strictly increase:
`q₁ + t₁ < q₂ + t₂`. -/
theorem leftClosedRepeat_end_nextOcc_strictMono {s : List α} {j t₁ t₂ q₁ q₂ : ℕ}
    (ht₂j : t₂ ≤ j) (hlt : t₁ < t₂)
    (hL₁ : IsLeftClosedRepeat s (j - t₁) t₁)
    (hnext₁ : IsNextOcc s (j - t₁) t₁ q₁)
    (hnext₂ : IsNextOcc s (j - t₂) t₂ q₂) :
    q₁ + t₁ < q₂ + t₂ := by
  have hsub_suf : substring s (q₂ + (t₂ - t₁)) t₁ = substring s (j - t₁) t₁ := by
    have := substring_eq_of_sub (d := t₂ - t₁) (t' := t₁) (by omega) hnext₂.sub_eq
    simpa [show j - t₂ + (t₂ - t₁) = j - t₁ by omega] using this
  have hle : q₁ ≤ q₂ + (t₂ - t₁) :=
    hnext₁.le_of_occ (by have := hnext₂.lt; omega) hsub_suf
  have hqle : q₁ + t₁ ≤ q₂ + t₂ := by omega
  apply lt_of_le_of_ne hqle
  intro heq
  obtain ⟨q', hq', hL⟩ := hL₁
  obtain rfl := hnext₁.unique hq'
  rcases hL with hj0 | hne
  · omega
  · apply hne
    have hidx : t₂ - t₁ - 1 < t₂ := by omega
    have hchar := (substring_eq_iff hnext₂.add_le (by have := hnext₂.left_add_lt; omega)).mp
      hnext₂.sub_eq (t₂ - t₁ - 1) hidx
    have h1 : j - t₁ - 1 = j - t₂ + (t₂ - t₁ - 1) := by omega
    have h2 : q₁ - 1 = q₂ + (t₂ - t₁ - 1) := by omega
    rw [List.getElem?_eq_getElem (by have := hnext₁.left_add_lt; omega),
      List.getElem?_eq_getElem (by have := hnext₁.add_le; have := hnext₁.pos_len; omega)]
    congr 1
    convert hchar.symm using 2

end Monotonicity

/-! ## Lemma 2: Growth of Next Occurrences (`\label{lem:next-occ}`, `main.tex:212-217`) -/

section NextOccGap

variable {α : Type*}

/-- Lemma 2 (`\label{lem:next-occ}`, `main.tex:212-217`): for any three right closed repeats
`s[i .. i + t₁)`, `s[i .. i + t₂)`, `s[i .. i + t₃)` at position `i` with `t₁ < t₂ < t₃` and
next occurrences `q₁, q₂, q₃`, we have `q₁ + t₁ < q₃`. -/
theorem rightClosedRepeat_nextOcc_gap {s : List α} {i t₁ t₂ t₃ q₁ q₂ q₃ : ℕ}
    (hR₁ : IsRightClosedRepeat s i t₁) (hR₂ : IsRightClosedRepeat s i t₂)
    (hnext₁ : IsNextOcc s i t₁ q₁) (hnext₂ : IsNextOcc s i t₂ q₂)
    (hnext₃ : IsNextOcc s i t₃ q₃)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    q₁ + t₁ < q₃ := by
  have hq12 : q₁ < q₂ := rightClosedRepeat_nextOcc_strictMono hR₁ hnext₁ hnext₂ h12
  have hq23 : q₂ < q₃ := rightClosedRepeat_nextOcc_strictMono hR₂ hnext₂ hnext₃ h23
  by_cases hgap : q₁ + t₁ ≤ q₂
  · omega
  push Not at hgap
  -- `q₁ < q₂ < q₁ + t₁`: let `p = q₂ - q₁ > 0`
  set p := q₂ - q₁
  have hp_pos : 0 < p := by omega
  have hp_lt : p < t₁ := by omega
  -- `p` is a period of `s[q₁ .. q₁ + t₁)` because
  -- `s[q₁ .. q₁ + t₁) = s[i .. i + t₁) = s[q₂ .. q₂ + t₁)`
  have hper : ∀ r, (hr : r + p < t₁) →
      s[q₁ + r]'(by have := hnext₁.add_le; omega) =
      s[q₁ + r + p]'(by have := hnext₁.add_le; omega) := by
    intro r hr
    have hsub12 : substring s q₂ t₁ = substring s q₁ t₁ :=
      (substring_eq_of_le (Nat.le_of_lt h12) hnext₂.sub_eq).trans hnext₁.sub_eq.symm
    have hchar := (substring_eq_iff (by have := hnext₂.add_le; omega) hnext₁.add_le).mp
      hsub12 r (by omega)
    convert hchar.symm using 2
    omega
  -- `s[q₁ + t₁] ≠ s[q₂ + t₁]` because `(i, t₁)` is right closed and `s[i + t₁] = s[q₂ + t₁]`
  have hq2t1_lt : q₂ + t₁ < s.length := by have := hnext₂.add_le; omega
  have hq1t1_lt : q₁ + t₁ < s.length := by omega
  have hne_end : s[q₁ + t₁]'hq1t1_lt ≠ s[q₂ + t₁]'hq2t1_lt := by
    obtain ⟨q', hq', hne⟩ := hR₁
    obtain rfl := hnext₁.unique hq'
    have hiq2 : s[i + t₁]'hnext₁.left_add_lt = s[q₂ + t₁]'hq2t1_lt := by
      have := (substring_eq_iff hnext₂.add_le (by have := hnext₂.left_add_lt; omega)).mp
        hnext₂.sub_eq t₁ h12
      exact this.symm
    intro heq
    apply hne
    rw [List.getElem?_eq_getElem hnext₁.left_add_lt, List.getElem?_eq_getElem hq1t1_lt]
    exact congrArg some (hiq2.trans heq.symm)
  -- Assume for contradiction `q₃ ≤ q₁ + t₁`
  by_contra hle
  push Not at hle
  have hsub13 : substring s q₃ t₁ = substring s q₁ t₁ :=
    (substring_eq_of_le (by omega) hnext₃.sub_eq).trans hnext₁.sub_eq.symm
  set r := q₁ + t₁ - q₃
  have hrp : r + p < t₁ := by omega
  have h1 : s[q₃ + r]'(by have := hnext₃.add_le; omega) =
      s[q₁ + r]'(by have := hnext₁.add_le; omega) :=
    (substring_eq_iff (by have := hnext₃.add_le; omega) hnext₁.add_le).mp hsub13 r (by omega)
  have h2 : s[q₃ + (r + p)]'(by have := hnext₃.add_le; omega) =
      s[q₁ + (r + p)]'(by have := hnext₁.add_le; omega) :=
    (substring_eq_iff (by have := hnext₃.add_le; omega) hnext₁.add_le).mp hsub13 (r + p) hrp
  have h3 := hper r hrp
  apply hne_end
  have heq1 : q₃ + r = q₁ + t₁ := by omega
  have heq2 : q₃ + (r + p) = q₂ + t₁ := by omega
  have heq3 : q₁ + (r + p) = q₁ + r + p := by omega
  calc s[q₁ + t₁]'hq1t1_lt = s[q₃ + r]'(by omega) := by congr 1; exact heq1.symm
    _ = s[q₁ + r]'(by have := hnext₁.add_le; omega) := h1
    _ = s[q₁ + r + p]'(by have := hnext₁.add_le; omega) := h3
    _ = s[q₁ + (r + p)]'(by have := hnext₁.add_le; omega) := by congr 1; exact heq3.symm
    _ = s[q₃ + (r + p)]'(by omega) := h2.symm
    _ = s[q₂ + t₁]'hq2t1_lt := by congr 1

/-- List formulation of Lemma 2 (`\label{lem:next-occ}`, `main.tex:212-217`): for any strictly
increasing list `ts` of lengths of right closed repeats at position `i`, every index `x` with
`x + 2 < ts.length` satisfies `nextOcc s i ts[x] + ts[x] < nextOcc s i ts[x + 2]`. -/
theorem rightClosedRepeats_list_gap [DecidableEq α] {s : List α} {i : ℕ} {ts : List ℕ}
    (hstrict : ts.Pairwise (· < ·))
    (hall : ∀ t ∈ ts, IsRightClosedRepeat s i t)
    {x : ℕ} (hx : x + 2 < ts.length) :
    nextOcc s i (ts[x]'(by omega)) + ts[x]'(by omega) < nextOcc s i (ts[x + 2]'hx) := by
  have hR₁ := hall (ts[x]'(by omega)) (List.getElem_mem (by omega))
  have hR₂ := hall (ts[x + 1]'(by omega)) (List.getElem_mem (by omega))
  have hR₃ := hall (ts[x + 2]'hx) (List.getElem_mem hx)
  have ⟨q₁, hnext₁, _⟩ := hR₁
  have ⟨q₂, hnext₂, _⟩ := hR₂
  have ⟨q₃, hnext₃, _⟩ := hR₃
  have hpw := List.pairwise_iff_getElem.mp hstrict
  have h12 : ts[x]'(by omega) < ts[x + 1]'(by omega) :=
    hpw x (x + 1) (by omega) (by omega) (by omega)
  have h23 : ts[x + 1]'(by omega) < ts[x + 2]'hx :=
    hpw (x + 1) (x + 2) (by omega) hx (by omega)
  rw [nextOcc_eq_of_isNextOcc hnext₁, nextOcc_eq_of_isNextOcc hnext₃]
  exact rightClosedRepeat_nextOcc_gap hR₁ hR₂ hnext₁ hnext₂ hnext₃ h12 h23

/-- List formulation of Lemma 2 (`\label{lem:next-occ}`, `main.tex:212-217`) for closed repeats. -/
theorem closedRepeats_list_gap [DecidableEq α] {s : List α} {i : ℕ} {ts : List ℕ}
    (hstrict : ts.Pairwise (· < ·))
    (hall : ∀ t ∈ ts, IsClosedRepeat s i t)
    {x : ℕ} (hx : x + 2 < ts.length) :
    nextOcc s i (ts[x]'(by omega)) + ts[x]'(by omega) < nextOcc s i (ts[x + 2]'hx) :=
  rightClosedRepeats_list_gap hstrict (fun t ht => (hall t ht).2) hx

end NextOccGap

end Papers.arxiv_2410_00209
