module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.PackedPrimitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Short Covers: Claim Disproof, Sharp Repair, and Sublinear Word RAM Routine (Section 3.1)

This module formalizes Section 3.1 of `arXiv:2409.14559` (`main.tex:225-296`):

1. **Disproof of literal Claim (`main.tex:281-283`)** (`short_cover_claim_disproof`): for `σ = 2`,
   `n = 4098`, `c = ⌊(1/6) log₂ n⌋ = 2` (with `c ∣ n`, requiring no padding), `T = 0 1 0^4096`, and
   `i = 1`, `C = T[0 .. 1) = 0` is a border of `T` and covers the middle `[c .. 2c)` of every
   length-`3c` factor starting at a multiple of `c`, yet `C` does not cover `T` (position `1` is
   uncovered).
2. **Sharp repaired characterization** (`short_cover_iff_repaired`): for `3c ≤ n` and `1 ≤ i ≤ c`,
   `T[0 .. i)` covers `T` iff it covers `[0 .. c)` inside `T[0 .. 2c)`, `[c .. 3c)` inside
   `T[n - 3c .. n)`, and `[c .. 2c)` inside every length-`3c` factor `T[kc .. kc + 3c)`.
3. **Sublinear Word RAM routine (`shortCoversCoreProg`)**: for `c = Nat.log 2 n / (8 * charBits σ)`
   with `2 ≤ c`, computes exact cover flags `outFlags[i] = 1 ↔ IsCover (T.take i) T` for all
   `1 ≤ i ≤ c` in `O(n / c + c^2 * 2^(3 * b * c)) = O(n / log_σ n)` Word RAM time under standard
   Lean axioms.

## Main definitions

* `Papers.arxiv_2409_14559.coversRangeProg`: pure bitwise `O(L)` interval-coverage checker.
* `Papers.arxiv_2409_14559.checkFactorSetProg`: checks coverage of `[c .. 2c)` across all seen
  length-`3c` factors.
* `Papers.arxiv_2409_14559.shortCoversCoreProg`: sublinear-time Word RAM short-cover routine.

## Main results

* `Papers.arxiv_2409_14559.short_cover_claim_disproof`: public disproof of literal Claim
  (`main.tex:281-283`).
* `Papers.arxiv_2409_14559.short_cover_iff_repaired`: sharp necessary and sufficient condition.
* `Papers.arxiv_2409_14559.realizes_shortCoversCoreProg`, `shortCoversCoreProg_spec`: uniform
  `Realizes .exact` certificate, functional correctness, and `O(n / c)` complexity bound.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Disproof of Claim (`main.tex:281-283`) and Sharp Repaired Equivalence -/

/-- Disproof of the literal Claim at `main.tex:281-283` (`arXiv:2409.14559`):
with `σ = 2`, `n = 4098`, `c = Nat.log 2 n / 6 = 2` (so `c ∣ n`, no padding needed),
`T = [0, 1] ++ List.replicate 4096 0`, and `i = 1`, the prefix `C = T[0 .. 1) = [0]` is a border
of `T` and covers the middle length-`c` part `[c .. 2c)` of every length-`3c` factor starting at
a multiple of `c`, yet `C` is not a cover of `T`. -/
theorem short_cover_claim_disproof :
    ∃ (T : List ℕ) (i : ℕ),
      let σ := 2
      let c := Nat.log σ T.length / 6
      (∀ a ∈ T, a < σ) ∧
      1 ≤ c ∧ c ∣ T.length ∧ 3 * c ≤ T.length ∧
      1 ≤ i ∧ i ≤ c ∧
      IsBorder (T.take i) T ∧
      (∀ k, k * c + 3 * c ≤ T.length →
        ∀ t, c ≤ t → t < 2 * c →
          ∃ p, OccursAt (T.take i) (subword T (k * c) (k * c + 3 * c)) p ∧
            p ≤ t ∧ t < p + i) ∧
      ¬ IsCover (T.take i) T := by
  let T : List ℕ := [0, 1] ++ List.replicate 4096 0
  have hTlen : T.length = 4098 := by
    simp only [T, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  have hc : Nat.log 2 T.length / 6 = 2 := by rw [hTlen]; decide
  have hget : ∀ j (hj : j < T.length), T[j]'hj = if j = 1 then 1 else 0 := by
    intro j hj
    rcases j with _ | _ | j
    · change ([0, 1] ++ List.replicate 4096 0)[0]'_ = _
      rw [List.getElem_append_left (by decide : 0 < ([0, 1] : List ℕ).length)]; rfl
    · change ([0, 1] ++ List.replicate 4096 0)[1]'_ = _
      rw [List.getElem_append_left (by decide : 1 < ([0, 1] : List ℕ).length)]; rfl
    · change ([0, 1] ++ List.replicate 4096 0)[j + 2]'_ = _
      rw [List.getElem_append_right (by simp : ([0, 1] : List ℕ).length ≤ j + 2)]
      simp only [List.getElem_replicate, show j + 2 ≠ 1 by omega, ↓reduceIte]
  have htake : T.take 1 = [0] := by
    change ([0, 1] ++ List.replicate 4096 0).take 1 = [0]
    rw [List.take_append_of_le_length (by decide : 1 ≤ ([0, 1] : List ℕ).length)]; rfl
  have hlen1 : (T.take 1).length = 1 := by rw [htake]; rfl
  refine ⟨T, 1, ?_, by omega, by rw [hc, hTlen]; decide, by omega, by omega, by omega,
    ?_, ?_, ?_⟩
  · intro a ha
    simp only [T, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at ha
    rcases ha with (rfl | rfl) | ⟨_, rfl⟩ <;> omega
  · refine ⟨List.take_prefix 1 T, ?_⟩
    rw [List.suffix_iff_eq_drop, hlen1, htake, hTlen]
    apply List.ext_getElem
    · simp only [List.length_cons, List.length_nil, List.length_drop, hTlen]
    · intro j hj1 hj2
      have hj0 : j = 0 := by simp at hj1; omega
      subst hj0; rw [List.getElem_drop]
      simpa using (hget 4097 (by omega)).symm
  · intro k hk t ht1 ht2
    rw [hc] at hk ht1 ht2 ⊢
    refine ⟨t, ?_, le_rfl, by omega⟩
    rw [occursAt_iff_getElem]
    have hsub_len : (subword T (k * 2) (k * 2 + 6)).length = 6 := by
      rw [length_subword_of_le (by omega)]; omega
    refine ⟨by rw [hsub_len, hlen1]; omega, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by rw [hlen1] at hj; omega
    subst hj0
    rw [getElem_subword (by rw [hsub_len]; omega), hget (k * 2 + (t + 0)) (by omega)]
    simp only [show k * 2 + (t + 0) ≠ 1 by omega, ↓reduceIte]
    exact (by rw [List.getElem_take]; exact hget 0 (by omega) :
      (T.take 1)[0]'(by rw [hlen1]; omega) = 0).symm
  · intro hcov
    obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 1 (by omega)
    rw [hlen1] at hp_gt
    have hp1 : p = 1 := by omega
    subst hp1
    have hg := hp_occ.getElem (j := 0) (by rw [hlen1]; omega)
    rw [hget 1 (by omega), show (T.take 1)[0]'(by rw [hlen1]; omega) = 0 by
      rw [List.getElem_take]; exact hget 0 (by omega)] at hg
    simp at hg

/-- Sharp repaired characterization of short covers (`main.tex:281-283`):
for `1 ≤ c`, `3 * c ≤ T.length`, and `1 ≤ i ≤ c`, `T[0 .. i)` covers `T` if and only if
occurrences of `T[0 .. i)` cover `[0 .. c)` inside `T[0 .. 2c)`, `[c .. 3c)` inside
`T[n - 3c .. n)`, and `[c .. 2c)` inside every factor `T[kc .. kc + 3c)` (`kc + 3c ≤ n`). -/
theorem short_cover_iff_repaired {α : Type*} {T : List α} {c i : ℕ}
    (hc : 1 ≤ c) (h3c : 3 * c ≤ T.length) (hi1 : 1 ≤ i) (hic : i ≤ c) :
    IsCover (T.take i) T ↔
      (∀ t < c,
        ∃ p, OccursAt (T.take i) (subword T 0 (2 * c)) p ∧ p ≤ t ∧ t < p + i) ∧
      (∀ t, c ≤ t → t < 3 * c →
        ∃ p, OccursAt (T.take i) (subword T (T.length - 3 * c) T.length) p ∧
          p ≤ t ∧ t < p + i) ∧
      (∀ k, k * c + 3 * c ≤ T.length →
        ∀ t, c ≤ t → t < 2 * c →
          ∃ p, OccursAt (T.take i) (subword T (k * c) (k * c + 3 * c)) p ∧
            p ≤ t ∧ t < p + i) := by
  have hilen : (T.take i).length = i := List.length_take_of_le (by omega)
  have hocc_sub : ∀ (a b p : ℕ), b ≤ T.length → a ≤ b →
      (OccursAt (T.take i) (subword T a b) p ↔
        p + i ≤ b - a ∧ OccursAt (T.take i) T (a + p)) := by
    intro a b p hb hab
    have hsub_len : (subword T a b).length = b - a := length_subword_of_le hb
    rw [occursAt_iff_getElem, occursAt_iff_getElem]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
      have hj' : j < i := by rwa [hilen] at hj
      have e := h2 j hj; rw [getElem_subword (by rw [hsub_len]; omega)] at e
      calc T[a + p + j]'(by omega) = T[a + (p + j)]'(by omega) := by congr 1; omega
        _ = (T.take i)[j]'hj := e
    · rintro ⟨h1, _, h2⟩
      refine ⟨by omega, fun j hj ↦ ?_⟩
      have hj' : j < i := by rwa [hilen] at hj
      rw [getElem_subword (by rw [hsub_len]; omega)]
      calc T[a + (p + j)]'(by omega) = T[a + p + j]'(by omega) := by congr 1; omega
        _ = (T.take i)[j]'hj := h2 j hj
  constructor
  · intro hcov
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 t (by omega)
      rw [hilen] at hp_gt
      exact ⟨p, (hocc_sub 0 (2 * c) p (by omega) (by omega)).mpr ⟨by omega, by simpa using hp_occ⟩,
        hp_le, hp_gt⟩
    · intro t ht1 ht2
      obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 (T.length - 3 * c + t) (by omega)
      rw [hilen] at hp_gt
      have hp_bound := hp_occ.1; rw [hilen] at hp_bound
      exact ⟨p - (T.length - 3 * c),
        (hocc_sub (T.length - 3 * c) T.length (p - (T.length - 3 * c)) le_rfl (by omega)).mpr
          ⟨by omega, by rwa [show T.length - 3 * c + (p - (T.length - 3 * c)) = p by omega]⟩,
        by omega, by omega⟩
    · intro k hk t ht1 ht2
      obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 (k * c + t) (by omega)
      rw [hilen] at hp_gt
      exact ⟨p - k * c,
        (hocc_sub (k * c) (k * c + 3 * c) (p - k * c) hk (by omega)).mpr
          ⟨by omega, by rwa [show k * c + (p - k * c) = p by omega]⟩,
        by omega, by omega⟩
  · rintro ⟨hpref, hsuf, hmid⟩
    refine ⟨by rw [hilen]; omega, fun t ht ↦ ?_⟩
    by_cases ht1 : t < c
    · obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hpref t ht1
      exact ⟨p, by simpa using ((hocc_sub 0 (2 * c) p (by omega) (by omega)).mp hp_occ).2,
        hp_le, by rw [hilen]; exact hp_gt⟩
    · by_cases ht2 : T.length - 2 * c ≤ t
      · obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hsuf (t - (T.length - 3 * c)) (by omega) (by omega)
        exact ⟨T.length - 3 * c + p,
          ((hocc_sub (T.length - 3 * c) T.length p le_rfl (by omega)).mp hp_occ).2,
          by omega, by rw [hilen]; omega⟩
      · set k := t / c - 1
        have hdiv_ge : 1 ≤ t / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
        have hkc_le : (k + 1) * c ≤ t := by
          rw [show k + 1 = t / c by omega, Nat.mul_comm]; exact Nat.mul_div_le t c
        have hkc_gt : t < (k + 2) * c := by
          have := Nat.lt_mul_div_succ t hc
          rwa [Nat.mul_comm, show t / c + 1 = k + 2 by omega] at this
        have hkc_mul1 : (k + 1) * c = k * c + c := Nat.add_one_mul k c
        have hkc_mul2 : (k + 2) * c = k * c + 2 * c := Nat.add_mul k 2 c
        have hk_bound : k * c + 3 * c ≤ T.length := by omega
        obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hmid k hk_bound (t - k * c) (by omega) (by omega)
        exact ⟨k * c + p, ((hocc_sub (k * c) (k * c + 3 * c) p hk_bound (by omega)).mp hp_occ).2,
          by omega, by rw [hilen]; omega⟩

/-! ## Pure Bitwise Interval-Coverage Checker (`coversRangeProg`) -/

/-- Pure reference function computing the rightmost position `≥ lo` covered greedily by occurrences
of `P` in `S` starting before step `k`. -/
@[expose] def coversRangeReach (S P : List ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | j + 1 =>
    let r := coversRangeReach S P lo j
    if j ≤ r ∧ OccursAt P S j then max r (j + P.length) else r

private theorem coversRangeReach_mono (S P : List ℕ) (lo : ℕ) {a b : ℕ} (hab : a ≤ b) :
    coversRangeReach S P lo a ≤ coversRangeReach S P lo b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    change coversRangeReach S P lo a ≤
      let r := coversRangeReach S P lo m
      if m ≤ r ∧ OccursAt P S m then max r (m + P.length) else r
    dsimp only
    split_ifs
    · exact ih.trans (le_max_left _ _)
    · exact ih

private theorem le_coversRangeReach (S P : List ℕ) (lo k : ℕ) :
    lo ≤ coversRangeReach S P lo k :=
  coversRangeReach_mono S P lo (Nat.zero_le k)

/-- Exact characterization of `coversRangeReach`: `hi ≤ coversRangeReach S P lo hi` holds if and
only if every position `t ∈ [lo .. hi)` is covered by an occurrence of `P` in `S`. -/
theorem le_coversRangeReach_iff {S P : List ℕ} {lo hi : ℕ} (_hlo : lo ≤ hi) :
    hi ≤ coversRangeReach S P lo hi ↔
      ∀ t, lo ≤ t → t < hi → ∃ p, OccursAt P S p ∧ p ≤ t ∧ t < p + P.length := by
  have hcov_below : ∀ k t, lo ≤ t → t < coversRangeReach S P lo k →
      ∃ p, OccursAt P S p ∧ p ≤ t ∧ t < p + P.length := by
    intro k
    induction k with
    | zero => intro t h1 h2; simp [coversRangeReach] at h2; omega
    | succ j ih =>
      intro t ht1 ht2
      simp only [coversRangeReach] at ht2
      split_ifs at ht2 with hcond
      · by_cases ht_old : t < coversRangeReach S P lo j
        · exact ih t ht1 ht_old
        · have ht_max : t < j + P.length := by omega
          exact ⟨j, hcond.2, by omega, ht_max⟩
      · exact ih t ht1 ht2
  constructor
  · intro hhi t ht1 ht2
    exact hcov_below hi t ht1 (lt_of_lt_of_le ht2 hhi)
  · intro hall
    by_contra hlt
    set r := coversRangeReach S P lo hi
    have hr_ge : lo ≤ r := le_coversRangeReach S P lo hi
    have hr_lt : r < hi := by omega
    obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hall r hr_ge hr_lt
    have hp_lt_hi : p < hi := by omega
    have hstuck : ∀ d, coversRangeReach S P lo p < p → coversRangeReach S P lo (p + d) < p := by
      intro d h0
      induction d with
      | zero => simpa using h0
      | succ d ihd =>
        rw [show p + (d + 1) = (p + d) + 1 by omega]
        simp only [coversRangeReach]
        split_ifs with hc
        · omega
        · exact ihd
    have hp_le_rp : p ≤ coversRangeReach S P lo p := by
      by_contra hltp
      have hfin := hstuck (hi - p) (by omega)
      rw [show p + (hi - p) = hi by omega] at hfin
      omega
    have hstep : p + P.length ≤ coversRangeReach S P lo (p + 1) := by
      simp only [coversRangeReach, hp_le_rp, hp_occ, and_self, ↓reduceIte]
      exact le_max_right _ _
    have hmon := coversRangeReach_mono S P lo (show p + 1 ≤ hi by omega)
    omega

/-- One step of the pure bitwise interval-coverage checker. -/
@[expose] def coversRangeStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))) :
    Memory.Prog (ℕ × ℕ) :=
  let ((((sVal, L), (patVal, i)), ((mask, b), (_lo, _hi))), (j, reach)) := p
  let reach' :=
    if j + i ≤ L then
      if j ≤ reach then
        if ((sVal >>> (j * b)) &&& mask) = patVal then
          max reach (j + i)
        else reach
      else reach
    else reach
  pure (j + 1, reach')

/-- Pure bitwise `O(hi)` Word RAM program checking whether packed pattern `patVal` (length `i`,
`mask = 2^(i*b) - 1`) covers `[lo .. hi)` inside packed factor `sVal` (length `L`). -/
@[expose] def coversRangeProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) : Memory.Prog ℕ := do
  let res ← iterate coversRangeStep d d.2.2.2 (0, d.2.2.1)
  pure (if d.2.2.2 ≤ res.2 then 1 else 0)

theorem clientState_coversRangeProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) (s : Memory.State) :
    (Memory.spec 0).clientState s (coversRangeProg d) = s := by
  have hloop : ∀ k st, (Memory.spec 0).clientState s (iterate coversRangeStep d k st) = s := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro st
      rw [show iterate coversRangeStep d (k + 1) st =
            coversRangeStep (d, st) >>= iterate coversRangeStep d k from rfl,
          StateTransitionSpec.clientState_bind]
      exact ih _
  unfold coversRangeProg
  rw [StateTransitionSpec.clientState_bind, hloop]
  rfl

@[simp]
theorem memoryCost_coversRangeProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) (s : Memory.State) :
    memoryCost (coversRangeProg d) s = 0 := by
  have hloop : ∀ k st, memoryCost (iterate coversRangeStep d k st) s = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro st
      rw [show iterate coversRangeStep d (k + 1) st =
            coversRangeStep (d, st) >>= iterate coversRangeStep d k from rfl,
          memoryCost_bind']
      change 0 + memoryCost (iterate coversRangeStep d k _) s = 0
      rw [ih]
  unfold coversRangeProg
  rw [memoryCost_bind', hloop]
  rfl

theorem validHistory_coversRangeProg (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (coversRangeProg d)) := by
  have hloop : ∀ k st,
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate coversRangeStep d k st)) := by
    intro k
    induction k with
    | zero => intro _; exact validHistory_pure _ _ _
    | succ k ih =>
      intro st
      rw [show iterate coversRangeStep d (k + 1) st =
            coversRangeStep (d, st) >>= iterate coversRangeStep d k from rfl]
      exact validHistory_bind_step (validHistory_pure _ _ _) (ih _)
  unfold coversRangeProg
  exact validHistory_bind_step (hloop _ _) (validHistory_pure _ _ _)

/-- Exact functional specification of `coversRangeProg` on packed words. -/
theorem clientResult_coversRangeProg {b lo hi : ℕ} {S P : List ℕ} (s : Memory.State)
    (hb : 0 < b) (hS : ∀ x ∈ S, x < 2 ^ b) (hP : ∀ x ∈ P, x < 2 ^ b) (hlo : lo ≤ hi) :
    let d := (((packFactor b S, S.length), (packFactor b P, P.length)),
      ((2 ^ (P.length * b) - 1, b), (lo, hi)))
    (Memory.spec 0).clientResult s (coversRangeProg d) = 1 ↔
      ∀ t, lo ≤ t → t < hi → ∃ p, OccursAt P S p ∧ p ≤ t ∧ t < p + P.length := by
  classical
  set d := (((packFactor b S, S.length), (packFactor b P, P.length)),
    ((2 ^ (P.length * b) - 1, b), (lo, hi)))
  have hstep_eq : ∀ j r,
      (Memory.spec 0).clientResult s (coversRangeStep (d, (j, r))) =
        (j + 1, if j ≤ r ∧ OccursAt P S j then max r (j + P.length) else r) := by
    intro j r
    simp only [coversRangeStep, d, StateTransitionSpec.clientResult_pure]
    congr 1
    by_cases hlen : j + P.length ≤ S.length
    · simp only [hlen, ↓reduceIte]
      have hocc_iff : ((packFactor b S >>> (j * b)) &&& (2 ^ (P.length * b) - 1) =
          packFactor b P) ↔ OccursAt P S j := by
        rw [packFactor_subword hb hS hlen]
        have hsub_len : (subword S j (j + P.length)).length = P.length := by
          rw [length_subword_of_le hlen]; omega
        have hsub_lt : ∀ x ∈ subword S j (j + P.length), x < 2 ^ b := fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
          rw [getElem_subword hq]; exact hS _ (List.getElem_mem _)
        constructor
        · intro heq
          have hs := packFactor_inj hb hsub_len hsub_lt hP heq
          exact occursAt_iff_subword.mpr ⟨hlen, hs⟩
        · intro hocc
          rw [(occursAt_iff_subword.mp hocc).2]
      by_cases hjr : j ≤ r
      · simp only [hjr, true_and, ↓reduceIte]
        by_cases hocc : OccursAt P S j
        · simp [hocc_iff.mpr hocc, hocc]
        · have hne : ¬ ((packFactor b S >>> (j * b)) &&& (2 ^ (P.length * b) - 1) =
              packFactor b P) := fun h ↦ hocc (hocc_iff.mp h)
          simp only [hne, hocc, ↓reduceIte]
      · simp [hjr]
    · have hno : ¬ OccursAt P S j := fun h ↦ hlen h.1
      simp [hlen, hno]
  have hiter : ∀ k st,
      st = (k, coversRangeReach S P lo k) →
      ∀ rem, (Memory.spec 0).clientResult s (iterate coversRangeStep d rem st) =
        (k + rem, coversRangeReach S P lo (k + rem)) := by
    intro k st hst rem
    induction rem generalizing k st with
    | zero => simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero]; exact hst
    | succ rem ih =>
      rw [show iterate coversRangeStep d (rem + 1) st =
            coversRangeStep (d, st) >>= iterate coversRangeStep d rem from rfl,
          StateTransitionSpec.clientResult_bind, hst, hstep_eq]
      change (Memory.spec 0).clientResult s
        (iterate coversRangeStep d rem (k + 1, coversRangeReach S P lo (k + 1))) = _
      rw [ih (k + 1) _ rfl]
      congr 1
      · omega
      · congr 1; omega
  unfold coversRangeProg; dsimp only
  rw [StateTransitionSpec.clientResult_bind, hiter 0 (0, lo) rfl hi, Nat.zero_add,
    StateTransitionSpec.clientResult_pure]
  dsimp only [d]
  split_ifs with h1
  · exact ⟨fun _ ↦ (le_coversRangeReach_iff hlo).mp h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd ((le_coversRangeReach_iff hlo).mpr h) h1⟩

/-- Uniform `Realizes .exact` certificate for `coversRangeProg` (`work = hi`). -/
theorem realizes_coversRangeProg :
    Realizes .exact coversRangeProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (((_, L), (_, i)), ((_, b), (lo, hi))) := d
        1 ≤ w ∧ lo ≤ hi ∧ hi ≤ L ∧ Fits w (L + i + 1) ∧ Fits w (hi * b))
      (fun d _ ↦ d.2.2.2) := by
  unfold coversRangeProg
  realize
  · rcases d with ⟨⟨⟨sVal, L⟩, ⟨patVal, i⟩⟩, ⟨⟨mask, b⟩, ⟨lo, hi⟩⟩⟩
    rcases h with ⟨hw1, hlo, hhi, hfitL, hfitB⟩
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦
      st.1 + rem = hi ∧ st.2 ≤ max hi (L + 1))
    · intro rem st s' hI
      refine ⟨?_, ?_⟩
      · have hj_mul : st.1 * b ≤ hi * b := Nat.mul_le_mul_right _ (by omega)
        dsimp only
        repeat' first
          | split_ifs
          | constructor
          | exact hfitL.of_le (by omega)
          | exact hfitB.of_le hj_mul
      · simp only [coversRangeStep, StateTransitionSpec.clientResult_pure]
        refine ⟨by omega, ?_⟩
        split_ifs <;> omega
    · exact ⟨Nat.zero_add _, by dsimp only; omega⟩
  · rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    exact Nat.one_lt_two_pow (by have := h.1; omega)
  · simp [iterationWork_zero]

/-! ## Checking All Seen Length-`3c` Factors (`checkFactorSetProg`) -/

/-- One step of scanning the `seen` table `[0 .. sz)` for a fixed short candidate `patVal`. -/
@[expose] def checkFactorSetStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let ((((seen, _sz), (patVal, i)), ((mask, b), c)), (x, ok)) := p
  do
    let flag ← Memory.read (seen + x)
    if flag = 0 then
      pure (x + 1, ok)
    else do
      let cov ← coversRangeProg (((x, 3 * c), (patVal, i)), ((mask, b), (c, 2 * c)))
      let ok' := if cov = 1 then ok else 0
      pure (x + 1, ok')

/-- Scans `seen[0 .. sz)` and returns `1` iff every marked factor `x` (`seen[x] ≠ 0`) has its middle
interval `[c .. 2c)` covered by `patVal`. -/
@[expose] def checkFactorSetProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) : Memory.Prog ℕ := do
  let res ← iterate checkFactorSetStep d d.1.1.2 (0, 1)
  pure res.2

theorem clientState_checkFactorSetProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkFactorSetProg d) = s := by
  have hstep : ∀ st, (Memory.spec 0).clientState s (checkFactorSetStep (d, st)) = s := by
    intro st
    unfold checkFactorSetStep
    dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_read]
    split_ifs
    · rfl
    · rw [StateTransitionSpec.clientState_bind, clientState_coversRangeProg]; rfl
  have hloop : ∀ k st, (Memory.spec 0).clientState s (iterate checkFactorSetStep d k st) = s := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro st
      rw [show iterate checkFactorSetStep d (k + 1) st =
            checkFactorSetStep (d, st) >>= iterate checkFactorSetStep d k from rfl,
          StateTransitionSpec.clientState_bind, hstep]
      exact ih _
  unfold checkFactorSetProg
  rw [StateTransitionSpec.clientState_bind, hloop]
  rfl

theorem memoryCost_checkFactorSetProg_le
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) (s : Memory.State) :
    memoryCost (checkFactorSetProg d) s ≤ d.1.1.2 := by
  have hstep : ∀ st, memoryCost (checkFactorSetStep (d, st)) s ≤ 1 := by
    intro st
    unfold checkFactorSetStep
    dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read]
    split_ifs
    · simp [memoryCost_pure]
    · rw [memoryCost_bind', memoryCost_coversRangeProg, memoryCost_pure]
  have hloop : ∀ k st, memoryCost (iterate checkFactorSetStep d k st) s ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp [iterate, memoryCost_pure]
    | succ k ih =>
      intro st
      rw [show iterate checkFactorSetStep d (k + 1) st =
            checkFactorSetStep (d, st) >>= iterate checkFactorSetStep d k from rfl,
          memoryCost_bind']
      have h1 := hstep st
      have h2 := ih ((Memory.spec 0).clientResult s (checkFactorSetStep (d, st)))
      have hst : (Memory.spec 0).clientState s (checkFactorSetStep (d, st)) = s := by
        unfold checkFactorSetStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read]
        split_ifs
        · rfl
        · rw [StateTransitionSpec.clientState_bind, clientState_coversRangeProg]; rfl
      rw [hst]; omega
  unfold checkFactorSetProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact hloop _ _

theorem validHistory_checkFactorSetProg {w : ℕ}
    {d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))} {s : Memory.State}
    (hfront : d.1.1.1 + d.1.1.2 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (checkFactorSetProg d)) := by
  rcases d with ⟨⟨⟨seen, sz⟩, ⟨patVal, i⟩⟩, ⟨⟨mask, b⟩, c⟩⟩
  dsimp only at hfront
  have hloop : ∀ k x ok, x + k ≤ sz →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (iterate checkFactorSetStep (((seen, sz), (patVal, i)), ((mask, b), c)) k (x, ok))) := by
    intro k
    induction k with
    | zero => intro _ _ _; exact validHistory_pure _ _ _
    | succ k ih =>
      intro x ok hxk
      rw [show iterate checkFactorSetStep (((seen, sz), (patVal, i)), ((mask, b), c)) (k + 1)
            (x, ok) =
            checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok)) >>=
              iterate checkFactorSetStep (((seen, sz), (patVal, i)), ((mask, b), c)) k from rfl]
      have hv_step : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s
            (checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok)))) := by
        unfold checkFactorSetStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        split_ifs
        · exact validHistory_pure _ _ _
        · exact validHistory_bind_step (validHistory_coversRangeProg w _ s)
            (by rw [clientState_coversRangeProg]; exact validHistory_pure _ _ _)
      have hst_step : (Memory.spec 0).clientState s
          (checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok))) = s := by
        unfold checkFactorSetStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read]
        split_ifs
        · rfl
        · rw [StateTransitionSpec.clientState_bind, clientState_coversRangeProg]; rfl
      have hres_fst : ((Memory.spec 0).clientResult s
          (checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok)))).1 =
            x + 1 := by
        unfold checkFactorSetStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs
        · rfl
        · rw [StateTransitionSpec.clientResult_bind]; rfl
      refine validHistory_bind_step hv_step ?_
      rw [hst_step]
      have hpair : (Memory.spec 0).clientResult s
          (checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok))) =
          (x + 1, ((Memory.spec 0).clientResult s
            (checkFactorSetStep ((((seen, sz), (patVal, i)), ((mask, b), c)), (x, ok)))).2) := by
        ext <;> [exact hres_fst; rfl]
      rw [hpair]
      exact ih (x + 1) _ (by omega)
  unfold checkFactorSetProg
  exact validHistory_bind_step (hloop sz 0 1 (by omega)) (validHistory_pure _ _ _)

/-- Uniform `Realizes .exact` certificate for `checkFactorSetProg` (`work = sz * (2 * c + 1)`). -/
theorem realizes_checkFactorSetProg :
    Realizes .exact checkFactorSetProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (((seen, sz), (_, i)), ((_, b), c)) := d
        2 ≤ w ∧ i ≤ c ∧ Fits w (seen + sz + 1) ∧ Fits w (4 * c + 1) ∧ Fits w (2 * c * b))
      (fun d _ ↦ d.1.1.2 * (2 * d.2.2 + 1)) := by
  unfold checkFactorSetProg checkFactorSetStep
  realize [realizes_coversRangeProg]
  · rcases d with ⟨⟨⟨seen, sz⟩, ⟨patVal, i⟩⟩, ⟨⟨mask, b⟩, c⟩⟩
    exact Nat.one_lt_two_pow (by have := h.1; omega)
  · rcases d with ⟨⟨⟨seen, sz⟩, ⟨patVal, i⟩⟩, ⟨⟨mask, b⟩, c⟩⟩
    rcases h with ⟨hw2, hic, hfitSeen, hfit4c, hfit2cb⟩
    have h4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw2
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦
      st.1 + rem = sz ∧ st.2 ≤ 1)
    · intro rem st s' hI
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | split_ifs
          | constructor
          | exact Nat.one_lt_two_pow (by omega)
          | exact (show Fits w _ by unfold Fits; omega)
          | exact hfitSeen.of_le (by omega)
          | exact hfit4c.of_le (by omega)
          | exact hfit2cb
          | omega
      · simp only [StateTransitionSpec.clientResult_bind, clientResult_read]
        split_ifs
        · simp only [StateTransitionSpec.clientResult_pure]; exact ⟨by omega, hI.2⟩
        · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
          refine ⟨by omega, ?_⟩
          split_ifs <;> omega
    · exact ⟨Nat.zero_add _, le_rfl⟩
  · have hwork : ∀ k st s',
        iterationWork
          (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) ↦
            do
              let flag ← Memory.read (p.1.1.1.1 + p.2.1)
              if flag = 0 then pure (p.2.1 + 1, p.2.2)
              else do
                let cov ← coversRangeProg
                  (((p.2.1, 3 * p.1.2.2), (p.1.1.2.1, p.1.1.2.2)),
                    ((p.1.2.1.1, p.1.2.1.2), (p.1.2.2, 2 * p.1.2.2)))
                let ok' := if cov = 1 then p.2.2 else 0
                pure (p.2.1 + 1, ok'))
          (fun p s'' ↦ if s''.mem (p.1.1.1.1 + p.2.1) = 0 then 0 else 2 * p.1.2.2)
          d k st s' ≤ k * (2 * d.2.2 + 1) := by
      intro k
      induction k with
      | zero => intro _ _; simp [iterationWork]
      | succ k ih =>
        intro st s'
        simp only [iterationWork]
        have hstep_le : (if s'.mem (d.1.1.1 + st.1) = 0 then 0 else 2 * d.2.2) ≤ 2 * d.2.2 := by
          split_ifs <;> omega
        refine le_trans (Nat.add_le_add (Nat.add_le_add hstep_le (ih _ _)) le_rfl) ?_
        exact (by ring : 2 * d.2.2 + k * (2 * d.2.2 + 1) + 1 = (k + 1) * (2 * d.2.2 + 1)).le
    exact hwork d.1.1.2 (0, 1) s

/-- Exact functional specification of `checkFactorSetProg` when `seen[x] = 1` precisely on the
packed factors `packFactor b (subword T (k * c) (k * c + 3 * c))`. -/
theorem clientResult_checkFactorSetProg {T : List ℕ} {b c i seen : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hic : i ≤ c) (h3c : 3 * c ≤ T.length)
    (hT : ∀ a ∈ T, a < 2 ^ b)
    (hseen : ∀ x < 2 ^ (3 * c * b),
      s.mem (seen + x) = 0 ↔
        ∀ k, k * c + 3 * c ≤ T.length →
          packFactor b (subword T (k * c) (k * c + 3 * c)) ≠ x) :
    let d := (((seen, 2 ^ (3 * c * b)), (packFactor b (T.take i), i)),
      ((2 ^ (i * b) - 1, b), c))
    (Memory.spec 0).clientResult s (checkFactorSetProg d) = 1 ↔
      ∀ k, k * c + 3 * c ≤ T.length →
        ∀ t, c ≤ t → t < 2 * c →
          ∃ p, OccursAt (T.take i) (subword T (k * c) (k * c + 3 * c)) p ∧
            p ≤ t ∧ t < p + i := by
  classical
  set sz := 2 ^ (3 * c * b)
  set P := T.take i
  have hPlen : P.length = i := List.length_take_of_le (by omega)
  have hP_lt : ∀ a ∈ P, a < 2 ^ b := fun a ha ↦ hT a (List.mem_of_mem_take ha)
  set d := (((seen, sz), (packFactor b P, i)), ((2 ^ (i * b) - 1, b), c))
  have hcov_x : ∀ x < sz,
      s.mem (seen + x) ≠ 0 →
      ((Memory.spec 0).clientResult s
        (coversRangeProg (((x, 3 * c), (packFactor b P, i)), ((2 ^ (i * b) - 1, b), (c, 2 * c)))) =
          1 ↔
        ∀ k, k * c + 3 * c ≤ T.length →
          packFactor b (subword T (k * c) (k * c + 3 * c)) = x →
          ∀ t, c ≤ t → t < 2 * c →
            ∃ p, OccursAt P (subword T (k * c) (k * c + 3 * c)) p ∧ p ≤ t ∧ t < p + i) := by
    intro x hx hne0
    have hex : ∃ k, k * c + 3 * c ≤ T.length ∧
        packFactor b (subword T (k * c) (k * c + 3 * c)) = x := by
      by_contra hno
      push Not at hno
      exact hne0 ((hseen x hx).mpr hno)
    obtain ⟨k0, hk0, hx0⟩ := hex
    set S0 := subword T (k0 * c) (k0 * c + 3 * c)
    have hS0_len : S0.length = 3 * c := by rw [length_subword_of_le hk0]; omega
    have hS0_lt : ∀ a ∈ S0, a < 2 ^ b := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
    have hres := clientResult_coversRangeProg (b := b) (lo := c) (hi := 2 * c) (S := S0) (P := P)
      s hb hS0_lt hP_lt (by omega)
    dsimp only at hres
    rw [hS0_len, hPlen, hx0] at hres
    rw [hres]
    constructor
    · intro hcond k hk hxk t ht1 ht2
      have hS_len : (subword T (k * c) (k * c + 3 * c)).length = 3 * c := by
        rw [length_subword_of_le hk]; omega
      have hS_lt : ∀ a ∈ subword T (k * c) (k * c + 3 * c), a < 2 ^ b := fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
      have hSeq : subword T (k * c) (k * c + 3 * c) = S0 :=
        packFactor_inj hb (by omega) hS_lt hS0_lt (hxk.trans hx0.symm)
      rw [hSeq]
      exact hcond t ht1 ht2
    · intro hall
      exact hall k0 hk0 hx0
  have hloop : ∀ rem x ok, x + rem ≤ sz → ok ≤ 1 →
      (((Memory.spec 0).clientResult s (iterate checkFactorSetStep d rem (x, ok))).2 = 1 ↔
        ok = 1 ∧ ∀ y, x ≤ y → y < x + rem → s.mem (seen + y) ≠ 0 →
          (Memory.spec 0).clientResult s
            (coversRangeProg
              (((y, 3 * c), (packFactor b P, i)), ((2 ^ (i * b) - 1, b), (c, 2 * c)))) = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro x ok _ _
      simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero]
      exact ⟨fun h ↦ ⟨h, fun _ h1 h2 _ ↦ by omega⟩, fun h ↦ h.1⟩
    | succ rem ih =>
      intro x ok hxrem hok
      rw [show iterate checkFactorSetStep d (rem + 1) (x, ok) =
            checkFactorSetStep (d, (x, ok)) >>= iterate checkFactorSetStep d rem from rfl,
          StateTransitionSpec.clientResult_bind]
      have hst_s : (Memory.spec 0).clientState s (checkFactorSetStep (d, (x, ok))) = s := by
        unfold checkFactorSetStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read]
        split_ifs
        · rfl
        · rw [StateTransitionSpec.clientState_bind, clientState_coversRangeProg]; rfl
      rw [hst_s]
      have hres_step : (Memory.spec 0).clientResult s (checkFactorSetStep (d, (x, ok))) =
          if s.mem (seen + x) = 0 then (x + 1, ok)
          else (x + 1, if (Memory.spec 0).clientResult s
              (coversRangeProg (((x, 3 * c), (packFactor b P, i)),
                ((2 ^ (i * b) - 1, b), (c, 2 * c)))) = 1 then ok else 0) := by
        unfold checkFactorSetStep; dsimp only [d]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        by_cases hflag : s.mem (seen + x) = 0
        · simp only [hflag, ↓reduceIte, StateTransitionSpec.clientResult_pure]
        · simp only [hflag, ↓reduceIte, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]
      rw [hres_step]
      by_cases hflag : s.mem (seen + x) = 0
      · simp only [hflag, ↓reduceIte]
        rw [ih (x + 1) ok (by omega) hok]
        constructor
        · rintro ⟨hok1, hall⟩
          refine ⟨hok1, fun y hy1 hy2 hyne ↦ ?_⟩
          by_cases hyx : y = x
          · subst hyx; exact absurd hflag hyne
          · exact hall y (by omega) (by omega) hyne
        · rintro ⟨hok1, hall⟩
          exact ⟨hok1, fun y hy1 hy2 hyne ↦ hall y (by omega) (by omega) hyne⟩
      · simp only [hflag, ↓reduceIte]
        set cov := (Memory.spec 0).clientResult s
          (coversRangeProg (((x, 3 * c), (packFactor b P, i)), ((2 ^ (i * b) - 1, b), (c, 2 * c))))
        have hok'_le : (if cov = 1 then ok else 0) ≤ 1 := by split_ifs <;> omega
        rw [ih (x + 1) _ (by omega) hok'_le]
        constructor
        · rintro ⟨hok1, hall⟩
          have hcov1 : cov = 1 := by by_contra hne; simp [hne] at hok1
          have hok_old : ok = 1 := by simpa [hcov1] using hok1
          refine ⟨hok_old, fun y hy1 hy2 hyne ↦ ?_⟩
          by_cases hyx : y = x
          · subst hyx; exact hcov1
          · exact hall y (by omega) (by omega) hyne
        · rintro ⟨hok1, hall⟩
          have hcov1 : cov = 1 := hall x le_rfl (by omega) hflag
          refine ⟨by simp [hcov1, hok1], fun y hy1 hy2 hyne ↦ hall y (by omega) (by omega) hyne⟩
  unfold checkFactorSetProg; dsimp only
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  rw [hloop sz 0 1 (by omega) le_rfl]
  simp only [true_and, Nat.zero_le, true_implies, Nat.zero_add]
  constructor
  · intro hall k hk t ht1 ht2
    set x := packFactor b (subword T (k * c) (k * c + 3 * c))
    have hsub_len : (subword T (k * c) (k * c + 3 * c)).length = 3 * c := by
      rw [length_subword_of_le hk]; omega
    have hsub_lt : ∀ a ∈ subword T (k * c) (k * c + 3 * c), a < 2 ^ b := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
    have hx_lt : x < sz := by
      have h := packFactor_lt hsub_lt; rwa [hsub_len] at h
    have hx_ne : s.mem (seen + x) ≠ 0 := fun h0 ↦ (hseen x hx_lt).mp h0 k hk rfl
    exact (hcov_x x hx_lt hx_ne).mp (hall x hx_lt hx_ne) k hk rfl t ht1 ht2
  · intro hall x hx hne0
    exact (hcov_x x hx hne0).mpr fun k hk _ t ht1 ht2 ↦ hall k hk t ht1 ht2

/-! ## Sublinear Short-Covers Word RAM Core (`shortCoversCoreProg`) -/

/-- Loop 1 step: read the `k`-th length-`3c` factor starting at `k * c` and mark `seen[x] := 1`. -/
@[expose] def markSeenStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((((base, b), (w, c)), seen), k) := p
  do
    let x ← readBlockProg (((base, k * c), (b, w)), 3 * c * b)
    Memory.write (seen + x) 1
    pure (k + 1)

/-- Loop 2 step: test candidate length `i ∈ [1 .. c]` against prefix, suffix, and `seen` table. -/
@[expose] def shortCoversOuterStep
    (p : (((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))) : Memory.Prog ℕ :=
  let (((((seen, sz), (pref2c, suf3c)), ((b, c), (outFlags, _))), i)) := p
  do
    let mask := (1 <<< (i * b)) - 1
    let patVal := pref2c &&& mask
    let ok1 ← coversRangeProg (((pref2c, 2 * c), (patVal, i)), ((mask, b), (0, c)))
    let ok2 ← coversRangeProg (((suf3c, 3 * c), (patVal, i)), ((mask, b), (c, 3 * c)))
    let ok3 ← checkFactorSetProg (((seen, sz), (patVal, i)), ((mask, b), c))
    let ans := if ok1 = 1 then if ok2 = 1 then if ok3 = 1 then 1 else 0 else 0 else 0
    Memory.write (outFlags + i) ans
    pure (i + 1)

/-- Sublinear-time Word RAM core for short covers in `[1 .. c]` (`main.tex:225-296`, repaired):
given `(((base, n), (b, w)), c)` with `2 ≤ c`, `3 * c ≤ n`, `3 * c * b < w`, allocates a
size-`(c + 1)` array `outFlags` where `outFlags[i] = 1 ↔ IsCover (T.take i) T` for all `1 ≤ i ≤ c`,
and returns `outFlags`. -/
@[expose] def shortCoversCoreProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((base, n), (b, w)), c) := d
  let sz := 1 <<< (3 * c * b)
  let numBlocks := (n - 3 * c) / c + 1
  do
    let seen ← Memory.alloc sz
    let outFlags ← Memory.alloc (c + 1)
    let _ ← iterate markSeenStep (((base, b), (w, c)), seen) numBlocks 0
    let pref2c ← readBlockProg (((base, 0), (b, w)), 2 * c * b)
    let suf3c ← readBlockProg (((base, n - 3 * c), (b, w)), 3 * c * b)
    let _ ← iterate shortCoversOuterStep
      (((seen, sz), (pref2c, suf3c)), ((b, c), (outFlags, 0))) c 1
    pure outFlags

/-- Arithmetic inequality certifying `O(c^2 * 2^(3 * b * c)) ≤ O(n / c)` whenever
`c = Nat.log 2 n / (8 * b)` and `2 ≤ c`. -/
theorem shortCovers_table_bound {n b : ℕ} (hb : 1 ≤ b)
    (hc : 2 ≤ Nat.log 2 n / (8 * b)) :
    let c := Nat.log 2 n / (8 * b)
    2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) ≤ n / c ∧
    3 * c ≤ n ∧
    3 * c * b < Nat.log 2 n := by
  set L := Nat.log 2 n
  set c := L / (8 * b)
  have hL16 : 16 ≤ L := by
    have h1 := (Nat.le_div_iff_mul_le (show 0 < 8 * b by omega)).mp hc
    omega
  have h8bc_le : 8 * b * c ≤ L := Nat.mul_div_le L (8 * b)
  have h3cb_lt : 3 * c * b < L := by nlinarith
  have hc_le : c ≤ L / 8 := by
    have : 8 ≤ 8 * b := by omega
    exact Nat.div_le_div_left this (by omega)
  have hn0 : n ≠ 0 := by rintro rfl; simp [L] at hL16
  have h2L_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hpoly : ∀ k, 16 ≤ k → (k / 8) * ((k / 8) * (2 * (k / 8) + 3) + 1) ≤ 2 ^ (5 * k / 8) := by
    intro k hk
    have hbase : ∀ q, 2 ≤ q → q * (q * (2 * q + 3) + 1) ≤ 2 ^ (5 * q) := by
      intro q hq
      induction q with
      | zero => omega
      | succ q ihq =>
        by_cases hq2 : q < 2
        · have : q = 1 := by omega
          subst this; decide
        · have hpow : 2 ^ (5 * (q + 1)) = 32 * 2 ^ (5 * q) := by
            rw [show 5 * (q + 1) = 5 * q + 5 by omega, Nat.pow_add]; ring
          rw [hpow]
          have hstep : (q + 1) * ((q + 1) * (2 * (q + 1) + 3) + 1) ≤
              32 * (q * (q * (2 * q + 3) + 1)) := by
            have hq2' : 2 ≤ q := by omega
            have hq_sq : 4 ≤ q * q := Nat.mul_le_mul hq2' hq2'
            zify at hq2' hq_sq ⊢; nlinarith
          exact hstep.trans (Nat.mul_le_mul_left 32 (ihq (by omega)))
    exact (hbase (k / 8) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul_le : 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) * c ≤ n := by
    have h1 : 3 * c * b ≤ 3 * L / 8 := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by linarith)
    have h2 : c * (c * (2 * c + 3) + 1) ≤ 2 ^ (5 * L / 8) :=
      (Nat.mul_le_mul hc_le (Nat.add_le_add_right (Nat.mul_le_mul hc_le (by omega)) 1)).trans
        (hpoly L hL16)
    calc 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) * c
        = 2 ^ (3 * c * b) * (c * (c * (2 * c + 3) + 1)) := by ring
      _ ≤ 2 ^ (3 * L / 8) * 2 ^ (5 * L / 8) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1) h2
      _ = 2 ^ (3 * L / 8 + 5 * L / 8) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := h2L_le
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr hmul_le, ?_, h3cb_lt⟩
  have h2 : L ≤ n := Nat.log_le_self 2 n; omega

/-- Uniform `Realizes .exact` certificate for `shortCoversCoreProg`. -/
theorem realizes_shortCoversCoreProg :
    Realizes .exact shortCoversCoreProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (((base, n), (b, w')), c) := d
        w = w' ∧ 2 ≤ w ∧ 1 ≤ b ∧ b ≤ w ∧ 2 ≤ c ∧ 3 * c ≤ n ∧ 3 * c * b < w ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (s.frontier + 2 ^ (3 * c * b) + c + 2) ∧
        Fits w (n + 1))
      (fun d _ ↦
        let (((_, n), (b, _)), c) := d
        ((n - 3 * c) / c + 1) + c * (2 ^ (3 * c * b) * (2 * c + 1) + 4 * c + 1)) := by
  unfold shortCoversCoreProg markSeenStep shortCoversOuterStep
  realize [realizes_readBlockProg, realizes_coversRangeProg, realizes_checkFactorSetProg]
  all_goals
    try (
      rcases d with ⟨⟨⟨base, n⟩, ⟨b, w'⟩⟩, c⟩
      rcases h with ⟨hw_eq, hw2, hb1, hbw, hc2, h3c, h3cb, hfitBase, hfitFront, hfitN⟩
      try dsimp only
      have h4 : 4 ≤ 2 ^ w := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw2
      have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
      have hsz_eq : 1 <<< (3 * c * b) = 2 ^ (3 * c * b) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hsz_lt : 2 ^ (3 * c * b) < 2 ^ w := Nat.pow_lt_pow_right (by decide) h3cb
      have hdiv_le : (n - 3 * c) / c ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have h2cb : 2 * c * b < w := by nlinarith
      first
        | omega
        | exact (show Fits w _ by unfold Fits; omega)
        | exact hfitN.of_le (by omega)
        | exact ⟨n, hw_eq, by omega, hbw, by omega, by omega, hfitBase⟩)
  -- Loop 1 (`markSeenStep`) safety
  · rcases d with ⟨⟨⟨base, n⟩, ⟨b, w'⟩⟩, c⟩
    rcases h with ⟨hw_eq, hw2, hb1, hbw, hc2, h3c, h3cb, hfitBase, hfitFront, hfitN⟩
    have hsz_eq : 1 <<< (3 * c * b) = 2 ^ (3 * c * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    apply iterationSafe_of_stepInv (I := fun rem (k : ℕ) _ ↦ k + rem = (n - 3 * c) / c + 1)
    · intro rem k s' hk
      have hk_le_n : k ≤ n :=
        (show k ≤ (n - 3 * c) / c by omega).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      have hkc_lt : k * c < n := by
        have h1 : k ≤ (n - 3 * c) / c := by omega
        have h2 : k * c ≤ n - 3 * c :=
          (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
        omega
      refine ⟨?_, ?_⟩
      · dsimp only
        have hlt_x : readBitSlice base (wordOffset b w' (k * c))
            (bitOffset b w' (k * c)) (3 * c * b) w' s'.mem < 2 ^ (3 * c * b) :=
          readBitSlice_lt _ _ _ _ _ _
        repeat' first
          | apply And.intro
          | exact Nat.one_lt_two_pow (by omega)
          | exact (show Fits w _ by unfold Fits; omega)
          | exact hfitN.of_le (by omega)
          | exact hfitFront.of_le (by rw [clientResult_readBlockProg]; omega)
          | exact ⟨n, hw_eq, by omega, hbw, h3cb, hkc_lt, hfitBase⟩
      · simp only [StateTransitionSpec.clientResult_bind, clientResult_readBlockProg,
          StateTransitionSpec.clientResult_pure]
        omega
    · exact Nat.zero_add _
  -- Loop 2 (`shortCoversOuterStep`) safety
  · rcases d with ⟨⟨⟨base, n⟩, ⟨b, w'⟩⟩, c⟩
    rcases h with ⟨hw_eq, hw2, hb1, hbw, hc2, h3c, h3cb, hfitBase, hfitFront, hfitN⟩
    have hsz_eq : 1 <<< (3 * c * b) = 2 ^ (3 * c * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    have h3c_lt : 3 * c < 2 ^ (3 * c * b) := lt_of_le_of_lt (by nlinarith) Nat.lt_two_pow_self
    apply iterationSafe_of_stepInv (I := fun rem (i : ℕ) _ ↦ 1 ≤ i ∧ i + rem = c + 1)
    · intro rem i s' hi
      have hib : i * b < w := by nlinarith
      have hcb : c * b < w := by nlinarith
      have h2cb : 2 * c * b < w := by nlinarith
      have h1_sh : 1 <<< (i * b) = 2 ^ (i * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h1_pos : 1 ≤ 1 <<< (i * b) := by rw [h1_sh]; exact Nat.two_pow_pos _
      have h1_fit : Fits w (1 <<< (i * b)) := by
        change 1 <<< (i * b) < 2 ^ w; rw [h1_sh]; exact Nat.pow_lt_pow_right (by decide) hib
      have hfit1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have hfit2 : Fits w 2 := by unfold Fits; omega
      have hfit3 : Fits w 3 := by unfold Fits; omega
      have hfitSz : Fits w (2 ^ (3 * c * b)) := Nat.pow_lt_pow_right (by decide) h3cb
      have hfitW : ∀ x, x < w → Fits w x := fun x hx ↦ by unfold Fits; omega
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hsz_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ⟨⟨hfitN.of_le (by omega), hfit2⟩, ⟨h1_pos, h1_fit, hfitW _ hib⟩,
            ⟨h1_pos, h1_fit, hfitW _ hib⟩, by omega, Nat.zero_le _, by omega,
            hfitFront.of_le (by omega), hfitW _ hcb⟩
        · exact ⟨⟨hfitN.of_le (by omega), hfit3⟩, ⟨h1_pos, h1_fit, hfitW _ hib⟩,
            ⟨h1_pos, h1_fit, hfitW _ hib⟩, by omega, by omega, le_rfl,
            hfitFront.of_le (by omega), hfitW _ h3cb⟩
        · exact ⟨⟨hfitSz, hfitW _ h3cb, hfitN.of_le (by omega), hfit3⟩,
            ⟨h1_pos, h1_fit, hfitW _ hib⟩, ⟨h1_pos, h1_fit, hfitW _ hib⟩,
            hw2, by omega, hfitFront.of_le (by omega), hfitFront.of_le (by omega), hfitW _ h2cb⟩
        · refine ⟨⟨hfitFront.of_le (by omega), hfit1, ?_⟩, hfitN.of_le (by omega)⟩
          split_ifs <;> simp [hfit1]
      · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        omega
    · exact ⟨le_rfl, by omega⟩
  -- Work comparison
  · have hsz_eq : 1 <<< (3 * d.2 * d.1.2.1) = 2 ^ (3 * d.2 * d.1.2.1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hwork2 : ∀ {α : Type} (body : α × ℕ → Memory.Prog ℕ) (D : α)
        (k st : ℕ) (s' : Memory.State),
        iterationWork body
          (fun _ _ ↦ d.2 + (3 * d.2 + (1 <<< (3 * d.2 * d.1.2.1)) * (2 * d.2 + 1))) D k st s' =
          k * (2 ^ (3 * d.2 * d.1.2.1) * (2 * d.2 + 1) + 4 * d.2 + 1) := by
      intro α body D k
      induction k with
      | zero => intro _ _; simp [iterationWork]
      | succ k ih => intro st s'; simp only [iterationWork]; rw [ih, hsz_eq]; ring
    simp only [hwork2]
    rcases d with ⟨⟨⟨_, n⟩, ⟨b, _⟩⟩, c⟩
    dsimp only
    have := Nat.zero_le ((n - 3 * c) / c)
    omega

/-- Correctness, admissibility, and memory-cost bound for `shortCoversCoreProg`. -/
theorem shortCoversCoreProg_spec {T : List ℕ} {base b w c : ℕ} {s : Memory.State}
    (hb : 1 ≤ b) (hw : 2 ≤ w) (hc : 2 ≤ c) (h3c : 3 * c ≤ T.length)
    (h3cb : 3 * c * b < w) (hT : ∀ a ∈ T, a < 2 ^ b)
    (hpack : base + packedWords T.length b w ≤ s.frontier)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hfitF : Fits w (s.frontier + 2 ^ (3 * c * b) + c + 2)) :
    let d := (((base, T.length), (b, w)), c)
    let outFlags := (Memory.spec w).clientResult s (shortCoversCoreProg d)
    let s' := (Memory.spec w).clientState s (shortCoversCoreProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shortCoversCoreProg d)) ∧
    memoryCost (shortCoversCoreProg d) s ≤
      2 ^ (3 * c * b) * (c + 1) + 3 * ((T.length - 3 * c) / c + 1) + 2 * c + 7 ∧
    outFlags = s.frontier + 2 ^ (3 * c * b) ∧
    s'.frontier = s.frontier + 2 ^ (3 * c * b) + c + 1 ∧
    (∀ addr < s.frontier, s'.mem addr = s.mem addr) ∧
    (∀ i, 1 ≤ i → i ≤ c →
      s'.mem (outFlags + i) = if IsCover (T.take i) T then 1 else 0) := by
  classical
  set n := T.length
  set sz := 2 ^ (3 * c * b)
  set numBlocks := (n - 3 * c) / c + 1
  set seen := s.frontier
  set outFlags := s.frontier + sz
  have hsz_eq : 1 <<< (3 * c * b) = sz := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  -- State after both `alloc`s: `s1` (after `alloc sz`), `s2` (after `alloc (c + 1)`).
  set s1 : Memory.State := (Memory.spec 0).clientState s (Memory.alloc sz)
  set s2 : Memory.State := (Memory.spec 0).clientState s1 (Memory.alloc (c + 1))
  have hseen_eq : seen = s.frontier := rfl
  have hs1_front : s1.frontier = s.frontier + sz := rfl
  have hs2_front : s2.frontier = s.frontier + sz + (c + 1) := rfl
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier sz a = s.mem a; unfold clear; split_ifs <;> omega
  have hs1_zero : ∀ a, s.frontier ≤ a → a < s.frontier + sz → s1.mem a = 0 := fun a h1 h2 ↦ by
    change clear s.mem s.frontier sz a = 0; unfold clear; split_ifs <;> omega
  have hs2_pres : ∀ a < s.frontier + sz, s2.mem a = s1.mem a := fun a ha ↦ by
    change clear s1.mem s1.frontier (c + 1) a = s1.mem a; unfold clear; rw [hs1_front]
    split_ifs <;> omega
  -- Loop 1 (`markSeenStep`): preserves `mem` outside `[seen, seen + sz)`, preserves `frontier`,
  -- marks `mem (seen + x) = 1` for all `x = packFactor b (subword T (k * c) (k * c + 3 * c))`.
  set D1 := (((base, b), (w, c)), seen)
  have hloop1 : ∀ k st (sCur : Memory.State),
      st + k ≤ numBlocks →
      sCur.frontier = s2.frontier →
      (∀ a < s.frontier, sCur.mem a = s.mem a) →
      (∀ a, seen + sz ≤ a → sCur.mem a = s2.mem a) →
      (∀ x < sz, sCur.mem (seen + x) = 0 ↔
        ∀ j < st, packFactor b (subword T (j * c) (j * c + 3 * c)) ≠ x) →
      let sEnd := (Memory.spec 0).clientState sCur (iterate markSeenStep D1 k st)
      (Memory.spec w).ValidHistory sCur
        ((Memory.spec w).clientHistory sCur (iterate markSeenStep D1 k st)) ∧
      memoryCost (iterate markSeenStep D1 k st) sCur ≤ 3 * k ∧
      sEnd.frontier = s2.frontier ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ a, seen + sz ≤ a → sEnd.mem a = s2.mem a) ∧
      (∀ x < sz, sEnd.mem (seen + x) = 0 ↔
        ∀ j < st + k, packFactor b (subword T (j * c) (j * c + 3 * c)) ≠ x) := by
    intro k
    induction k with
    | zero =>
      intro st sCur _ hfr hpre hpost hseen
      refine ⟨validHistory_pure _ _ _, by simp [iterate, memoryCost_pure], hfr, hpre, hpost, ?_⟩
      change ∀ x < sz, sCur.mem (seen + x) = 0 ↔
        ∀ j < st + 0, packFactor b (subword T (j * c) (j * c + 3 * c)) ≠ x
      simpa only [Nat.add_zero] using hseen
    | succ k ih =>
      intro st sCur hstk hfr hpre hpost hseen
      have hst_bound : st * c + 3 * c ≤ n := by
        have h1 : st ≤ (n - 3 * c) / c := by omega
        have h2 : st * c ≤ n - 3 * c :=
          (Nat.mul_le_mul_right c h1).trans (Nat.div_mul_le_self _ _)
        omega
      have hread_cur : ∀ j (hj : j < n), readPacked base b w sCur.mem j = T[j]'hj := by
        intro j hj
        have hcongr := readPacked_congr (base := base) (N := n) (k := b) (w := w) (by omega)
          (fun addr ⟨ha1, ha2⟩ ↦ hpre addr (by omega)) hj
        rw [hcongr]; exact hread j hj
      set x := packFactor b (subword T (st * c) (st * c + 3 * c))
      have hx_lt : x < sz := by
        have hsub_len : (subword T (st * c) (st * c + 3 * c)).length = 3 * c := by
          rw [length_subword_of_le hst_bound]; omega
        have hsub_lt : ∀ a ∈ subword T (st * c) (st * c + 3 * c), a < 2 ^ b := fun a ha ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
        have h := packFactor_lt hsub_lt; rwa [hsub_len] at h
      have hrb_val : (Memory.spec 0).clientResult sCur
          (readBlockProg (((base, st * c), (b, w)), 3 * c * b)) = x := by
        rw [clientResult_readBlockProg]
        exact readBitSlice_eq_packFactor hb (by omega) (by omega) hst_bound hT hread_cur
      have hstep_res : (Memory.spec 0).clientResult sCur (markSeenStep (D1, st)) = st + 1 := by
        unfold markSeenStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg, hrb_val,
          StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState sCur (markSeenStep (D1, st)) =
          ⟨Function.update sCur.mem (seen + x) 1, sCur.frontier⟩ := by
        unfold markSeenStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hrb_val,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hstep_hv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur (markSeenStep (D1, st))) := by
        unfold markSeenStep; dsimp only [D1]
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega)
            (by rw [hfr, hs2_front, ← hseen_eq]; omega)) ?_
        rw [clientState_readBlockProg, hrb_val]
        exact validHistory_write_bind (by rw [hfr, hs2_front, hseen_eq]; omega)
          (Nat.one_lt_two_pow (by omega)) (validHistory_pure _ _ _)
      have hstep_cost : memoryCost (markSeenStep (D1, st)) sCur = 3 := by
        unfold markSeenStep; dsimp only
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hrb_val,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      set sNext := (Memory.spec 0).clientState sCur (markSeenStep (D1, st))
      have ih' := ih (st + 1) sNext (by omega) (by rw [hstep_st]; exact hfr)
        (fun a ha ↦ by
          rw [hstep_st]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
        (fun a ha ↦ by
          rw [hstep_st]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpost a ha)
        (fun y hy ↦ by
          rw [hstep_st]; dsimp only
          by_cases hyx : y = x
          · subst hyx
            rw [Function.update_self]
            constructor
            · intro h; omega
            · intro hall; exact absurd rfl (hall st (by omega))
          · rw [Function.update_of_ne (by omega), hseen y hy]
            constructor
            · intro hall j hj
              by_cases hjst : j = st
              · subst hjst; exact Ne.symm hyx
              · exact hall j (by omega)
            · intro hall j hj; exact hall j (by omega))
      rw [show iterate markSeenStep D1 (k + 1) st =
            markSeenStep (D1, st) >>= iterate markSeenStep D1 k from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine validHistory_bind_step hstep_hv ?_
        rw [hstep_res]
        exact ih'.1
      · rw [memoryCost_bind', hstep_cost, hstep_res]
        have := ih'.2.1; change 3 + memoryCost _ sNext ≤ _; omega
      · rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.1
      · intro a ha; rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.1 a ha
      · intro a ha; rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.2.1 a ha
      · intro y hy; rw [StateTransitionSpec.clientState_bind, hstep_res]
        simpa only [show st + 1 + k = st + (k + 1) by omega] using ih'.2.2.2.2.2 y hy
  -- Apply Loop 1 starting from `s2`.
  have h1 := hloop1 numBlocks 0 s2 (by omega) rfl
    (fun a ha ↦ by rw [hs2_pres a (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)), hs1_pres a ha])
    (fun _ _ ↦ rfl)
    (fun x hx ↦ by
      rw [hs2_pres (seen + x) (by rw [hseen_eq]; omega),
        hs1_zero (seen + x) (by rw [hseen_eq]; omega) (by rw [hseen_eq]; omega)]
      simp)
  set s3 := (Memory.spec 0).clientState s2 (iterate markSeenStep D1 numBlocks 0)
  have hread_s3 : ∀ j (hj : j < n), readPacked base b w s3.mem j = T[j]'hj := by
    intro j hj
    have hcongr := readPacked_congr (base := base) (N := n) (k := b) (w := w) (by omega)
      (fun addr ⟨ha1, ha2⟩ ↦ h1.2.2.2.1 addr (by omega)) hj
    rw [hcongr]; exact hread j hj
  have hseen_s3 : ∀ x < sz, s3.mem (seen + x) = 0 ↔
      ∀ k, k * c + 3 * c ≤ n → packFactor b (subword T (k * c) (k * c + 3 * c)) ≠ x := by
    intro x hx
    rw [h1.2.2.2.2.2 x hx]
    constructor
    · intro hall k hk
      have hk_lt : k < 0 + numBlocks := by
        have h1' : k * c ≤ n - 3 * c := by omega
        have h2' : k ≤ (n - 3 * c) / c := (Nat.le_div_iff_mul_le (by omega)).mpr h1'
        omega
      exact hall k hk_lt
    · intro hall k hk
      have h1' : k ≤ (n - 3 * c) / c := by omega
      have h2' : k * c ≤ n - 3 * c :=
        (Nat.mul_le_mul_right c h1').trans (Nat.div_mul_le_self _ _)
      exact hall k (by omega)
  have h2cb : 2 * c * b < w := by nlinarith
  have hpref2c_val : (Memory.spec 0).clientResult s3
      (readBlockProg (((base, 0), (b, w)), 2 * c * b)) = packFactor b (subword T 0 (2 * c)) := by
    rw [clientResult_readBlockProg]
    simpa only [Nat.zero_add] using
      readBitSlice_eq_packFactor (pos := 0) (k := 2 * c) hb (by omega) h2cb.le (by omega) hT
        hread_s3
  have hsuf3c_val : (Memory.spec 0).clientResult s3
      (readBlockProg (((base, n - 3 * c), (b, w)), 3 * c * b)) =
        packFactor b (subword T (n - 3 * c) n) := by
    rw [clientResult_readBlockProg]
    have h := readBitSlice_eq_packFactor (base := base) (b := b) (w := w) (pos := n - 3 * c)
      (k := 3 * c) (T := T) (mem := s3.mem) hb (by omega) (by omega) (by omega) hT hread_s3
    rwa [show n - 3 * c + 3 * c = n by omega] at h
  -- Loop 2 (`shortCoversOuterStep`): iterates `i = 1 .. c`, writing `outFlags + i`.
  set pref2c := packFactor b (subword T 0 (2 * c))
  set suf3c := packFactor b (subword T (n - 3 * c) n)
  set D2 := (((seen, sz), (pref2c, suf3c)), ((b, c), (outFlags, 0)))
  have hloop2 : ∀ rem i (sCur : Memory.State),
      1 ≤ i → i + rem ≤ c + 1 →
      sCur.frontier = s2.frontier →
      (∀ a < seen + sz, sCur.mem a = s3.mem a) →
      (∀ j, 1 ≤ j → j < i → sCur.mem (outFlags + j) = if IsCover (T.take j) T then 1 else 0) →
      let sEnd := (Memory.spec 0).clientState sCur (iterate shortCoversOuterStep D2 rem i)
      (Memory.spec w).ValidHistory sCur
        ((Memory.spec w).clientHistory sCur (iterate shortCoversOuterStep D2 rem i)) ∧
      memoryCost (iterate shortCoversOuterStep D2 rem i) sCur ≤ rem * (sz + 1) ∧
      sEnd.frontier = s2.frontier ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ j, 1 ≤ j → j < i + rem →
        sEnd.mem (outFlags + j) = if IsCover (T.take j) T then 1 else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro i sCur _ _ hfr hpres hflags
      refine ⟨validHistory_pure _ _ _, by simp [iterate, memoryCost_pure], hfr,
        fun a ha ↦
          (hpres a (by rw [hseen_eq]; exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))).trans
            (h1.2.2.2.1 a ha), ?_⟩
      change ∀ j, 1 ≤ j → j < i + 0 →
        sCur.mem (outFlags + j) = if IsCover (T.take j) T then 1 else 0
      simpa only [Nat.add_zero] using hflags
    | succ rem ih =>
      intro i sCur hi1 hirem hfr hpres hflags
      have hic : i ≤ c := by omega
      have hmask_eq : (1 <<< (i * b)) - 1 = 2 ^ (i * b) - 1 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hsub2_lt : ∀ a ∈ subword T 0 (2 * c), a < 2 ^ b := fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
      have hsub3_lt : ∀ a ∈ subword T (n - 3 * c) n, a < 2 ^ b := fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [getElem_subword hj]; exact hT _ (List.getElem_mem _)
      have hP_lt : ∀ a ∈ T.take i, a < 2 ^ b := fun a ha ↦ hT a (List.mem_of_mem_take ha)
      have hsub2_len : (subword T 0 (2 * c)).length = 2 * c := by
        rw [length_subword_of_le (by omega)]; omega
      have hsub3_len : (subword T (n - 3 * c) n).length = 3 * c := by
        rw [length_subword_of_le le_rfl]; omega
      have hPlen : (T.take i).length = i := List.length_take_of_le (by omega)
      have hpat_eq : pref2c &&& (2 ^ (i * b) - 1) = packFactor b (T.take i) := by
        have h := packFactor_subword (b := b) (S := subword T 0 (2 * c)) (i := 0) (len := i)
          hb hsub2_lt (by omega)
        simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.zero_add] at h
        rw [h, subword_subword_zero (by omega)]
      have hok1_iff : (Memory.spec 0).clientResult sCur
          (coversRangeProg (((pref2c, 2 * c), (packFactor b (T.take i), i)),
            ((2 ^ (i * b) - 1, b), (0, c)))) = 1 ↔
          ∀ t < c, ∃ p, OccursAt (T.take i) (subword T 0 (2 * c)) p ∧ p ≤ t ∧ t < p + i := by
        have h := clientResult_coversRangeProg (b := b) (lo := 0) (hi := c)
          (S := subword T 0 (2 * c)) (P := T.take i) sCur hb hsub2_lt hP_lt (Nat.zero_le c)
        dsimp only at h
        rw [hsub2_len, hPlen] at h
        change (Memory.spec 0).clientResult sCur
          (coversRangeProg (((packFactor b (subword T 0 (2 * c)), 2 * c),
            (packFactor b (T.take i), i)), ((2 ^ (i * b) - 1, b), (0, c)))) = 1 ↔ _
        rw [h]
        exact forall_congr' fun t ↦ by simp
      have hok2_iff : (Memory.spec 0).clientResult sCur
          (coversRangeProg (((suf3c, 3 * c), (packFactor b (T.take i), i)),
            ((2 ^ (i * b) - 1, b), (c, 3 * c)))) = 1 ↔
          ∀ t, c ≤ t → t < 3 * c →
              ∃ p, OccursAt (T.take i) (subword T (n - 3 * c) n) p ∧ p ≤ t ∧ t < p + i := by
        have h := clientResult_coversRangeProg (b := b) (lo := c) (hi := 3 * c)
          (S := subword T (n - 3 * c) n) (P := T.take i) sCur hb hsub3_lt hP_lt (by omega)
        rwa [hsub3_len, hPlen] at h
      have hseen_cur : ∀ x < sz, sCur.mem (seen + x) = 0 ↔
          ∀ k, k * c + 3 * c ≤ n → packFactor b (subword T (k * c) (k * c + 3 * c)) ≠ x := by
        intro x hx; rw [hpres (seen + x) (by omega)]; exact hseen_s3 x hx
      have hok3_iff := clientResult_checkFactorSetProg (T := T) (b := b) (c := c) (i := i)
        (seen := seen) (s := sCur) hb (by omega) hic h3c hT hseen_cur
      set ok1 := (Memory.spec 0).clientResult sCur
        (coversRangeProg (((pref2c, 2 * c), (packFactor b (T.take i), i)),
          ((2 ^ (i * b) - 1, b), (0, c))))
      set ok2 := (Memory.spec 0).clientResult sCur
        (coversRangeProg (((suf3c, 3 * c), (packFactor b (T.take i), i)),
          ((2 ^ (i * b) - 1, b), (c, 3 * c))))
      set ok3 := (Memory.spec 0).clientResult sCur
        (checkFactorSetProg (((seen, sz), (packFactor b (T.take i), i)),
          ((2 ^ (i * b) - 1, b), c)))
      set ans := if ok1 = 1 then if ok2 = 1 then if ok3 = 1 then 1 else 0 else 0 else 0
      have hans_eq : ans = if IsCover (T.take i) T then 1 else 0 := by
        have hiff := short_cover_iff_repaired (T := T) (c := c) (i := i) (by omega) h3c hi1 hic
        by_cases hcov : IsCover (T.take i) T
        · obtain ⟨hp1, hp2, hp3⟩ := hiff.mp hcov
          have h1' : ok1 = 1 := hok1_iff.mpr hp1
          have h2' : ok2 = 1 := hok2_iff.mpr hp2
          have h3' : ok3 = 1 := hok3_iff.mpr hp3
          simp [ans, h1', h2', h3', hcov]
        · simp only [hcov, ↓reduceIte]
          by_contra hne
          have h1' : ok1 = 1 := by by_contra h'; simp [ans, h'] at hne
          have h2' : ok2 = 1 := by by_contra h'; simp [ans, h1', h'] at hne
          have h3' : ok3 = 1 := by by_contra h'; simp [ans, h1', h2', h'] at hne
          exact hcov (hiff.mpr ⟨hok1_iff.mp h1', hok2_iff.mp h2', hok3_iff.mp h3'⟩)
      have hout_eq : outFlags = s.frontier + sz := rfl
      have hstep_res : (Memory.spec 0).clientResult sCur
          (shortCoversOuterStep (D2, i)) = i + 1 := by
        unfold shortCoversOuterStep; dsimp only [D2]
        rw [hmask_eq, hpat_eq, StateTransitionSpec.clientResult_bind, clientState_coversRangeProg,
          StateTransitionSpec.clientResult_bind, clientState_coversRangeProg,
          StateTransitionSpec.clientResult_bind, clientState_checkFactorSetProg,
          StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState sCur (shortCoversOuterStep (D2, i)) =
          ⟨Function.update sCur.mem (outFlags + i) ans, sCur.frontier⟩ := by
        unfold shortCoversOuterStep; dsimp only [D2]
        rw [hmask_eq, hpat_eq, StateTransitionSpec.clientState_bind, clientState_coversRangeProg,
          StateTransitionSpec.clientState_bind, clientState_coversRangeProg,
          StateTransitionSpec.clientState_bind, clientState_checkFactorSetProg,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hstep_hv : (Memory.spec w).ValidHistory sCur
          ((Memory.spec w).clientHistory sCur (shortCoversOuterStep (D2, i))) := by
        unfold shortCoversOuterStep; dsimp only [D2]
        rw [hmask_eq, hpat_eq]
        refine validHistory_bind_step (validHistory_coversRangeProg w _ sCur) ?_
        rw [clientState_coversRangeProg]
        refine validHistory_bind_step (validHistory_coversRangeProg w _ sCur) ?_
        rw [clientState_coversRangeProg]
        refine validHistory_bind_step
          (validHistory_checkFactorSetProg (by dsimp only; rw [hfr, hs2_front]; omega)) ?_
        rw [clientState_checkFactorSetProg]
        have hans_lt : Fits w ans := by
          have h1' : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
          unfold Fits; rw [hans_eq]; split_ifs <;> omega
        exact validHistory_write_bind (by rw [hfr, hs2_front, hout_eq]; omega)
          hans_lt (validHistory_pure _ _ _)
      have hstep_cost : memoryCost (shortCoversOuterStep (D2, i)) sCur ≤ sz + 1 := by
        unfold shortCoversOuterStep; dsimp only [D2]
        rw [hmask_eq, hpat_eq, memoryCost_bind', memoryCost_coversRangeProg,
          clientState_coversRangeProg, memoryCost_bind', memoryCost_coversRangeProg,
          clientState_coversRangeProg, memoryCost_bind', clientState_checkFactorSetProg,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
        have h3 := memoryCost_checkFactorSetProg_le
          (((seen, sz), (packFactor b (T.take i), i)), ((2 ^ (i * b) - 1, b), c)) sCur
        dsimp only at h3; omega
      set sNext := (Memory.spec 0).clientState sCur (shortCoversOuterStep (D2, i))
      have ih' := ih (i + 1) sNext (by omega) (by omega) (by rw [hstep_st]; exact hfr)
        (fun a ha ↦ by
          rw [hstep_st]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha)
        (fun j hj1 hj2 ↦ by
          rw [hstep_st]; dsimp only
          by_cases hji : j = i
          · subst hji; rw [Function.update_self, hans_eq]
          · rw [Function.update_of_ne (by omega)]; exact hflags j hj1 (by omega))
      rw [show iterate shortCoversOuterStep D2 (rem + 1) i =
            shortCoversOuterStep (D2, i) >>= iterate shortCoversOuterStep D2 rem from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine validHistory_bind_step hstep_hv ?_; rw [hstep_res]; exact ih'.1
      · rw [memoryCost_bind', hstep_res]
        have hc_ih := ih'.2.1
        change memoryCost (shortCoversOuterStep (D2, i)) sCur +
          memoryCost (iterate shortCoversOuterStep D2 rem (i + 1)) sNext ≤ _
        rw [Nat.add_one_mul]; omega
      · rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.1
      · intro a ha; rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.1 a ha
      · intro j hj1 hj2; rw [StateTransitionSpec.clientState_bind, hstep_res]
        exact ih'.2.2.2.2 j hj1 (by omega)
  have h2 := hloop2 c 1 s3 le_rfl (by omega) h1.2.2.1 (fun _ _ ↦ rfl) (fun _ h1' h2' ↦ by omega)
  -- Assemble the full `shortCoversCoreProg` trace!
  have hv_alloc1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.alloc sz)) :=
    validHistory_alloc (hfitF.of_le (by omega))
  have hv_alloc2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (Memory.alloc (c + 1))) :=
    validHistory_alloc (hfitF.of_le (by rw [hs1_front]; omega))
  have hres_alloc1 : (Memory.spec 0).clientResult s (Memory.alloc sz) = seen := rfl
  have hres_alloc2 : (Memory.spec 0).clientResult s1 (Memory.alloc (c + 1)) = outFlags := rfl
  have hs1_eq : (Memory.spec 0).clientState s (Memory.alloc sz) = s1 := rfl
  have hs2_eq : (Memory.spec 0).clientState s1 (Memory.alloc (c + 1)) = s2 := rfl
  set s4 := (Memory.spec 0).clientState s3 (iterate shortCoversOuterStep D2 c 1)
  have hres_all : (Memory.spec w).clientResult s (shortCoversCoreProg (((base, n), (b, w)), c)) =
      outFlags := by
    rw [clientResult_width]
    unfold shortCoversCoreProg; dsimp only; rw [hsz_eq]
    rw [StateTransitionSpec.clientResult_bind, hs1_eq, hres_alloc1,
      StateTransitionSpec.clientResult_bind, hs2_eq, hres_alloc2,
      StateTransitionSpec.clientResult_bind]
    change (Memory.spec 0).clientResult s3 _ = outFlags
    rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
      StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec w).clientState s (shortCoversCoreProg (((base, n), (b, w)), c)) =
      s4 := by
    rw [clientState_width]
    unfold shortCoversCoreProg; dsimp only; rw [hsz_eq]
    rw [StateTransitionSpec.clientState_bind, hs1_eq, hres_alloc1,
      StateTransitionSpec.clientState_bind, hs2_eq, hres_alloc2,
      StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState s3 _ = s4
    rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hpref2c_val,
      StateTransitionSpec.clientState_bind, clientState_readBlockProg, hsuf3c_val,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_⟩
  · unfold shortCoversCoreProg; dsimp only; rw [hsz_eq]
    refine validHistory_bind_step hv_alloc1 ?_
    rw [hs1_eq, hres_alloc1]
    refine validHistory_bind_step hv_alloc2 ?_
    rw [hs2_eq, hres_alloc2]
    refine validHistory_bind_step h1.1 ?_
    change (Memory.spec w).ValidHistory s3 _
    have hs3_front : s3.frontier = s.frontier + sz + (c + 1) := h1.2.2.1.trans hs2_front
    have hpack_s3 : base + packedWords n b w ≤ s3.frontier := by
      rw [hs3_front]
      exact hpack.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    refine validHistory_bind_step
      (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack_s3) ?_
    rw [clientState_readBlockProg, hpref2c_val]
    refine validHistory_bind_step
      (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack_s3) ?_
    rw [clientState_readBlockProg, hsuf3c_val]
    exact validHistory_bind_step h2.1 (validHistory_pure _ _ _)
  · unfold shortCoversCoreProg; dsimp only; rw [hsz_eq]
    rw [memoryCost_bind', memoryCost_alloc, hs1_eq, hres_alloc1,
      memoryCost_bind', memoryCost_alloc, hs2_eq, hres_alloc2,
      memoryCost_bind']
    change (sz + 1) + ((c + 1 + 1) + (memoryCost (iterate markSeenStep D1 numBlocks 0) s2 +
      memoryCost _ s3)) ≤ _
    rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hpref2c_val,
      memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hsuf3c_val,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hc1 := h1.2.1
    have hc2 := h2.2.1
    change (sz + 1) + ((c + 1 + 1) + (memoryCost (iterate markSeenStep D1 numBlocks 0) s2 +
      (2 + (2 + memoryCost (iterate shortCoversOuterStep D2 c 1) s3)))) ≤ _
    have hmul : c * (sz + 1) = c * sz + c := by ring
    have hmul2 : sz * (c + 1) = c * sz + sz := by ring
    rw [hmul] at hc2
    rw [hmul2]
    omega
  · rw [hst_all, h2.2.2.1, hs2_front]; omega
  · intro a ha; rw [hst_all]; exact h2.2.2.2.1 a ha
  · intro i hi1 hic; rw [hres_all, hst_all]; exact h2.2.2.2.2 i hi1 (by omega)

end Papers.arxiv_2409_14559

end
