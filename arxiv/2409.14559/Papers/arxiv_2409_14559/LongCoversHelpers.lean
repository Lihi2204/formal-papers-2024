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

public import Papers.arxiv_2409_14559.LongCoversRuns
public import Papers.arxiv_2409_14559.LongCoversOccs
public import Papers.arxiv_2409_14559.DyadicAPOps
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Bridges & Subroutines for Long Covers (`arXiv:2409.14559`, Section 3.2)

This module proves the pure combinatorial characterizations and sublinear-time Word RAM helper
routines underlying the Case A / Case B1 / Case B2a / Case B2b split of `longCoversProg`:

1. **Pure periodicity & run combinatorics**:
   * `aperiodic_occ_gap_two`: any three occurrences of an aperiodic pattern `P` satisfy
     `p₁ + |P| ≤ p₃` (so at most two occurrences fall in any length-`|P|` block).
   * `unique_shift_of_minPeriod`: inside any period-`p` factor of length `≥ 2p`, the shortest
     period-prefix `T[0 .. p)` of a periodic `T[0 .. c)` occurs at a unique residue mod `p`.
   * `caseB1_cover_iff`: if `T` has period `p` (`2p ≤ c`, `p` minimal on `T[0 .. c)`), then
     `IsCover (T.take ℓ) T ↔ p ∣ (n - ℓ)` for all `c < ℓ ≤ n`.
   * `isAperiodic_breakFactor`: if `T[0 .. L)` has period `p` (`2p ≤ c ≤ L < n`) and
     `T[L] ≠ T[L - p]`, then `Q = T[L - c .. L + 1)` (length `c + 1`) is aperiodic.
   * `occursAt_take_iff_in_maxRun`: exact characterization of occurrences of `T[0 .. ℓ)`
     (`c ≤ ℓ ≤ L`) via the unique maximal period-`p` run `[rL, rR)` and its shift `δ`.
   * `caseB2a_borders_iff` and `caseB2a_cover_iff`: exact border AP and private-position
     run-scan characterization of all covers in `(c .. L]`.
2. **`minPeriodPrefixProg`**: computes the smallest period `p ≤ c / 2` of `T[0 .. c)` (or
   `c / 2 + 1` if `T[0 .. c)` is aperiodic) in `O(c)` Word RAM time via packed block comparisons.
3. **`scanRunsCaseB2aProg`**: scans the sorted maximal period-`p` runs in `O(numRuns)` Word RAM
   time to compute `(ok, curEnd, minK)` determining the exact Case B2a cover AP.

## Main definitions

* `Papers.arxiv_2409_14559.minPeriodPrefixStep`, `minPeriodPrefixProg`: `O(c)` prefix period
  finder.
* `Papers.arxiv_2409_14559.scanRunsCaseB2aStep`, `scanRunsCaseB2aProg`: `O(numRuns)` Case B2a
  run scanner.
* `Papers.arxiv_2409_14559.scanRunsRef`: pure reference fold matching `scanRunsCaseB2aProg`.

## Main results

* `Papers.arxiv_2409_14559.aperiodic_occ_gap_two`, `unique_shift_of_minPeriod`,
  `caseB1_cover_iff`, `isAperiodic_breakFactor`, `occursAt_take_iff_in_maxRun`,
  `caseB2a_borders_iff`, `caseB2a_cover_iff`.
* `Papers.arxiv_2409_14559.minPeriodPrefixProg_spec`, `realizes_minPeriodPrefixProg`.
* `Papers.arxiv_2409_14559.scanRunsCaseB2aProg_spec`, `realizes_scanRunsCaseB2aProg`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod)
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## 1. Pure Combinatorial Lemmas for Long Covers -/

/-- Any three strictly increasing occurrences of an aperiodic pattern `P` in `T` satisfy
`p₁ + |P| ≤ p₃` (hence `p₁ / |P| < p₃ / |P|`, giving at most two occurrences per block). -/
theorem aperiodic_occ_gap_two {α : Type*} {P T : List α} (hA : IsAperiodic P)
    {p₁ p₂ p₃ : ℕ} (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (ho1 : OccursAt P T p₁) (ho2 : OccursAt P T p₂) (ho3 : OccursAt P T p₃) :
    p₁ + P.length ≤ p₃ := by
  have hd12 : P.length < 2 * (p₂ - p₁) := by
    by_contra hle
    exact absurd (occursAt_eq_of_isAperiodic_of_dist_le hA ho1 ho2 h12.le (by omega)) (by omega)
  have hd23 : P.length < 2 * (p₃ - p₂) := by
    by_contra hle
    exact absurd (occursAt_eq_of_isAperiodic_of_dist_le hA ho2 ho3 h23.le (by omega)) (by omega)
  omega

/-- If `T.take c` has minimal positive period `p` (`2 * p ≤ c ≤ T.length`) and `T[j] = T[(j+d)%p]`
for all `j < p`, then `d` is a period of `T.take c`. -/
private theorem isPeriod_take_of_cyclic_shift {α : Type*} {T : List α} {c p d : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hc : c ≤ T.length)
    (hper : IsPeriod (T.take c) p)
    (hcyc : ∀ j (hj : j < p), T[j]'(by omega) = T[(j + d) % p]'(by
      have := Nat.mod_lt (j + d) hp; omega)) :
    IsPeriod (T.take c) d := by
  intro i hi
  rw [List.length_take_of_le hc] at hi
  simp only [List.getElem_take]
  have h1 : T[i]'(by omega) = T[i % p]'(by have := Nat.mod_lt i hp; omega) := by
    have h := isPeriod_getElem_mod hper (i := i) (j := i % p)
      (by rw [List.length_take_of_le hc]; omega)
      (by rw [List.length_take_of_le hc]; have := Nat.mod_lt i hp; omega)
      (by rw [Nat.mod_mod])
    simpa only [List.getElem_take] using h
  have h2 : T[i + d]'(by omega) = T[(i + d) % p]'(by have := Nat.mod_lt (i + d) hp; omega) := by
    have h := isPeriod_getElem_mod hper (i := i + d) (j := (i + d) % p)
      (by rw [List.length_take_of_le hc]; omega)
      (by rw [List.length_take_of_le hc]; have := Nat.mod_lt (i + d) hp; omega)
      (by rw [Nat.mod_mod])
    simpa only [List.getElem_take] using h
  have hmod : (i % p + d) % p = (i + d) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, hcyc (i % p) (Nat.mod_lt i hp)]
  congr 1

/-- Inside any period-`p` string `S` of length `≥ 2 * p`, if `p` is the minimal positive period
of `T.take c` (`2 * p ≤ c ≤ T.length`), then `T.take p` can occur in `S` at most once in
`[0 .. p)`. -/
theorem unique_shift_of_minPeriod {α : Type*} {T S : List α} {c p δ₁ δ₂ : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hc : c ≤ T.length)
    (hper : IsPeriod (T.take c) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hSlen : 2 * p ≤ S.length) (hSper : IsPeriod S p)
    (hδ₁ : δ₁ < p) (hδ₂ : δ₂ < p)
    (ho₁ : OccursAt (T.take p) S δ₁) (ho₂ : OccursAt (T.take p) S δ₂) :
    δ₁ = δ₂ := by
  wlog hle : δ₁ ≤ δ₂ generalizing δ₁ δ₂
  · exact (this hδ₂ hδ₁ ho₂ ho₁ (by omega)).symm
  by_contra hne
  have hd_pos : 0 < δ₂ - δ₁ := by omega
  have hd_lt : δ₂ - δ₁ < p := by omega
  have hper_d : IsPeriod (T.take c) (δ₂ - δ₁) := by
    apply isPeriod_take_of_cyclic_shift hp h2p hc hper
    intro j hj
    have hlt_m : (j + (δ₂ - δ₁)) % p < p := Nat.mod_lt _ hp
    have h1 := ho₁.getElem (j := (j + (δ₂ - δ₁)) % p)
      (by rw [List.length_take_of_le (by omega)]; exact hlt_m)
    have h2 := ho₂.getElem (j := j) (by rw [List.length_take_of_le (by omega)]; exact hj)
    simp only [List.getElem_take] at h1 h2
    have hmod_eq : (δ₁ + (j + (δ₂ - δ₁)) % p) % p = (δ₂ + j) % p := by
      have hsum : δ₁ + (j + (δ₂ - δ₁)) = δ₂ + j := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum]
    have h3 := isPeriod_getElem_mod hSper (i := δ₁ + (j + (δ₂ - δ₁)) % p) (j := δ₂ + j)
      (by omega) (by omega) hmod_eq
    rw [← h2, ← h3, h1]
  exact hmin (δ₂ - δ₁) hd_pos hd_lt hper_d

/-- Case B1 exact cover characterization: if `T` is globally period-`p` and `p` is the minimal
positive period of `T.take c` (`2 * p ≤ c ≤ T.length`), then for all `c < ℓ ≤ T.length`,
`IsCover (T.take ℓ) T ↔ p ∣ (T.length - ℓ)`. -/
theorem caseB1_cover_iff {α : Type*} {T : List α} {c p ℓ : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hc : c ≤ T.length)
    (hper : IsPeriod T p) (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hℓ1 : c < ℓ) (hℓ2 : ℓ ≤ T.length) :
    IsCover (T.take ℓ) T ↔ p ∣ (T.length - ℓ) := by
  constructor
  · intro hcov
    have hbord : IsBorder (T.take ℓ) T := hcov.isBorder (by omega)
    have hper_q : IsPeriod T (T.length - ℓ) := (isBorder_take_iff_isPeriod hℓ2).mp hbord
    rcases Nat.eq_zero_or_pos (T.length - ℓ) with h0 | hq
    · rw [h0]; exact dvd_zero p
    · have hper_g : IsPeriod T (Nat.gcd p (T.length - ℓ)) :=
        fine_and_wilf hp hq (by omega) hper hper_q
      have hper_gc : IsPeriod (T.take c) (Nat.gcd p (T.length - ℓ)) := by
        intro i hi; rw [List.length_take_of_le hc] at hi
        simp only [List.getElem_take]
        exact hper_g i (by omega)
      have hg_pos : 0 < Nat.gcd p (T.length - ℓ) := Nat.gcd_pos_of_pos_left _ hp
      have hg_le : Nat.gcd p (T.length - ℓ) ≤ p := Nat.gcd_le_left _ hp
      have hge : p ≤ Nat.gcd p (T.length - ℓ) := by
        by_contra hlt; exact hmin _ hg_pos (by omega) hper_gc
      have hgp : Nat.gcd p (T.length - ℓ) = p := by omega
      rw [← hgp]; exact Nat.gcd_dvd_right p (T.length - ℓ)
  · rintro ⟨k, hk⟩
    refine ⟨by rw [List.length_take_of_le hℓ2]; omega, fun pos hpos ↦ ?_⟩
    set t := min (pos / p) k
    have ht_le : t ≤ k := Nat.min_le_right _ _
    have ht_pos : t * p ≤ pos := by
      have h1 : t * p ≤ (pos / p) * p := Nat.mul_le_mul_right p (Nat.min_le_left _ _)
      have h2 : (pos / p) * p ≤ pos := by rw [Nat.mul_comm]; exact Nat.mul_div_le pos p
      omega
    have hpos_lt : pos < t * p + ℓ := by
      by_cases hle : pos / p ≤ k
      · have ht_eq : t = pos / p := Nat.min_eq_left hle
        rw [ht_eq]
        have hdm := Nat.div_add_mod pos p; have hml := Nat.mod_lt pos hp
        rw [Nat.mul_comm] at hdm; omega
      · have ht_eq : t = k := Nat.min_eq_right (by omega)
        rw [ht_eq, Nat.mul_comm]; omega
    have hocc : OccursAt (T.take ℓ) T (t * p) := by
      rw [occursAt_iff_getElem]
      refine ⟨by rw [List.length_take_of_le hℓ2]
                 have : t * p ≤ k * p := Nat.mul_le_mul_right p ht_le; rw [Nat.mul_comm] at hk
                 omega, fun j hj ↦ ?_⟩
      rw [List.length_take_of_le hℓ2] at hj
      simp only [List.getElem_take]
      have hmod : j % p = (t * p + j) % p := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      exact (isPeriod_getElem_mod hper (i := j) (j := t * p + j) (by omega)
        (by have : t * p ≤ k * p := Nat.mul_le_mul_right p ht_le; rw [Nat.mul_comm] at hk; omega)
        hmod).symm
    exact ⟨t * p, hocc, ht_pos, by rw [List.length_take_of_le hℓ2]; exact hpos_lt⟩

/-- Case B2b break-factor aperiodicity: if `T.take L` has period `p` (`2 * p ≤ c ≤ L < T.length`),
`p` is the minimal positive period of `T.take c`, and `T[L] ≠ T[L - p]`, then
`Q = subword T (L - c) (L + 1)` (length `c + 1`) is aperiodic. -/
theorem isAperiodic_breakFactor {α : Type*} {T : List α} {c p L : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < T.length)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hbreak : T[L]'hLn ≠ T[L - p]'(by omega)) :
    IsAperiodic (subword T (L - c) (L + 1)) := by
  set Q := subword T (L - c) (L + 1)
  have hQlen : Q.length = c + 1 := by
    dsimp only [Q]; rw [length_subword_of_le (by omega)]; omega
  rintro ⟨_, q, hq_pos, h2q, hperQ⟩
  rw [hQlen] at h2q
  have hQc_len : (Q.take c).length = c := List.length_take_of_le (by omega)
  have hperQc_p : IsPeriod (Q.take c) p := by
    intro i hi; rw [hQc_len] at hi
    simp only [List.getElem_take, Q]
    rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
      getElem_subword (by rw [length_subword_of_le (by omega)]; omega)]
    have h1 := hperL (L - c + i) (by rw [List.length_take_of_le (by omega)]; omega)
    simp only [List.getElem_take] at h1
    simpa only [show L - c + (i + p) = L - c + i + p by omega] using h1
  have hperQc_q : IsPeriod (Q.take c) q := by
    intro i hi; rw [hQc_len] at hi
    simp only [List.getElem_take]
    exact hperQ i (by omega)
  set g := Nat.gcd p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hg_le : g ≤ p := Nat.gcd_le_left q hp
  have hperQc_g : IsPeriod (Q.take c) g :=
    fine_and_wilf hp hq_pos (by omega) hperQc_p hperQc_q
  have hper_c_p : IsPeriod (T.take c) p := by
    intro i hi; rw [List.length_take_of_le (by omega)] at hi
    simp only [List.getElem_take]
    have h := hperL i (by rw [List.length_take_of_le (by omega)]; omega)
    simpa only [List.getElem_take] using h
  have hper_c_g : IsPeriod (T.take c) g := by
    apply isPeriod_take_of_cyclic_shift hp h2p (by omega) hper_c_p
    intro j hj
    set r := (L - c) % p
    have hr_lt : r < p := Nat.mod_lt _ hp
    set t := (p - r + j) % p
    have ht_lt : t < p := Nat.mod_lt _ hp
    have hrt_mod : (L - c + t) % p = j := by
      have h1 : (L - c + t) % p = (r + t) % p := by rw [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have h2 : (r + t) % p = (r + (p - r + j)) % p := by
        rw [Nat.add_mod, show t % p = (p - r + j) % p from Nat.mod_mod _ _, ← Nat.add_mod]
      rw [h2, show r + (p - r + j) = p + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    have hrtg_mod : (L - c + (t + g)) % p = (j + g) % p := by
      rw [show L - c + (t + g) = (L - c + t) + g by omega, Nat.add_mod, hrt_mod,
        Nat.add_mod j g, Nat.mod_eq_of_lt hj]
    have hA := isPeriod_getElem_mod hperL (i := j) (j := L - c + t)
      (by rw [List.length_take_of_le (by omega)]; omega)
      (by rw [List.length_take_of_le (by omega)]; omega)
      (by rw [hrt_mod, Nat.mod_eq_of_lt hj])
    have hB := isPeriod_getElem_mod hperL (i := (j + g) % p) (j := L - c + (t + g))
      (by rw [List.length_take_of_le (by omega)]; have := Nat.mod_lt (j + g) hp; omega)
      (by rw [List.length_take_of_le (by omega)]; omega)
      (by rw [hrtg_mod, Nat.mod_mod])
    simp only [List.getElem_take] at hA hB
    have hC := hperQc_g t (by rw [hQc_len]; omega)
    simp only [List.getElem_take, Q] at hC
    rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
      getElem_subword (by rw [length_subword_of_le (by omega)]; omega)] at hC
    rw [hA, hC, ← hB]
  have hgp : g = p := by
    by_contra hne; exact hmin g hg_pos (by omega) hper_c_g
  have hp_dvd_q : p ∣ q := by rw [← hgp]; exact Nat.gcd_dvd_right p q
  have hQ_eq := hperQ (c - q) (by omega)
  simp only [Q] at hQ_eq
  rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
    getElem_subword (by rw [length_subword_of_le (by omega)]; omega)] at hQ_eq
  have hidx1 : L - c + (c - q) = L - q := by omega
  have hidx2 : L - c + (c - q + q) = L := by omega
  have hTL_eq : T[L - q]'(by omega) = T[L]'hLn := by
    simpa only [hidx1, hidx2] using hQ_eq
  have hmod_qp : (L - q) % p = (L - p) % p := by
    obtain ⟨m, hm⟩ := hp_dvd_q
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hm; omega
      · omega
    have hrel : L - p = (L - q) + (m - 1) * p := by
      have hq_eq : q = m * p := by rw [hm, Nat.mul_comm]
      have hm_eq : (m - 1) * p = m * p - p := by rw [Nat.sub_mul, Nat.one_mul]
      have hp_le_mp : p ≤ m * p := by simpa [Nat.one_mul] using Nat.mul_le_mul_right p hm1
      have hq_le_L : q ≤ L := by omega
      omega
    rw [hrel, Nat.add_mul_mod_self_right]
  have hLp_eq := isPeriod_getElem_mod hperL (i := L - q) (j := L - p)
    (by rw [List.length_take_of_le (by omega)]; omega)
    (by rw [List.length_take_of_le (by omega)]; omega) hmod_qp
  simp only [List.getElem_take] at hLp_eq
  exact hbreak (hTL_eq.symm.trans hLp_eq)

/-- Helper: `IsPeriod` on a subword `subword T a b` is equivalent to `f j = f (j + p)` on
`[a, b - p)`. -/
private theorem isPeriod_subword_iff {α : Type*} {T : List α} {a b p : ℕ} (hab : a ≤ b)
    (hb : b ≤ T.length) :
    IsPeriod (subword T a b) p ↔
      ∀ j, a ≤ j → ∀ h : j + p < b, T[j]'(by omega) = T[j + p]'(by omega) := by
  have hlen : (subword T a b).length = b - a := length_subword_of_le hb
  constructor
  · intro hper j hj1 hj2
    have h := hper (j - a) (by rw [hlen]; omega)
    rw [getElem_subword (by rw [hlen]; omega), getElem_subword (by rw [hlen]; omega)] at h
    simpa only [show a + (j - a) = j by omega, show a + (j - a + p) = j + p by omega] using h
  · intro hf i hi
    rw [hlen] at hi
    rw [getElem_subword (by rw [hlen]; omega), getElem_subword (by rw [hlen]; omega)]
    simpa only [show a + (i + p) = a + i + p by omega] using hf (a + i) (by omega) (by omega)

/-- Every occurrence of `T.take ℓ` (`c ≤ ℓ ≤ L`) in `T` lies inside a maximal period-`p` run
`[rL, rR)` of length `≥ c` in `T`. -/
theorem exists_maxPeriodRun_of_occursAt {T : List ℕ} {f : ℕ → ℕ} {c p L ℓ pos : ℕ}
    (hread : ∀ j (hj : j < T.length), f j = T[j]'hj)
    (hp : 0 < p) (hcℓ : c ≤ ℓ) (hℓL : ℓ ≤ L) (hLn : L ≤ T.length)
    (hperL : IsPeriod (T.take L) p)
    (hocc : OccursAt (T.take ℓ) T pos) :
    ∃ rL rR, IsMaxPeriodRun f T.length p c rL rR ∧ rL ≤ pos ∧ pos + ℓ ≤ rR := by
  have hlenℓ : (T.take ℓ).length = ℓ := List.length_take_of_le (by omega)
  have hposℓ : pos + ℓ ≤ T.length := by have := hocc.1; rw [hlenℓ] at this; exact this
  have hwin : ∀ j, pos ≤ j → j + p < pos + ℓ → f j = f (j + p) := by
    intro j hj1 hj2
    rw [hread j (by omega), hread (j + p) (by omega)]
    have h1 := hocc.getElem (j := j - pos) (by rw [hlenℓ]; omega)
    have h2 := hocc.getElem (j := j - pos + p) (by rw [hlenℓ]; omega)
    simp only [List.getElem_take] at h1 h2
    have h3 := hperL (j - pos) (by rw [List.length_take_of_le hLn]; omega)
    simp only [List.getElem_take] at h3
    have he1 : pos + (j - pos) = j := by omega
    have he2 : pos + (j - pos + p) = j + p := by omega
    simp only [he1] at h1; simp only [he2] at h2
    exact h1.trans (h3.trans h2.symm)
  set rL := pos - perExtL f p pos
  set rR := pos + ℓ + perExtR f T.length p (pos + ℓ)
  have hspL := perExtL_spec f p pos
  have hspR := perExtR_spec f T.length p (pos + ℓ)
  have hleR := perExtR_le f T.length p (pos + ℓ)
  refine ⟨rL, rR, ⟨by dsimp only [rL, rR]; omega,
    by dsimp only [rR]; omega, fun j hj1 hj2 ↦ ?_, ?_, ?_⟩,
    Nat.sub_le _ _, Nat.le_add_right _ _⟩
  · by_cases hjp : j < pos
    · have h1 := (hspL.1 (pos - 1 - j) (by dsimp only [rL] at hj1 ⊢; omega)).2
      have heq : pos - 1 - (pos - 1 - j) = j := by omega
      rw [heq] at h1; exact h1
    · by_cases hjr : j + p < pos + ℓ
      · exact hwin j (by omega) hjr
      · have h1 := (hspR.1 (j + p - (pos + ℓ))
          (by dsimp only [rR] at hj2 ⊢; omega)).2
        have he1 : pos + ℓ + (j + p - (pos + ℓ)) = j + p := by omega
        rw [he1, Nat.add_sub_cancel] at h1; exact h1.symm
  · rcases hspL.2 with h0 | ⟨_, hne⟩
    · left; dsimp only [rL]; omega
    · right
      have heq : rL - 1 = pos - 1 - perExtL f p pos := by dsimp only [rL]; omega
      rw [heq]; exact hne
  · rcases hspR.2 with hn | ⟨_, hne⟩
    · left; dsimp only [rR]; omega
    · right; exact hne

/-- Inside any period-`p` interval `[rL, rR)` of length `≥ 2 * p` in `T`, with `p` minimal on
`T.take c` (`2 * p ≤ c ≤ L ≤ T.length`, `IsPeriod (T.take L) p`), let `δ` be `firstShiftMatch` of
`T.take p` inside `T[rL .. rL + 2p)`. Then for any `ℓ` (`p ≤ ℓ ≤ L`) and any `pos` with
`rL ≤ pos` and `pos + ℓ ≤ rR`:
`OccursAt (T.take ℓ) T pos ↔ δ < p ∧ rL + δ ≤ pos ∧ (pos - (rL + δ)) % p = 0`. -/
theorem occursAt_take_iff_shift_in_period {T : List ℕ} {b c p L rL rR ℓ pos : ℕ}
    (hb : 0 < b) (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L ≤ T.length)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hrLen : rL + 2 * p ≤ rR) (hrn : rR ≤ T.length)
    (hrunPer : ∀ j, rL ≤ j → ∀ h : j + p < rR, T[j]'(by omega) = T[j + p]'(by omega))
    (hpℓ : p ≤ ℓ) (hℓL : ℓ ≤ L) (hposL : rL ≤ pos) (hposR : pos + ℓ ≤ rR) :
    let δ := firstShiftMatch b p (packFactor b (T.take p))
      (packFactor b (subword T rL (rL + 2 * p)))
    OccursAt (T.take ℓ) T pos ↔ δ < p ∧ rL + δ ≤ pos ∧ (pos - (rL + δ)) % p = 0 := by
  dsimp only
  set F := subword T rL (rL + 2 * p)
  set δ := firstShiftMatch b p (packFactor b (T.take p)) (packFactor b F)
  have hFlen : F.length = 2 * p := by dsimp only [F]; rw [length_subword_of_le (by omega)]; omega
  have hFlt : ∀ a ∈ F, a < 2 ^ b := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hj]
    exact hT_lt _ (List.getElem_mem _)
  have hPlt : ∀ a ∈ T.take p, a < 2 ^ b := fun a ha ↦ hT_lt a (List.mem_of_mem_take ha)
  have hFper : IsPeriod F p := (isPeriod_subword_iff (by omega) (by omega)).mpr
    (fun j hj1 hj2 ↦ hrunPer j hj1 (by omega))
  have hRun_per : IsPeriod (subword T rL rR) p :=
    (isPeriod_subword_iff (by omega) hrn).mpr hrunPer
  have hper_c : IsPeriod (T.take c) p := by
    intro i hi; rw [List.length_take_of_le (by omega)] at hi
    simp only [List.getElem_take]
    have h := hperL i (by rw [List.length_take_of_le hLn]; omega)
    simpa only [List.getElem_take] using h
  have hsm := firstShiftMatch_packFactor hb hFlen
    (List.length_take_of_le (show p ≤ T.length by omega)) hFlt hPlt
  constructor
  · intro hocc
    set δ' := (pos - rL) % p
    have hδ'_lt : δ' < p := Nat.mod_lt _ hp
    have hsub_eq : subword F δ' (δ' + p) = T.take p := by
      apply List.ext_getElem
      · rw [length_subword_of_le (by omega), List.length_take_of_le (by omega)]; omega
      · intro j hj1 hj2
        rw [length_subword_of_le (by omega)] at hj1
        rw [getElem_subword (by rw [length_subword_of_le (by omega)]; exact hj1)]
        simp only [F]
        rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega), List.getElem_take]
        have hocc_j := hocc.getElem (j := j) (by rw [List.length_take_of_le (by omega)]; omega)
        simp only [List.getElem_take] at hocc_j
        have hmod : (δ' + j) % p = (pos - rL + j) % p := by
          dsimp only [δ']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hrun_eq := isPeriod_getElem_mod hRun_per (i := δ' + j) (j := pos - rL + j)
          (by rw [length_subword_of_le hrn]; omega)
          (by rw [length_subword_of_le hrn]; omega) hmod
        rw [getElem_subword (by rw [length_subword_of_le hrn]; omega),
          getElem_subword (by rw [length_subword_of_le hrn]; omega)] at hrun_eq
        have he2 : rL + (pos - rL + j) = pos + j := by omega
        simp only [he2] at hrun_eq
        exact hrun_eq.trans hocc_j
    have hδ_lt : δ < p := by
      by_contra hge
      have hδ_eq : δ = p := by have := hsm.1; omega
      exact hsm.2.1 δ' (by omega) hsub_eq
    have ho_δ : OccursAt (T.take p) F δ := by
      rw [occursAt_iff_subword, List.length_take_of_le (by omega)]
      exact ⟨by omega, hsm.2.2 hδ_lt⟩
    have ho_δ' : OccursAt (T.take p) F δ' := by
      rw [occursAt_iff_subword, List.length_take_of_le (by omega)]
      exact ⟨by omega, hsub_eq⟩
    have hδ_eq : δ = δ' :=
      unique_shift_of_minPeriod hp h2p (by omega) hper_c hmin (by omega) hFper hδ_lt hδ'_lt
        ho_δ ho_δ'
    have hdm := Nat.div_add_mod (pos - rL) p
    refine ⟨hδ_lt, by omega, ?_⟩
    have hsub : pos - (rL + δ) = p * ((pos - rL) / p) := by
      rw [hδ_eq]; dsimp only [δ']; omega
    rw [hsub, Nat.mul_mod_right]
  · rintro ⟨hδ_lt, hle, hmod0⟩
    have hsub_δ : subword F δ (δ + p) = T.take p := hsm.2.2 hδ_lt
    rw [occursAt_iff_getElem]
    refine ⟨by rw [List.length_take_of_le (by omega)]; omega, fun j hj ↦ ?_⟩
    rw [List.length_take_of_le (by omega)] at hj
    simp only [List.getElem_take]
    have hmod1 : (pos - rL + j) % p = (δ + j % p) % p := by
      have h1 : pos - rL = δ + (pos - (rL + δ)) := by omega
      rw [h1, Nat.add_assoc, Nat.add_mod, Nat.add_mod (pos - (rL + δ)), hmod0, Nat.zero_add,
        Nat.mod_mod, Nat.add_mod δ (j % p), Nat.mod_mod]
    have hrun1 := isPeriod_getElem_mod hRun_per (i := pos - rL + j) (j := δ + j % p)
      (by rw [length_subword_of_le hrn]; omega)
      (by rw [length_subword_of_le hrn]; have := Nat.mod_lt j hp; omega) hmod1
    rw [getElem_subword (by rw [length_subword_of_le hrn]; omega),
      getElem_subword (by rw [length_subword_of_le hrn]; have := Nat.mod_lt j hp; omega)] at hrun1
    have he1 : rL + (pos - rL + j) = pos + j := by omega
    simp only [he1] at hrun1
    have hj_mod_lt : j % p < p := Nat.mod_lt j hp
    have h2 := congrArg (fun S ↦ S[j % p]?) hsub_δ
    rw [List.getElem?_eq_getElem (by rw [length_subword_of_le (by omega)]; omega),
      List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; exact hj_mod_lt),
      Option.some.injEq, getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
      List.getElem_take] at h2
    simp only [F] at h2
    rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega)] at h2
    have h3 := isPeriod_getElem_mod hperL (i := j % p) (j := j)
      (by rw [List.length_take_of_le hLn]; omega)
      (by rw [List.length_take_of_le hLn]; omega) (by rw [Nat.mod_mod])
    simp only [List.getElem_take] at h3
    rw [hrun1, h2, h3]

/-- Case B2a border characterization: using `rL_suf = n - p - perExtL f p (n - p)` and its shift
`δ_suf`, characterizes ALL borders of `T` in `(c .. L]` as a single step-`p` arithmetic
progression `(ℓ₀, p, r)` (or empty when `R_suf ≤ c`, `p ≤ δ_suf`, or `hiB < ℓ₀`). -/
theorem caseB2a_borders_iff {T : List ℕ} {f : ℕ → ℕ} {b c p L : ℕ}
    (hb : 0 < b) (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), f j = T[j]'hj)
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < T.length)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) :
    let n := T.length
    let rL_suf := n - p - perExtL f p (n - p)
    let R_suf := n - rL_suf
    let δ_suf := if c < R_suf then
      firstShiftMatch b p (packFactor b (T.take p))
        (packFactor b (subword T rL_suf (rL_suf + 2 * p)))
      else p
    let hiB := min L (R_suf - δ_suf)
    let ℓ₀ := c + 1 + (R_suf - δ_suf - (c + 1)) % p
    let r := if c < R_suf ∧ δ_suf < p ∧ ℓ₀ ≤ hiB then (hiB - ℓ₀) / p + 1 else 0
    ∀ ℓ, c < ℓ → ℓ ≤ L →
      (IsBorder (T.take ℓ) T ↔ ∃ t < r, ℓ = ℓ₀ + t * p) := by
  dsimp only
  set n := T.length
  set rL_suf := n - p - perExtL f p (n - p)
  set R_suf := n - rL_suf
  set δ_suf := if c < R_suf then
    firstShiftMatch b p (packFactor b (T.take p))
      (packFactor b (subword T rL_suf (rL_suf + 2 * p)))
    else p
  set hiB := min L (R_suf - δ_suf)
  set ℓ₀ := c + 1 + (R_suf - δ_suf - (c + 1)) % p
  set r := if c < R_suf ∧ δ_suf < p ∧ ℓ₀ ≤ hiB then (hiB - ℓ₀) / p + 1 else 0
  have hspL := perExtL_spec f p (n - p)
  have hrL_le : rL_suf + p ≤ n := by dsimp only [rL_suf]; omega
  have hsuf_per : ∀ j, rL_suf ≤ j → ∀ h : j + p < n, T[j]'(by omega) = T[j + p]'(by omega) := by
    intro j hj1 hj2
    rw [← hread j (by omega), ← hread (j + p) (by omega)]
    have h1 := (hspL.1 (n - p - 1 - j) (by dsimp only [rL_suf] at hj1 ⊢; omega)).2
    have heq : n - p - 1 - (n - p - 1 - j) = j := by omega
    rw [heq] at h1; exact h1
  have hbord_ge_rL : ∀ ℓ, c < ℓ → ℓ ≤ L → IsBorder (T.take ℓ) T → rL_suf ≤ n - ℓ := by
    intro ℓ hℓ1 hℓ2 hbord
    by_contra hlt
    have hocc : OccursAt (T.take ℓ) T (n - ℓ) := by
      have hlenℓ : (T.take ℓ).length = ℓ := List.length_take_of_le (by omega)
      have h1 := (occursAt_sub_iff (P := T.take ℓ) (T := T) (by rw [hlenℓ]; omega)).mpr hbord.2
      rwa [hlenℓ] at h1
    rcases hspL.2 with h0 | ⟨_, hne⟩
    · have : rL_suf = 0 := by dsimp only [rL_suf]; omega
      omega
    · have heq : rL_suf - 1 = n - p - 1 - perExtL f p (n - p) := by dsimp only [rL_suf]; omega
      rw [← heq, hread (rL_suf - 1) (by omega), hread (rL_suf - 1 + p) (by omega)] at hne
      have h1 := hocc.getElem (j := rL_suf - 1 - (n - ℓ))
        (by rw [List.length_take_of_le (by omega)]; omega)
      have h2 := hocc.getElem (j := rL_suf - 1 - (n - ℓ) + p)
        (by rw [List.length_take_of_le (by omega)]; omega)
      simp only [List.getElem_take] at h1 h2
      have h3 := hperL (rL_suf - 1 - (n - ℓ)) (by rw [List.length_take_of_le (by omega)]; omega)
      simp only [List.getElem_take] at h3
      have ha1 : n - ℓ + (rL_suf - 1 - (n - ℓ)) = rL_suf - 1 := by omega
      have ha2 : n - ℓ + (rL_suf - 1 - (n - ℓ) + p) = rL_suf - 1 + p := by omega
      simp only [ha1] at h1; simp only [ha2] at h2
      exact hne (h1.trans (h3.trans h2.symm))
  intro ℓ hℓ1 hℓ2
  by_cases hRsuf : c < R_suf
  · have hδ_eq : δ_suf = firstShiftMatch b p (packFactor b (T.take p))
        (packFactor b (subword T rL_suf (rL_suf + 2 * p))) := by
      dsimp only [δ_suf]; simp only [hRsuf, ↓reduceIte]
    have hocc_iff : IsBorder (T.take ℓ) T ↔ OccursAt (T.take ℓ) T (n - ℓ) := by
      have hlenℓ : (T.take ℓ).length = ℓ := List.length_take_of_le (by omega)
      constructor
      · intro hb'
        have h1 := (occursAt_sub_iff (P := T.take ℓ) (T := T) (by rw [hlenℓ]; omega)).mpr hb'.2
        rwa [hlenℓ] at h1
      · intro ho
        refine ⟨List.take_prefix ℓ T, ?_⟩
        exact (occursAt_sub_iff (P := T.take ℓ) (T := T) (by rw [hlenℓ]; omega)).mp
          (by rwa [hlenℓ])
    have hmain : IsBorder (T.take ℓ) T ↔
        δ_suf < p ∧ rL_suf + δ_suf ≤ n - ℓ ∧ (n - ℓ - (rL_suf + δ_suf)) % p = 0 := by
      have hrL2p : rL_suf + 2 * p ≤ n := by dsimp only [R_suf] at hRsuf; omega
      constructor
      · intro hb'
        have hrL_le' := hbord_ge_rL ℓ hℓ1 hℓ2 hb'
        have hsh := (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn.le hperL hmin
          hrL2p le_rfl hsuf_per (by omega) hℓ2 hrL_le' (by omega)).mp (hocc_iff.mp hb')
        rwa [← hδ_eq] at hsh
      · rintro ⟨hδ, hle, hmod⟩
        have hsh := (occursAt_take_iff_shift_in_period (pos := n - ℓ) hb hT_lt hp h2p hcL hLn.le
          hperL hmin hrL2p le_rfl hsuf_per (by omega) hℓ2 (by omega) (by omega)).mpr
          (by rw [← hδ_eq]; exact ⟨hδ, hle, hmod⟩)
        exact hocc_iff.mpr hsh
    rw [hmain]
    by_cases hcond : δ_suf < p ∧ ℓ₀ ≤ hiB
    · have hr_eq : r = (hiB - ℓ₀) / p + 1 := by
        dsimp only [r]; simp only [hRsuf, hcond.1, hcond.2, and_self, ↓reduceIte]
      have hℓ0_le : ℓ₀ ≤ R_suf - δ_suf := by have := hcond.2; dsimp only [hiB] at this; omega
      have hℓ0_mod : (R_suf - δ_suf - ℓ₀) % p = 0 := by
        have hdm := Nat.div_add_mod (R_suf - δ_suf - (c + 1)) p
        have hsub : R_suf - δ_suf - ℓ₀ = p * ((R_suf - δ_suf - (c + 1)) / p) := by
          dsimp only [ℓ₀]; omega
        rw [hsub, Nat.mul_mod_right]
      constructor
      · rintro ⟨_, hle, hmod⟩
        have hℓ_le_hi : ℓ ≤ hiB := by dsimp only [hiB]; omega
        have hsub_eq : n - ℓ - (rL_suf + δ_suf) = R_suf - δ_suf - ℓ := by omega
        rw [hsub_eq] at hmod
        have hℓ_ge : ℓ₀ ≤ ℓ := by
          by_contra hlt
          have h1 : (R_suf - δ_suf - (c + 1)) % p = ((ℓ - (c + 1)) + (R_suf - δ_suf - ℓ)) % p := by
            congr 1; omega
          simp only [Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod] at h1
          have h2 : ℓ - (c + 1) < (R_suf - δ_suf - (c + 1)) % p := by dsimp only [ℓ₀] at hlt; omega
          have h3 : (ℓ - (c + 1)) % p = ℓ - (c + 1) := Nat.mod_eq_of_lt (by
            have := Nat.mod_lt (R_suf - δ_suf - (c + 1)) hp; omega)
          omega
        have hdiff_mod : (ℓ - ℓ₀) % p = 0 := by
          have hsum : R_suf - δ_suf - ℓ₀ = (ℓ - ℓ₀) + (R_suf - δ_suf - ℓ) := by omega
          simp only [hsum, Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod] at hℓ0_mod
          exact hℓ0_mod
        refine ⟨(ℓ - ℓ₀) / p, ?_, ?_⟩
        · rw [hr_eq]; have := Nat.div_le_div_right (c := p) (show ℓ - ℓ₀ ≤ hiB - ℓ₀ by omega); omega
        · have hdm := Nat.div_add_mod (ℓ - ℓ₀) p; rw [hdiff_mod, Nat.add_zero, Nat.mul_comm] at hdm
          omega
      · rintro ⟨t, ht, rfl⟩
        rw [hr_eq] at ht
        have htp_le : t * p ≤ hiB - ℓ₀ := by
          have h1 : t * p ≤ ((hiB - ℓ₀) / p) * p := Nat.mul_le_mul_right p (by omega)
          have h2 : ((hiB - ℓ₀) / p) * p ≤ hiB - ℓ₀ := by
            rw [Nat.mul_comm]; exact Nat.mul_div_le _ p
          omega
        refine ⟨hcond.1, by dsimp only [hiB] at htp_le; omega, ?_⟩
        have hsub : n - (ℓ₀ + t * p) - (rL_suf + δ_suf) = R_suf - δ_suf - ℓ₀ - t * p := by
          dsimp only [hiB] at htp_le; omega
        rw [hsub]
        have hdm := Nat.div_add_mod (R_suf - δ_suf - ℓ₀) p
        rw [hℓ0_mod, Nat.add_zero, Nat.mul_comm] at hdm
        have ht_le_div : t ≤ (R_suf - δ_suf - ℓ₀) / p :=
          (Nat.le_div_iff_mul_le hp).mpr (by dsimp only [hiB] at htp_le; omega)
        have htp_le_dm : t * p ≤ ((R_suf - δ_suf - ℓ₀) / p) * p :=
          Nat.mul_le_mul_right p ht_le_div
        have hsub2 : R_suf - δ_suf - ℓ₀ - t * p = ((R_suf - δ_suf - ℓ₀) / p - t) * p := by
          rw [Nat.sub_mul]; omega
        rw [hsub2, Nat.mul_mod_left]
    · have hr0 : r = 0 := by
        dsimp only [r]; simp only [show ¬ (c < R_suf ∧ δ_suf < p ∧ ℓ₀ ≤ hiB) by tauto, ↓reduceIte]
      rw [hr0]
      constructor
      · rintro ⟨hδ, hle, hmod⟩
        have hlt_hi : hiB < ℓ₀ := by omega
        have hℓ_le_hi : ℓ ≤ hiB := by dsimp only [hiB]; omega
        have hsub_eq : n - ℓ - (rL_suf + δ_suf) = R_suf - δ_suf - ℓ := by omega
        rw [hsub_eq] at hmod
        have h1 : (R_suf - δ_suf - (c + 1)) % p = ((ℓ - (c + 1)) + (R_suf - δ_suf - ℓ)) % p := by
          congr 1; omega
        simp only [Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod] at h1
        have h2 : ℓ - (c + 1) < (R_suf - δ_suf - (c + 1)) % p := by
          dsimp only [ℓ₀] at hlt_hi; omega
        have h3 : (ℓ - (c + 1)) % p = ℓ - (c + 1) := Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (R_suf - δ_suf - (c + 1)) hp; omega)
        omega
      · rintro ⟨_, ht, _⟩; omega
  · have hr0 : r = 0 := by dsimp only [r]; simp only [hRsuf, false_and, ↓reduceIte]
    rw [hr0]
    constructor
    · intro hb'; have := hbord_ge_rL ℓ hℓ1 hℓ2 hb'; omega
    · rintro ⟨_, ht, _⟩; omega

/-- Pure reference fold matching `scanRunsCaseB2aProg` over `j = 0 .. m - 1`. -/
@[expose] def scanRunsRef (rL rR δ : ℕ → ℕ) (p ℓ₀ n : ℕ) : ℕ → ℕ × (ℕ × ℕ)
  | 0 => (1, (0, n + 1))
  | m + 1 =>
    let (ok, (curEnd, minK)) := scanRunsRef rL rR δ p ℓ₀ n m
    if δ m < p then
      let sPos := rL m + δ m
      if sPos + ℓ₀ ≤ rR m then
        let k := (rR m - sPos - ℓ₀) / p + 1
        let ePos := sPos + (k - 1) * p + ℓ₀
        let ok' := if ok = 1 then if sPos ≤ curEnd then 1 else 0 else 0
        let curEnd' := if curEnd < ePos then ePos else curEnd
        let minK' := if k < minK then k else minK
        (ok', (curEnd', minK'))
      else (ok, (curEnd, minK))
    else (ok, (curEnd, minK))

/-- Case B2a exact cover characterization via `scanRunsRef` and the private-position argument:
for any `t < r` with `ℓ = ℓ₀ + t * p ∈ (c .. L]`, `IsCover (T.take ℓ) T` holds iff
`st.1 = 1 ∧ st.2.1 = n ∧ t < st.2.2`. -/
theorem caseB2a_cover_iff {T : List ℕ} {f : ℕ → ℕ} {b c p L ℓ₀ r numRuns : ℕ}
    {rL rR δ : ℕ → ℕ}
    (hb : 0 < b) (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), f j = T[j]'hj)
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L ≤ T.length)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hℓ0_gt : c < ℓ₀) (hmax_le : ℓ₀ + (r - 1) * p ≤ L)
    (hruns_max : ∀ j < numRuns, IsMaxPeriodRun f T.length p c (rL j) (rR j))
    (hruns_ord : ∀ j, j + 1 < numRuns →
      rR j ≤ rL (j + 1) + p - 1 ∧ rL j < rL (j + 1) ∧ rR j < rR (j + 1))
    (hruns_comp : ∀ a b', IsMaxPeriodRun f T.length p c a b' →
      ∃ j < numRuns, rL j = a ∧ rR j = b')
    (hδ_eq : ∀ j < numRuns,
      δ j = firstShiftMatch b p (packFactor b (T.take p))
        (packFactor b (subword T (rL j) (rL j + 2 * p)))) :
    let st := scanRunsRef rL rR δ p ℓ₀ T.length numRuns
    ∀ t < r, IsCover (T.take (ℓ₀ + t * p)) T ↔ st.1 = 1 ∧ st.2.1 = T.length ∧ t < st.2.2 := by
  dsimp only
  set n := T.length
  set st := scanRunsRef rL rR δ p ℓ₀ n numRuns
  have hord_trans : ∀ j₁ j₂, j₁ < j₂ → j₂ < numRuns →
      rR j₁ ≤ rL j₂ + p - 1 ∧ rL j₁ < rL j₂ ∧ rR j₁ < rR j₂ := by
    intro j₁ j₂ h12 h2
    induction h12 with
    | refl => exact hruns_ord j₁ h2
    | @step k hk ih =>
      obtain ⟨h1, h2', h3'⟩ := ih (by omega)
      obtain ⟨h4, h5, h6⟩ := hruns_ord k h2
      have hMk1 := (hruns_max k (by omega)).1
      change rR j₁ ≤ rL (k + 1) + p - 1 ∧ rL j₁ < rL (k + 1) ∧ rR j₁ < rR (k + 1)
      exact ⟨by omega, by omega, by omega⟩
  have hrun_per : ∀ j (hj : j < numRuns), ∀ i, rL j ≤ i → ∀ hi2 : i + p < rR j,
      T[i]'(by have := (hruns_max j hj).2.1; omega) =
      T[i + p]'(by have := (hruns_max j hj).2.1; omega) := by
    intro j hj i hi1 hi2
    have hM := hruns_max j hj
    have hM2 := hM.2.1
    rw [← hread i (by omega), ← hread (i + p) (by omega)]
    exact hM.2.2.1 i hi1 hi2
  -- Clean induction on `m ≤ numRuns` for `scanRunsRef` invariants (including `rR j ≤ n` and gap).
  have hscan : ∀ m ≤ numRuns,
      let u := scanRunsRef rL rR δ p ℓ₀ n m
      (u.1 = 0 ∨ u.1 = 1) ∧
      u.2.1 ≤ n ∧
      (u.1 = 1 → ∀ x < u.2.1,
        ∃ j < m, δ j < p ∧ rL j + δ j + ℓ₀ ≤ rR j ∧
          rL j + δ j ≤ x ∧ x < rL j + δ j + ((rR j - (rL j + δ j) - ℓ₀) / p) * p + ℓ₀) ∧
      (∀ j < m, δ j < p → rL j + δ j + ℓ₀ ≤ rR j →
        u.2.2 ≤ (rR j - (rL j + δ j) - ℓ₀) / p + 1) ∧
      (u.1 = 1 → ∀ j < m, δ j < p → rL j + δ j + ℓ₀ ≤ rR j →
        rL j + δ j + ((rR j - (rL j + δ j) - ℓ₀) / p) * p + ℓ₀ ≤ u.2.1) ∧
      (u.1 = 0 → ∃ y < n, ∀ j < numRuns, δ j < p → rL j + δ j + ℓ₀ ≤ rR j →
        ¬ (rL j + δ j ≤ y ∧ y < rL j + δ j + ((rR j - (rL j + δ j) - ℓ₀) / p) * p + ℓ₀)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨Or.inr rfl, Nat.zero_le n, fun _ _ hx ↦ by dsimp only [scanRunsRef] at hx; omega,
        fun _ h ↦ by omega, fun _ _ h ↦ by omega, fun h ↦ by simp [scanRunsRef] at h⟩
    | succ m ih =>
      intro hm
      obtain ⟨h01, hcn, hcov, hminK, hcur, hgap⟩ := ih (by omega)
      have hMm := hruns_max m (by omega)
      have hMm2 := hMm.2.1
      unfold scanRunsRef; dsimp only
      generalize scanRunsRef rL rR δ p ℓ₀ n m = u at h01 hcn hcov hminK hcur hgap ⊢
      rcases u with ⟨uok, ucur, umin⟩
      dsimp only at h01 hcn hcov hminK hcur hgap ⊢
      by_cases hδ : δ m < p
      · simp only [hδ, ↓reduceIte]
        by_cases hact : rL m + δ m + ℓ₀ ≤ rR m
        · simp only [hact, ↓reduceIte]
          set sPos := rL m + δ m
          set k := (rR m - sPos - ℓ₀) / p + 1
          set ePos := sPos + (k - 1) * p + ℓ₀
          have hePos_eq : ePos = sPos + ((rR m - sPos - ℓ₀) / p) * p + ℓ₀ := by
            dsimp only [ePos, k]; rw [Nat.add_sub_cancel]
          have hePos_le : ePos ≤ rR m := by
            rw [hePos_eq]
            have h1 : ((rR m - sPos - ℓ₀) / p) * p ≤ rR m - sPos - ℓ₀ := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le _ p
            omega
          refine ⟨by split_ifs <;> simp, by split_ifs <;> dsimp only [ePos] at hePos_le ⊢ <;> omega,
            ?_, ?_, ?_, ?_⟩
          · intro hok' x hx
            have hok1 : uok = 1 := by by_contra hne; simp [hne] at hok'
            have hsle : sPos ≤ ucur := by by_contra hgt; simp [hok1, hgt] at hok'
            by_cases hxold : x < ucur
            · obtain ⟨j, hj, h1, h2, h3, h4⟩ := hcov hok1 x hxold
              exact ⟨j, by omega, h1, h2, h3, h4⟩
            · have hlt : x < ePos := by dsimp only [ePos]; split_ifs at hx <;> omega
              exact ⟨m, Nat.lt_succ_self m, hδ, hact, by omega, by rwa [← hePos_eq]⟩
          · intro j hj hδj hactj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have := hminK j hlt hδj hactj; split_ifs <;> omega
            · dsimp only [k, sPos] at *; split_ifs <;> omega
          · intro hok' j hj hδj hactj
            have hok1 : uok = 1 := by by_contra hne; simp [hne] at hok'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have := hcur hok1 j hlt hδj hactj; split_ifs <;> omega
            · rw [← hePos_eq]; dsimp only [ePos, k, sPos] at *; split_ifs <;> omega
          · intro hok0
            by_cases hprev : uok = 0
            · exact hgap hprev
            · have hok1 : uok = 1 := by omega
              have hlt_s : ucur < sPos := by
                by_contra hle; simp [hok1, show sPos ≤ ucur by omega] at hok0
              refine ⟨ucur, by dsimp only [sPos] at hlt_s; omega,
                fun j hj hδj hactj ⟨hlo, hhi⟩ ↦ ?_⟩
              by_cases hjm : j < m
              · have := hcur hok1 j hjm hδj hactj; omega
              · by_cases hjeq : j = m
                · subst hjeq; dsimp only [sPos] at hlt_s; omega
                · have ho := hord_trans m j (by omega) hj
                  dsimp only [sPos] at hlt_s; omega
        · simp only [hact, ↓reduceIte]
          refine ⟨h01, hcn, fun h1 x hx ↦ ?_, fun j hj hδj hactj ↦ ?_,
            fun h1 j hj hδj hactj ↦ ?_, hgap⟩
          · obtain ⟨j, hj, h1', h2', h3', h4'⟩ := hcov h1 x hx
            exact ⟨j, by omega, h1', h2', h3', h4'⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hminK j hlt hδj hactj
            · exact absurd hactj hact
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hcur h1 j hlt hδj hactj
            · exact absurd hactj hact
      · simp only [hδ, ↓reduceIte]
        refine ⟨h01, hcn, fun h1 x hx ↦ ?_, fun j hj hδj hactj ↦ ?_,
          fun h1 j hj hδj hactj ↦ ?_, hgap⟩
        · obtain ⟨j, hj, h1', h2', h3', h4'⟩ := hcov h1 x hx
          exact ⟨j, by omega, h1', h2', h3', h4'⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hminK j hlt hδj hactj
          · exact absurd hδj hδ
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hcur h1 j hlt hδj hactj
          · exact absurd hδj hδ
  obtain ⟨h01, hcn, hcov_all, hminK_all, hcur_all, hgap_all⟩ := hscan numRuns le_rfl
  intro t ht
  set ℓ := ℓ₀ + t * p
  have hℓ_gt : c < ℓ := by omega
  have hℓ_le : ℓ ≤ L := by
    have : t * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  constructor
  · intro hcov
    -- Step 1: Private-position argument gives `t < k_j` for every active run `j`.
    have ht_lt_k : ∀ j < numRuns, δ j < p → rL j + δ j + ℓ₀ ≤ rR j →
        t < (rR j - (rL j + δ j) - ℓ₀) / p + 1 := by
      intro j hj hδj hactj
      have hMj := hruns_max j hj
      set x := rL j + p
      have hx_lt : x < n := by have := hMj.1; have := hMj.2.1; dsimp only [x]; omega
      obtain ⟨pos, hocc, hpos1, hpos2⟩ := hcov.2 x hx_lt
      rw [List.length_take_of_le (by omega)] at hpos2
      obtain ⟨a, b', hMab, ha_le, hb_ge⟩ := exists_maxPeriodRun_of_occursAt hread hp
        hℓ_gt.le hℓ_le hLn hperL hocc
      obtain ⟨j', hj', rfl, rfl⟩ := hruns_comp a b' hMab
      have hj'_eq : j' = j := by
        rcases lt_trichotomy j' j with hlt | rfl | hgt
        · have ho := hord_trans j' j hlt hj; omega
        · rfl
        · have ho := hord_trans j j' hgt hj'; omega
      rw [hj'_eq] at ha_le hb_ge
      have hsh := (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn hperL hmin
        (by have := hMj.1; omega) hMj.2.1 (hrun_per j hj) (by omega) hℓ_le ha_le hb_ge).mp hocc
      rw [← hδ_eq j hj] at hsh
      have htp_le : t * p ≤ rR j - (rL j + δ j) - ℓ₀ := by omega
      have hdiv : t ≤ (rR j - (rL j + δ j) - ℓ₀) / p := by
        have := Nat.div_le_div_right (c := p) htp_le
        rwa [Nat.mul_div_cancel t hp] at this
      omega
    -- Step 2: Any `y < n` is covered by some active run `[s_j, e_j)`.
    have hpoint_cov : ∀ y < n, ∃ j < numRuns, δ j < p ∧ rL j + δ j + ℓ₀ ≤ rR j ∧
        rL j + δ j ≤ y ∧ y < rL j + δ j + ((rR j - (rL j + δ j) - ℓ₀) / p) * p + ℓ₀ := by
      intro y hyn
      obtain ⟨pos, hocc, hpos1, hpos2⟩ := hcov.2 y hyn
      rw [List.length_take_of_le (by omega)] at hpos2
      obtain ⟨a, b', hMab, ha_le, hb_ge⟩ := exists_maxPeriodRun_of_occursAt hread hp
        hℓ_gt.le hℓ_le hLn hperL hocc
      obtain ⟨j, hj, rfl, rfl⟩ := hruns_comp a b' hMab
      have hMj := hruns_max j hj
      have hsh := (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn hperL hmin
        (by have := hMj.1; omega) hMj.2.1 (hrun_per j hj) (by omega) hℓ_le ha_le hb_ge).mp hocc
      rw [← hδ_eq j hj] at hsh
      obtain ⟨hδj, hsj, hmod0⟩ := hsh
      have hactj : rL j + δ j + ℓ₀ ≤ rR j := by omega
      set q := (pos - (rL j + δ j)) / p
      have hpos_eq : pos = rL j + δ j + q * p := by
        have hdm := Nat.div_add_mod (pos - (rL j + δ j)) p
        rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm; dsimp only [q]; omega
      have hqt_le : (q + t) * p ≤ rR j - (rL j + δ j) - ℓ₀ := by
        rw [Nat.add_mul]; omega
      have hqt_div : q + t ≤ (rR j - (rL j + δ j) - ℓ₀) / p := by
        have := Nat.div_le_div_right (c := p) hqt_le
        rwa [Nat.mul_div_cancel _ hp] at this
      have hmul_le : (q + t) * p ≤ ((rR j - (rL j + δ j) - ℓ₀) / p) * p :=
        Nat.mul_le_mul_right p hqt_div
      rw [Nat.add_mul] at hmul_le
      exact ⟨j, hj, hδj, hactj, by omega, by omega⟩
    have hok1 : st.1 = 1 := by
      rcases h01 with h0 | h1
      · obtain ⟨y, hyn, hnot⟩ := hgap_all h0
        obtain ⟨j, hj, hδj, hactj, hlo, hhi⟩ := hpoint_cov y hyn
        exact absurd ⟨hlo, hhi⟩ (hnot j hj hδj hactj)
      · exact h1
    have hcur_eq : st.2.1 = n := by
      change (scanRunsRef rL rR δ p ℓ₀ n numRuns).2.1 = n
      by_contra hne
      have hlt : (scanRunsRef rL rR δ p ℓ₀ n numRuns).2.1 < n := by omega
      obtain ⟨j, hj, hδj, hactj, hlo, hhi⟩ := hpoint_cov _ hlt
      have := hcur_all hok1 j hj hδj hactj; omega
    -- Step 3: `t < st.2.2` by induction on `m` using `ht_lt_k`.
    have ht_lt_min : ∀ m ≤ numRuns, t < (scanRunsRef rL rR δ p ℓ₀ n m).2.2 := by
      intro m; induction m with
      | zero =>
        intro _; dsimp only [scanRunsRef]
        have : t * 1 ≤ t * p := Nat.mul_le_mul_left t hp
        omega
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        unfold scanRunsRef; dsimp only
        by_cases hδm : δ m < p
        · simp only [hδm, ↓reduceIte]
          by_cases hactm : rL m + δ m + ℓ₀ ≤ rR m
          · simp only [hactm, ↓reduceIte]
            have hkm := ht_lt_k m (by omega) hδm hactm
            split_ifs <;> omega
          · simp only [hactm, ↓reduceIte]; exact hprev
        · simp only [hδm, ↓reduceIte]; exact hprev
    exact ⟨hok1, hcur_eq, ht_lt_min numRuns le_rfl⟩
  · rintro ⟨hok1, hcur_eq, ht_min⟩
    refine ⟨by rw [List.length_take_of_le (by omega)]; omega, fun x hx ↦ ?_⟩
    obtain ⟨j, hj, hδj, hactj, hx1, hx2⟩ := hcov_all hok1 x (by rw [hcur_eq]; exact hx)
    have hMj := hruns_max j hj
    have htk : t < (rR j - (rL j + δ j) - ℓ₀) / p + 1 :=
      lt_of_lt_of_le ht_min (hminK_all j hj hδj hactj)
    set sPos := rL j + δ j
    set dMax := (rR j - sPos - ℓ₀) / p - t
    set q := min ((x - sPos) / p) dMax
    have hq_le : q ≤ dMax := Nat.min_le_right _ _
    have hqp_le : q * p ≤ x - sPos := by
      have h1 : q * p ≤ ((x - sPos) / p) * p := Nat.mul_le_mul_right p (Nat.min_le_left _ _)
      have h2 : ((x - sPos) / p) * p ≤ x - sPos := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ p
      omega
    have hx_lt_end : x < sPos + q * p + ℓ := by
      by_cases hle : (x - sPos) / p ≤ dMax
      · have hq_eq : q = (x - sPos) / p := Nat.min_eq_left hle
        rw [hq_eq]
        have hdm := Nat.div_add_mod (x - sPos) p; have hml := Nat.mod_lt (x - sPos) hp
        rw [Nat.mul_comm] at hdm; omega
      · have hq_eq : q = dMax := Nat.min_eq_right (by omega)
        rw [hq_eq]
        have h1 : (dMax + t) * p = ((rR j - sPos - ℓ₀) / p) * p := by
          dsimp only [dMax]; rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul] at h1
        dsimp only [ℓ]; omega
    have hpos_rR : sPos + q * p + ℓ ≤ rR j := by
      have h1 : (q + t) * p ≤ ((rR j - sPos - ℓ₀) / p) * p :=
        Nat.mul_le_mul_right p (by omega)
      have h2 : ((rR j - sPos - ℓ₀) / p) * p ≤ rR j - sPos - ℓ₀ := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le _ p
      rw [Nat.add_mul] at h1; dsimp only [ℓ]; omega
    have hocc : OccursAt (T.take ℓ) T (sPos + q * p) := by
      apply (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn hperL hmin
        (by have := hMj.1; omega) hMj.2.1 (hrun_per j hj) (by omega) hℓ_le
        (by dsimp only [sPos]; omega) hpos_rR).mpr
      rw [← hδ_eq j hj]
      refine ⟨hδj, by omega, ?_⟩
      rw [show sPos + q * p - (rL j + δ j) = q * p by omega, Nat.mul_mod_left]
    exact ⟨sPos + q * p, hocc, by omega, by rw [List.length_take_of_le (by omega)]; exact hx_lt_end⟩

/-! ## 2. `minPeriodPrefixProg` (`O(c)` Packed Minimal Period of `T.take c`) -/

/-- One step of `minPeriodPrefixProg`: tests period `q` (`1 ≤ q ≤ c / 2`) of `T.take c` in `O(1)`
via two `readBlockProg` calls of `(c - q) * b` bits. -/
@[expose] def minPeriodPrefixStep
    (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((((base, _n), (b, w)), c), (q, ans)) := p
  if ans ≤ c / 2 then pure (q + 1, ans)
  else do
    let x ← readBlockProg (((base, 0), (b, w)), (c - q) * b)
    let y ← readBlockProg (((base, q), (b, w)), (c - q) * b)
    if x = y then pure (q + 1, q)
    else pure (q + 1, ans)

/-- Computes the smallest positive period `p ≤ c / 2` of `T.take c`, or returns `c / 2 + 1` if
`T.take c` is aperiodic, in `O(c)` Word RAM time. -/
def minPeriodPrefixProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((base, n), (b, w)), c) := d
  do
    let res ← iterate minPeriodPrefixStep (((base, n), (b, w)), c) (c / 2) (1, c / 2 + 1)
    pure res.2

/-- Exact specification of `minPeriodPrefixProg`: read-only, `O(c)` memory cost, returns the
minimal positive period `p ≤ c / 2` of `T.take c`, or `c / 2 + 1` iff `IsAperiodic (T.take c)`. -/
theorem minPeriodPrefixProg_spec {T : List ℕ} {w base n b c : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc2 : 2 ≤ c) (hcn : c ≤ n) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj) :
    let prog := minPeriodPrefixProg (((base, n), (b, w)), c)
    let p := (Memory.spec 0).clientResult s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * c ∧
    (Memory.spec 0).clientState s prog = s ∧
    1 ≤ p ∧ p ≤ c / 2 + 1 ∧
    (p ≤ c / 2 → IsPeriod (T.take c) p ∧ ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) ∧
    (p = c / 2 + 1 → IsAperiodic (T.take c)) := by
  have hchk_iff : ∀ q, 1 ≤ q → q ≤ c / 2 →
      (((Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), (c - q) * b)) =
        (Memory.spec 0).clientResult s (readBlockProg (((base, q), (b, w)), (c - q) * b))) ↔
      IsPeriod (T.take c) q) := by
    intro q hq1 hq2
    have hqb : (c - q) * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hcb
    rw [clientResult_readBlockProg, clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hT_lt hread,
      readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hT_lt hread]
    have hlen1 : (subword T 0 (0 + (c - q))).length = c - q := by
      rw [length_subword_of_le (by omega)]; omega
    have hlen2 : (subword T q (q + (c - q))).length = c - q := by
      rw [length_subword_of_le (by omega)]; omega
    have hlt1 : ∀ a ∈ subword T 0 (0 + (c - q)), a < 2 ^ b := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hj]
      exact hT_lt _ (List.getElem_mem _)
    have hlt2 : ∀ a ∈ subword T q (q + (c - q)), a < 2 ^ b := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hj]
      exact hT_lt _ (List.getElem_mem _)
    constructor
    · intro heq
      have hsub := packFactor_inj hb (by omega) hlt1 hlt2 heq
      intro i hi; rw [List.length_take_of_le (by omega)] at hi
      simp only [List.getElem_take]
      have h := congrArg (fun S ↦ S[i]?) hsub
      rw [List.getElem?_eq_getElem (by rw [hlen1]; omega),
        List.getElem?_eq_getElem (by rw [hlen2]; omega), Option.some.injEq,
        getElem_subword (by rw [hlen1]; omega), getElem_subword (by rw [hlen2]; omega)] at h
      simpa only [Nat.zero_add, Nat.add_comm q i] using h
    · intro hper; congr 1
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      rw [getElem_subword hi1, getElem_subword hi2]
      have h := hper i (by rw [List.length_take_of_le (by omega)]; omega)
      simp only [List.getElem_take] at h
      simpa only [Nat.zero_add, Nat.add_comm q i] using h
  set cfg := (((base, n), (b, w)), c)
  have hloop : ∀ rem q ans,
      1 ≤ q → q + rem = c / 2 + 1 →
      1 ≤ ans → ans ≤ c / 2 + 1 →
      (ans ≤ c / 2 → ans < q ∧ IsPeriod (T.take c) ans ∧
        ∀ q', 0 < q' → q' < ans → ¬ IsPeriod (T.take c) q') →
      (ans = c / 2 + 1 → ∀ q', 0 < q' → q' < q → ¬ IsPeriod (T.take c) q') →
      let prog := iterate minPeriodPrefixStep cfg rem (q, ans)
      let res := (Memory.spec 0).clientResult s prog
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 4 * rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      1 ≤ res.2 ∧ res.2 ≤ c / 2 + 1 ∧
      (res.2 ≤ c / 2 → IsPeriod (T.take c) res.2 ∧
        ∀ q', 0 < q' → q' < res.2 → ¬ IsPeriod (T.take c) q') ∧
      (res.2 = c / 2 + 1 → ∀ q', 0 < q' → q' ≤ c / 2 → ¬ IsPeriod (T.take c) q') := by
    intro rem; induction rem with
    | zero =>
      intro q ans hq1 hsum ha1 ha2 hfound hnone
      dsimp only
      rw [iterate, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
      refine ⟨validHistory_pure w s _, by simp [memoryCost_pure], rfl, ha1, ha2,
        fun h ↦ ⟨(hfound h).2.1, (hfound h).2.2⟩, fun h q' hq'1 hq'2 ↦ hnone h q' hq'1 (by omega)⟩
    | succ rem ih =>
      intro q ans hq1 hsum ha1 ha2 hfound hnone
      have hq_le : q ≤ c / 2 := by omega
      have hstep_hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (minPeriodPrefixStep (cfg, (q, ans)))) := by
        unfold minPeriodPrefixStep; dsimp only [cfg]
        split_ifs
        · exact validHistory_pure w s _
        · refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg]
          refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg]
          split_ifs <;> exact validHistory_pure w s _
      have hstep_cost : memoryCost (minPeriodPrefixStep (cfg, (q, ans))) s ≤ 4 := by
        unfold minPeriodPrefixStep; dsimp only [cfg]
        split_ifs
        · simp [memoryCost_pure]
        · rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg]
          split_ifs <;> rw [memoryCost_pure]
      have hstep_st : (Memory.spec 0).clientState s (minPeriodPrefixStep (cfg, (q, ans))) = s := by
        unfold minPeriodPrefixStep; dsimp only [cfg]
        split_ifs
        · rw [StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg]
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      set ans' := if ans ≤ c / 2 then ans
        else if (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), (c - q) * b)) =
            (Memory.spec 0).clientResult s (readBlockProg (((base, q), (b, w)), (c - q) * b))
          then q else ans
      have hstep_res : (Memory.spec 0).clientResult s (minPeriodPrefixStep (cfg, (q, ans))) =
          (q + 1, ans') := by
        unfold minPeriodPrefixStep; dsimp only [cfg, ans']
        by_cases h1 : ans ≤ c / 2
        · simp only [h1, ↓reduceIte]; rfl
        · simp only [h1, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg]
          split_ifs <;> rfl
      have ih' := ih (q + 1) ans' (by omega) (by omega)
        (by dsimp only [ans']; split_ifs <;> omega)
        (by dsimp only [ans']; split_ifs <;> omega)
        (fun hle ↦ by
          dsimp only [ans'] at hle ⊢
          split_ifs at hle ⊢ with h1 h2
          · obtain ⟨ha, hp1, hm1⟩ := hfound h1; exact ⟨by omega, hp1, hm1⟩
          · exact ⟨by omega, (hchk_iff q hq1 hq_le).mp h2,
              fun q' hq'1 hq'2 ↦ hnone (by omega) q' hq'1 hq'2⟩
          · omega)
        (fun heq q' hq'1 hq'2 ↦ by
          dsimp only [ans'] at heq
          split_ifs at heq with h1 h2
          · omega
          · omega
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hq'2 with hlt | hq'eq
            · exact hnone (by omega) q' hq'1 hlt
            · rw [hq'eq]; exact mt (hchk_iff q hq1 hq_le).mpr h2)
      rw [show iterate minPeriodPrefixStep cfg (rem + 1) (q, ans) =
            minPeriodPrefixStep (cfg, (q, ans)) >>= iterate minPeriodPrefixStep cfg rem from rfl]
      refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
        by rw [memoryCost_bind', hstep_st, hstep_res]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
        by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]; exact ih'.2.2.2.2.1,
        fun h ↦ by
          rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at h ⊢
          exact ih'.2.2.2.2.2.1 h,
        fun h ↦ by
          rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at h
          exact ih'.2.2.2.2.2.2 h⟩
  have hL := hloop (c / 2) 1 (c / 2 + 1) le_rfl (by omega) (by omega) le_rfl
    (fun h ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
  unfold minPeriodPrefixProg; dsimp only [cfg] at hL ⊢
  refine ⟨validHistory_bind_step hL.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', hL.2.2.1, memoryCost_pure, Nat.add_zero]
       have := hL.2.1; have := Nat.mul_div_le c 2; omega,
    by rw [StateTransitionSpec.clientState_bind, hL.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure]
       exact hL.2.2.2.1,
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure]
       exact hL.2.2.2.2.1,
    fun h ↦ by
      rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure]
        at h ⊢
      exact hL.2.2.2.2.2.1 h,
    fun h ↦ by
      rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure]
        at h
      rintro ⟨_, q, hq1, h2q, hper⟩
      rw [List.length_take_of_le (by omega)] at h2q
      exact hL.2.2.2.2.2.2 h q hq1 (by omega) hper⟩

private theorem realizes_minPeriodPrefixStep :
    Realizes .exact minPeriodPrefixStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let ((((base, n), (b, ww)), c), (q, _ans)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 2 ≤ c ∧ c ≤ n ∧ c * b < w ∧
        1 ≤ q ∧ q ≤ c / 2 ∧ Fits w (base + packedWords n b w) ∧ Fits w (c + 2))
      (fun _ _ ↦ 0) := by
  unfold minPeriodPrefixStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, c⟩, ⟨q, ans⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc2, hcn, hcb, hq1, hq2, hfitB, hfitC⟩
    dsimp only at *
  all_goals
    have hb_lt : b < w := by
      have : 2 * b ≤ c * b := Nat.mul_le_mul_right b hc2; omega
    have hw2 : 2 ≤ w := by
      have : 2 * 1 ≤ c * b := Nat.mul_le_mul hc2 hb1; omega
    have hqb : (c - q) * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hcb
    first
      | omega
      | exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact hfitC.of_le (by omega)
      | exact lt_trans hqb Nat.lt_two_pow_self
      | exact ⟨n, rfl, hw1, by omega, hqb, by omega, hfitB⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `minPeriodPrefixProg` (`work = c/2`).
-/
theorem realizes_minPeriodPrefixProg :
    Realizes .exact minPeriodPrefixProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (((base, n), (b, ww)), c) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 2 ≤ c ∧ c ≤ n ∧ c * b < w ∧
        Fits w (base + packedWords n b w) ∧ Fits w (c + 2))
      (fun d _ ↦ d.2 / 2) := by
  unfold minPeriodPrefixProg
  realize [realizes_minPeriodPrefixStep]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, c⟩
    rcases h with ⟨rfl, hw1, hb1, hc2, hcn, hcb, hfitB, hfitC⟩
    dsimp only at *
  all_goals
    have hw2 : 2 ≤ w := by
      have : 2 * 1 ≤ c * b := Nat.mul_le_mul hc2 hb1; omega
    first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
      | exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact hfitC.of_le (by omega)
      | (rw [iterationWork_zero])
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦
            1 ≤ st.1 ∧ st.1 + rem = c / 2 + 1)
         · intro rem st s' ⟨hq1, hsum⟩
           dsimp only
           refine ⟨⟨rfl, hw1, hb1, hc2, hcn, hcb, hq1, by omega, hfitB, hfitC⟩, ?_⟩
           have hres : ((Memory.spec 0).clientResult s'
               (minPeriodPrefixStep ((((base, n), (b, w)), c), st))).1 = st.1 + 1 := by
             unfold minPeriodPrefixStep; dsimp only
             split_ifs
             · rw [StateTransitionSpec.clientResult_pure]
             · rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientResult_bind, clientState_readBlockProg]
               split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
           rw [hres]; omega
         · exact ⟨le_rfl, by omega⟩)

/-! ## 3. `scanRunsCaseB2aProg` (`O(numRuns)` Case B2a Run Scanner) -/

/-- Pure state-update helper for one Case B2a run `(rL, rR, δ)` with period `p` and base length
`ℓ₀`. Factored out so `realize` avoids branching across memory reads. -/
@[expose] def scanRunsUpdateProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (((rL, rR), (δ, p)), (ℓ₀, (ok, (curEnd, minK)))) := d
  if δ < p then
    let sPos := rL + δ
    if sPos + ℓ₀ ≤ rR then
      let q := (rR - sPos - ℓ₀) / p
      let k := q + 1
      let ePos := sPos + q * p + ℓ₀
      let ok' := if ok = 1 then if sPos ≤ curEnd then 1 else 0 else 0
      let curEnd' := if curEnd < ePos then ePos else curEnd
      let minK' := if k < minK then k else minK
      pure (ok', (curEnd', minK'))
    else pure (ok, (curEnd, minK))
  else pure (ok, (curEnd, minK))

private theorem validHistory_scanRunsUpdateProg (w : ℕ) (s : Memory.State) (d) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanRunsUpdateProg d)) := by
  unfold scanRunsUpdateProg; dsimp only; split_ifs <;> exact validHistory_pure w s _

private theorem memoryCost_scanRunsUpdateProg (s : Memory.State) (d) :
    memoryCost (scanRunsUpdateProg d) s = 0 := by
  unfold scanRunsUpdateProg; dsimp only; split_ifs <;> exact memoryCost_pure _ _

private theorem clientState_scanRunsUpdateProg (s : Memory.State) (d) :
    (Memory.spec 0).clientState s (scanRunsUpdateProg d) = s := by
  unfold scanRunsUpdateProg; dsimp only
  split_ifs <;> exact StateTransitionSpec.clientState_pure _ _

/-- One run-scanning step for Case B2a: reads `(rL, rR)`, looks up `δ = shiftTbl[T[rL..rL+2p)]`,
and updates `(ok, (curEnd, minK))` when the run is active (`δ < p ∧ rL + δ + ℓ₀ ≤ rR`). -/
@[expose] def scanRunsCaseB2aStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) ×
      (ℕ × (ℕ × (ℕ × ℕ)))) : Memory.Prog (ℕ × (ℕ × (ℕ × ℕ))) :=
  let (((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), _n), (j, st)) := d
  do
    let rL ← Memory.read (runL + j)
    let rR ← Memory.read (runR + j)
    let blk ← readBlockProg (((base, rL), (b, w)), 2 * p * b)
    let δ ← Memory.read (shiftTbl + blk)
    let st' ← scanRunsUpdateProg (((rL, rR), (δ, p)), (ℓ₀, st))
    pure (j + 1, st')

/-- Scans all `numRuns` maximal period-`p` runs in `O(numRuns)` Word RAM time, returning
`(ok, (curEnd, minK)) = scanRunsRef ... numRuns`. -/
def scanRunsCaseB2aProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n)) := d
  do
    let res ← iterate scanRunsCaseB2aStep
      ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), n) numRuns (0, (1, (0, n + 1)))
    pure res.2

/-- Exact specification of `scanRunsCaseB2aProg`: read-only, `O(numRuns)` memory cost, computes
`scanRunsRef` over `(runL, runR)` with exact `shiftTbl` lookups. -/
theorem scanRunsCaseB2aProg_spec {T : List ℕ} {w base n b p runL runR shiftTbl ℓ₀ numRuns : ℕ}
    {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hp : 1 ≤ p) (h2pb : 2 * p * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hrunL_f : runL + numRuns ≤ s.frontier)
    (hrunR_f : runR + numRuns ≤ s.frontier)
    (hsh_f : shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hruns_ok : ∀ j < numRuns, s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧
      s.mem (runR + j) ≤ n)
    (hsh_val : ∀ x < 2 ^ (2 * p * b),
      s.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x) :
    let d := ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n))
    let prog := scanRunsCaseB2aProg d
    let δ := fun j ↦ firstShiftMatch b p (packFactor b (T.take p))
      (packFactor b (subword T (s.mem (runL + j)) (s.mem (runL + j) + 2 * p)))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * numRuns ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      scanRunsRef (fun j ↦ s.mem (runL + j)) (fun j ↦ s.mem (runR + j)) δ p ℓ₀ n numRuns := by
  set cfg := ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), n)
  set rLf := fun j ↦ s.mem (runL + j)
  set rRf := fun j ↦ s.mem (runR + j)
  set δ := fun j ↦ firstShiftMatch b p (packFactor b (T.take p))
    (packFactor b (subword T (rLf j) (rLf j + 2 * p)))
  have hloop : ∀ rem j, j + rem = numRuns →
      let prog := iterate scanRunsCaseB2aStep cfg rem (j, scanRunsRef rLf rRf δ p ℓ₀ n j)
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 5 * rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      (Memory.spec 0).clientResult s prog =
        (numRuns, scanRunsRef rLf rRf δ p ℓ₀ n numRuns) := by
    intro rem; induction rem with
    | zero =>
      intro j hj
      have hj_eq : j = numRuns := by omega
      subst hj_eq; dsimp only
      rw [iterate, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
      exact ⟨validHistory_pure w s _, by simp [memoryCost_pure], rfl, rfl⟩
    | succ rem ih =>
      intro j hj
      have hj_lt : j < numRuns := by omega
      have hro := hruns_ok j hj_lt
      have hblk_val : (Memory.spec 0).clientResult s
          (readBlockProg (((base, rLf j), (b, w)), 2 * p * b)) =
          packFactor b (subword T (rLf j) (rLf j + 2 * p)) := by
        rw [clientResult_readBlockProg,
          readBitSlice_eq_packFactor hb (by omega) (by omega)
            (by dsimp only [rLf]; omega) hT_lt hread]
      have hblk_lt : packFactor b (subword T (rLf j) (rLf j + 2 * p)) < 2 ^ (2 * p * b) := by
        have h1 := packFactor_lt (b := b) (S := subword T (rLf j) (rLf j + 2 * p)) (fun a ha ↦ by
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hu]
          exact hT_lt _ (List.getElem_mem _))
        rw [length_subword_of_le (by dsimp only [rLf]; omega)] at h1
        simpa only [show rLf j + 2 * p - rLf j = 2 * p by omega] using h1
      have hsh_j : s.mem (shiftTbl + packFactor b (subword T (rLf j) (rLf j + 2 * p))) = δ j :=
        hsh_val _ hblk_lt
      set st := scanRunsRef rLf rRf δ p ℓ₀ n j
      have hst_hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (scanRunsCaseB2aStep (cfg, (j, st)))) := by
        unfold scanRunsCaseB2aStep; dsimp only [cfg]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
        rw [clientState_readBlockProg, hblk_val]
        refine validHistory_read_bind (by omega)
          (validHistory_bind_step (validHistory_scanRunsUpdateProg w s _) ?_)
        rw [clientState_scanRunsUpdateProg]; exact validHistory_pure w s _
      have hst_cost : memoryCost (scanRunsCaseB2aStep (cfg, (j, st))) s ≤ 5 := by
        unfold scanRunsCaseB2aStep; dsimp only [cfg]
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_scanRunsUpdateProg, clientState_scanRunsUpdateProg,
          memoryCost_pure]
      have hst_st : (Memory.spec 0).clientState s (scanRunsCaseB2aStep (cfg, (j, st))) = s := by
        unfold scanRunsCaseB2aStep; dsimp only [cfg]
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_scanRunsUpdateProg,
          StateTransitionSpec.clientState_pure]
      have hst_res : (Memory.spec 0).clientResult s (scanRunsCaseB2aStep (cfg, (j, st))) =
          (j + 1, scanRunsRef rLf rRf δ p ℓ₀ n (j + 1)) := by
        unfold scanRunsCaseB2aStep; dsimp only [cfg]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_readBlockProg, hblk_val,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsh_j,
          StateTransitionSpec.clientResult_bind, clientState_scanRunsUpdateProg,
          StateTransitionSpec.clientResult_pure]
        congr 1
        unfold scanRunsUpdateProg scanRunsRef; dsimp only [st, rLf, rRf]
        simp only [Nat.add_sub_cancel]
        split_ifs <;> rfl
      have ih' := ih (j + 1) (by omega)
      rw [show iterate scanRunsCaseB2aStep cfg (rem + 1) (j, st) =
            scanRunsCaseB2aStep (cfg, (j, st)) >>= iterate scanRunsCaseB2aStep cfg rem from rfl]
      exact ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact ih'.1),
        by rw [memoryCost_bind', hst_st, hst_res]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]; exact ih'.2.2.2⟩
  have hL := hloop numRuns 0 (Nat.zero_add numRuns)
  dsimp only [scanRunsRef, cfg] at hL
  unfold scanRunsCaseB2aProg; dsimp only
  exact ⟨validHistory_bind_step hL.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', hL.2.2.1, memoryCost_pure, Nat.add_zero]; exact hL.2.1,
    by rw [StateTransitionSpec.clientState_bind, hL.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, hL.2.2.2,
        StateTransitionSpec.clientResult_pure]⟩

private theorem realizes_scanRunsUpdateProg :
    Realizes .exact scanRunsUpdateProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ ↦
        let (((rL, rR), (δ, p)), (ℓ₀, _)) := d
        1 ≤ w ∧ 1 ≤ p ∧ rL + 2 * p ≤ rR ∧ δ ≤ p ∧ Fits w (rR + ℓ₀ + p + 2))
      (fun _ _ ↦ 0) := by
  unfold scanRunsUpdateProg
  realize []
  all_goals
    rcases d with ⟨⟨⟨rL, rR⟩, ⟨δ, p⟩⟩, ⟨ℓ₀, ⟨ok, ⟨curEnd, minK⟩⟩⟩⟩
    rcases h with ⟨hw1, hp1, hro, hδ, hfit⟩
    dsimp only at *
    have hdiv1 := Nat.div_mul_le_self (rR - (rL + δ) - ℓ₀) p
    have hdiv2 := Nat.div_le_self (rR - (rL + δ) - ℓ₀) p
    first | omega | exact Nat.one_lt_two_pow (by omega) | exact hfit.of_le (by omega)

private theorem realizes_scanRunsCaseB2aStep :
    Realizes .exact scanRunsCaseB2aStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) ×
        (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun w d s ↦
        let (((((base, b), (ww, p)), ((runL, runR), (shiftTbl, ℓ₀))), n), (j, _)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p * b < w ∧
        s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n ∧
        Fits w (base + packedWords n b w) ∧ Fits w (runL + j + 1) ∧ Fits w (runR + j + 1) ∧
        Fits w (shiftTbl + 2 ^ (2 * p * b) + 2) ∧ Fits w (j + 2) ∧ Fits w (2 * n + p + 2) ∧
        ℓ₀ ≤ n ∧ ∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p)
      (fun _ _ ↦ 0) := by
  unfold scanRunsCaseB2aStep
  realize [realizes_readBlockProg, realizes_scanRunsUpdateProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, b⟩, ⟨ww, p⟩⟩, ⟨⟨runL, runR⟩, ⟨shiftTbl, ℓ₀⟩⟩⟩, n⟩, ⟨j, st⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hp1, h2pb, hro1, hro2, hfitB, hfitRL, hfitRR, hfitSh,
      hfitJ, hfitN, hℓn, hsh_le⟩
    dsimp only at *
    have hw2 : 2 ≤ w := by
      have : 2 * 1 * 1 ≤ 2 * p * b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp1) hb1; omega
    have hb_lt : b < w := by
      have : 2 * b ≤ 2 * p * b := Nat.mul_le_mul_right b (by omega); omega
    have h2p_fit : 2 * p < 2 ^ w := by
      have : 2 * p * 1 ≤ 2 * p * b := Nat.mul_le_mul_left (2 * p) hb1
      exact lt_of_le_of_lt (by omega) (lt_trans h2pb Nat.lt_two_pow_self)
    have hblk : (Memory.spec 0).clientResult s
        (readBlockProg (((base, s.mem (runL + j)), (b, w)), 2 * p * b)) < 2 ^ (2 * p * b) := by
      rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
    repeat rw [clientState_readBlockProg] at *
    first
      | omega
      | exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact lt_trans h2pb Nat.lt_two_pow_self
      | exact (show Fits w (2 * p) by unfold Fits; exact h2p_fit)
      | exact hfitRL.of_le (by omega) | exact hfitRR.of_le (by omega)
      | exact hfitSh.of_le (by omega)
      | exact hfitN.of_le (by omega) | exact hsh_le _ hblk
      | exact ⟨n, rfl, hw1, by omega, h2pb, by omega, hfitB⟩

private theorem clientState_scanRunsCaseB2aStep (p : _) (s : Memory.State) :
    (Memory.spec 0).clientState s (scanRunsCaseB2aStep p) = s := by
  unfold scanRunsCaseB2aStep; dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_read, StateTransitionSpec.clientState_bind,
    clientState_read, StateTransitionSpec.clientState_bind, clientState_readBlockProg,
    StateTransitionSpec.clientState_bind, clientState_read, StateTransitionSpec.clientState_bind,
    clientState_scanRunsUpdateProg, StateTransitionSpec.clientState_pure]

/-- `scanRunsCaseB2aProg` is unconditionally read-only on memory state. -/
theorem clientState_scanRunsCaseB2aProg (base b w p runL runR shiftTbl ℓ₀ numRuns n : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (scanRunsCaseB2aProg
      ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n))) = s := by
  unfold scanRunsCaseB2aProg; dsimp only
  rw [StateTransitionSpec.clientState_bind,
    clientState_iterate_eq_of _ _ (fun _ _ ↦ clientState_scanRunsCaseB2aStep _ _),
    StateTransitionSpec.clientState_pure]

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `scanRunsCaseB2aProg`
(`work = numRuns`). -/
theorem realizes_scanRunsCaseB2aProg :
    Realizes .exact scanRunsCaseB2aProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s ↦
        let ((((base, b), (ww, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p * b < w ∧ ℓ₀ ≤ n ∧
        (∀ j < numRuns, s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n) ∧
        Fits w (base + packedWords n b w) ∧ Fits w (runL + numRuns + 1) ∧
        Fits w (runR + numRuns + 1) ∧ Fits w (shiftTbl + 2 ^ (2 * p * b) + 2) ∧
        Fits w (numRuns + 2) ∧ Fits w (2 * n + p + 2) ∧
        ∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p)
      (fun d _ ↦ d.2.1) := by
  unfold scanRunsCaseB2aProg
  realize [realizes_scanRunsCaseB2aStep]
  all_goals
    rcases d with ⟨⟨⟨⟨base, b⟩, ⟨ww, p⟩⟩, ⟨⟨runL, runR⟩, ⟨shiftTbl, ℓ₀⟩⟩⟩, ⟨numRuns, n⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hp1, h2pb, hℓn, hruns_ok, hfitB, hfitRL, hfitRR, hfitSh,
      hfitM, hfitN, hsh_le⟩
    dsimp only at *
    first
      | omega | exact Nat.one_lt_two_pow (by omega) | exact hfitN.of_le (by omega)
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × (ℕ × (ℕ × ℕ))) sc ↦
            st.1 + rem = numRuns ∧ sc.mem = s.mem)
         · intro rem st sc ⟨hsum, hmeq⟩; dsimp only
           have hro := hruns_ok st.1 (by omega)
           refine ⟨⟨rfl, hw1, hb1, hp1, h2pb, by rw [hmeq]; exact hro.1, by rw [hmeq]; exact hro.2,
             hfitB, hfitRL.of_le (by omega), hfitRR.of_le (by omega), hfitSh,
             hfitM.of_le (by omega), hfitN, hℓn, fun x hx ↦ by rw [hmeq]; exact hsh_le x hx⟩,
             ?_, by rw [clientState_scanRunsCaseB2aStep]; exact hmeq⟩
           unfold scanRunsCaseB2aStep; dsimp only
           rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
             StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
             StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
             StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
             StateTransitionSpec.clientResult_bind, clientState_scanRunsUpdateProg,
             StateTransitionSpec.clientResult_pure]; omega
         · exact ⟨Nat.zero_add numRuns, rfl⟩)

end Papers.arxiv_2409_14559

end
