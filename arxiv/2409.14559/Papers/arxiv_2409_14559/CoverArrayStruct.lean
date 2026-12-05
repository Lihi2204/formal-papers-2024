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

public import Papers.arxiv_2409_14559.Periodicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cover Array Structure and Sublinear-Space Memory Layout (Section 4.2 of `arXiv:2409.14559`)

This module proves the combinatorial structure of proper shortest covers (`main.tex:400-408`) and
constructs the static sublinear-space word layout `coverArrayDSWords T σ w` together with its
exact word-count bound `O(n * (log σ + log log n) / log n)` (`main.tex:145-147, 412`).
The `O(1)` Word RAM query program and final **Theorem `\label{thm:online}`** live in
`Papers.arxiv_2409_14559.CoverArrayDS`.

## Main definitions

* `Papers.arxiv_2409_14559.shortestAperiodicLen`: length `p_j ∈ [j .. 2j - 1]` of the shortest
  aperiodic prefix of `T` of length `≥ j`.
* `Papers.arxiv_2409_14559.dsCutOff`, `largeSquareHalves`, `blockOccEntry`, `blockOccTable`,
  `coverCodeVal`, `buildMetaAndOcc`, `coverArrayDSWords`: static sublinear-space word array
  encoding `Cov_T[1 .. n]`.

## Main results

* `Papers.arxiv_2409_14559.IsSuperprimitive.isAperiodic`: every superprimitive string is
  aperiodic (`main.tex:400`).
* `Papers.arxiv_2409_14559.primSquarePrefixHalf_two_mul_sub_one_aperiodic`: for any primitively
  rooted square prefix `T[0 .. 2j)`, `T[0 .. 2j - 1)` is aperiodic (`main.tex:408`).
* `Papers.arxiv_2409_14559.proper_shortestCover_anchor`: rightmost-occurrence anchor lemma for
  every proper shortest cover (`main.tex:400-406`).
* `Papers.arxiv_2409_14559.coverArrayDSWords_length_le`: explicit sublinear space bound
  `O(n * (charBits σ + log log n) / log n)` words (`main.tex:146, 412`).
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Structural Properties of Proper Shortest Covers (`main.tex:400-408`) -/

/-- Every superprimitive string is aperiodic (`main.tex:400`). -/
theorem IsSuperprimitive.isAperiodic {α : Type*} {U : List α} (hsp : IsSuperprimitive U) :
    IsAperiodic U := by
  rintro ⟨hpos, p, hp, h2p, hper⟩
  set q := U.length - p
  have hbd : IsBorder (U.take q) U :=
    (isBorder_take_iff_isPeriod (by omega)).mpr
      (by simpa [q, show U.length - q = p by omega] using hper)
  have hqlen : (U.take q).length = q := List.length_take_of_le (by omega)
  have hocc_suf : OccursAt (U.take q) U p := by
    have h := (occursAt_sub_iff (by omega)).mpr hbd.2
    rwa [hqlen, show U.length - q = p by omega] at h
  have hcov : IsCover (U.take q) U := by
    refine ⟨by omega, fun i hi ↦ ?_⟩
    by_cases h1 : i < q
    · exact ⟨0, occursAt_take_zero U q, Nat.zero_le _, by rw [hqlen]; omega⟩
    · exact ⟨p, hocc_suf, by omega, by rw [hqlen]; omega⟩
  exact hsp (U.take q) ⟨hcov, by rw [hqlen]; omega⟩

/-- For any primitively rooted square prefix `T[0 .. 2j)`, the prefix `T[0 .. 2j - 1)` is
aperiodic (`main.tex:408`, by Fine–Wilf `perlemma`). -/
theorem primSquarePrefixHalf_two_mul_sub_one_aperiodic {α : Type*} {T : List α} {j : ℕ}
    (hsq : IsPrimSquarePrefixHalf T j) :
    IsAperiodic (T.take (2 * j - 1)) := by
  obtain ⟨hj, h2j, hUprim, htake2j⟩ := hsq
  set U := T.take j
  have hUlen : U.length = j := List.length_take_of_le (by omega)
  have hper_2j : Cslib.Algorithms.Lean.KMP.IsPeriod (T.take (2 * j)) j := by
    rw [htake2j]
    intro i hi
    rw [List.length_append] at hi
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have hper_sub : Cslib.Algorithms.Lean.KMP.IsPeriod (T.take (2 * j - 1)) j := by
    have h : (T.take (2 * j)).take (2 * j - 1) = T.take (2 * j - 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h]
    exact isPeriod_take hper_2j
  rintro ⟨_, p, hp, h2p, hper_p⟩
  have hlen : (T.take (2 * j - 1)).length = 2 * j - 1 := List.length_take_of_le (by omega)
  rw [hlen] at h2p
  have hp_lt_j : p < j := by omega
  have hg_per : Cslib.Algorithms.Lean.KMP.IsPeriod (T.take (2 * j - 1)) (Nat.gcd p j) :=
    fine_and_wilf hp hj (by rw [hlen]; omega) hper_p hper_sub
  set g := Nat.gcd p j
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left j hp
  have hg_dvd : g ∣ j := Nat.gcd_dvd_right p j
  have hg_lt : g < j := lt_of_le_of_lt (Nat.gcd_le_left j hp) hp_lt_j
  have hU_per_g : Cslib.Algorithms.Lean.KMP.IsPeriod U g := by
    have h : (T.take (2 * j - 1)).take j = U := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h]
    exact isPeriod_take hg_per
  have hno := (isPrimitive_iff_no_proper_dvd_period.mp hUprim).2
  exact hno g hg_pos (by omega) (by rwa [hUlen]) hU_per_g

/-- Shortest aperiodic prefix length `p_j ∈ [j .. 2j - 1]` associated with a primitively rooted
square prefix half-length `j` (`main.tex:402, 408`). -/
@[expose] def shortestAperiodicLen {α : Type*} [DecidableEq α] (T : List α) (j : ℕ) : ℕ :=
  let S := (Finset.Icc j (2 * j - 1)).filter fun p ↦ IsAperiodic (T.take p)
  if h : S.Nonempty then S.min' h else j

theorem shortestAperiodicLen_spec {α : Type*} [DecidableEq α] {T : List α} {j : ℕ}
    (hsq : IsPrimSquarePrefixHalf T j) :
    let p := shortestAperiodicLen T j
    j ≤ p ∧ p ≤ 2 * j - 1 ∧ IsAperiodic (T.take p) ∧
      ∀ q, j ≤ q → q ≤ 2 * j - 1 → IsAperiodic (T.take q) → p ≤ q := by
  set S := (Finset.Icc j (2 * j - 1)).filter fun p ↦ IsAperiodic (T.take p)
  have hmem_top : 2 * j - 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by have := hsq.1; omega, le_rfl⟩, primSquarePrefixHalf_two_mul_sub_one_aperiodic hsq⟩
  have hne : S.Nonempty := ⟨2 * j - 1, hmem_top⟩
  have hmin_mem := Finset.min'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hmin_mem
  have heq : shortestAperiodicLen T j = S.min' hne := by
    unfold shortestAperiodicLen; simp [S, hne]
  rw [heq]
  refine ⟨hmin_mem.1.1, hmin_mem.1.2, hmin_mem.2, fun q hq1 hq2 hqa ↦ ?_⟩
  exact Finset.min'_le S q
    (by simp only [S, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hq1, hq2⟩, hqa⟩)

/-- Helper: if `C = T[0 .. c)` is aperiodic and `j` is an occurrence of `C` with `c / 2 < j ≤ c`,
then `j` is the half-length of a primitively rooted square prefix `T[0 .. 2j)`. -/
private theorem isPrimSquarePrefixHalf_of_aperiodic_occ {α : Type*} {T : List α} {c j : ℕ}
    (hc_le : c ≤ T.length) (hap_C : IsAperiodic (T.take c))
    (hj_pos : 1 ≤ j) (hj_gt : c / 2 < j) (hj_le : j ≤ c)
    (hj_occ : OccursAt (T.take c) T j) :
    IsPrimSquarePrefixHalf T j := by
  have hClen : (T.take c).length = c := List.length_take_of_le hc_le
  have h2j_le : 2 * j ≤ T.length := by have := hj_occ.1; rw [hClen] at this; omega
  have hsq_eq : T.take (2 * j) = T.take j ++ T.take j := by
    apply List.ext_getElem
    · rw [List.length_take_of_le h2j_le, List.length_append, List.length_take_of_le (by omega)]
      omega
    · intro t ht1 ht2
      rw [List.length_take_of_le h2j_le] at ht1
      rw [List.getElem_take]
      by_cases hlt : t < j
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hlt),
          List.getElem_take]
      · rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; omega),
          List.getElem_take]
        have hget := hj_occ.getElem (j := t - j) (by rw [hClen]; omega)
        simp only [List.getElem_take] at hget
        calc T[t]'(by omega)
            = T[j + (t - j)]'(by omega) := by congr 1; omega
          _ = T[t - j]'(by omega) := hget
          _ = T[t - (T.take j).length]'(by rw [List.length_take_of_le (by omega)]; omega) := by
              congr 1; rw [List.length_take_of_le (by omega)]
  refine ⟨hj_pos, h2j_le, ?_, hsq_eq⟩
  rw [isPrimitive_iff_no_proper_dvd_period]
  refine ⟨by rw [List.length_take_of_le (by omega)]; omega, fun d hd_pos hd_lt hd_dvd hper_d ↦ ?_⟩
  rw [List.length_take_of_le (by omega)] at hd_lt hd_dvd
  have h2d_le_j : 2 * d ≤ j := by
    obtain ⟨k, hk⟩ := hd_dvd
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · nlinarith
  have hper_2j : Cslib.Algorithms.Lean.KMP.IsPeriod (T.take (2 * j)) d := by
    rw [hsq_eq]
    intro i hi
    rw [List.length_append, List.length_take_of_le (by omega)] at hi
    have hpow := wordPow_eq_of_isPeriod_of_dvd hd_pos hper_d
      (by rwa [List.length_take_of_le (by omega)])
    have hmod_j : j % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
    have htake_at : ∀ r (hr : r < 2 * j),
        (T.take j ++ T.take j)[r]'(by
          rw [List.length_append, List.length_take_of_le (by omega)]; omega) =
          (T.take j)[r % j]'(by
            rw [List.length_take_of_le (by omega)]; exact Nat.mod_lt r (by omega)) := by
      intro r hr
      by_cases hrj : r < j
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hrj)]
        congr 1; exact (Nat.mod_eq_of_lt hrj).symm
      · rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; omega)]
        congr 1
        rw [List.length_take_of_le (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [htake_at i (by omega), htake_at (i + d) (by omega)]
    have hcongr : (i % j) % d = ((i + d) % j) % d := by
      rw [Nat.mod_mod_of_dvd i hd_dvd, Nat.mod_mod_of_dvd (i + d) hd_dvd, Nat.add_mod_right]
    exact isPeriod_getElem_mod hper_d
      (by rw [List.length_take_of_le (by omega)]; exact Nat.mod_lt _ (by omega))
      (by rw [List.length_take_of_le (by omega)]; exact Nat.mod_lt _ (by omega)) hcongr
  have hper_C : Cslib.Algorithms.Lean.KMP.IsPeriod (T.take c) d := by
    have h : (T.take (2 * j)).take c = T.take c := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h]
    exact isPeriod_take hper_2j
  exact hap_C ⟨by omega, d, hd_pos, by rw [hClen]; omega, hper_C⟩

/-- Second occurrence of a proper shortest cover `C = T[0 .. c)` of `T[0 .. ℓ)`
(`main.tex:400-406`): returns the minimal `j ≥ 1` with `OccursAt (T.take c) T j`, proving
`c / 2 < j ≤ c`, `IsPrimSquarePrefixHalf T j`, and that for `p := shortestAperiodicLen T j`,
`p ≤ c < 2 * p`, `T[0 .. p)` occurs at `ℓ - c`, and no occurrence of `T[0 .. p)` lies strictly
between `ℓ - c` and `ℓ - p`. -/
theorem proper_shortestCover_anchor {α : Type*} [DecidableEq α] {T : List α} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length) (hprop : coverArray T ℓ < ℓ) :
    let c := coverArray T ℓ
    ∃ j, c / 2 < j ∧ j ≤ c ∧
      OccursAt (T.take c) T j ∧
      (∀ j' ∈ Finset.Ico 1 j, ¬ OccursAt (T.take c) T j') ∧
      IsPrimSquarePrefixHalf T j ∧
      let p := shortestAperiodicLen T j
      p ≤ c ∧ c < 2 * p ∧
      OccursAt (T.take p) T (ℓ - c) ∧
      ∀ q, ℓ - c < q → q ≤ ℓ - p → ¬ OccursAt (T.take p) T q := by
  set c := coverArray T ℓ
  set U := T.take ℓ
  have hUlen : U.length = ℓ := List.length_take_of_le hℓn
  have hc1 : 1 ≤ c := coverArray_pos hℓ1 hℓn
  have hcov : IsCover (T.take c) U := by
    have h : IsCover (U.take c) U := isCover_take_shortestCoverLen (T := U) (by omega)
    have htake : U.take c = T.take c := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rwa [htake] at h
  have hsp : IsSuperprimitive (T.take c) := by
    have h : IsSuperprimitive (U.take c) := shortestCover_isSuperprimitive (T := U) (by omega)
    have htake : U.take c = T.take c := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rwa [htake] at h
  have hap_C : IsAperiodic (T.take c) := hsp.isAperiodic
  have hClen : (T.take c).length = c := List.length_take_of_le (by omega)
  obtain ⟨i, hi_occ, hi_le, hi_gt⟩ := hcov.2 c (by omega)
  rw [hClen] at hi_gt
  have hi_occT : OccursAt (T.take c) T i := hi_occ.of_take
  set S_occ := (Finset.Icc 1 (T.length - c)).filter fun j ↦ OccursAt (T.take c) T j
  have hi_mem : i ∈ S_occ := by
    simp only [S_occ, Finset.mem_filter, Finset.mem_Icc]
    have := hi_occT.1; rw [hClen] at this
    exact ⟨⟨by omega, by omega⟩, hi_occT⟩
  have hne : S_occ.Nonempty := ⟨i, hi_mem⟩
  set j := S_occ.min' hne
  have hj_mem := Finset.min'_mem S_occ hne
  simp only [S_occ, Finset.mem_filter, Finset.mem_Icc] at hj_mem
  have hj_pos : 1 ≤ j := hj_mem.1.1
  have hj_occ : OccursAt (T.take c) T j := hj_mem.2
  have hj_le_c : j ≤ c := (Finset.min'_le S_occ i hi_mem).trans hi_le
  have hj_least : ∀ j' ∈ Finset.Ico 1 j, ¬ OccursAt (T.take c) T j' := by
    intro j' hj' hocc'
    rw [Finset.mem_Ico] at hj'
    have hmem' : j' ∈ S_occ := by
      simp only [S_occ, Finset.mem_filter, Finset.mem_Icc]
      have := hocc'.1; rw [hClen] at this
      exact ⟨⟨hj'.1, by omega⟩, hocc'⟩
    have := Finset.min'_le S_occ j' hmem'
    omega
  have hj_gt_half : c / 2 < j := by
    by_contra hle
    have hper := isPeriod_of_two_occursAt (Nat.zero_le j) (occursAt_take_zero T c) hj_occ
    exact hap_C ⟨by omega, j, hj_pos, by rw [hClen]; omega, hper⟩
  have hsq : IsPrimSquarePrefixHalf T j :=
    isPrimSquarePrefixHalf_of_aperiodic_occ (by omega) hap_C hj_pos hj_gt_half hj_le_c hj_occ
  obtain ⟨hp_ge, hp_le_2j, hp_ap, hp_min⟩ := shortestAperiodicLen_spec hsq
  set p := shortestAperiodicLen T j
  have hp_le_c : p ≤ c := hp_min c hj_le_c (by omega) hap_C
  have hC_suf : OccursAt (T.take c) T (ℓ - c) := by
    have hbd := hcov.isBorder (by omega)
    have h := (occursAt_sub_iff (by rw [hClen, hUlen]; omega)).mpr hbd.2
    rw [hUlen, hClen] at h
    exact h.of_take
  have hP_occ : OccursAt (T.take p) T (ℓ - c) := by
    have htake : (T.take c).take p = T.take p := by rw [List.take_take, Nat.min_eq_left hp_le_c]
    rw [← htake]
    exact hC_suf.take (by rw [hClen]; exact hp_le_c)
  refine ⟨j, hj_gt_half, hj_le_c, hj_occ, hj_least, hsq, hp_le_c, by omega, hP_occ,
    fun q hq1 hq2 hq_occ ↦ ?_⟩
  set d := q - (ℓ - c)
  have hd_pos : 0 < d := by omega
  have hd_lt_j : d < j := by omega
  have hP_occ_d : OccursAt (T.take p) T d := by
    rw [occursAt_iff_getElem]
    refine ⟨by rw [List.length_take_of_le (by omega)]; omega, fun t ht ↦ ?_⟩
    rw [List.length_take_of_le (by omega)] at ht
    have e1 := hC_suf.getElem (j := d + t) (by rw [hClen]; omega)
    have e2 := hq_occ.getElem (j := t) (by rw [List.length_take_of_le (by omega)]; exact ht)
    simp only [List.getElem_take] at e1 e2 ⊢
    calc T[d + t]'(by omega)
        = T[ℓ - c + (d + t)]'(by omega) := e1.symm
      _ = T[q + t]'(by omega) := by congr 1; omega
      _ = T[t]'(by omega) := e2
  have hP_occ_j : OccursAt (T.take p) T j := by
    have htake : (T.take c).take p = T.take p := by rw [List.take_take, Nat.min_eq_left hp_le_c]
    rw [← htake]
    exact hj_occ.take (by rw [hClen]; exact hp_le_c)
  have hper1 := isPeriod_of_two_occursAt (Nat.zero_le d) (occursAt_take_zero T p) hP_occ_d
  have hper2 := isPeriod_of_two_occursAt hd_lt_j.le hP_occ_d hP_occ_j
  by_cases h2d : 2 * d ≤ p
  · exact hp_ap ⟨by rw [List.length_take_of_le (by omega)]; omega, d, hd_pos,
      by rw [List.length_take_of_le (by omega)]; exact h2d, hper1⟩
  · exact hp_ap ⟨by rw [List.length_take_of_le (by omega)]; omega, j - d, by omega,
      by rw [List.length_take_of_le (by omega)]; omega, hper2⟩

/-! ## Static Sublinear-Space Memory Construction (`coverArrayDSWords`) -/

/-- Cut-off parameter `cCut = Nat.log 2 n / (2 * charBits σ)` for Theorem `\label{thm:online}`. -/
@[expose] def dsCutOff (n σ : ℕ) : ℕ :=
  Nat.log 2 n / (2 * charBits σ)

/-- Filtered list of primitively rooted square prefix half-lengths `j ≥ cCut`. -/
@[expose] def largeSquareHalves (T : List ℕ) (cCut : ℕ) : List ℕ :=
  (primSquarePrefixHalves T).filter fun j ↦ decide (cCut ≤ j)

/-- Unique occurrence of `T[0 .. p)` in block `[m * b .. (m + 1) * b)` encoded as `pos + 1` (or `0`
if none exists). -/
@[expose] def blockOccEntry (T : List ℕ) (p b m : ℕ) : ℕ :=
  match ((List.range b).map fun r ↦ m * b + r).find?
      (fun pos ↦ decide (OccursAt (T.take p) T pos)) with
  | none => 0
  | some pos => pos + 1

/-- Flat block table `occTable T p b` of length `T.length / b + 1`. -/
@[expose] def blockOccTable (T : List ℕ) (p b : ℕ) : List ℕ :=
  (List.range (T.length / b + 1)).map fun m ↦ blockOccEntry T p b m

/-- Encoded `code` value for prefix length `ℓ ∈ [1 .. n]` in mode 1. -/
@[expose] def coverCodeVal (T : List ℕ) (cCut : ℕ) (big : List ℕ) (ℓ : ℕ) : ℕ :=
  let c := coverArray T ℓ
  if c = ℓ then
    0
  else if c < 2 * cCut then
    c
  else
    let idx := (List.range big.length).find? fun i ↦
      match big[i]? with
      | none => false
      | some j =>
        decide (c / 2 < j ∧ j ≤ c ∧ OccursAt (T.take c) T j) &&
          (List.range j).all fun j' ↦ decide (j' = 0) || !decide (OccursAt (T.take c) T j')
    2 * cCut + idx.getD 0

/-- Auxiliary recursion for `buildMetaAndOcc`: emits `(p_i, b_i, offOcc_i)` metadata triples and
concatenated block occurrence tables starting at word address `curOff`. -/
@[expose] def buildMetaAndOcc.go (T : List ℕ) : List ℕ → ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | j :: tl, curOff =>
    let p := shortestAperiodicLen T j
    let b := p / 2 + 1
    let tbl := blockOccTable T p b
    let (mTl, oTl) := buildMetaAndOcc.go T tl (curOff + tbl.length)
    ([p, b, curOff] ++ mTl, tbl ++ oTl)

/-- Build the concatenated metadata triples `(p_i, b_i, offOcc_i)` and block occurrence tables
starting at word address `baseOcc`. Returns `(metaWords, occWords)`. -/
@[expose] def buildMetaAndOcc (T : List ℕ) (big : List ℕ) (baseOcc : ℕ) : List ℕ × List ℕ :=
  buildMetaAndOcc.go T big baseOcc

/-- Static sublinear-space word array `coverArrayDSWords T σ w` representing `Cov_T[1 .. n]`.
When prepended with query `ℓ`, words `[0..7]` form the exact `CoverQueryInput` header. -/
@[expose] def coverArrayDSWords (T : List ℕ) (σ w : ℕ) : List ℕ :=
  let n := T.length
  let cCut := dsCutOff n σ
  if n < 64 ∨ cCut < 2 then
    [n, 0, 0, 0, w, 9, 9 + n] ++ (List.range n).map fun i ↦ coverArray T (i + 1)
  else
    let big := largeSquareHalves T cCut
    let codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    let codes := (List.range n).map fun i ↦ coverCodeVal T cCut big (i + 1)
    let packedCodes := packListWords codeBits w codes
    let offCode := 9
    let offMeta := offCode + packedCodes.length
    let baseOcc := offMeta + 3 * big.length
    let (metaWords, occWords) := buildMetaAndOcc T big baseOcc
    [n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++ metaWords ++ occWords

/-! ## Layout Correctness & Explicit Space Bound -/

theorem length_blockOccTable (T : List ℕ) (p b : ℕ) :
    (blockOccTable T p b).length = T.length / b + 1 := by
  simp [blockOccTable]

/-- Membership characterization for `largeSquareHalves`. -/
theorem mem_largeSquareHalves {T : List ℕ} {cCut j : ℕ} :
    j ∈ largeSquareHalves T cCut ↔ j ∈ primSquarePrefixHalves T ∧ cCut ≤ j := by
  simp [largeSquareHalves]

/-- Mode-0 (direct table) expansion of `coverArrayDSWords`. -/
theorem coverArrayDSWords_mode0 {T : List ℕ} {σ w : ℕ}
    (h : T.length < 64 ∨ dsCutOff T.length σ < 2) :
    coverArrayDSWords T σ w =
      [T.length, 0, 0, 0, w, 9, 9 + T.length] ++
        (List.range T.length).map fun i ↦ coverArray T (i + 1) := by
  unfold coverArrayDSWords; dsimp only; simp only [h, ↓reduceIte]

/-- Mode-1 (compressed sublinear-space) expansion of `coverArrayDSWords`. -/
theorem coverArrayDSWords_mode1 {T : List ℕ} {σ w : ℕ}
    (h : ¬ (T.length < 64 ∨ dsCutOff T.length σ < 2)) :
    let n := T.length
    let cCut := dsCutOff n σ
    let big := largeSquareHalves T cCut
    let codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    let codes := (List.range n).map fun i ↦ coverCodeVal T cCut big (i + 1)
    let packedCodes := packListWords codeBits w codes
    let offMeta := 9 + packedCodes.length
    let mo := buildMetaAndOcc T big (offMeta + 3 * big.length)
    coverArrayDSWords T σ w =
      [n, 1, cCut, codeBits, w, 9, offMeta] ++ packedCodes ++ mo.1 ++ mo.2 := by
  unfold coverArrayDSWords; dsimp only; simp only [h, ↓reduceIte]

/-- Strict range bound on `coverCodeVal`. -/
theorem coverCodeVal_lt (T : List ℕ) (cCut : ℕ) (big : List ℕ) (ℓ : ℕ) :
    coverCodeVal T cCut big ℓ < 2 * cCut + big.length + 1 := by
  unfold coverCodeVal; dsimp only
  split_ifs with h1 h2
  · omega
  · omega
  · cases hfind : ((List.range big.length).find? _) with
    | none => simp
    | some idx =>
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      simp; omega

/-- Zero-code characterization: `coverCodeVal = 0` iff the prefix is self-covering. -/
theorem coverCodeVal_eq_zero_iff {T : List ℕ} {cCut : ℕ} {big : List ℕ} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length) (hcCut : 1 ≤ cCut) :
    coverCodeVal T cCut big ℓ = 0 ↔ coverArray T ℓ = ℓ := by
  unfold coverCodeVal; dsimp only
  have hpos := coverArray_pos hℓ1 hℓn
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩

/-- Small-code characterization: nonzero codes below `2 * cCut` store `coverArray T ℓ` verbatim. -/
theorem coverCodeVal_eq_coverArray_of_lt {T : List ℕ} {cCut : ℕ} {big : List ℕ} {ℓ : ℕ}
    (h0 : coverCodeVal T cCut big ℓ ≠ 0) (hlt : coverCodeVal T cCut big ℓ < 2 * cCut) :
    coverCodeVal T cCut big ℓ = coverArray T ℓ := by
  unfold coverCodeVal at h0 hlt ⊢; dsimp only at h0 hlt ⊢
  split_ifs at h0 hlt ⊢ with h1 h2
  · omega
  · rfl
  · omega

/-- Large-code anchor recovery: codes `≥ 2 * cCut` decode to a valid index in `largeSquareHalves`
satisfying all `proper_shortestCover_anchor` invariants. -/
theorem coverCodeVal_ge_two_mul_anchor {T : List ℕ} {cCut ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length) (hcCut2 : 2 ≤ cCut)
    (h0 : coverCodeVal T cCut (largeSquareHalves T cCut) ℓ ≠ 0)
    (hge : 2 * cCut ≤ coverCodeVal T cCut (largeSquareHalves T cCut) ℓ) :
    let big := largeSquareHalves T cCut
    let c := coverArray T ℓ
    let idx := coverCodeVal T cCut big ℓ - 2 * cCut
    ∃ hidx : idx < big.length,
      let j := big[idx]'hidx
      let p := shortestAperiodicLen T j
      c < ℓ ∧ IsPrimSquarePrefixHalf T j ∧ p ≤ c ∧ c < 2 * p ∧
      OccursAt (T.take p) T (ℓ - c) ∧
      ∀ q, ℓ - c < q → q ≤ ℓ - p → ¬ OccursAt (T.take p) T q := by
  set big := largeSquareHalves T cCut
  set c := coverArray T ℓ
  have hc_le : c ≤ ℓ := coverArray_le hℓ1 hℓn
  have hc_ne_ℓ : c ≠ ℓ := by
    intro heq; exact h0 ((coverCodeVal_eq_zero_iff hℓ1 hℓn (by omega)).mpr heq)
  have hc_ge_2c : 2 * cCut ≤ c := by
    by_contra hlt
    have hlt' : c < 2 * cCut := by omega
    have heq : coverCodeVal T cCut big ℓ = c := by
      unfold coverCodeVal; dsimp only; simp only [c, hc_ne_ℓ, hlt', ↓reduceIte]
    omega
  have hc_lt : c < ℓ := by omega
  obtain ⟨j, hj_gt, hj_le, hj_occ, hj_least, hj_sq, hp_le, hc_lt2p, hP_occ, hP_none⟩ :=
    proper_shortestCover_anchor hℓ1 hℓn hc_lt
  have hj_big : j ∈ big :=
    mem_largeSquareHalves.mpr ⟨mem_primSquarePrefixHalves.mpr hj_sq, by omega⟩
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hj_big
  let pred : ℕ → Bool := fun i ↦
    match big[i]? with
    | none => false
    | some jj =>
      decide (c / 2 < jj ∧ jj ≤ c ∧ OccursAt (T.take c) T jj) &&
        (List.range jj).all fun j' ↦ decide (j' = 0) || !decide (OccursAt (T.take c) T j')
  have hne_none : (List.range big.length).find? pred ≠ none := by
    intro hnone
    have h := List.find?_eq_none.mp hnone k (List.mem_range.mpr hk)
    have htrue : pred k = true := by
      dsimp only [pred]
      rw [List.getElem?_eq_getElem hk, hkeq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨hj_gt, hj_le, hj_occ⟩, fun j' hj' ↦ ?_⟩
      rcases Nat.eq_zero_or_pos j' with rfl | hj'pos
      · exact Or.inl rfl
      · exact Or.inr (hj_least j' (Finset.mem_Ico.mpr ⟨hj'pos, hj'⟩))
    exact h htrue
  cases hf : (List.range big.length).find? pred with
  | none => exact absurd hf hne_none
  | some idx =>
    have hidx : idx < big.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    dsimp only [pred] at hpred
    rw [List.getElem?_eq_getElem hidx] at hpred
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpred
    obtain ⟨⟨hj'_gt, hj'_le, hj'_occ⟩, hj'_least⟩ := hpred
    have hjeq : big[idx]'hidx = j := by
      rcases lt_trichotomy (big[idx]'hidx) j with hlt | heq | hgt
      · exact absurd hj'_occ (hj_least _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩))
      · exact heq
      · rcases hj'_least j hgt with hj0 | hno
        · omega
        · exact absurd hj_occ hno
    have hcode_eq : coverCodeVal T cCut big ℓ = 2 * cCut + idx := by
      unfold coverCodeVal; dsimp only
      have hnot : ¬ c < 2 * cCut := by omega
      simp only [c, hc_ne_ℓ, hnot, ↓reduceIte]
      change 2 * cCut + ((List.range big.length).find? pred).getD 0 = 2 * cCut + idx
      rw [hf]; rfl
    have hidx_eq : coverCodeVal T cCut big ℓ - 2 * cCut = idx := by omega
    refine ⟨by omega, ?_⟩
    simp only [hidx_eq, hjeq]
    exact ⟨hc_lt, hj_sq, hp_le, hc_lt2p, hP_occ, hP_none⟩

theorem blockOccEntry_spec {T : List ℕ} {p b m : ℕ}
    (hap : IsAperiodic (T.take p)) (hp_le : p ≤ T.length)
    (hb_le : b ≤ p / 2 + 1) :
    (blockOccEntry T p b m = 0 ↔
      ∀ pos, m * b ≤ pos → pos < (m + 1) * b → ¬ OccursAt (T.take p) T pos) ∧
    (∀ v, blockOccEntry T p b m = v → 0 < v →
      m * b ≤ v - 1 ∧ v - 1 < (m + 1) * b ∧ OccursAt (T.take p) T (v - 1)) ∧
    (∀ pos, m * b ≤ pos → pos < (m + 1) * b → OccursAt (T.take p) T pos →
      blockOccEntry T p b m = pos + 1) := by
  unfold blockOccEntry
  set L := (List.range b).map fun r ↦ m * b + r
  set pred := fun pos ↦ decide (OccursAt (T.take p) T pos)
  have hmemL : ∀ pos, pos ∈ L ↔ m * b ≤ pos ∧ pos < (m + 1) * b := by
    intro pos
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · rintro ⟨h1, h2⟩; rw [Nat.add_mul, Nat.one_mul] at h2; exact ⟨pos - m * b, by omega, by omega⟩
  cases hfind : L.find? pred with
  | none =>
    have hnone : ∀ pos ∈ L, ¬ pred pos = true := List.find?_eq_none.mp hfind
    have hno : ∀ pos, m * b ≤ pos → pos < (m + 1) * b → ¬ OccursAt (T.take p) T pos := by
      intro pos h1 h2 hocc
      exact hnone pos ((hmemL pos).mpr ⟨h1, h2⟩) (by simp [pred, hocc])
    exact ⟨⟨fun _ ↦ hno, fun _ ↦ rfl⟩, fun v hv hpos ↦ by dsimp only at hv; omega,
      fun pos h1 h2 hocc ↦ absurd hocc (hno pos h1 h2)⟩
  | some q =>
    have hq_mem : q ∈ L := List.mem_of_find?_eq_some hfind
    have hq_pred : pred q = true := List.find?_some hfind
    simp only [pred, decide_eq_true_eq] at hq_pred
    obtain ⟨hq1, hq2⟩ := (hmemL q).mp hq_mem
    refine ⟨⟨fun h ↦ by dsimp only at h; omega, fun hall ↦ absurd hq_pred (hall q hq1 hq2)⟩,
      fun v hv _ ↦ by dsimp only at hv; rw [← hv]; exact ⟨hq1, hq2, hq_pred⟩,
      fun pos h1 h2 hocc ↦ ?_⟩
    have hPlen : (T.take p).length = p := List.length_take_of_le hp_le
    have heq : q = pos := by
      rcases le_total q pos with hqp | hpq
      · exact occursAt_eq_of_isAperiodic_of_dist_le hap hq_pred hocc hqp
          (by rw [hPlen]; rw [Nat.add_mul, Nat.one_mul] at hq2 h2; omega)
      · exact (occursAt_eq_of_isAperiodic_of_dist_le hap hocc hq_pred hpq
          (by rw [hPlen]; rw [Nat.add_mul, Nat.one_mul] at hq2 h2; omega)).symm
    dsimp only; omega

theorem length_buildMetaAndOcc_go_fst (T : List ℕ) (big : List ℕ) (baseOcc : ℕ) :
    (buildMetaAndOcc.go T big baseOcc).1.length = 3 * big.length := by
  induction big generalizing baseOcc with
  | nil => simp [buildMetaAndOcc.go]
  | cons j tl ih =>
    simp only [buildMetaAndOcc.go, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem length_buildMetaAndOcc_go_snd (T : List ℕ) (big : List ℕ) (baseOcc : ℕ) :
    (buildMetaAndOcc.go T big baseOcc).2.length =
      (big.map fun j ↦ T.length / (shortestAperiodicLen T j / 2 + 1) + 1).sum := by
  induction big generalizing baseOcc with
  | nil => simp [buildMetaAndOcc.go]
  | cons j tl ih =>
    simp only [buildMetaAndOcc.go, List.length_append, List.map_cons, List.sum_cons,
      length_blockOccTable, ih]

theorem buildMetaAndOcc_go_spec (T : List ℕ) (big : List ℕ) (baseOcc : ℕ) :
    ∀ idx (hidx : idx < big.length),
      let j := big[idx]'hidx
      let p := shortestAperiodicLen T j
      let b := p / 2 + 1
      let off := (buildMetaAndOcc.go T big baseOcc).1[3 * idx + 2]'(by
        rw [length_buildMetaAndOcc_go_fst]; omega)
      (buildMetaAndOcc.go T big baseOcc).1[3 * idx]'(by
        rw [length_buildMetaAndOcc_go_fst]; omega) = p ∧
      (buildMetaAndOcc.go T big baseOcc).1[3 * idx + 1]'(by
        rw [length_buildMetaAndOcc_go_fst]; omega) = b ∧
      baseOcc ≤ off ∧
      off + (T.length / b + 1) ≤ baseOcc + (buildMetaAndOcc.go T big baseOcc).2.length ∧
      ∀ m < T.length / b + 1,
        ∃ hm2 : off - baseOcc + m < (buildMetaAndOcc.go T big baseOcc).2.length,
          (buildMetaAndOcc.go T big baseOcc).2[off - baseOcc + m]'hm2 = blockOccEntry T p b m := by
  induction big generalizing baseOcc with
  | nil => intro idx hidx; exact absurd hidx (Nat.not_lt_zero _)
  | cons j tl ih =>
    intro idx hidx
    simp only [buildMetaAndOcc.go]
    let p := shortestAperiodicLen T j
    let b := p / 2 + 1
    let sub := buildMetaAndOcc.go T tl (baseOcc + (blockOccTable T p b).length)
    have hm_len : sub.1.length = 3 * tl.length := length_buildMetaAndOcc_go_fst T tl _
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨trivial, trivial, le_rfl, ?_, fun m hm ↦ ?_⟩
      · rw [List.length_append, length_blockOccTable]; omega
      · refine ⟨by rw [List.length_append, length_blockOccTable]; omega, ?_⟩
        simp only [Nat.sub_self, Nat.zero_add]
        rw [List.getElem_append_left (by rw [length_blockOccTable]; exact hm)]
        simp [blockOccTable]
    | succ idx' =>
      have hidx' : idx' < tl.length := by simp at hidx; omega
      obtain ⟨hp', hb', hoff1, hoff2, hocc'⟩ :=
        ih (baseOcc + (blockOccTable T p b).length) idx' hidx'
      have hm_at : ∀ r (hr : r < sub.1.length),
          ([p, b, baseOcc] ++ sub.1)[3 + r]'(by simp; omega) = sub.1[r]'hr := by
        intro r hr
        rw [List.getElem_append_right (by simp)]
        simp
      have hoff_eq : ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega) =
          sub.1[3 * idx' + 2]'(by omega) := by
        calc ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega)
            = ([p, b, baseOcc] ++ sub.1)[3 + (3 * idx' + 2)]'(by simp [hm_len]; omega) := by
                congr 1; omega
          _ = sub.1[3 * idx' + 2]'(by omega) := hm_at (3 * idx' + 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_, fun m hm ↦ ?_⟩
      · calc ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1)]'(by simp [hm_len]; omega)
            = ([p, b, baseOcc] ++ sub.1)[3 + 3 * idx']'(by simp [hm_len]; omega) := by
                congr 1; omega
          _ = sub.1[3 * idx']'(by omega) := hm_at (3 * idx') (by omega)
          _ = shortestAperiodicLen T tl[idx'] := hp'
      · calc ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 1]'(by simp [hm_len]; omega)
            = ([p, b, baseOcc] ++ sub.1)[3 + (3 * idx' + 1)]'(by simp [hm_len]; omega) := by
                congr 1; omega
          _ = sub.1[3 * idx' + 1]'(by omega) := hm_at (3 * idx' + 1) (by omega)
          _ = shortestAperiodicLen T tl[idx'] / 2 + 1 := hb'
      · change baseOcc ≤ ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega)
        rw [hoff_eq]; exact le_trans (Nat.le_add_right _ _) hoff1
      · change ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega) +
            (T.length / (shortestAperiodicLen T tl[idx'] / 2 + 1) + 1) ≤
            baseOcc + (blockOccTable T p b ++ sub.2).length
        rw [hoff_eq, List.length_append]
        exact hoff2.trans_eq (Nat.add_assoc _ _ _)
      · obtain ⟨hm2', hval'⟩ := hocc' m hm
        have hpos_eq :
            ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega) -
              baseOcc + m =
            (blockOccTable T p b).length +
              (sub.1[3 * idx' + 2]'(by omega) - (baseOcc + (blockOccTable T p b).length) + m) := by
          rw [hoff_eq]
          have : baseOcc + (blockOccTable T p b).length ≤ sub.1[3 * idx' + 2]'(by omega) := hoff1
          omega
        have hlt_app : ([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by simp [hm_len]; omega) -
            baseOcc + m < (blockOccTable T p b ++ sub.2).length := by
          rw [hpos_eq, List.length_append]
          exact Nat.add_lt_add_left hm2' _
        refine ⟨hlt_app, ?_⟩
        calc (blockOccTable T p b ++ sub.2)[([p, b, baseOcc] ++ sub.1)[3 * (idx' + 1) + 2]'(by
                simp [hm_len]; omega) - baseOcc + m]'hlt_app
            = (blockOccTable T p b ++ sub.2)[(blockOccTable T p b).length +
                (sub.1[3 * idx' + 2]'(by omega) -
                  (baseOcc + (blockOccTable T p b).length) + m)]'(by
                rw [List.length_append]; exact Nat.add_lt_add_left hm2' _) := by congr 1
          _ = sub.2[sub.1[3 * idx' + 2]'(by omega) -
                (baseOcc + (blockOccTable T p b).length) + m]'hm2' := by
                rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
          _ = blockOccEntry T (shortestAperiodicLen T tl[idx'])
                (shortestAperiodicLen T tl[idx'] / 2 + 1) m := hval'

/-- Every word produced by `packArrayMem` fits in `w` bits (`< 2 ^ w`) whenever `0 < w` and
`k ≤ w`. -/
theorem packArrayMem_lt_two_pow {base k w : ℕ} (hw : 0 < w) (hkw : k ≤ w) (xs : List ℕ)
    (addr : ℕ) : packArrayMem base k w xs addr < 2 ^ w := by
  have hfold : ∀ (ps : List (ℕ × ℕ)) (mem : ℕ → ℕ),
      (∀ a, mem a < 2 ^ w) →
      ∀ a, ps.foldl (fun m p ↦ writePacked base k w m p.2 p.1) mem a < 2 ^ w := by
    intro ps
    induction ps with
    | nil => intro mem hmem a; exact hmem a
    | cons p tl ih =>
      intro mem hmem a
      simp only [List.foldl_cons]
      exact ih _ (writePacked_lt_two_pow hw hkw hmem p.2 p.1) a
  exact hfold xs.zipIdx (fun _ ↦ 0) (fun _ ↦ Nat.two_pow_pos w) addr

/-- Every word in `packListWords k w xs` is `< 2 ^ w` whenever `0 < w` and `k ≤ w`. -/
theorem packListWords_mem_lt {k w : ℕ} (hw : 0 < w) (hkw : k ≤ w) (xs : List ℕ) {a : ℕ}
    (ha : a ∈ packListWords k w xs) : a < 2 ^ w := by
  obtain ⟨i, _, rfl⟩ := mem_packListWords.mp ha
  exact packArrayMem_lt_two_pow hw hkw xs i

/-- Every word in `coverArrayDSWords T σ w` fits in `w` bits (`< 2 ^ w`). -/
theorem coverArrayDSWords_mem_lt {T : List ℕ} {σ w : ℕ}
    (hw : 1 ≤ w) (hfit_n : T.length + 1 < 2 ^ w)
    (hfit_len : (coverArrayDSWords T σ w).length + 3 < 2 ^ w) :
    ∀ a ∈ coverArrayDSWords T σ w, a < 2 ^ w := by
  intro a ha_ds
  unfold coverArrayDSWords at ha_ds hfit_len
  dsimp only at ha_ds hfit_len
  split_ifs at ha_ds hfit_len with hmode
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at ha_ds
    rcases ha_ds with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · exact Nat.lt_two_pow_self
    · simp at hfit_len; omega
    · simp at hfit_len; omega
    · have := coverArray_le (T := T) (ℓ := i + 1) (by omega) (by omega); omega
  · set cCut := dsCutOff T.length σ
    set big := largeSquareHalves T cCut
    set codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    set codes := (List.range T.length).map fun i ↦ coverCodeVal T cCut big (i + 1)
    set packedCodes := packListWords codeBits w codes
    set offCode := 9
    set offMeta := offCode + packedCodes.length
    set baseOcc := offMeta + 3 * big.length
    set mo := buildMetaAndOcc T big baseOcc
    have hmo1_len : mo.1.length = 3 * big.length := length_buildMetaAndOcc_go_fst T big baseOcc
    have hspec := buildMetaAndOcc_go_spec T big baseOcc
    have hbig_le : big.length ≤ 2 * Nat.log 2 T.length + 2 :=
      (List.length_filter_le _ _).trans (primSquarePrefixHalves_length_le T)
    have h64 : 64 ≤ T.length := by omega
    have hcb_w : codeBits ≤ w := by
      have hcCut_le : cCut ≤ Nat.log 2 T.length / 2 := by
        have hb1 : 1 ≤ charBits σ := charBits_pos σ
        exact Nat.div_le_div_left (by omega : 2 ≤ 2 * charBits σ) (by omega)
      have harg_le : 2 * cCut + big.length + 1 ≤ 2 ^ w := by
        have h3 : 2 * cCut + big.length + 1 ≤ 3 * Nat.log 2 T.length + 3 := by omega
        have h4 : 3 * Nat.log 2 T.length + 3 ≤ T.length := by
          have h2pow : 2 ^ Nat.log 2 T.length ≤ T.length := Nat.pow_log_le_self 2 (by omega)
          have hl6 : 6 ≤ Nat.log 2 T.length :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega : 2 ^ 6 ≤ T.length)
          have hlin : ∀ k, 6 ≤ k → 3 * k + 3 ≤ 2 ^ k := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ihk =>
              by_cases hk6 : k < 6
              · have : k = 5 := by omega
                subst this; decide
              · have := ihk (by omega)
                rw [Nat.pow_succ]; omega
          exact (hlin _ hl6).trans h2pow
        omega
      have hclog := Nat.clog_le_of_le_pow (b := 2) harg_le
      simp only [codeBits]; omega
    have htot : (([T.length, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++
        mo.1 ++ mo.2) : List ℕ).length =
        7 + packedCodes.length + mo.1.length + mo.2.length := by
      simp [List.length_append]; omega
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha_ds
    rcases ha_ds with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hpk) | hmt) | hoc
    · omega
    · omega
    · have : dsCutOff T.length σ ≤ Nat.log 2 T.length := Nat.div_le_self _ _
      have : Nat.log 2 T.length ≤ T.length := Nat.log_le_self 2 T.length
      omega
    · have : w < 2 ^ w := Nat.lt_two_pow_self
      omega
    · exact Nat.lt_two_pow_self
    · omega
    · omega
    · exact packListWords_mem_lt hw hcb_w codes hpk
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmt
      set q := idx / 3
      have hq : q < big.length := by omega
      obtain ⟨hpq, hbq, _, hoff2, _⟩ := hspec q hq
      have hj_sq : IsPrimSquarePrefixHalf T big[q] :=
        mem_primSquarePrefixHalves.mp (List.mem_filter.mp (List.getElem_mem hq)).1
      obtain ⟨_, hp_le_2j, _, _⟩ := shortestAperiodicLen_spec hj_sq
      have h2j_le : 2 * big[q] ≤ T.length := hj_sq.2.1
      have hrem : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have hval : mo.1[idx]'hidx = shortestAperiodicLen T big[q] := by
          calc mo.1[idx]'hidx = mo.1[3 * q]'(by omega) := by congr 1; omega
            _ = shortestAperiodicLen T big[q] := hpq
        rw [hval]; omega
      · have hval : mo.1[idx]'hidx = shortestAperiodicLen T big[q] / 2 + 1 := by
          calc mo.1[idx]'hidx = mo.1[3 * q + 1]'(by omega) := by congr 1; omega
            _ = shortestAperiodicLen T big[q] / 2 + 1 := hbq
        rw [hval]; omega
      · have hgo1_len : (buildMetaAndOcc.go T big baseOcc).1.length = 3 * big.length :=
          length_buildMetaAndOcc_go_fst T big baseOcc
        have hval : mo.1[idx]'hidx =
            (buildMetaAndOcc.go T big baseOcc).1[3 * q + 2]'(by omega) := by
          calc mo.1[idx]'hidx = mo.1[3 * q + 2]'(by omega) := by congr 1; omega
            _ = (buildMetaAndOcc.go T big baseOcc).1[3 * q + 2]'(by omega) := rfl
        have hoff_le : (buildMetaAndOcc.go T big baseOcc).1[3 * q + 2]'(by omega) ≤
            baseOcc + mo.2.length := le_trans (Nat.le_add_right _ _) hoff2
        rw [hval]; omega
    · have hocc_le : ∀ (L : List ℕ) (off : ℕ) (x : ℕ),
          (∀ j ∈ L, IsPrimSquarePrefixHalf T j) →
          x ∈ (buildMetaAndOcc.go T L off).2 → x ≤ T.length := by
        intro L
        induction L with
        | nil => intro _ _ _ hx; simp [buildMetaAndOcc.go] at hx
        | cons j tl ihL =>
          intro off x hL hx
          simp only [buildMetaAndOcc.go, List.mem_append] at hx
          rcases hx with htbl | htl
          · simp only [blockOccTable, List.mem_map, List.mem_range] at htbl
            obtain ⟨m, _, rfl⟩ := htbl
            have hj_sq := hL j (List.mem_cons_self ..)
            obtain ⟨hp1, hp2, _, _⟩ := shortestAperiodicLen_spec hj_sq
            unfold blockOccEntry
            cases hf : (((List.range _).map _).find? _) with
            | none => exact Nat.zero_le _
            | some pos =>
              have hp_pred := List.find?_some hf
              simp only [decide_eq_true_eq] at hp_pred
              have := hp_pred.1
              rw [List.length_take_of_le (by have := hj_sq.2.1; omega)] at this
              have := hj_sq.1; dsimp only; omega
          · exact ihL _ _ (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) htl
      have hbig_sq : ∀ j ∈ big, IsPrimSquarePrefixHalf T j := fun j hj ↦
        mem_primSquarePrefixHalves.mp (List.mem_filter.mp hj).1
      have := hocc_le big baseOcc a hbig_sq hoc
      omega

/-- Exact space bound of `coverArrayDSWords T σ w` (`main.tex:146, 412`):
for every nonempty `T` (`n = T.length ≥ 1`), alphabet size `σ`, and word width `w ≥ Nat.log 2 n`,
the static data structure uses at most
`72 * n * (charBits σ + Nat.log 2 (Nat.log 2 n + 2) + 1) / max 1 (Nat.log 2 n) + 20`
machine words (and at most `8 * n + 20` words unconditionally). -/
theorem coverArrayDSWords_length_le {T : List ℕ} {σ w : ℕ}
    (hT : 1 ≤ T.length) (hw : Nat.log 2 T.length ≤ w) (hw_pos : 1 ≤ w) :
    (coverArrayDSWords T σ w).length ≤
      72 * T.length * (charBits σ + Nat.log 2 (Nat.log 2 T.length + 2) + 1) /
        max 1 (Nat.log 2 T.length) + 20 ∧
    (coverArrayDSWords T σ w).length ≤ 8 * T.length + 20 := by
  set n := T.length
  set b := charBits σ
  have hb1 : 1 ≤ b := charBits_pos σ
  set cCut := dsCutOff n σ
  unfold coverArrayDSWords
  dsimp only
  split_ifs with hmode
  · have hlen : ([n, 0, 0, 0, w, 9, 9 + n] ++
        (List.range n).map fun i ↦ coverArray T (i + 1)).length = 7 + n := by
      simp; omega
    rw [hlen]
    refine ⟨?_, by omega⟩
    rcases hmode with hn64 | hc2
    · have hlog_le : max 1 (Nat.log 2 n) ≤ 6 := by
        have h1 : Nat.log 2 n ≤ 5 := by
          have hlt : n < 2 ^ 6 := by omega
          exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt)
        omega
      have hmul : n * max 1 (Nat.log 2 n) ≤ n * 6 := Nat.mul_le_mul_left n hlog_le
      have hdiv : n ≤ 72 * n * (b + Nat.log 2 (Nat.log 2 n + 2) + 1) / max 1 (Nat.log 2 n) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hpos : 2 ≤ b + Nat.log 2 (Nat.log 2 n + 2) + 1 := by omega
        nlinarith
      omega
    · have hlog_le : max 1 (Nat.log 2 n) ≤ 4 * b := by
        have hlt : Nat.log 2 n < 2 * (2 * b) := (Nat.div_lt_iff_lt_mul (by omega)).mp hc2
        omega
      have hdiv : n ≤ 72 * n * (b + Nat.log 2 (Nat.log 2 n + 2) + 1) / max 1 (Nat.log 2 n) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have h1 : n * max 1 (Nat.log 2 n) ≤ n * (4 * b) := Nat.mul_le_mul_left n hlog_le
        have h2 : n * (4 * b) ≤ 72 * n * (b + Nat.log 2 (Nat.log 2 n + 2) + 1) := by nlinarith
        exact h1.trans h2
      omega
  · push Not at hmode
    obtain ⟨hn64, hcCut2⟩ := hmode
    set big := largeSquareHalves T cCut
    set codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    set codes := (List.range n).map fun i ↦ coverCodeVal T cCut big (i + 1)
    set packedCodes := packListWords codeBits w codes
    set offCode := 9
    set offMeta := offCode + packedCodes.length
    set baseOcc := offMeta + 3 * big.length
    set mo := buildMetaAndOcc T big baseOcc
    have hmo1_len : mo.1.length = 3 * big.length := length_buildMetaAndOcc_go_fst T big baseOcc
    have hmo2_len : mo.2.length =
        (big.map fun j ↦ T.length / (shortestAperiodicLen T j / 2 + 1) + 1).sum :=
      length_buildMetaAndOcc_go_snd T big baseOcc
    have hlog6 : 6 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega : 2 ^ 6 ≤ n)
    have hmax_log : max 1 (Nat.log 2 n) = Nat.log 2 n := by omega
    have hbig_len : big.length ≤ 2 * Nat.log 2 n + 2 :=
      (List.length_filter_le _ _).trans (primSquarePrefixHalves_length_le T)
    have hpk_len : packedCodes.length = packedWords n codeBits w := by
      simp [packedCodes, codes]
    have hpk_bound : packedCodes.length ≤ n * codeBits / Nat.log 2 n + 3 := by
      rw [hpk_len]
      unfold packedWords
      have h1 : (n * codeBits + w - 1) / w ≤ n * codeBits / w + 1 := by
        calc (n * codeBits + w - 1) / w
            ≤ (n * codeBits + w) / w := Nat.div_le_div_right (by omega)
          _ = n * codeBits / w + 1 := Nat.add_div_right _ hw_pos
      have h2 : n * codeBits / w ≤ n * codeBits / Nat.log 2 n :=
        Nat.div_le_div_left hw (by omega)
      omega
    have hcb_bound : codeBits ≤ Nat.log 2 (Nat.log 2 n + 2) + 4 := by
      have hcCut_le : cCut ≤ Nat.log 2 n / 2 :=
        Nat.div_le_div_left (by omega : 2 ≤ 2 * b) (by omega)
      have harg : 2 * cCut + big.length + 1 ≤ 4 * (Nat.log 2 n + 2) := by omega
      have hpow : 4 * (Nat.log 2 n + 2) ≤ 2 ^ (Nat.log 2 (Nat.log 2 n + 2) + 3) := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n + 2)
        have hmul : 2 ^ (Nat.log 2 (Nat.log 2 n + 2) + 3) =
            4 * 2 ^ (Nat.log 2 (Nat.log 2 n + 2) + 1) := by
          rw [show Nat.log 2 (Nat.log 2 n + 2) + 3 =
              (Nat.log 2 (Nat.log 2 n + 2) + 1) + 2 by omega, Nat.pow_add]; ring
        omega
      have hclog := Nat.clog_le_of_le_pow (b := 2) (harg.trans hpow)
      simp only [codeBits]; omega
    have hbig_ge : ∀ i (hi : i < big.length), cCut ≤ big[i] := by
      intro i hi
      have hm := List.mem_filter.mp (List.getElem_mem hi)
      simpa only [decide_eq_true_eq] using hm.2
    have hbig_step : ∀ i (hi : i + 2 < big.length), 2 * big[i] ≤ big[i + 2] := by
      set L := primSquarePrefixHalves T
      have hmono : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      have hsub : ∃ pref, L = pref ++ big := by
        have hfilt : ∀ (M : List ℕ), M.Pairwise (· < ·) →
            ∃ pref, M = pref ++ M.filter (fun j ↦ decide (cCut ≤ j)) := by
          intro M
          induction M with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons x tl ihM =>
            intro hpw
            rw [List.pairwise_cons] at hpw
            by_cases hx : cCut ≤ x
            · have hall : ∀ y ∈ tl, decide (cCut ≤ y) = true := fun y hy ↦
                decide_eq_true (hx.trans (hpw.1 y hy).le)
              refine ⟨[], ?_⟩
              simp [hx, List.filter_eq_self.mpr hall]
            · obtain ⟨pref, hpref⟩ := ihM hpw.2
              refine ⟨x :: pref, ?_⟩
              simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte,
                List.cons_append]
              exact congrArg (x :: ·) hpref
        exact hfilt L hmono
      obtain ⟨pref, hpref⟩ := hsub
      have hLlen : (primSquarePrefixHalves T).length = pref.length + big.length := by
        change L.length = _; rw [hpref, List.length_append]
      intro i hi
      have h1 := primSquarePrefixHalves_double_step T (i := pref.length + i) (by omega)
      have hget : ∀ r (hr : r < big.length),
          L[pref.length + r]'(by rw [hpref, List.length_append]; omega) = big[r]'hr := by
        intro r hr
        have hlen_p : pref.length ≤ pref.length + r := by omega
        calc L[pref.length + r]'(by rw [hpref, List.length_append]; omega)
            = (pref ++ big)[pref.length + r]'(by rw [← hpref, hpref, List.length_append]; omega) :=
                by simp [hpref]
          _ = big[r]'hr := by rw [List.getElem_append_right hlen_p]; simp
      have ha := hget i (by omega)
      have hb' := hget (i + 2) hi
      have hb'' : L[pref.length + i + 2]'(by rw [hpref, List.length_append]; omega) =
          big[i + 2]'hi := by
        calc L[pref.length + i + 2]'(by rw [hpref, List.length_append]; omega)
            = L[pref.length + (i + 2)]'(by rw [hpref, List.length_append]; omega) := by congr 1
          _ = big[i + 2]'hi := hb'
      rw [ha, hb''] at h1
      exact h1
    have hocc_sum : mo.2.length ≤ 8 * n / cCut + big.length := by
      rw [hmo2_len]
      have hterm2 : ∀ j ∈ big, n / (shortestAperiodicLen T j / 2 + 1) + 1 ≤ (2 * n) / j + 1 := by
        intro j hj
        have hsq : IsPrimSquarePrefixHalf T j :=
          mem_primSquarePrefixHalves.mp (List.mem_filter.mp hj).1
        obtain ⟨hp_ge, _, _, _⟩ := shortestAperiodicLen_spec hsq
        have hj_pos : 0 < j := hsq.1
        have h2b : j ≤ 2 * (shortestAperiodicLen T j / 2 + 1) := by omega
        have hdiv1 : n / (shortestAperiodicLen T j / 2 + 1) ≤ 2 * n / j := by
          rw [Nat.le_div_iff_mul_le hj_pos]
          calc n / (shortestAperiodicLen T j / 2 + 1) * j
              ≤ n / (shortestAperiodicLen T j / 2 + 1) *
                  (2 * (shortestAperiodicLen T j / 2 + 1)) := Nat.mul_le_mul_left _ h2b
            _ = 2 * (n / (shortestAperiodicLen T j / 2 + 1) *
                  (shortestAperiodicLen T j / 2 + 1)) := by ring
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
        omega
      have hsum_step : ∀ (L : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ L, f x ≤ g x) →
          (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons x tl ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg x (List.mem_cons_self ..))
            (ihL fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy))
      have hsum_add1 : ∀ (L : List ℕ) (f : ℕ → ℕ),
          (L.map fun x ↦ f x + 1).sum = (L.map f).sum + L.length := by
        intro L f
        induction L with
        | nil => simp
        | cons x tl ihL => simp only [List.map_cons, List.sum_cons, List.length_cons, ihL]; omega
      calc (big.map fun j ↦ n / (shortestAperiodicLen T j / 2 + 1) + 1).sum
          ≤ (big.map fun j ↦ (2 * n) / j + 1).sum := hsum_step big _ _ hterm2
        _ = (big.map fun j ↦ (2 * n) / j).sum + big.length := hsum_add1 big _
        _ ≤ 4 * (2 * n) / cCut + big.length :=
            Nat.add_le_add_right
              (sum_div_le_of_double_step (m := cCut)
                (show 0 < cCut by change 0 < dsCutOff T.length σ; omega) hbig_ge hbig_step) _
        _ = 8 * n / cCut + big.length := by ring_nf
    have h8_bound : 8 * n / cCut ≤ 32 * n * b / Nat.log 2 n := by
      have hlog_le : Nat.log 2 n < (cCut + 1) * (2 * b) := by
        have := Nat.lt_mul_div_succ (Nat.log 2 n) (show 0 < 2 * b by omega)
        rwa [Nat.mul_comm] at this
      have hlog_le2 : Nat.log 2 n ≤ 4 * b * cCut := by nlinarith
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc 8 * n / cCut * Nat.log 2 n
          ≤ 8 * n / cCut * (4 * b * cCut) := Nat.mul_le_mul_left _ hlog_le2
        _ = 4 * b * (8 * n / cCut * cCut) := by ring
        _ ≤ 4 * b * (8 * n) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = 32 * n * b := by ring
    have hlog_sq : Nat.log 2 n * Nat.log 2 n ≤ n := by
      have h2pow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hsq : ∀ k, 6 ≤ k → k * k ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk6 : k < 6
          · have : k = 5 := by omega
            subst this; decide
          · have h1 := ihk (by omega)
            rw [Nat.pow_succ]; nlinarith
      exact (hsq _ hlog6).trans h2pow
    have h4big_bound : 4 * big.length ≤ 12 * n / Nat.log 2 n := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : 4 * big.length ≤ 12 * Nat.log 2 n := by omega
      calc 4 * big.length * Nat.log 2 n
          ≤ 12 * Nat.log 2 n * Nat.log 2 n := Nat.mul_le_mul_right _ h1
        _ = 12 * (Nat.log 2 n * Nat.log 2 n) := by ring
        _ ≤ 12 * n := Nat.mul_le_mul_left 12 hlog_sq
    have htot :
        ([n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++ mo.1 ++ mo.2).length =
        7 + packedCodes.length + 3 * big.length + mo.2.length := by
      simp [List.length_append, hmo1_len]; omega
    rw [htot, hmax_log]
    have hpk_bound2 : n * codeBits / Nat.log 2 n ≤
        n * (Nat.log 2 (Nat.log 2 n + 2) + 4) / Nat.log 2 n :=
      Nat.div_le_div_right (Nat.mul_le_mul_left n hcb_bound)
    have hadd_div : ∀ A B C D : ℕ, 0 < D → A / D + B / D + C / D ≤ (A + B + C) / D := by
      intro A B C D hD
      rw [Nat.le_div_iff_mul_le hD]
      have h1 := Nat.div_mul_le_self A D
      have h2 := Nat.div_mul_le_self B D
      have h3 := Nat.div_mul_le_self C D
      nlinarith
    have hcomb1 : n * (Nat.log 2 (Nat.log 2 n + 2) + 4) / Nat.log 2 n +
        12 * n / Nat.log 2 n + 32 * n * b / Nat.log 2 n ≤
        72 * n * (b + Nat.log 2 (Nat.log 2 n + 2) + 1) / Nat.log 2 n := by
      calc n * (Nat.log 2 (Nat.log 2 n + 2) + 4) / Nat.log 2 n +
            12 * n / Nat.log 2 n + 32 * n * b / Nat.log 2 n
          ≤ (n * (Nat.log 2 (Nat.log 2 n + 2) + 4) + 12 * n + 32 * n * b) / Nat.log 2 n :=
            hadd_div _ _ _ _ (by omega)
        _ ≤ 72 * n * (b + Nat.log 2 (Nat.log 2 n + 2) + 1) / Nat.log 2 n :=
            Nat.div_le_div_right (by nlinarith)
    refine ⟨by omega, ?_⟩
    have hcb_le_2log : codeBits ≤ 2 * Nat.log 2 n := by
      have h1 : Nat.log 2 (Nat.log 2 n + 2) ≤ Nat.log 2 n + 2 := Nat.log_le_self 2 _
      omega
    have hpk_le_2n : n * codeBits / Nat.log 2 n ≤ 2 * n := by
      calc n * codeBits / Nat.log 2 n
          ≤ n * (2 * Nat.log 2 n) / Nat.log 2 n :=
            Nat.div_le_div_right (Nat.mul_le_mul_left n hcb_le_2log)
        _ = (2 * n) * Nat.log 2 n / Nat.log 2 n := by ring_nf
        _ = 2 * n := Nat.mul_div_cancel _ (by omega)
    have h8_le_4n : 8 * n / cCut ≤ 4 * n := by
      calc 8 * n / cCut ≤ 8 * n / 2 := Nat.div_le_div_left hcCut2 (by omega)
        _ = 4 * n := by omega
    have h4big_le_2n : 4 * big.length ≤ 2 * n := by
      have h1 : 12 * n / Nat.log 2 n ≤ 2 * n := by
        calc 12 * n / Nat.log 2 n ≤ 12 * n / 6 := Nat.div_le_div_left hlog6 (by omega)
          _ = 2 * n := by omega
      omega
    omega

end Papers.arxiv_2409_14559

end
