module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.Strings

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7 (Base): Duality, 4-Piece Partition, Case I, and Case II Structural Lemmas

Foundational structural lemmas for Section 7 (`CPM in the Read-only Setting`, `main.tex`
lines 645–713) of Bathie, Charalampopoulos, and Starikovskaya (`arXiv:2404.17502`, CPM 2024).

## Main definitions

* `cpmWindow`: overlapping `(2m - 1)`-length windows partitioning the text `T`.
* `pieceCut`, `patternPiece`, `anchorLimit`: 4-fragment partition `P_0, P_1, P_2, P_3` of `P` and
  anchor bound `φ = 2 * ⌈m / 4⌉`.
* `IsMaximalRhoAP`: maximal arithmetic progression of occurrences of `Q` with step `ρ`.
* `periodicWord`: infinite periodic fragment `Q^∞[off .. off + m)`.

## Main results

* `obs_duality`: **Observation 7.2** (`\label{obs:duality}`, `main.tex` lines 662–665).
* `readonly_window_unique_cover`: every rotation occurrence of `P` in `T` lies in a unique
  `(2m - 1)`-window.
* `exists_piece_in_first_phi`: every rotation of `P` contains some piece `P_i` starting within
  its first `⌈m / 4⌉ ≤ φ` positions.
* `caseI_occ_card_le`, `caseI_rotation_iff`: `O(1)` occurrence bound (`≤ 56`) and exact
  `LCE^R`/`LCE` characterization for Case I (`per(P_i) > |P_i| / 4`).
* `caseII_maximalRhoAP_sep`, `caseII_maximalRhoAPs_card_le`, `caseIIa_endpoint_alignment`,
  `caseIIb_residue_iff`: `O(1)` maximal `ρ`-AP bound (`≤ 29`), Subcase II(a) first/last endpoint
  alignment, and Subcase II(b) `O(1)` residue-interval characterization.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section DualityAndWindows

variable {α : Type u}

/-- **Observation 7.2 (`\label{obs:duality}`, `main.tex` lines 662–665)**:
assuming `T[j - m .. j) = P.rotate Δ` (where `m = |P|`, `m ≤ j ≤ |T|`, `Δ < m`), a string `Q`
occurs in `T` at position `ℓ` with `j - m ≤ ℓ` and `ℓ + |Q| ≤ j` if and only if `Q` occurs in
`P ++ P` at position `p = Δ + ℓ - (j - m)`. -/
theorem obs_duality {P T Q : List α} {j Δ ℓ : ℕ}
    (hm : P.length ≤ j) (hj : j ≤ T.length) (hΔ : Δ < P.length)
    (hrot : slice T (j - P.length) j = P.rotate Δ)
    (hℓ1 : j - P.length ≤ ℓ) (hℓ2 : ℓ + Q.length ≤ j) :
    OccursAt Q T ℓ ↔ OccursAt Q (P ++ P) (Δ + ℓ - (j - P.length)) := by
  have hrot_sl : slice T (j - P.length) j = slice (P ++ P) Δ (Δ + P.length) := by
    rw [hrot, rotate_eq_slice_append P (le_of_lt hΔ)]
  have h1 : slice T ℓ (ℓ + Q.length) =
      slice (slice T (j - P.length) j) (ℓ - (j - P.length)) (ℓ - (j - P.length) + Q.length) := by
    rw [slice_slice T (by omega)]; congr 1 <;> omega
  have h2 : slice (P ++ P) (Δ + ℓ - (j - P.length)) (Δ + ℓ - (j - P.length) + Q.length) =
      slice (slice (P ++ P) Δ (Δ + P.length)) (ℓ - (j - P.length))
        (ℓ - (j - P.length) + Q.length) := by
    rw [slice_slice (P ++ P) (by omega)]; congr 1 <;> omega
  have hlenPP : (P ++ P).length = 2 * P.length := by rw [List.length_append]; omega
  constructor
  · intro hocc
    refine ⟨by omega, ?_⟩
    rw [h2, ← hrot_sl, ← h1]
    exact hocc.2
  · intro hocc
    refine ⟨by omega, ?_⟩
    rw [h1, hrot_sl, ← h2]
    exact hocc.2

/-- Overlapping `(2m - 1)`-length window `W_k = T[k * m .. min (k * m + 2 * m - 1) |T|)`
(`main.tex` line 652). Adjacent windows overlap by `m - 1` letters. -/
@[expose] def cpmWindow (T : List α) (m k : ℕ) : List α :=
  slice T (k * m) (min (k * m + 2 * m - 1) T.length)

theorem cpmWindow_length_le (T : List α) (m k : ℕ) :
    (cpmWindow T m k).length ≤ 2 * m - 1 := by
  dsimp only [cpmWindow]
  have h := slice_length_le T (k * m) (min (k * m + 2 * m - 1) T.length)
  omega

/-- **Window reduction (`main.tex` line 652)**:
for any nonempty pattern `P` of length `m`, every rotation occurrence of `P` in `T` at position
`pos` lies in the **unique** window `k = pos / m < |T| / m + 1` (each of length `≤ 2m - 1`). -/
theorem readonly_window_unique_cover {P T : List α} (hP : P ≠ []) (pos : ℕ) :
    IsRotationOcc P T pos ↔
      ∃ k < T.length / P.length + 1,
        k * P.length ≤ pos ∧ pos < (k + 1) * P.length ∧
        IsRotationOcc P (cpmWindow T P.length k) (pos - k * P.length) := by
  have hm : 0 < P.length := List.length_pos_iff.mpr hP
  constructor
  · intro hocc
    rw [isRotationOcc_iff_occursAt_append hP] at hocc
    obtain ⟨hfit, Δ, hΔ, hslice⟩ := hocc
    set k := pos / P.length
    have hdm : k * P.length + pos % P.length = pos := by
      have h := Nat.div_add_mod pos P.length
      rw [Nat.mul_comm] at h
      exact h
    have hml : pos % P.length < P.length := Nat.mod_lt pos hm
    have hk_lt : k < T.length / P.length + 1 := by
      have : k ≤ T.length / P.length := Nat.div_le_div_right (by omega)
      omega
    have hk_hi : pos < (k + 1) * P.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨k, hk_lt, by omega, hk_hi, ?_⟩
    rw [isRotationOcc_iff_occursAt_append hP]
    have hwin_len : (cpmWindow T P.length k).length =
        min (k * P.length + 2 * P.length - 1) T.length - k * P.length :=
      slice_length T (min_le_right _ _)
    have hhi_le : pos + P.length ≤ k * P.length + 2 * P.length - 1 := by
      rw [Nat.add_mul, Nat.one_mul] at hk_hi; omega
    refine ⟨by omega, Δ, hΔ, ?_⟩
    dsimp only [cpmWindow]
    rw [slice_slice T (by omega)]
    have e1 : k * P.length + (pos - k * P.length) = pos := by omega
    have e2 : k * P.length + (pos - k * P.length + P.length) = pos + P.length := by omega
    rw [e1, e2, hslice]
  · rintro ⟨k, _, hlo, hhi, hocc⟩
    rw [isRotationOcc_iff_occursAt_append hP] at hocc ⊢
    obtain ⟨hfit, Δ, hΔ, hslice⟩ := hocc
    have hwin_len : (cpmWindow T P.length k).length =
        min (k * P.length + 2 * P.length - 1) T.length - k * P.length :=
      slice_length T (min_le_right _ _)
    rw [hwin_len] at hfit
    dsimp only [cpmWindow] at hslice
    rw [slice_slice T (by omega)] at hslice
    have e1 : k * P.length + (pos - k * P.length) = pos := by omega
    have e2 : k * P.length + (pos - k * P.length + P.length) = pos + P.length := by omega
    rw [e1, e2] at hslice
    exact ⟨by omega, Δ, hΔ, hslice⟩

end DualityAndWindows

section FourPiecePartition

variable {α : Type u}

/-- Cut point `cut m i = i * m / 4` partitioning `[0 .. m)` into 4 fragments of lengths `⌊m/4⌋` or
`⌈m/4⌉` (`main.tex` line 654). -/
@[expose] def pieceCut (m i : ℕ) : ℕ :=
  i * m / 4

/-- `i`-th fragment `P_i` (`i : Fin 4`) of `P` (`main.tex` line 654). -/
@[expose] def patternPiece (P : List α) (i : Fin 4) : List α :=
  slice P (pieceCut P.length i.1) (pieceCut P.length (i.1 + 1))

/-- Anchor window width `φ = 2 * ⌈m / 4⌉` (`main.tex` line 667). -/
@[expose] def anchorLimit (m : ℕ) : ℕ :=
  2 * ((m + 3) / 4)

theorem anchorLimit_eq_two_mul (m : ℕ) : anchorLimit m = 2 * ((m + 3) / 4) := rfl

theorem patternPiece_length_bounds (P : List α) (i : Fin 4) :
    P.length / 4 ≤ (patternPiece P i).length ∧
    (patternPiece P i).length ≤ (P.length + 3) / 4 := by
  dsimp only [patternPiece, pieceCut]
  have hle : (i.1 + 1) * P.length / 4 ≤ P.length := by
    have : (i.1 + 1) * P.length ≤ 4 * P.length := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [slice_length P hle]
  rcases i with ⟨v, hv⟩
  dsimp only
  interval_cases v <;> omega

theorem patternPiece_ne_nil {P : List α} (hm : 4 ≤ P.length) (i : Fin 4) :
    patternPiece P i ≠ [] := by
  apply List.ne_nil_of_length_pos
  have := (patternPiece_length_bounds P i).1
  omega

/-- **Anchor Lemma (`main.tex` line 667)**:
for any pattern `P` with `|P| ≥ 4` and any rotation `P.rotate Δ` (`Δ < |P|`), there exists
`i : Fin 4` and an offset `off < (|P| + 3) / 4` (hence `off < anchorLimit |P|`) such that
`patternPiece P i` occurs in `P.rotate Δ` at `off`. -/
theorem exists_piece_in_first_phi {P : List α} (hm : 4 ≤ P.length) {Δ : ℕ} (hΔ : Δ < P.length) :
    ∃ (i : Fin 4) (off : ℕ),
      off < (P.length + 3) / 4 ∧
      off + (patternPiece P i).length ≤ P.length ∧
      OccursAt (patternPiece P i) (P.rotate Δ) off := by
  have hcut0 : pieceCut P.length 0 = 0 := by simp [pieceCut]
  have hpiece_in_PP : ∀ (i : Fin 4),
      slice (P ++ P) (pieceCut P.length i.1) (pieceCut P.length (i.1 + 1)) = patternPiece P i ∧
      slice (P ++ P) (P.length + pieceCut P.length i.1)
        (P.length + pieceCut P.length (i.1 + 1)) = patternPiece P i := by
    intro i
    have hle : pieceCut P.length (i.1 + 1) ≤ P.length := by
      dsimp only [pieceCut]; have := i.2
      have : (i.1 + 1) * P.length ≤ 4 * P.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : slice (P ++ P) (pieceCut P.length i.1) (pieceCut P.length (i.1 + 1)) =
        patternPiece P i := by
      apply slice_eq_of_getElem? rfl
      intro k hk
      rw [List.getElem?_append_left (by omega)]
    have h2 : slice (P ++ P) (P.length + pieceCut P.length i.1)
        (P.length + pieceCut P.length (i.1 + 1)) = patternPiece P i := by
      apply slice_eq_of_getElem? (by omega)
      intro k hk
      rw [List.getElem?_append_right (by omega)]
      congr 1; omega
    exact ⟨h1, h2⟩
  have hfrom_PP : ∀ (i : Fin 4) (q : ℕ), Δ ≤ q → q - Δ < (P.length + 3) / 4 →
      q + (patternPiece P i).length ≤ Δ + P.length →
      slice (P ++ P) q (q + (patternPiece P i).length) = patternPiece P i →
      ∃ (i' : Fin 4) (off : ℕ), off < (P.length + 3) / 4 ∧
        off + (patternPiece P i').length ≤ P.length ∧
        OccursAt (patternPiece P i') (P.rotate Δ) off := by
    intro i q hΔq hoff hfit hEq
    refine ⟨i, q - Δ, hoff, by omega, ?_⟩
    refine ⟨by rw [List.length_rotate]; omega, ?_⟩
    rw [rotate_eq_slice_append P (le_of_lt hΔ), slice_slice (P ++ P) (by omega)]
    have e1 : Δ + (q - Δ) = q := by omega
    have e2 : Δ + (q - Δ + (patternPiece P i).length) = q + (patternPiece P i).length := by omega
    rw [e1, e2, hEq]
  have hlen_piece : ∀ i : Fin 4, (patternPiece P i).length =
      pieceCut P.length (i.1 + 1) - pieceCut P.length i.1 := fun i => by
    dsimp only [patternPiece, pieceCut]
    have := i.2
    have hle : (i.1 + 1) * P.length / 4 ≤ P.length := by
      have : (i.1 + 1) * P.length ≤ 4 * P.length := Nat.mul_le_mul_right _ (by omega); omega
    exact slice_length P hle
  by_cases h0 : Δ = 0
  · subst h0
    have hl := hlen_piece ⟨0, by omega⟩
    exact hfrom_PP ⟨0, by omega⟩ 0 le_rfl (by omega) (by dsimp only [pieceCut] at hl; omega)
      (by simpa only [hcut0, hl, Nat.sub_zero, Nat.zero_add] using (hpiece_in_PP ⟨0, by omega⟩).1)
  · by_cases h1 : Δ ≤ pieceCut P.length 1
    · have hl := hlen_piece ⟨1, by omega⟩
      have hcut_le : pieceCut P.length 1 ≤ pieceCut P.length 2 := by dsimp only [pieceCut]; omega
      exact hfrom_PP ⟨1, by omega⟩ (pieceCut P.length 1) h1
        (by dsimp only [pieceCut] at h1 ⊢; omega)
        (by dsimp only [pieceCut] at h1 hl ⊢; omega)
        (by
          have heq := (hpiece_in_PP ⟨1, by omega⟩).1
          rw [hl, Nat.add_sub_cancel' hcut_le]; exact heq)
    · by_cases h2 : Δ ≤ pieceCut P.length 2
      · have hl := hlen_piece ⟨2, by omega⟩
        have hcut_le : pieceCut P.length 2 ≤ pieceCut P.length 3 := by dsimp only [pieceCut]; omega
        exact hfrom_PP ⟨2, by omega⟩ (pieceCut P.length 2) h2
          (by dsimp only [pieceCut] at h1 h2 ⊢; omega)
          (by dsimp only [pieceCut] at h1 h2 hl ⊢; omega)
          (by
            have heq := (hpiece_in_PP ⟨2, by omega⟩).1
            rw [hl, Nat.add_sub_cancel' hcut_le]; exact heq)
      · by_cases h3 : Δ ≤ pieceCut P.length 3
        · have hl := hlen_piece ⟨3, by omega⟩
          have hcut_le : pieceCut P.length 3 ≤ pieceCut P.length 4 := by
            dsimp only [pieceCut]; omega
          exact hfrom_PP ⟨3, by omega⟩ (pieceCut P.length 3) h3
            (by dsimp only [pieceCut] at h2 h3 ⊢; omega)
            (by dsimp only [pieceCut] at h2 h3 hl ⊢; omega)
            (by
              have heq := (hpiece_in_PP ⟨3, by omega⟩).1
              rw [hl, Nat.add_sub_cancel' hcut_le]; exact heq)
        · have hl := hlen_piece ⟨0, by omega⟩
          exact hfrom_PP ⟨0, by omega⟩ P.length (le_of_lt hΔ)
            (by dsimp only [pieceCut] at h3 ⊢; omega)
            (by dsimp only [pieceCut] at h3 hl ⊢; omega)
            (by
              have heq := (hpiece_in_PP ⟨0, by omega⟩).2
              simpa only [hcut0, hl, Nat.sub_zero, Nat.add_zero] using heq)

end FourPiecePartition

section CaseI

variable {α : Type u}

/-- **Case I occurrence count bound (`main.tex` line 672)**:
if `|P| ≥ 4`, `minPeriod (patternPiece P i) > (patternPiece P i).length / 4`, and `|W| ≤ 2 |P|`,
then `patternPiece P i` has at most `56` (`O(1)`) occurrences in `W`. -/
theorem caseI_occ_card_le [DecidableEq α] {P W : List α} (hm : 4 ≤ P.length)
    (hW : W.length ≤ 2 * P.length) (i : Fin 4)
    (hcaseI : (patternPiece P i).length / 4 < minPeriod (patternPiece P i)) :
    (occsInRange (patternPiece P i) W 0 (W.length + 1)).card ≤ 56 := by
  set Q := patternPiece P i
  set ρ := minPeriod Q
  have hQne : Q ≠ [] := patternPiece_ne_nil hm i
  have hρ_pos : 0 < ρ := minPeriod_pos hQne
  have hQlo : P.length / 4 ≤ Q.length := (patternPiece_length_bounds P i).1
  have h4ρ : Q.length < 4 * ρ := by omega
  have hm_le : P.length ≤ 7 * (P.length / 4) := by omega
  have hW_lt : W.length < 56 * ρ := by omega
  have hsep : ∀ x ∈ occsInRange Q W 0 (W.length + 1), ∀ y ∈ occsInRange Q W 0 (W.length + 1),
      x < y → ρ ≤ y - x := by
    intro x hx y hy hxy
    have hxo : OccursAt Q W x := (mem_occsInRange_iff.mp hx).2.2
    have hyo : OccursAt Q W y := (mem_occsInRange_iff.mp hy).2.2
    by_cases hov : y - x < Q.length
    · exact minPeriod_le_of_isPeriod (isPeriod_of_occursAt_lt hxo hyo hxy)
    · have := minPeriod_le_length Q; omega
  have hinj : Set.InjOn (· / ρ) (occsInRange Q W 0 (W.length + 1) : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    by_contra hne
    have h1 := Nat.div_add_mod x ρ
    have h2 := Nat.div_add_mod y ρ
    have hm1 := Nat.mod_lt x hρ_pos
    have hm2 := Nat.mod_lt y hρ_pos
    rw [hdiv] at h1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge := hsep x hx y hy hlt; omega
    · have hge := hsep y hy x hx hgt; omega
  have hsub : (occsInRange Q W 0 (W.length + 1)).image (· / ρ) ⊆ Finset.range 56 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hxo : OccursAt Q W x := (mem_occsInRange_iff.mp hx).2.2
    have hxlt : x < 56 * ρ := by have := hxo.1; have := List.length_pos_iff.mpr hQne; omega
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hρ_pos).mpr hxlt)
  calc (occsInRange Q W 0 (W.length + 1)).card
      = ((occsInRange Q W 0 (W.length + 1)).image (· / ρ)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 56).card := Finset.card_le_card hsub
    _ = 56 := Finset.card_range 56

/-- **Case I exact extension characterization (`main.tex` lines 674–680)**:
given an occurrence of `Q` at `ℓ` in `T` with `j - m ≤ ℓ`, `ℓ - (j - m) ≤ φ`, `ℓ + |Q| ≤ j`,
and `Δ < m`, `T[j - m .. j) = P.rotate Δ` holds iff `Q` occurs in `P ++ P` at
`p = Δ + ℓ - (j - m)`, `ℓ - (j - m) ≤ min φ (lcsufTwo T (P ++ P) ℓ p)`, and
`j - (ℓ + |Q|) ≤ lcpTwo T (P ++ P) (ℓ + |Q|) (p + |Q|)`. -/
theorem caseI_rotation_iff [DecidableEq α] {P T Q : List α} {j Δ ℓ φ : ℕ}
    (hm : P.length ≤ j) (hj : j ≤ T.length) (hΔ : Δ < P.length)
    (hℓ1 : j - P.length ≤ ℓ) (hℓ_phi : ℓ - (j - P.length) ≤ φ) (hℓ2 : ℓ + Q.length ≤ j)
    (hoccT : OccursAt Q T ℓ) :
    slice T (j - P.length) j = P.rotate Δ ↔
      let p := Δ + ℓ - (j - P.length)
      OccursAt Q (P ++ P) p ∧
      ℓ - (j - P.length) ≤ min φ (lcsufTwo T (P ++ P) ℓ p) ∧
      j - (ℓ + Q.length) ≤ lcpTwo T (P ++ P) (ℓ + Q.length) (p + Q.length) := by
  set m := P.length
  set p := Δ + ℓ - (j - m)
  have hlenPP : (P ++ P).length = 2 * m := by rw [List.length_append]; omega
  constructor
  · intro hrot
    have hoccP : OccursAt Q (P ++ P) p :=
      (obs_duality hm hj hΔ hrot hℓ1 hℓ2).mp hoccT
    have hrot_sl : slice T (j - m) j = slice (P ++ P) Δ (Δ + m) := by
      rw [hrot, rotate_eq_slice_append P (le_of_lt hΔ)]
    have hleft_sl : slice T (j - m) ℓ = slice (P ++ P) Δ p := by
      have h1 : slice T (j - m) ℓ = slice (slice T (j - m) j) 0 (ℓ - (j - m)) := by
        rw [slice_slice T (by omega)]; congr 1; omega
      have h2 : slice (P ++ P) Δ p = slice (slice (P ++ P) Δ (Δ + m)) 0 (ℓ - (j - m)) := by
        rw [slice_slice (P ++ P) (by omega)]; congr 1; omega
      rw [h1, h2, hrot_sl]
    have hright_sl : slice T (ℓ + Q.length) j = slice (P ++ P) (p + Q.length) (Δ + m) := by
      have h1 : slice T (ℓ + Q.length) j =
          slice (slice T (j - m) j) (ℓ + Q.length - (j - m)) m := by
        rw [slice_slice T (by omega)]; congr 1 <;> omega
      have h2 : slice (P ++ P) (p + Q.length) (Δ + m) =
          slice (slice (P ++ P) Δ (Δ + m)) (ℓ + Q.length - (j - m)) m := by
        rw [slice_slice (P ++ P) (by omega)]; congr 1; omega
      rw [h1, h2, hrot_sl]
    have hlcsuf : ℓ - (j - m) ≤ lcsufTwo T (P ++ P) ℓ p := by
      rw [le_lcsufTwo_iff (by omega) (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      have e1 : ℓ - (ℓ - (j - m)) = j - m := by omega
      have e2 : p - (ℓ - (j - m)) = Δ := by omega
      rw [e1, e2, hleft_sl]
    have hlcp : j - (ℓ + Q.length) ≤ lcpTwo T (P ++ P) (ℓ + Q.length) (p + Q.length) := by
      rw [le_lcpTwo_iff (by omega) (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      have e1 : ℓ + Q.length + (j - (ℓ + Q.length)) = j := by omega
      have e2 : p + Q.length + (j - (ℓ + Q.length)) = Δ + m := by omega
      rw [e1, e2, hright_sl]
    exact ⟨hoccP, le_min hℓ_phi hlcsuf, hlcp⟩
  · rintro ⟨hoccP, hmin_l, hlcp⟩
    have hlcsuf : ℓ - (j - m) ≤ lcsufTwo T (P ++ P) ℓ p := le_trans hmin_l (min_le_right _ _)
    rw [le_lcsufTwo_iff (by omega) (by omega)] at hlcsuf
    rw [le_lcpTwo_iff (by omega) (by omega)] at hlcp
    have hleft_sl : slice T (j - m) ℓ = slice (P ++ P) Δ p := by
      have h := hlcsuf.2.2
      have e1 : ℓ - (ℓ - (j - m)) = j - m := by omega
      have e2 : p - (ℓ - (j - m)) = Δ := by omega
      rwa [e1, e2] at h
    have hmid_sl : slice T ℓ (ℓ + Q.length) = slice (P ++ P) p (p + Q.length) :=
      hoccT.2.trans hoccP.2.symm
    have hright_sl : slice T (ℓ + Q.length) j = slice (P ++ P) (p + Q.length) (Δ + m) := by
      have h := hlcp.2.2
      have e1 : ℓ + Q.length + (j - (ℓ + Q.length)) = j := by omega
      have e2 : p + Q.length + (j - (ℓ + Q.length)) = Δ + m := by omega
      rwa [e1, e2] at h
    rw [rotate_eq_slice_append P (le_of_lt hΔ)]
    calc slice T (j - m) j
        = slice T (j - m) (ℓ + Q.length) ++ slice T (ℓ + Q.length) j :=
          (slice_append_slice T (by omega) hℓ2).symm
      _ = slice T (j - m) ℓ ++ slice T ℓ (ℓ + Q.length) ++ slice T (ℓ + Q.length) j := by
          rw [slice_append_slice T hℓ1 (Nat.le_add_right _ _)]
      _ = slice (P ++ P) Δ p ++ slice (P ++ P) p (p + Q.length) ++
            slice (P ++ P) (p + Q.length) (Δ + m) := by
          rw [hleft_sl, hmid_sl, hright_sl]
      _ = slice (P ++ P) Δ (p + Q.length) ++ slice (P ++ P) (p + Q.length) (Δ + m) := by
          rw [slice_append_slice (P ++ P) (by omega) (Nat.le_add_right _ _)]
      _ = slice (P ++ P) Δ (Δ + m) := slice_append_slice (P ++ P) (by omega) (by omega)

end CaseI

section CaseII

variable {α : Type u}

/-- A maximal arithmetic progression of occurrences of `Q` in `W` with step `ρ = minPeriod Q`
(`main.tex` line 686): starts at `l`, ends at `r = l + k * ρ`, every intermediate step is an
occurrence, and neither `l - ρ` (if `ρ ≤ l`) nor `r + ρ` is an occurrence of `Q` in `W`. -/
@[expose] def IsMaximalRhoAP (Q W : List α) (ρ l r : ℕ) : Prop :=
  0 < ρ ∧ l ≤ r ∧ ρ ∣ (r - l) ∧
  (∀ x ≤ r, l ≤ x → ρ ∣ (x - l) → OccursAt Q W x) ∧
  (ρ ≤ l → ¬ OccursAt Q W (l - ρ)) ∧
  ¬ OccursAt Q W (r + ρ)

/-- Helper: every occurrence `x` of `Q` in `W` (with `ρ = minPeriod Q > 0`) belongs to a unique
maximal `ρ`-AP `(l, r)` in `W`. -/
theorem exists_maximalRhoAP_containing [DecidableEq α] {Q W : List α} {x : ℕ}
    (hQ : Q ≠ []) (hx : OccursAt Q W x) :
    ∃ l r, IsMaximalRhoAP Q W (minPeriod Q) l r ∧
      l ≤ x ∧ x ≤ r ∧ minPeriod Q ∣ (x - l) := by
  set ρ := minPeriod Q
  have hρ_pos : 0 < ρ := minPeriod_pos hQ
  set sL := (Finset.range (x / ρ + 1)).filter fun k => ∀ m ≤ k, OccursAt Q W (x - m * ρ)
  have hsL_ne : sL.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      fun m hm => by rw [Nat.le_zero.mp hm, zero_mul, Nat.sub_zero]; exact hx⟩⟩
  set kL := sL.max' hsL_ne
  have hkL_mem := Finset.mem_filter.mp (Finset.max'_mem sL hsL_ne)
  have hkL_le : kL ≤ x / ρ := by
    have hlt : kL < x / ρ + 1 := Finset.mem_range.mp hkL_mem.1; omega
  have hkL_mul : kL * ρ ≤ x :=
    (Nat.mul_le_mul_right ρ hkL_le).trans (Nat.div_mul_le_self x ρ)
  set l := x - kL * ρ
  set sR := (Finset.range (W.length / ρ + 1)).filter fun k => ∀ m ≤ k, OccursAt Q W (x + m * ρ)
  have hsR_ne : sR.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      fun m hm => by rw [Nat.le_zero.mp hm, zero_mul, Nat.add_zero]; exact hx⟩⟩
  set kR := sR.max' hsR_ne
  have hkR_mem := Finset.mem_filter.mp (Finset.max'_mem sR hsR_ne)
  set r := x + kR * ρ
  have hdvd_rl : ρ ∣ (r - l) :=
    ⟨kL + kR, by rw [Nat.mul_add, Nat.mul_comm ρ kL, Nat.mul_comm ρ kR]; omega⟩
  refine ⟨l, r, ⟨hρ_pos, by omega, hdvd_rl, ?_, ?_, ?_⟩,
    by omega, by omega, ⟨kL, by rw [Nat.mul_comm]; omega⟩⟩
  · intro y hy2 hy1 hdvd
    obtain ⟨m, hm⟩ := hdvd
    rw [Nat.mul_comm] at hm
    by_cases hle_x : y ≤ x
    · have hm_le : m ≤ kL := by
        have : m * ρ ≤ kL * ρ := by omega
        exact Nat.le_of_mul_le_mul_right this hρ_pos
      have hyeq : y = x - (kL - m) * ρ := by
        have := Nat.sub_mul kL m ρ; omega
      rw [hyeq]
      exact hkL_mem.2 (kL - m) (by omega)
    · have hm_ge : kL ≤ m := by
        have : kL * ρ ≤ m * ρ := by omega
        exact Nat.le_of_mul_le_mul_right this hρ_pos
      have hm_le : m - kL ≤ kR := by
        have : (m - kL) * ρ ≤ kR * ρ := by rw [Nat.sub_mul]; omega
        exact Nat.le_of_mul_le_mul_right this hρ_pos
      have hyeq : y = x + (m - kL) * ρ := by rw [Nat.sub_mul]; omega
      rw [hyeq]
      exact hkR_mem.2 (m - kL) hm_le
  · intro hρl hocc
    have hkL1_le : kL + 1 ≤ x / ρ := (Nat.le_div_iff_mul_le hρ_pos).mpr
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hall : ∀ m ≤ kL + 1, OccursAt Q W (x - m * ρ) := by
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact hkL_mem.2 m (by omega)
      · have heq : x - (kL + 1) * ρ = l - ρ := by rw [Nat.add_mul, Nat.one_mul]; omega
        rwa [heq]
    have hle := Finset.le_max' sL (kL + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)
    omega
  · intro hocc
    have hr_bound : x + (kR + 1) * ρ ≤ W.length := by
      have := hocc.1; have := List.length_pos_iff.mpr hQ; rw [Nat.add_mul, Nat.one_mul]; omega
    have hkR1_le : kR + 1 ≤ W.length / ρ := (Nat.le_div_iff_mul_le hρ_pos).mpr (by omega)
    have hall : ∀ m ≤ kR + 1, OccursAt Q W (x + m * ρ) := by
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact hkR_mem.2 m (by omega)
      · have heq : x + (kR + 1) * ρ = r + ρ := by rw [Nat.add_mul, Nat.one_mul]; omega
        rwa [heq]
    have hle := Finset.le_max' sR (kR + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)
    omega

/-- **Case II separation lemma**: if `minPeriod Q ≤ |Q| / 4`, then any two distinct maximal
`ρ`-APs `(l₁, r₁)` and `(l₂, r₂)` with `l₁ < l₂` satisfy `r₁ + |Q| / 2 < l₂`. -/
theorem caseII_maximalRhoAP_sep [DecidableEq α] {Q W : List α}
    (hQ : Q ≠ []) (hcaseII : 4 * minPeriod Q ≤ Q.length)
    {l₁ r₁ l₂ r₂ : ℕ}
    (h1 : IsMaximalRhoAP Q W (minPeriod Q) l₁ r₁)
    (h2 : IsMaximalRhoAP Q W (minPeriod Q) l₂ r₂)
    (hlt : l₁ < l₂) :
    r₁ + Q.length / 2 < l₂ := by
  set ρ := minPeriod Q
  have hρ_pos : 0 < ρ := h1.1
  have hr₁_occ : OccursAt Q W r₁ := h1.2.2.2.1 r₁ le_rfl h1.2.1 h1.2.2.1
  have hl₂_occ : OccursAt Q W l₂ := h2.2.2.2.1 l₂ h2.2.1 le_rfl ⟨0, by simp⟩
  have hr₁_lt_l₂ : r₁ < l₂ := by
    by_contra hle
    set y := l₁ + ((l₂ - l₁) / ρ) * ρ
    have hy_le_l₂ : y ≤ l₂ := by
      have := Nat.div_mul_le_self (l₂ - l₁) ρ; omega
    have hy_occ : OccursAt Q W y := h1.2.2.2.1 y (by omega) (Nat.le_add_right _ _)
      ⟨(l₂ - l₁) / ρ, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
    have hy_diff : l₂ - y < ρ := by
      have hdm := Nat.div_add_mod (l₂ - l₁) ρ
      have hml := Nat.mod_lt (l₂ - l₁) hρ_pos
      rw [Nat.mul_comm] at hdm; omega
    rcases eq_or_lt_of_le hy_le_l₂ with hy_eq | hy_lt
    · have hm_pos : 0 < (l₂ - l₁) / ρ := by
        by_contra h0
        have h0' : (l₂ - l₁) / ρ = 0 := Nat.eq_zero_of_not_pos h0
        dsimp only [y] at hy_eq
        rw [h0', zero_mul, add_zero] at hy_eq
        omega
      have hρ_le_mul : ρ ≤ ((l₂ - l₁) / ρ) * ρ := by
        have := Nat.mul_le_mul_right ρ hm_pos; simpa using this
      have hprev : OccursAt Q W (l₂ - ρ) := by
        dsimp only [y] at hy_eq
        have hsub : l₂ - ρ = l₁ + ((l₂ - l₁) / ρ - 1) * ρ := by
          have := Nat.sub_mul ((l₂ - l₁) / ρ) 1 ρ; rw [Nat.one_mul] at this; omega
        rw [hsub]
        exact h1.2.2.2.1 _ (by omega) (Nat.le_add_right _ _)
          ⟨(l₂ - l₁) / ρ - 1, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
      exact h2.2.2.2.2.1 (by dsimp only [y] at hy_eq; omega) hprev
    · have hper := isPeriod_of_occursAt_lt hy_occ hl₂_occ hy_lt
      have := minPeriod_le_of_isPeriod hper
      omega
  by_contra hclose
  have hdiff_le : l₂ - r₁ ≤ Q.length / 2 := by omega
  have hper_d : IsPeriod Q (l₂ - r₁) := isPeriod_of_occursAt_lt hr₁_occ hl₂_occ hr₁_lt_l₂
  have hdvd : ρ ∣ (l₂ - r₁) := minPeriod_dvd_of_isPeriod_of_add_le hQ hper_d (by omega)
  have hnext : OccursAt Q W (r₁ + ρ) :=
    occursAt_of_isPeriod_between hr₁_occ hl₂_occ (isPeriod_minPeriod hQ) (le_of_lt hr₁_lt_l₂)
      (by omega) (r₁ + ρ) (Nat.le_add_right _ _) (by
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | k
        · simp at hk; omega
        · rw [Nat.mul_succ] at hk; omega)
      ⟨1, by omega⟩ hdvd
  exact h1.2.2.2.2.2 hnext

/-- **Case II count bound (`main.tex` line 701)**:
if `|P| ≥ 4`, `4 * minPeriod (patternPiece P i) ≤ (patternPiece P i).length`, and `|W| ≤ 2 |P|`,
then any finite set `S` of starting positions of maximal `ρ`-APs of `patternPiece P i` in `W`
satisfies `S.card ≤ 29` (`O(1)`). -/
theorem caseII_maximalRhoAPs_card_le [DecidableEq α] {P W : List α} (hm : 4 ≤ P.length)
    (hW : W.length ≤ 2 * P.length) (i : Fin 4)
    (hcaseII : 4 * minPeriod (patternPiece P i) ≤ (patternPiece P i).length)
    (S : Finset ℕ)
    (hS : ∀ l ∈ S, ∃ r ≤ W.length,
      IsMaximalRhoAP (patternPiece P i) W (minPeriod (patternPiece P i)) l r) :
    S.card ≤ 29 := by
  set Q := patternPiece P i
  set ρ := minPeriod Q
  have hQne : Q ≠ [] := patternPiece_ne_nil hm i
  have hQlo : P.length / 4 ≤ Q.length := (patternPiece_length_bounds P i).1
  have hQ4 : 4 ≤ Q.length := by have := minPeriod_pos hQne; omega
  have hhalf_pos : 0 < Q.length / 2 := by omega
  have hsep : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ < l₂ → Q.length / 2 < l₂ - l₁ := by
    intro l₁ hl₁ l₂ hl₂ hlt
    obtain ⟨r₁, _, hAP1⟩ := hS l₁ hl₁
    obtain ⟨r₂, _, hAP2⟩ := hS l₂ hl₂
    have := caseII_maximalRhoAP_sep hQne hcaseII hAP1 hAP2 hlt
    have := hAP1.2.1
    omega
  have hinj : Set.InjOn (· / (Q.length / 2)) (S : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ hdiv
    dsimp only at hdiv
    by_contra hne
    have h1 := Nat.div_add_mod l₁ (Q.length / 2)
    have h2 := Nat.div_add_mod l₂ (Q.length / 2)
    have hm1 := Nat.mod_lt l₁ hhalf_pos
    have hm2 := Nat.mod_lt l₂ hhalf_pos
    rw [hdiv] at h1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep l₁ hl₁ l₂ hl₂ hlt; omega
    · have := hsep l₂ hl₂ l₁ hl₁ hgt; omega
  have hsub : S.image (· / (Q.length / 2)) ⊆ Finset.range 29 := by
    intro b hb
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, _, hAP⟩ := hS l hl
    have hlocc : OccursAt Q W l := hAP.2.2.2.1 l hAP.2.1 le_rfl ⟨0, by simp⟩
    have hlt_W : l + Q.length ≤ W.length := hlocc.1
    have hm_le : P.length ≤ 7 * (P.length / 4) := by omega
    have hlt29 : l < 29 * (Q.length / 2) := by omega
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hhalf_pos).mpr hlt29)
  calc S.card = (S.image (· / (Q.length / 2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 29).card := Finset.card_le_card hsub
    _ = 29 := Finset.card_range 29

/-- Helper: every maximal `ρ`-AP `(l, r)` of `Q` in `W` induces period `ρ` on `W[l .. r + |Q|)`. -/
theorem isPeriod_of_isMaximalRhoAP [DecidableEq α] {Q W : List α} {l r : ℕ}
    (hQ : Q ≠ []) (hAP : IsMaximalRhoAP Q W (minPeriod Q) l r) :
    IsPeriod (slice W l (r + Q.length)) (minPeriod Q) := by
  set ρ := minPeriod Q
  have hρ_pos : 0 < ρ := hAP.1
  have hlr : l ≤ r := hAP.2.1
  have hperQ : IsPeriod Q ρ := isPeriod_minPeriod hQ
  have hr_occ : OccursAt Q W r := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
  refine ⟨hρ_pos, fun k hk => ?_⟩
  rw [slice_length W hr_occ.1] at hk
  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
  obtain ⟨q, hq⟩ := hAP.2.2.1
  have hq' : r - l = q * ρ := by rw [Nat.mul_comm] at hq; exact hq
  set t := min (k / ρ) q
  have ht_le : t ≤ q := min_le_right _ _
  have htr_le : t * ρ ≤ k :=
    (Nat.mul_le_mul_right ρ (min_le_left _ _)).trans (Nat.div_mul_le_self k ρ)
  have hocc_t : OccursAt Q W (l + t * ρ) :=
    hAP.2.2.2.1 (l + t * ρ) (by have := Nat.mul_le_mul_right ρ ht_le; omega) (Nat.le_add_right _ _)
      ⟨t, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
  by_cases htq : t < q
  · have ht_eq : t = k / ρ := by dsimp only [t] at htq ⊢; omega
    have hsub_lt : k - t * ρ < ρ := by
      have hdm := Nat.div_add_mod k ρ; have hml := Nat.mod_lt k hρ_pos
      rw [Nat.mul_comm, ← ht_eq] at hdm; omega
    have hocc_t1 : OccursAt Q W (l + (t + 1) * ρ) :=
      hAP.2.2.2.1 (l + (t + 1) * ρ)
        (by have := Nat.mul_le_mul_right ρ (show t + 1 ≤ q by omega); omega)
        (Nat.le_add_right _ _)
        ⟨t + 1, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
    have h1 := congrArg (fun u => u[k - t * ρ]?) hocc_t.2
    have h2 := congrArg (fun u => u[k - t * ρ]?) hocc_t1.2
    rw [slice_getElem?, ite_eq_left (by have := minPeriod_le_length Q; omega)] at h1 h2
    have e1 : l + t * ρ + (k - t * ρ) = l + k := by omega
    have e2 : l + (t + 1) * ρ + (k - t * ρ) = l + (k + ρ) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e1] at h1; rw [e2] at h2
    exact h1.trans h2.symm
  · have ht_eq : t = q := by omega
    have ht_mul : t * ρ = r - l := by rw [ht_eq, hq']
    have hsub_lt : k - t * ρ + ρ < Q.length := by omega
    have h1 := congrArg (fun u => u[k - t * ρ]?) hocc_t.2
    have h2 := congrArg (fun u => u[k - t * ρ + ρ]?) hocc_t.2
    rw [slice_getElem?, ite_eq_left (by omega)] at h1
    rw [slice_getElem?, ite_eq_left (by omega)] at h2
    have e1 : l + t * ρ + (k - t * ρ) = l + k := by omega
    have e2 : l + t * ρ + (k - t * ρ + ρ) = l + (k + ρ) := by omega
    rw [e1] at h1; rw [e2] at h2
    exact h1.trans ((hperQ.2 (k - t * ρ) hsub_lt).trans h2.symm)

/-- **Subcase II(a) endpoint alignment (`main.tex` lines 693–699)**:
suppose `slice T (j - m) j = P.rotate Δ`, `Q = patternPiece P i` has period `ρ = minPeriod Q`
with `4 * ρ ≤ |Q|`, `minPeriod (slice T (j - m) j) ≠ ρ`, and `Q` occurs in `T` at some `pos`
inside `[j - m, j - |Q|]`. Let `(l, r)` be the maximal `ρ`-AP of `Q` in `T` containing `pos`.
Then either:
1. `j - m ≤ l` and `(l, Δ + l - (j - m))` are BOTH first elements of maximal `ρ`-APs of `Q` in
   `T` and `P ++ P`, respectively; OR
2. `r + |Q| ≤ j` and `(r, Δ + r - (j - m))` are BOTH last elements of maximal `ρ`-APs of `Q` in
   `T` and `P ++ P`, respectively! -/
theorem caseIIa_endpoint_alignment [DecidableEq α] {P T : List α} {j Δ pos l r : ℕ} {i : Fin 4}
    (hm : 4 ≤ P.length) (hjm : P.length ≤ j) (hj : j ≤ T.length) (hΔ : Δ < P.length)
    (hrot : slice T (j - P.length) j = P.rotate Δ)
    (hcaseII : 4 * minPeriod (patternPiece P i) ≤ (patternPiece P i).length)
    (hnot_per : minPeriod (slice T (j - P.length) j) ≠ minPeriod (patternPiece P i))
    (hpos1 : j - P.length ≤ pos) (hpos2 : pos + (patternPiece P i).length ≤ j)
    (hAP : IsMaximalRhoAP (patternPiece P i) T (minPeriod (patternPiece P i)) l r)
    (hlp : l ≤ pos) (hpr : pos ≤ r) (hdvd : minPeriod (patternPiece P i) ∣ (pos - l)) :
    (j - P.length ≤ l ∧
      ∃ rP, IsMaximalRhoAP (patternPiece P i) (P ++ P) (minPeriod (patternPiece P i))
        (Δ + l - (j - P.length)) rP) ∨
    (r + (patternPiece P i).length ≤ j ∧
      ∃ lP, IsMaximalRhoAP (patternPiece P i) (P ++ P) (minPeriod (patternPiece P i))
        lP (Δ + r - (j - P.length))) := by
  set Q := patternPiece P i
  set ρ := minPeriod Q
  set m := P.length
  have hQne : Q ≠ [] := patternPiece_ne_nil hm i
  have hρ_pos : 0 < ρ := hAP.1
  have hperQ : IsPeriod Q ρ := isPeriod_minPeriod hQne
  have hrun_per : IsPeriod (slice T l (r + Q.length)) ρ := isPeriod_of_isMaximalRhoAP hQne hAP
  have hrot_sl : slice T (j - m) j = slice (P ++ P) Δ (Δ + m) := by
    rw [hrot, rotate_eq_slice_append P (le_of_lt hΔ)]
  have hT_eq_PP : ∀ k, j - m ≤ k → k < j → T[k]? = (P ++ P)[Δ + k - (j - m)]? := by
    intro k hk1 hk2
    have hget := congrArg (fun u => u[k - (j - m)]?) hrot_sl
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
    have e1 : j - m + (k - (j - m)) = k := by omega
    have e2 : Δ + (k - (j - m)) = Δ + k - (j - m) := by omega
    rwa [e1, e2] at hget
  have hnot_per_T : ¬ IsPeriod (slice T (j - m) j) ρ := by
    intro hper_T
    have hle_ρ : minPeriod (slice T (j - m) j) ≤ ρ := minPeriod_le_of_isPeriod hper_T
    have hpos_occ : OccursAt Q T pos := hAP.2.2.2.1 pos hpr hlp hdvd
    have hQ_sub : slice (slice T (j - m) j) (pos - (j - m)) (pos + Q.length - (j - m)) = Q := by
      have h1 : slice (slice T (j - m) j) (pos - (j - m)) (pos + Q.length - (j - m)) =
          slice T pos (pos + Q.length) := by
        rw [slice_slice T (by omega)]; congr 1 <;> omega
      rw [h1, hpos_occ.2]
    have hge_ρ : ρ ≤ minPeriod (slice T (j - m) j) := by
      have h1' := minPeriod_slice_le (T := slice T (j - m) j)
        (l := pos - (j - m)) (r := pos + Q.length - (j - m))
        (by rw [slice_length T hj]; omega)
      rwa [hQ_sub] at h1'
    exact hnot_per (le_antisymm hle_ρ hge_ρ)
  have hex_brk : ∃ b, j - m ≤ b ∧ b + ρ < j ∧ T[b]? ≠ T[b + ρ]? := by
    by_contra hall
    push Not at hall
    apply hnot_per_T
    refine ⟨hρ_pos, fun k hk => ?_⟩
    rw [slice_length T hj] at hk
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have e1 : j - m + (k + ρ) = (j - m + k) + ρ := by omega
    rw [e1]
    exact hall (j - m + k) (Nat.le_add_right _ _) (by omega)
  obtain ⟨b, hb1, hb2, hb_ne⟩ := hex_brk
  have hnot_mid : ¬ (l ≤ b ∧ b + ρ < r + Q.length) := by
    rintro ⟨h1, h2⟩
    have hr_occ := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
    have hstep := hrun_per.2 (b - l) (by rw [slice_length T hr_occ.1]; omega)
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hstep
    have e1 : l + (b - l) = b := by omega
    have e2 : l + (b - l + ρ) = b + ρ := by omega
    rw [e1, e2] at hstep
    exact hb_ne hstep
  by_cases hbl : b < l
  · left
    have hl_ge : j - m ≤ l := by omega
    have hl_occ : OccursAt Q T l := hAP.2.2.2.1 l hAP.2.1 le_rfl ⟨0, by simp⟩
    have hl_fit : l + Q.length ≤ j := by omega
    set pL := Δ + l - (j - m)
    have hpL_occ : OccursAt Q (P ++ P) pL :=
      (obs_duality hjm hj hΔ hrot hl_ge hl_fit).mp hl_occ
    obtain ⟨lP, rP, hAP_P, hlP_le, hrP_ge, hdvd_P⟩ := exists_maximalRhoAP_containing hQne hpL_occ
    have hno_prev : ρ ≤ pL → ¬ OccursAt Q (P ++ P) (pL - ρ) := by
      intro hρpL hprev
      by_cases hfar : j - m + ρ ≤ l
      · have hprevT : OccursAt Q T (l - ρ) :=
          (obs_duality hjm hj hΔ hrot (ℓ := l - ρ) (by omega) (by omega)).mpr
            (by rw [show Δ + (l - ρ) - (j - m) = pL - ρ by omega]; exact hprev)
        exact hAP.2.2.2.2.1 (by omega) hprevT
      · set bP := Δ + b - (j - m)
        have h1 := congrArg (fun u => u[bP - (pL - ρ)]?) hprev.2
        have h2 := congrArg (fun u => u[bP - (pL - ρ) + ρ]?) hprev.2
        rw [slice_getElem?, ite_eq_left (by omega)] at h1
        rw [slice_getElem?, ite_eq_left (by omega)] at h2
        have e1 : pL - ρ + (bP - (pL - ρ)) = bP := by omega
        have e2 : pL - ρ + (bP - (pL - ρ) + ρ) = bP + ρ := by omega
        rw [e1] at h1; rw [e2] at h2
        have hper_bP : (P ++ P)[bP]? = (P ++ P)[bP + ρ]? :=
          h1.trans ((hperQ.2 (bP - (pL - ρ)) (by omega)).trans h2.symm)
        have heq1 := hT_eq_PP b hb1 (by omega)
        have heq2 := hT_eq_PP (b + ρ) (by omega) hb2
        have e3 : Δ + (b + ρ) - (j - m) = bP + ρ := by omega
        rw [e3] at heq2
        exact hb_ne (heq1.trans (hper_bP.trans heq2.symm))
    have hlP_eq : lP = pL := by
      by_contra hne
      obtain ⟨k, hk⟩ := hdvd_P
      have hk' : pL - lP = k * ρ := by rw [Nat.mul_comm] at hk; exact hk
      rcases k with _ | k
      · simp at hk'; omega
      · rw [Nat.add_mul, Nat.one_mul] at hk'
        have hprev : OccursAt Q (P ++ P) (pL - ρ) := by
          have hsub : pL - ρ = lP + k * ρ := by omega
          rw [hsub]
          exact hAP_P.2.2.2.1 _ (by omega) (Nat.le_add_right _ _)
            ⟨k, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
        exact hno_prev (by omega) hprev
    subst hlP_eq
    exact ⟨hl_ge, rP, hAP_P⟩
  · right
    have hr_le : r + Q.length ≤ j := by omega
    have hr_occ : OccursAt Q T r := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
    set pR := Δ + r - (j - m)
    have hpR_occ : OccursAt Q (P ++ P) pR :=
      (obs_duality hjm hj hΔ hrot (by omega) hr_le).mp hr_occ
    obtain ⟨lP, rP, hAP_P, hlP_le, hrP_ge, hdvd_P⟩ := exists_maximalRhoAP_containing hQne hpR_occ
    have hno_next : ¬ OccursAt Q (P ++ P) (pR + ρ) := by
      intro hnext
      by_cases hfar : r + ρ + Q.length ≤ j
      · have hnextT : OccursAt Q T (r + ρ) :=
          (obs_duality hjm hj hΔ hrot (ℓ := r + ρ) (by omega) hfar).mpr
            (by rw [show Δ + (r + ρ) - (j - m) = pR + ρ by omega]; exact hnext)
        exact hAP.2.2.2.2.2 hnextT
      · set bP := Δ + b - (j - m)
        have h1 := congrArg (fun u => u[bP - (pR + ρ)]?) hnext.2
        have h2 := congrArg (fun u => u[bP - (pR + ρ) + ρ]?) hnext.2
        rw [slice_getElem?, ite_eq_left (by omega)] at h1
        rw [slice_getElem?, ite_eq_left (by omega)] at h2
        have e1 : pR + ρ + (bP - (pR + ρ)) = bP := by omega
        have e2 : pR + ρ + (bP - (pR + ρ) + ρ) = bP + ρ := by omega
        rw [e1] at h1; rw [e2] at h2
        have hper_bP : (P ++ P)[bP]? = (P ++ P)[bP + ρ]? :=
          h1.trans ((hperQ.2 (bP - (pR + ρ)) (by omega)).trans h2.symm)
        have heq1 := hT_eq_PP b hb1 (by omega)
        have heq2 := hT_eq_PP (b + ρ) (by omega) hb2
        have e3 : Δ + (b + ρ) - (j - m) = bP + ρ := by omega
        rw [e3] at heq2
        exact hb_ne (heq1.trans (hper_bP.trans heq2.symm))
    have hrP_eq : rP = pR := by
      by_contra hne
      obtain ⟨k1, hk1⟩ := hdvd_P
      obtain ⟨k2, hk2⟩ := hAP_P.2.2.1
      have hk1' : pR - lP = k1 * ρ := by rw [Nat.mul_comm] at hk1; exact hk1
      have hk2' : rP - lP = k2 * ρ := by rw [Nat.mul_comm] at hk2; exact hk2
      have hk_lt : k1 < k2 := by
        have hlt_mul : k1 * ρ < k2 * ρ := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      have hnext : OccursAt Q (P ++ P) (pR + ρ) := by
        have hsub : pR + ρ = lP + (k1 + 1) * ρ := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        exact hAP_P.2.2.2.1 _
          (by have := Nat.mul_le_mul_right ρ (show k1 + 1 ≤ k2 by omega); omega)
          (Nat.le_add_right _ _)
          ⟨k1 + 1, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
      exact hno_next hnext
    subst hrP_eq
    exact ⟨hr_le, lP, hAP_P⟩

/-- Infinite periodic string fragment `Q^∞[off .. off + m)` (`main.tex` line 709). -/
@[expose] def periodicWord (Q : List α) (hQ : 0 < Q.length) (off m : ℕ) : List α :=
  List.ofFn fun k : Fin m => Q[(off + k.1) % Q.length]'(Nat.mod_lt _ hQ)

theorem periodicWord_length (Q : List α) (hQ : 0 < Q.length) (off m : ℕ) :
    (periodicWord Q hQ off m).length = m :=
  List.length_ofFn

theorem periodicWord_getElem? (Q : List α) (hQ : 0 < Q.length) (off m k : ℕ) :
    (periodicWord Q hQ off m)[k]? =
      if k < m then Q[(off + k) % Q.length]? else none := by
  dsimp only [periodicWord]
  by_cases hk : k < m
  · rw [ite_eq_left hk, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk),
      List.getElem_ofFn, List.getElem?_eq_getElem (Nat.mod_lt _ hQ)]
  · rw [ite_eq_right hk, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]

/-- **Subcase II(b) residue-interval characterization (`main.tex` lines 708–711)**:
if `slice T (j - m) j` has period `ρ = minPeriod (patternPiece P i)` (`ρ ≤ |P_i|`) and contains
an occurrence of `patternPiece P i` at `ℓ ∈ [j - m, j - |P_i|]`, then `slice T (j - m) j` equals
`periodicWord Q_i hρ off m` where `Q_i = slice (patternPiece P i) 0 ρ` and
`off = (ρ - (ℓ - (j - m)) % ρ) % ρ`. Consequently, `IsRotationOcc P T (j - m)` holds iff
`off` belongs to the precomputed set
`{r < ρ | ∃ Δ < m, slice (P ++ P) Δ (Δ + m) = periodicWord Q_i hρ r m}`. -/
theorem caseIIb_residue_iff [DecidableEq α] {P T : List α} {j ℓ : ℕ} {i : Fin 4}
    (hm : 4 ≤ P.length) (hjm : P.length ≤ j) (hj : j ≤ T.length)
    (hℓ1 : j - P.length ≤ ℓ) (hℓ2 : ℓ + (patternPiece P i).length ≤ j)
    (hocc : OccursAt (patternPiece P i) T ℓ)
    (hper : IsPeriod (slice T (j - P.length) j) (minPeriod (patternPiece P i))) :
    let Q := patternPiece P i
    let ρ := minPeriod Q
    have hQne : Q ≠ [] := patternPiece_ne_nil hm i
    have hρ_pos : 0 < ρ := minPeriod_pos hQne
    have hρ_le : ρ ≤ Q.length := minPeriod_le_length Q
    let Qi := slice Q 0 ρ
    have hQi_pos : 0 < Qi.length := by rw [slice_length Q hρ_le]; omega
    let off := (ρ - (ℓ - (j - P.length)) % ρ) % ρ
    slice T (j - P.length) j = periodicWord Qi hQi_pos off P.length ∧
    (IsRotationOcc P T (j - P.length) ↔
      ∃ Δ < P.length, slice (P ++ P) Δ (Δ + P.length) = periodicWord Qi hQi_pos off P.length) := by
  set Q := patternPiece P i
  set ρ := minPeriod Q
  set m := P.length
  have hQne : Q ≠ [] := patternPiece_ne_nil hm i
  have hρ_pos : 0 < ρ := minPeriod_pos hQne
  have hρ_le : ρ ≤ Q.length := minPeriod_le_length Q
  set Qi := slice Q 0 ρ
  have hQi_len : Qi.length = ρ := by rw [slice_length Q hρ_le]; omega
  have hQi_pos : 0 < Qi.length := by omega
  set off := (ρ - (ℓ - (j - m)) % ρ) % ρ
  have heq : slice T (j - m) j = periodicWord Qi hQi_pos off m := by
    apply List.ext_getElem?
    intro k
    rw [slice_getElem?, periodicWord_getElem?]
    by_cases hk : k < m
    · rw [ite_eq_left (by omega), ite_eq_left hk]
      set r := (off + k) % Qi.length
      have hr_lt : r < ρ := by rw [← hQi_len]; exact Nat.mod_lt _ hQi_pos
      have hQi_get : Qi[r]? = Q[r]? := by
        dsimp only [Qi]; rw [slice_getElem?, ite_eq_left (by omega), Nat.zero_add]
      rw [hQi_get]
      have hQ_get : Q[r]? = T[ℓ + r]? := by
        have hget := congrArg (fun u => u[r]?) hocc.2
        rw [slice_getElem?, ite_eq_left (by omega)] at hget
        exact hget.symm
      rw [hQ_get]
      have hmod_eq : k % ρ = (ℓ - (j - m) + r) % ρ := by
        have hml := Nat.mod_lt (ℓ - (j - m)) hρ_pos
        have hr_eq : r = ((ρ - (ℓ - (j - m)) % ρ) + k) % ρ := by
          dsimp only [r, off]; rw [hQi_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        symm
        calc (ℓ - (j - m) + r) % ρ
            = ((ℓ - (j - m)) % ρ + r % ρ) % ρ := Nat.add_mod _ _ _
          _ = ((ℓ - (j - m)) % ρ + ((ρ - (ℓ - (j - m)) % ρ) + k) % ρ) % ρ := by
              rw [hr_eq, Nat.mod_mod]
          _ = ((ℓ - (j - m)) % ρ + ((ρ - (ℓ - (j - m)) % ρ) + k)) % ρ := by
              rw [Nat.add_mod ((ℓ - (j - m)) % ρ) ((ρ - (ℓ - (j - m)) % ρ) + k), Nat.mod_mod]
          _ = (ρ + k) % ρ := by congr 1; omega
          _ = k % ρ := Nat.add_mod_left ρ k
      have hstep := isPeriod_mod_eq hper (i := k) (j := ℓ - (j - m) + r)
        (by rw [slice_length T hj]; omega) (by rw [slice_length T hj]; omega) hmod_eq
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hstep
      have e1 : j - m + (ℓ - (j - m) + r) = ℓ + r := by omega
      rwa [e1] at hstep
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  refine ⟨heq, ?_⟩
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [isRotationOcc_iff_occursAt_append hPne]
  have e1 : j - m + m = j := by omega
  rw [e1, heq]
  exact ⟨fun ⟨_, Δ, hΔ, h⟩ => ⟨Δ, hΔ, h.symm⟩, fun ⟨Δ, hΔ, h⟩ => ⟨hj, Δ, hΔ, h.symm⟩⟩

end CaseII

end Papers.arxiv_2404_17502
