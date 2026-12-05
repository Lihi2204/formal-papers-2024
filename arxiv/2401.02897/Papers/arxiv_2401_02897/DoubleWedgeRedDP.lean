module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRedScan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Splitting-Line Dynamic Program (Section 7.1, Lemma 7.1)

This module proves **Lemma 7.1 (`lem_antipodal_optimal_segment`, `main.tex:893-895`)** of
*Robust Bichromatic Classification using Two Lines* (`arXiv:2401.02897`): given antipodal
outer-face boundary chains `P_j, Q_j` of `A(B*)` of total complexity `m_j` with `s_j` splitting
lines among `n` red lines, `antipodalOptimalSegmentM` computes an optimal segment with endpoints
on `P_j` and `Q_j` intersecting as few red lines as possible in `O(s_j² + m_j + n)` time via the
`O((s_j + 1)²)` dynamic program of `main.tex:912-918`.

## Main definitions

- `spltCount`, `redCrossCount`: exact splitting-line and total red-line crossing counts.
- `initSplitRowM`, `stepSplitRowM`, `scanRowBestM`, `dpRowsM`, `solveAntipodalDPM`:
  `O((s + 1)²)` splitting-line DP table and global minimizer.
- `antipodalOptimalSegmentM`: full `O(s² + m + n)` antipodal segment optimizer.

## Main results

- `redCrossCount_eq_splt_add_stab`: exact decomposition `redCrossCount = spltCount + stabScore`.
- `lem_antipodal_optimal_segment`: **Lemma 7.1 (`main.tex:893-895`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean
/-! ### Section 1: Sign Helpers and Splitting-Line Dynamic Program (`O(s²)`) -/

private lemma sign_mul_trans_red {a b c : ℝ}
    (h1 : (0 : ℝ) < a * b) (h2 : (0 : ℝ) < b * c) : (0 : ℝ) < a * c := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · have ha : a < 0 := by nlinarith
    have hc : c < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg ha hc
  · have ha : (0 : ℝ) < a := by nlinarith
    have hc : (0 : ℝ) < c := by nlinarith
    exact mul_pos ha hc

private lemma sign_mul_neg_of_pos_neg {a b c : ℝ}
    (h1 : (0 : ℝ) < a * b) (h2 : b * c < (0 : ℝ)) : a * c < (0 : ℝ) := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · have ha : a < 0 := by nlinarith
    have hc : (0 : ℝ) < c := by nlinarith
    exact mul_neg_of_neg_of_pos ha hc
  · have ha : (0 : ℝ) < a := by nlinarith
    have hc : c < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg ha hc

private lemma sign_mul_pos_of_neg_neg {a b c : ℝ}
    (h1 : a * b < (0 : ℝ)) (h2 : b * c < (0 : ℝ)) : (0 : ℝ) < a * c := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · have ha : (0 : ℝ) < a := by nlinarith
    have hc : (0 : ℝ) < c := by nlinarith
    exact mul_pos ha hc
  · have ha : a < 0 := by nlinarith
    have hc : c < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg ha hc

/-- Exact count of splitting lines for antipodal pair `j` strictly crossed by segment `p -- q`. -/
@[expose]
noncomputable def spltCount (Bstar Rstar : List (ℝ × ℝ)) (j : ℕ) (p q : ℝ × ℝ) : ℕ :=
  ((List.range Rstar.length).filter (fun k ↦
    let r := Rstar.getD k (0, 0)
    isSplitLine Bstar j r && decProp (lineSign r p * lineSign r q < 0))).length

/-- Exact count of all red lines in `Rstar` strictly crossed by segment `p -- q`. -/
@[expose]
noncomputable def redCrossCount (Rstar : List (ℝ × ℝ)) (p q : ℝ × ℝ) : ℕ :=
  ((List.range Rstar.length).filter (fun k ↦
    let r := Rstar.getD k (0, 0)
    decProp (lineSign r p * lineSign r q < 0))).length

/-- Filtered-range characterization of `redCrossCount`. -/
theorem redCrossCount_eq_filter_length (Rstar : List (ℝ × ℝ)) (p q : ℝ × ℝ) :
    redCrossCount Rstar p q =
      ((List.range Rstar.length).filter (fun k ↦
        let r := Rstar.getD k (0, 0)
        decProp (lineSign r p * lineSign r q < 0))).length := rfl

/-- Total red crossing count splits cleanly into splitting crossings + stabbing crossings via
`stab_identity`. -/
theorem redCrossCount_eq_splt_add_stab {Bstar Rstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {j : ℕ} (hj : j < Bstar.length)
    (hne : ∀ r ∈ Rstar, ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1)
    {p q : ℝ × ℝ} (hp : InClosedCell Bstar (sigmaLeft Bstar.length j) p)
    (hq : InClosedCell Bstar (sigmaRight Bstar.length j) q)
    (hp_nz : ∀ r ∈ Rstar, lineSign r p ≠ 0) (hq_nz : ∀ r ∈ Rstar, lineSign r q ≠ 0) :
    let stabTotal := Rstar.length - (Rstar.filter (isSplitLine Bstar j)).length
    chainStabScore Bstar Rstar j 1 p + chainStabScore Bstar Rstar j (-1) q ≤ stabTotal ∧
    redCrossCount Rstar p q = spltCount Bstar Rstar j p q +
      (stabTotal - chainStabScore Bstar Rstar j 1 p - chainStabScore Bstar Rstar j (-1) q) := by
  dsimp only
  have hstab := stab_identity hm hsort hj hne hp hq hp_nz hq_nz
  dsimp only at hstab
  have hR_eq : Rstar = (List.range Rstar.length).map (fun k ↦ Rstar.getD k (0, 0)) := by
    apply List.ext_getElem
    · simp
    · intro k hk _; simp only [List.getElem_map, List.getElem_range]
      exact (list_getD_eq Rstar k (0, 0) hk).symm
  have hpart : ∀ (l : List (ℝ × ℝ)) (p1 p2 : (ℝ × ℝ) → Bool),
      (l.filter p2).length =
      ((l.filter p1).filter p2).length + ((l.filter (fun x ↦ !p1 x)).filter p2).length := by
    intro l p1 p2
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      cases h1 : p1 x
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.filter_cons]
        cases h2 : p2 x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases h2 : p2 x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hpart_len : Rstar.length =
      (Rstar.filter (isSplitLine Bstar j)).length +
      (Rstar.filter (fun r ↦ !isSplitLine Bstar j r)).length := by
    have h := hpart Rstar (isSplitLine Bstar j) (fun _ ↦ true)
    simpa using h
  have hx_eq : chainStabScore Bstar Rstar j 1 p =
      ((Rstar.filter (fun r ↦ !isSplitLine Bstar j r)).filter
        (fun r ↦ decProp (stabOrient Bstar j r * lineSign r p < 0))).length := by
    rw [chainStabScore_eq_filter_length]
    congr 1; apply List.filter_congr; intro r _; simp
  have hy_eq : chainStabScore Bstar Rstar j (-1) q =
      ((Rstar.filter (fun r ↦ !isSplitLine Bstar j r)).filter
        (fun r ↦ decProp ((0 : ℝ) < stabOrient Bstar j r * lineSign r q))).length := by
    rw [chainStabScore_eq_filter_length]
    congr 1; apply List.filter_congr; intro r _
    have hiff : (-1 : ℝ) * stabOrient Bstar j r * lineSign r q < 0 ↔
        (0 : ℝ) < stabOrient Bstar j r * lineSign r q := by
      constructor <;> intro h <;> linarith
    by_cases h : (0 : ℝ) < stabOrient Bstar j r * lineSign r q
    · rw [(decProp_eq_true _).mpr (hiff.mpr h), (decProp_eq_true _).mpr h]
    · rw [(decProp_eq_false _).mpr (fun h' ↦ h (hiff.mp h')), (decProp_eq_false _).mpr h]
  have hred_eq : redCrossCount Rstar p q =
      (Rstar.filter (fun r ↦ decProp (lineSign r p * lineSign r q < 0))).length := by
    unfold redCrossCount
    conv_rhs => rw [hR_eq, List.filter_map, List.length_map]
    rfl
  have hsplt_eq : spltCount Bstar Rstar j p q =
      ((Rstar.filter (isSplitLine Bstar j)).filter
        (fun r ↦ decProp (lineSign r p * lineSign r q < 0))).length := by
    unfold spltCount
    conv_rhs => rw [hR_eq, List.filter_map, List.filter_map, List.length_map]
    simp [List.filter_filter, Bool.and_comm]
  have hdecomp := hpart Rstar (isSplitLine Bstar j)
    (fun r ↦ decProp (lineSign r p * lineSign r q < 0))
  omega

/-- Helper: `spltCount` is invariant when all splitting lines preserve strict signs at `p`
and `q`. -/
private lemma spltCount_congr {Bstar Rstar : List (ℝ × ℝ)} {j : ℕ} {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (hp : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      (0 : ℝ) < lineSign Rstar[k] p₁ * lineSign Rstar[k] p₂)
    (hq : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      (0 : ℝ) < lineSign Rstar[k] q₁ * lineSign Rstar[k] q₂) :
    spltCount Bstar Rstar j p₁ q₁ = spltCount Bstar Rstar j p₂ q₂ := by
  unfold spltCount
  congr 1
  apply List.filter_congr
  intro k hk
  have hk_lt : k < Rstar.length := List.mem_range.mp hk
  dsimp only
  rw [list_getD_eq Rstar k (0, 0) hk_lt]
  cases hs : isSplitLine Bstar j Rstar[k] with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    have hp_k := hp ⟨k, hk_lt⟩ hs; have hq_k := hq ⟨k, hk_lt⟩ hs
    simp only [Fin.getElem_fin] at hp_k hq_k
    have hiff : lineSign Rstar[k] p₁ * lineSign Rstar[k] q₁ < 0 ↔
        lineSign Rstar[k] p₂ * lineSign Rstar[k] q₂ < 0 := by
      constructor
      · intro h
        have h1 : lineSign Rstar[k] p₁ * lineSign Rstar[k] q₂ < 0 := by
          rw [mul_comm]
          exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact hq_k) (by rw [mul_comm]; exact h)
        exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact hp_k) h1
      · intro h
        have h1 : lineSign Rstar[k] p₂ * lineSign Rstar[k] q₁ < 0 := by
          rw [mul_comm]
          exact sign_mul_neg_of_pos_neg hq_k (by rw [mul_comm]; exact h)
        exact sign_mul_neg_of_pos_neg hp_k h1
    by_cases h1 : lineSign Rstar[k] p₁ * lineSign Rstar[k] q₁ < 0
    · rw [(decProp_eq_true _).mpr h1, (decProp_eq_true _).mpr (hiff.mp h1)]
    · rw [(decProp_eq_false _).mpr h1, (decProp_eq_false _).mpr (fun h ↦ h1 (hiff.mpr h))]

/-- Row-0 base case of the DP (`main.tex:914`): `spltCount Bstar Rstar j p0 qb = s - b`. -/
private lemma spltCount_row0 {Bstar Rstar : List (ℝ × ℝ)} {j : ℕ} {pA qA p0 : ℝ × ℝ}
    {pcsQ : List (ChainSubSeg × ℕ)} {spsQ : List ℕ}
    (hsps_len : spsQ.length = (Rstar.filter (isSplitLine Bstar j)).length)
    (hpcs_len : pcsQ.length = spsQ.length + 1)
    (hsps_nd : spsQ.Nodup)
    (hsps_mem : ∀ idx ∈ spsQ, ∃ h : idx < Rstar.length, isSplitLine Bstar j Rstar[idx] = true)
    (hopp_start : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      lineSign Rstar[k] pA * lineSign Rstar[k] qA < (0 : ℝ))
    (hp0_sign : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      (0 : ℝ) < lineSign Rstar[k] p0 * lineSign Rstar[k] pA)
    (hq0_sign : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      (0 : ℝ) < lineSign Rstar[k] (pcsQ[0]'(by omega)).1.mid * lineSign Rstar[k] qA)
    (hq_adj : ∀ (b : ℕ) (hb : b < spsQ.length),
      ∃ hlt : spsQ[b] < Rstar.length,
        lineSign Rstar[spsQ[b]] (pcsQ[b]'(by omega)).1.mid *
          lineSign Rstar[spsQ[b]] (pcsQ[b + 1]'(by omega)).1.mid < (0 : ℝ) ∧
        ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true → k.1 ≠ spsQ[b] →
          (0 : ℝ) < lineSign Rstar[k] (pcsQ[b]'(by omega)).1.mid *
              lineSign Rstar[k] (pcsQ[b + 1]'(by omega)).1.mid) :
    ∀ (b : ℕ) (hb : b ≤ spsQ.length),
      spltCount Bstar Rstar j p0 (pcsQ[b]'(by omega)).1.mid = spsQ.length - b := by
  -- Induction on `b`: track exact sign of every splitting line relative to `qA`.
  have hsign_q : ∀ (b : ℕ) (hb : b ≤ spsQ.length) (k : Fin Rstar.length),
      isSplitLine Bstar j Rstar[k] = true →
      (k.1 ∈ spsQ.take b →
        lineSign Rstar[k] (pcsQ[b]'(by omega)).1.mid * lineSign Rstar[k] qA < (0 : ℝ)) ∧
      (k.1 ∉ spsQ.take b →
        (0 : ℝ) < lineSign Rstar[k] (pcsQ[b]'(by omega)).1.mid * lineSign Rstar[k] qA) := by
    intro b
    induction b with
    | zero =>
      intro _ k hk
      refine ⟨fun h ↦ by simp at h, fun _ ↦ hq0_sign k hk⟩
    | succ b ih =>
      intro hb k hk
      obtain ⟨hprev_in, hprev_out⟩ := ih (by omega) k hk
      obtain ⟨hlt_b, hflip_b, hpres_b⟩ := hq_adj b (by omega)
      have htake_eq : spsQ.take (b + 1) = spsQ.take b ++ [spsQ[b]'(by omega)] :=
        List.take_add_one (l := spsQ) (i := b) ▸ by simp [show b < spsQ.length by omega]
      have hnot_in_prev : spsQ[b]'(by omega) ∉ spsQ.take b := by
        intro hmem
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        have hi_lt : i < b := by simp [List.length_take] at hi; omega
        rw [List.getElem_take] at hget
        have heq := (List.Nodup.getElem_inj_iff hsps_nd).mp hget
        omega
      constructor
      · intro hmem
        rw [htake_eq, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hin | heq
        · have hne : k.1 ≠ spsQ[b]'(by omega) := fun h ↦ hnot_in_prev (h ▸ hin)
          have hp := hpres_b k hk hne
          exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact hp) (hprev_in hin)
        · have hfe : k = ⟨spsQ[b]'(by omega), hlt_b⟩ := Fin.ext heq
          have hout := hprev_out (heq ▸ hnot_in_prev)
          rw [hfe] at hout ⊢
          simp only [Fin.getElem_fin] at hout ⊢
          rw [mul_comm]
          exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact hout) hflip_b
      · intro hnot
        rw [htake_eq, List.mem_append, List.mem_singleton, not_or] at hnot
        have hp := hpres_b k hk hnot.2
        exact sign_mul_trans_red (by rw [mul_comm]; exact hp) (hprev_out hnot.1)
  -- `spsQ` is a permutation of all splitting-line indices in `List.range Rstar.length`.
  set allS := (List.range Rstar.length).filter (fun k ↦ isSplitLine Bstar j (Rstar.getD k (0, 0)))
  have hallS_len : allS.length = spsQ.length := by
    rw [hsps_len]
    have hR_eq : Rstar = (List.range Rstar.length).map (fun k ↦ Rstar.getD k (0, 0)) := by
      apply List.ext_getElem
      · simp
      · intro k hk _; simp only [List.getElem_map, List.getElem_range]
        exact (list_getD_eq Rstar k (0, 0) hk).symm
    conv_rhs => rw [hR_eq, List.filter_map, List.length_map]
    rfl
  have hperm_all : allS.Perm spsQ := by
    have hsub : spsQ.toFinset ⊆ allS.toFinset := by
      intro idx hidx
      rw [List.mem_toFinset] at hidx ⊢
      obtain ⟨hlt, hsp⟩ := hsps_mem idx hidx
      rw [List.mem_filter, List.mem_range, list_getD_eq Rstar idx (0, 0) hlt]
      exact ⟨hlt, hsp⟩
    have hfeq : spsQ.toFinset = allS.toFinset := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hsps_nd,
        List.toFinset_card_of_nodup (List.nodup_range.filter _),
        hallS_len])
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hsps_nd]
    intro idx
    have he := Finset.ext_iff.mp hfeq idx
    rw [List.mem_toFinset, List.mem_toFinset] at he
    exact he.symm
  intro b hb
  unfold spltCount
  have hflt_eq : ((List.range Rstar.length).filter (fun k ↦
      let r := Rstar.getD k (0, 0)
      isSplitLine Bstar j r &&
        decProp (lineSign r p0 * lineSign r (pcsQ[b]'(by omega)).1.mid < 0))).Perm
      (spsQ.drop b) := by
    have hnd_drop : (spsQ.drop b).Nodup :=
      (List.nodup_append.mp (by rwa [List.take_append_drop])).2.1
    have hdisj_td : ∀ x ∈ spsQ.take b, ∀ y ∈ spsQ.drop b, x ≠ y :=
      (List.nodup_append.mp (by rwa [List.take_append_drop])).2.2
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd_drop]
    intro idx
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decProp_eq_true]
    constructor
    · rintro ⟨hlt, hsp, hcr⟩
      rw [list_getD_eq Rstar idx (0, 0) hlt] at hsp hcr
      have hin_all : idx ∈ allS := by
        rw [List.mem_filter, List.mem_range, list_getD_eq Rstar idx (0, 0) hlt]; exact ⟨hlt, hsp⟩
      have hin_sps : idx ∈ spsQ := hperm_all.mem_iff.mp hin_all
      rw [← List.take_append_drop b spsQ, List.mem_append] at hin_sps
      rcases hin_sps with htk | hdr
      · exfalso
        have h1 := (hsign_q b hb ⟨idx, hlt⟩ hsp).1 htk
        have h2 := hopp_start ⟨idx, hlt⟩ hsp
        have h3 := hp0_sign ⟨idx, hlt⟩ hsp
        simp only [Fin.getElem_fin] at h1 h2 h3
        have h4 : (0 : ℝ) < lineSign Rstar[idx]
          (pcsQ[b]'(by omega)).1.mid * lineSign Rstar[idx] pA :=
          sign_mul_pos_of_neg_neg h1 (by simpa [mul_comm] using h2)
        have h5 : (0 : ℝ) < lineSign Rstar[idx] p0 * lineSign Rstar[idx]
          (pcsQ[b]'(by omega)).1.mid :=
          sign_mul_trans_red h3 (by simpa [mul_comm] using h4)
        linarith
      · exact hdr
    · intro hdr
      have hin_sps : idx ∈ spsQ := by
        rw [← List.take_append_drop b spsQ]; exact List.mem_append_right _ hdr
      obtain ⟨hlt, hsp⟩ := hsps_mem idx hin_sps
      have hnot_tk : idx ∉ spsQ.take b := fun htk ↦ hdisj_td idx htk idx hdr rfl
      refine ⟨hlt, by rw [list_getD_eq Rstar idx (0, 0) hlt]; exact hsp, ?_⟩
      rw [list_getD_eq Rstar idx (0, 0) hlt]
      have h1 := (hsign_q b hb ⟨idx, hlt⟩ hsp).2 hnot_tk
      have h2 := hopp_start ⟨idx, hlt⟩ hsp
      have h3 := hp0_sign ⟨idx, hlt⟩ hsp
      simp only [Fin.getElem_fin] at h1 h2 h3
      have h4 : lineSign Rstar[idx] pA * lineSign Rstar[idx] (pcsQ[b]'(by omega)).1.mid < (0 : ℝ)
        := by
        rw [mul_comm]
        exact sign_mul_neg_of_pos_neg h1 (by rw [mul_comm]; exact h2)
      exact sign_mul_neg_of_pos_neg h3 h4
  rw [hflt_eq.length_eq, List.length_drop]

/-- Single-splitting-line flip identity for `spltCount` (`main.tex:915-916`). -/
private lemma spltCount_flip_one {Bstar Rstar : List (ℝ × ℝ)} {j rIdx : ℕ}
    (hr_lt : rIdx < Rstar.length) (hsp : isSplitLine Bstar j Rstar[rIdx] = true)
    {p₁ p₂ q : ℝ × ℝ}
    (hflip : lineSign Rstar[rIdx] p₁ * lineSign Rstar[rIdx] p₂ < (0 : ℝ))
    (hpres : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true → k.1 ≠ rIdx →
      (0 : ℝ) < lineSign Rstar[k] p₁ * lineSign Rstar[k] p₂)
    (hq_nz : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
      lineSign Rstar[k] q ≠ 0) :
    spltCount Bstar Rstar j p₂ q =
      if decProp (lineSign Rstar[rIdx] p₂ * lineSign Rstar[rIdx] q < 0) then
        spltCount Bstar Rstar j p₁ q + 1
      else
        spltCount Bstar Rstar j p₁ q - 1 := by
  let pred : (ℝ × ℝ) → ℕ → Bool := fun pt k ↦
    let r := Rstar.getD k (0, 0)
    isSplitLine Bstar j r && decProp (lineSign r pt * lineSign r q < 0)
  have hsplit : List.range Rstar.length =
      List.range rIdx ++ rIdx :: (List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk _
      simp only [List.getElem_range]
      by_cases h1 : k < rIdx
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : k = rIdx
        · simp [h2]
        · have hsub : k - (List.range rIdx).length = (k - rIdx - 1) + 1 := by simp; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  have hcongr_ne : ∀ (k : ℕ), k < Rstar.length → k ≠ rIdx → pred p₁ k = pred p₂ k := by
    intro k hk hne
    dsimp only [pred]
    rw [list_getD_eq Rstar k (0, 0) hk]
    cases hs : isSplitLine Bstar j Rstar[k] with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      have hpr := hpres ⟨k, hk⟩ hs hne
      simp only [Fin.getElem_fin] at hpr
      have hiff : lineSign Rstar[k] p₁ * lineSign Rstar[k] q < 0 ↔
          lineSign Rstar[k] p₂ * lineSign Rstar[k] q < 0 := by
        constructor
        · intro h; exact sign_mul_neg_of_pos_neg (by simpa [mul_comm] using hpr) h
        · intro h; exact sign_mul_neg_of_pos_neg hpr h
      by_cases h1 : lineSign Rstar[k] p₁ * lineSign Rstar[k] q < 0
      · rw [(decProp_eq_true _).mpr h1, (decProp_eq_true _).mpr (hiff.mp h1)]
      · rw [(decProp_eq_false _).mpr h1, (decProp_eq_false _).mpr (fun h ↦ h1 (hiff.mpr h))]
  have h1_eq : ((List.range rIdx).filter (pred p₁)).length =
      ((List.range rIdx).filter (pred p₂)).length := by
    congr 1; apply List.filter_congr; intro k hk
    have := List.mem_range.mp hk; exact hcongr_ne k (by omega) (by omega)
  have h2_eq : (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter
        (pred p₁)).length =
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred p₂)).length := by
    congr 1; apply List.filter_congr; intro k hk
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    have := List.mem_range.mp hm; exact hcongr_ne _ (by omega) (by omega)
  have hs1 : spltCount Bstar Rstar j p₁ q =
      ((List.range rIdx).filter (pred p₁)).length +
      (if pred p₁ rIdx then 1 else 0) +
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred p₁)).length := by
    change ((List.range Rstar.length).filter (pred p₁)).length = _
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
    cases hp : pred p₁ rIdx with
    | false => simp
    | true => simp; omega
  have hs2 : spltCount Bstar Rstar j p₂ q =
      ((List.range rIdx).filter (pred p₂)).length +
      (if pred p₂ rIdx then 1 else 0) +
      (((List.range (Rstar.length - rIdx - 1)).map (· + (rIdx + 1))).filter (pred p₂)).length := by
    change ((List.range Rstar.length).filter (pred p₂)).length = _
    rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
    cases hp : pred p₂ rIdx with
    | false => simp
    | true => simp; omega
  rw [hs1, hs2, h1_eq, h2_eq]
  have hp1_r : pred p₁ rIdx = decProp (lineSign Rstar[rIdx] p₁ * lineSign Rstar[rIdx] q < 0) := by
    dsimp only [pred]; rw [list_getD_eq Rstar rIdx (0, 0) hr_lt, hsp]; simp
  have hp2_r : pred p₂ rIdx = decProp (lineSign Rstar[rIdx] p₂ * lineSign Rstar[rIdx] q < 0) := by
    dsimp only [pred]; rw [list_getD_eq Rstar rIdx (0, 0) hr_lt, hsp]; simp
  rw [hp1_r, hp2_r]
  have hq0 : lineSign Rstar[rIdx] q ≠ 0 := hq_nz ⟨rIdx, hr_lt⟩ hsp
  have hp2_nz : lineSign Rstar[rIdx] p₂ ≠ 0 :=
    fun h ↦ by rw [h, mul_zero] at hflip; exact lt_irrefl _ hflip
  by_cases hcr : lineSign Rstar[rIdx] p₂ * lineSign Rstar[rIdx] q < 0
  · have hnc : ¬ lineSign Rstar[rIdx] p₁ * lineSign Rstar[rIdx] q < 0 := by
      have hpos := sign_mul_pos_of_neg_neg hflip hcr; linarith
    simp only [(decProp_eq_true _).mpr hcr, (decProp_eq_false _).mpr hnc, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · have hpos2 : (0 : ℝ) < lineSign Rstar[rIdx] p₂ * lineSign Rstar[rIdx] q :=
      lt_of_le_of_ne (not_lt.mp hcr) (mul_ne_zero hp2_nz hq0).symm
    have hcr1 : lineSign Rstar[rIdx] p₁ * lineSign Rstar[rIdx] q < 0 := by
      rw [mul_comm]
      exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact hpos2) (by rw [mul_comm]; exact hflip)
    simp only [(decProp_eq_false _).mpr hcr, (decProp_eq_true _).mpr hcr1, Bool.false_eq_true,
      ↓reduceIte]
    omega

/-- Builds the initial DP row `[s, s - 1, ..., 0]` in `s + 1` ticks. -/
def initSplitRowM : ℕ → TimeM ℕ (List ℕ)
  | 0 => do tick1; pure [0]
  | k + 1 => do
    tick1
    let tl ← initSplitRowM k
    pure ((k + 1) :: tl)

private lemma initSplitRowM_spec (s : ℕ) :
    let res := initSplitRowM s
    res.time = s + 1 ∧
    ∃ hlen : res.ret.length = s + 1,
      ∀ (b : ℕ) (hb : b ≤ s), res.ret[b]'(by omega) = s - b := by
  induction s with
  | zero =>
    simp only [initSplitRowM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_singleton]
    refine ⟨trivial, trivial, fun b hb ↦ by simp [Nat.eq_zero_of_le_zero hb]⟩
  | succ k ih =>
    dsimp only at ih ⊢
    simp only [initSplitRowM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
    obtain ⟨ht, hlen, hget⟩ := ih
    refine ⟨by omega, by omega, fun b hb ↦ ?_⟩
    cases b with
    | zero => simp
    | succ b' =>
      simp only [List.getElem_cons_succ]
      rw [hget b' (by omega)]; omega

/-- Computes the next DP row from row `a` to row `a + 1` in `|row|` ticks. -/
noncomputable def stepSplitRowM (r pNext : ℝ × ℝ) (pcsQ : Array (ChainSubSeg × ℕ)) :
    ℕ → List ℕ → TimeM ℕ (List ℕ)
  | _, [] => pure []
  | b, val :: rest => do
    tick1
    let q := (pcsQ.getD b (defaultSubSeg, 0)).1.mid
    let val' := if decProp (lineSign r pNext * lineSign r q < 0) then val + 1 else val - 1
    let tl ← stepSplitRowM r pNext pcsQ (b + 1) rest
    pure (val' :: tl)

private lemma stepSplitRowM_spec (r pNext : ℝ × ℝ) (pcsQ : Array (ChainSubSeg × ℕ))
    (b0 : ℕ) (row : List ℕ) :
    let res := stepSplitRowM r pNext pcsQ b0 row
    res.time = row.length ∧
    ∃ hlen : res.ret.length = row.length,
      ∀ (k : ℕ) (hk : k < row.length),
        let q := (pcsQ.getD (b0 + k) (defaultSubSeg, 0)).1.mid
        res.ret[k]'(by omega) =
          if decProp (lineSign r pNext * lineSign r q < 0) then row[k] + 1 else row[k] - 1 := by
  induction row generalizing b0 with
  | nil => simp [stepSplitRowM]
  | cons val rest ih =>
    dsimp only
    simp only [stepSplitRowM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
    obtain ⟨ht, hlen, hget⟩ := ih (b0 + 1)
    refine ⟨by omega, by omega, fun k hk ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have hidx : b0 + (k' + 1) = b0 + 1 + k' := by omega
      simpa only [hidx] using hget k' (by omega)

/-- Scans one DP row to find the minimum total crossing cost for piece `a` on `P_j`. -/
def scanRowBestM (segP : ChainSubSeg) (xP stabTotal : ℕ) (pcsQ : Array (ChainSubSeg × ℕ)) :
    ℕ → List ℕ → (ChainSubSeg × ChainSubSeg × ℕ) → TimeM ℕ (ChainSubSeg × ChainSubSeg × ℕ)
  | _, [], best => pure best
  | b, spltVal :: rest, best => do
    tick1
    let pcQ := pcsQ.getD b (defaultSubSeg, 0)
    let cost := spltVal + (stabTotal - xP - pcQ.2)
    let best' := if cost < best.2.2 then (segP, pcQ.1, cost) else best
    scanRowBestM segP xP stabTotal pcsQ (b + 1) rest best'

private lemma scanRowBestM_spec (segP : ChainSubSeg) (xP stabTotal : ℕ)
    (pcsQ : Array (ChainSubSeg × ℕ)) (b0 : ℕ) (row : List ℕ)
    (best : ChainSubSeg × ChainSubSeg × ℕ) :
    let res := scanRowBestM segP xP stabTotal pcsQ b0 row best
    res.time = row.length ∧
    res.ret.2.2 ≤ best.2.2 ∧
    (res.ret = best ∨ ∃ (k : ℕ) (hk : k < row.length),
      let pcQ := pcsQ.getD (b0 + k) (defaultSubSeg, 0)
      res.ret = (segP, pcQ.1, row[k] + (stabTotal - xP - pcQ.2))) ∧
    (∀ (k : ℕ) (hk : k < row.length),
      let pcQ := pcsQ.getD (b0 + k) (defaultSubSeg, 0)
      res.ret.2.2 ≤ row[k] + (stabTotal - xP - pcQ.2)) := by
  induction row generalizing b0 best with
  | nil => simp [scanRowBestM]
  | cons spltVal rest ih =>
    dsimp only
    simp only [scanRowBestM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.length_cons]
    set pcQ := pcsQ.getD b0 (defaultSubSeg, 0)
    set cost := spltVal + (stabTotal - xP - pcQ.2)
    set best' := if cost < best.2.2 then (segP, pcQ.1, cost) else best
    obtain ⟨ht, hle, hmem, hmin⟩ := ih (b0 + 1) best'
    have hbest'_le : best'.2.2 ≤ best.2.2 ∧ best'.2.2 ≤ cost := by
      dsimp only [best']; split_ifs <;> simp <;> omega
    refine ⟨by omega, le_trans hle hbest'_le.1, ?_, ?_⟩
    · rcases hmem with hEq | ⟨k, hk, hEq⟩
      · rw [hEq]
        dsimp only [best']; split_ifs
        · right; exact ⟨0, by simp, by simp [pcQ, cost]⟩
        · left; rfl
      · right
        refine ⟨k + 1, by omega, ?_⟩
        have hidx : b0 + (k + 1) = b0 + 1 + k := by omega
        simpa only [hidx, List.getElem_cons_succ] using hEq
    · intro k hk
      cases k with
      | zero => simpa [pcQ, cost] using le_trans hle hbest'_le.2
      | succ k' =>
        have hidx : b0 + (k' + 1) = b0 + 1 + k' := by omega
        simpa only [hidx, List.getElem_cons_succ] using hmin k' (by omega)

/-- Iterates through rows `a = 0, ..., s` of the splitting DP, taking `O((s + 1)²)` ticks. -/
noncomputable def dpRowsM (Rarr : Array (ℝ × ℝ)) (pcsP pcsQ : Array (ChainSubSeg × ℕ))
    (spsP : Array ℕ) (stabTotal : ℕ) :
    ℕ → ℕ → List ℕ → (ChainSubSeg × ChainSubSeg × ℕ) → TimeM ℕ (ChainSubSeg × ChainSubSeg × ℕ)
  | 0, a, row, best => do
    let pcP := pcsP.getD a (defaultSubSeg, 0)
    scanRowBestM pcP.1 pcP.2 stabTotal pcsQ 0 row best
  | rem + 1, a, row, best => do
    let pcP := pcsP.getD a (defaultSubSeg, 0)
    let best' ← scanRowBestM pcP.1 pcP.2 stabTotal pcsQ 0 row best
    let r := Rarr.getD (spsP.getD a 0) (0, 0)
    let pNext := (pcsP.getD (a + 1) (defaultSubSeg, 0)).1.mid
    let row' ← stepSplitRowM r pNext pcsQ 0 row
    dpRowsM Rarr pcsP pcsQ spsP stabTotal rem (a + 1) row' best'

/-- Full `O(s²)` dynamic program (`main.tex:912-922`) over the `(s + 1) × (s + 1)` grid of piece
representatives. -/
noncomputable def solveAntipodalDPM (Rarr : Array (ℝ × ℝ))
    (pcsP pcsQ : Array (ChainSubSeg × ℕ)) (spsP : Array ℕ) (s stabTotal : ℕ) :
    TimeM ℕ (ChainSubSeg × ChainSubSeg × ℕ) := do
  let row0 ← initSplitRowM s
  let initBest : ChainSubSeg × ChainSubSeg × ℕ :=
    ((pcsP.getD 0 (defaultSubSeg, 0)).1, (pcsQ.getD 0 (defaultSubSeg, 0)).1, s + stabTotal + 1)
  dpRowsM Rarr pcsP pcsQ spsP stabTotal s 0 row0 initBest

/-- Helper: converts a list to an array with explicit linear tick charge. -/
def listToArrayM {α : Type*} (xs : List α) : TimeM ℕ (Array α) := do
  TimeM.tick (xs.length + 1)
  pure xs.toArray

/-- Exact return value and time of `listToArrayM`. -/
theorem listToArrayM_spec {α : Type*} (xs : List α) :
    (listToArrayM xs).ret = xs.toArray ∧ (listToArrayM xs).time = xs.length + 1 := by
  simp [listToArrayM]

private lemma array_getD_toArray {α : Type*} (xs : List α) (i : ℕ) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  unfold Array.getD
  split_ifs with h
  · have hi : i < xs.length := by simpa using h
    rw [list_getD_eq xs i d hi]; simp
  · have hi : xs.length ≤ i := by simp at h; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-! ### Section 2: Lemma 7.1 (`antipodalOptimalSegmentM`) -/

/-- **Lemma 7.1 Algorithm (`main.tex:893-922`)**: computes an optimal dual segment `(p*, q*)` on the
antipodal inner boundary chains `(P_j, Q_j)` of `A(B*)` intersecting as few red lines of `R*` as
possible, in `O(s_j² + m_j + |R*|)` time. -/
noncomputable def antipodalOptimalSegmentM (Bstar Rstar : List (ℝ × ℝ)) (Rarr : Array (ℝ × ℝ))
    (arrB arrBR : Arrangement) (j : ℕ) : TimeM ℕ (((ℝ × ℝ) × (ℝ × ℝ)) × ℕ) := do
  let eL := arrB.leftWall.getD j 0
  let eR := arrB.rightWall.getD j 0
  let chainP ← extractInnerChainM arrB eL
  let chainQ ← extractInnerChainM arrB eR
  let (firstP, stepsP) ← walkChainSubSegsM arrB arrBR Bstar.length chainP
  let (firstQ, stepsQ) ← walkChainSubSegsM arrB arrBR Bstar.length chainQ
  let (pcsP, spsP) ← scanChainM Bstar Rstar Rarr j 1 firstP stepsP
  let (pcsQ, _) ← scanChainM Bstar Rstar Rarr j (-1) firstQ stepsQ
  let pcsPArr ← listToArrayM pcsP
  let spsPArr ← listToArrayM spsP
  let pcsQArr ← listToArrayM pcsQ
  let s := spsPArr.size
  let (bestP, bestQ, bestCost) ←
    solveAntipodalDPM Rarr pcsPArr pcsQArr spsPArr s (Rstar.length - s)
  pure (pickNonVertPair bestP bestQ, bestCost)

/-- **Lemma 7.1 (`lem_antipodal_optimal_segment`, `main.tex:893-895`)**: Given slope-sorted `B*`,
`R*`, and the two-layer arrangement `(arrB, arrBR)` for `B*` and `B* ++ R*`, for every antipodal
pair `j < B*.length` with `m_j = |fL j| + |fR j|` and `s_j` splitting lines,
`antipodalOptimalSegmentM` constructs `(p*, q*)` with `p*.1 ≠ q*.1` lying in the closed antipodal
faces `(sigmaLeft m j, sigmaRight m j)` that minimizes `redCrossCount Rstar p q` over all
`R*`-avoiding point pairs `(p, q)` on the inner chains `P_j × Q_j`, in `O(s_j² + m_j + |R*|)`
time. -/
theorem lem_antipodal_optimal_segment {Bstar Rstar : List (ℝ × ℝ)} {box : BoundingBox}
    {arrB arrBR : Arrangement} {σB : ℕ → (Fin Bstar.length → Bool)}
    (hinv : ArrInvWith Bstar box arrB σB) (hbox : box.Valid (Bstar ++ Rstar))
    (hgp : LinesGP (Bstar ++ Rstar)) (hm_pos : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    (href : MultiRefines Bstar Rstar arrB arrBR)
    {j : ℕ} (hj : j < Bstar.length) :
    let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
    let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
    let chainP := (extractInnerChainM arrB eL).ret
    let chainQ := (extractInnerChainM arrB eR).ret
    let fL := (getEdge arrB eL).face
    let fR := (getEdge arrB eR).face
    let mj := (arrB.faces.getD fL ⟨[]⟩).edges.length + (arrB.faces.getD fR ⟨[]⟩).edges.length
    let sj := (Rstar.filter (isSplitLine Bstar j)).length
    let res := antipodalOptimalSegmentM Bstar Rstar Rstar.toArray arrB arrBR j
    let pStar := res.ret.1.1
    let qStar := res.ret.1.2
    pStar.1 ≠ qStar.1 ∧
    closedBox box pStar ∧ InClosedCell Bstar (sigmaLeft Bstar.length j) pStar ∧
    closedBox box qStar ∧ InClosedCell Bstar (sigmaRight Bstar.length j) qStar ∧
    res.ret.2 = redCrossCount Rstar pStar qStar ∧
    (∀ e₁ ∈ chainP, ∀ u₁ : ℝ, (0 : ℝ) ≤ u₁ → u₁ ≤ 1 →
      ∀ e₂ ∈ chainQ, ∀ u₂ : ℝ, (0 : ℝ) ≤ u₂ → u₂ ≤ 1 →
      let p := segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁
      let q := segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂
      (∀ r ∈ Rstar, lineSign r p ≠ 0) → (∀ r ∈ Rstar, lineSign r q ≠ 0) →
      redCrossCount Rstar pStar qStar ≤ redCrossCount Rstar p q) ∧
    res.time ≤ 3 * sj * sj + 15 * mj + 25 * Rstar.length + 12 := by
  dsimp only
  have hboxB : box.Valid Bstar := BoundingBox.Valid.of_append_left hbox
  have hne_slopes : ∀ r ∈ Rstar, ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1 := by
    intro r hr i
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    have h := hgp.distinctSlopes ⟨Bstar.length + idx, by rw [List.length_append]; omega⟩
      ⟨i.1, by rw [List.length_append]; omega⟩ (by
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval; omega)
    simp only [Fin.getElem_fin, List.getElem_append_left i.2] at h
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h
    simpa using h
  have heL_eq : arrB.leftWall.getD j 0 = arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega) :=
    list_getD_eq _ _ _ (by rw [hinv.leftWall_len]; omega)
  have heR_eq : arrB.rightWall.getD j 0 = arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega) :=
    list_getD_eq _ _ _ (by rw [hinv.rightWall_len]; omega)
  set eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
  set eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
  have hchain := extractInnerChainM_antipodal_spec hinv hboxB hm_pos hsort hj
  dsimp only at hchain
  obtain ⟨hfL, hfR, hσL, hσR, hcP, htP_ex, hcQ, htQ_ex⟩ := hchain
  have hgetL : arrB.faces.getD (getEdge arrB eL).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eL).face]'hfL := by
    unfold Array.getD
    split_ifs with h
    · rfl
    · exact absurd hfL h
  have hgetR : arrB.faces.getD (getEdge arrB eR).face ⟨[]⟩ =
      arrB.faces[(getEdge arrB eR).face]'hfR := by
    unfold Array.getD
    split_ifs with h
    · rfl
    · exact absurd hfR h
  set chainP := (extractInnerChainM arrB eL).ret
  set chainQ := (extractInnerChainM arrB eR).ret
  have hwP := walkChainSubSegsM_spec hinv href hfL hcP
  have hwQ := walkChainSubSegsM_spec hinv href hfR hcQ
  dsimp only at hwP hwQ
  obtain ⟨hwP_t, hwP_l, hwP_ok, hwP_comp, hwP_cnt⟩ := hwP
  obtain ⟨hwQ_t, hwQ_l, hwQ_ok, hwQ_comp, hwQ_cnt⟩ := hwQ
  have hcrossP_le := chain_total_crossings_le hinv hboxB href hfL hcP.nodup
    (fun e he ↦ by have := hcP.sub_face e he; rwa [hgetL] at this)
  have hcrossQ_le := chain_total_crossings_le hinv hboxB href hfR hcQ.nodup
    (fun e he ↦ by have := hcQ.sub_face e he; rwa [hgetR] at this)
  have hchainP_le : chainP.length ≤ (arrB.faces[(getEdge arrB eL).face]'hfL).edges.length := by
    have hsub : chainP.toFinset ⊆ (arrB.faces[(getEdge arrB eL).face]'hfL).edges.toFinset := by
      intro e he; rw [List.mem_toFinset] at he ⊢
      have := hcP.sub_face e he; rwa [hgetL] at this
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hcP.nodup,
      List.toFinset_card_of_nodup (hinv.face_edges_nodup _ hfL)] at hc
  have hchainQ_le : chainQ.length ≤ (arrB.faces[(getEdge arrB eR).face]'hfR).edges.length := by
    have hsub : chainQ.toFinset ⊆ (arrB.faces[(getEdge arrB eR).face]'hfR).edges.toFinset := by
      intro e he; rw [List.mem_toFinset] at he ⊢
      have := hcQ.sub_face e he; rwa [hgetR] at this
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hcQ.nodup,
      List.toFinset_card_of_nodup (hinv.face_edges_nodup _ hfR)] at hc
  -- Splitting lines cross both `P_j` and `Q_j` once, with opposite signs at `pA` and `qA`.
  have hsplit_u : ∀ rIdx : Fin Rstar.length, isSplitLine Bstar j Rstar[rIdx] = true →
      lineSign Rstar[rIdx] (-box.M, affEval Bstar[j] (-box.M)) *
        lineSign Rstar[rIdx] (box.M, affEval Bstar[j] box.M) < (0 : ℝ) ∧
      ((walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2.filter
        (fun st ↦ st.1 == some rIdx.1)).length = 1 ∧
      ((walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2.filter
        (fun st ↦ st.1 == some rIdx.1)).length = 1 := by
    intro rIdx hsp
    have havL : ∀ e ∈ (arrB.faces.getD (getEdge arrB eL).face ⟨[]⟩).edges,
        lineSign Rstar[rIdx] (getEdge arrB e).pStart ≠ 0 ∧
        lineSign Rstar[rIdx] (getEdge arrB e).pEnd ≠ 0 := by
      intro e he; rw [hgetL] at he
      have hw := walkSubChainM_spec href (hinv.face_edges_lt _ hfL e he)
      exact ⟨(hw.2.2.2.2 rIdx).1, (hw.2.2.2.2 rIdx).2.1⟩
    have havR : ∀ e ∈ (arrB.faces.getD (getEdge arrB eR).face ⟨[]⟩).edges,
        lineSign Rstar[rIdx] (getEdge arrB e).pStart ≠ 0 ∧
        lineSign Rstar[rIdx] (getEdge arrB e).pEnd ≠ 0 := by
      intro e he; rw [hgetR] at he
      have hw := walkSubChainM_spec href (hinv.face_edges_lt _ hfR e he)
      exact ⟨(hw.2.2.2.2 rIdx).1, (hw.2.2.2.2 rIdx).2.1⟩
    have hu := splitLine_crosses_inner_chain_unique hinv hbox hm_pos hsort hj hsp havL havR
    dsimp only at hu
    refine ⟨hu.1, ?_, ?_⟩
    · rw [hwP_cnt rIdx]; exact hu.2.2.2.1
    · rw [hwQ_cnt rIdx]; exact hu.2.2.2.2
  have hscP := scanChainM_spec (Or.inl rfl) hwP_ok (fun rIdx hsp ↦ (hsplit_u rIdx hsp).2.1)
  have hscQ := scanChainM_spec (Or.inr rfl) hwQ_ok (fun rIdx hsp ↦ (hsplit_u rIdx hsp).2.2)
  dsimp only at hscP hscQ
  obtain ⟨hscP_t, hspsP_len, hpcsP_len, hspsP_nd, hspsP_mem, hpcsP_ok, hp0_s, hp_adj, hp_opt⟩ :=
    hscP
  obtain ⟨hscQ_t, hspsQ_len, hpcsQ_len, hspsQ_nd, hspsQ_mem, hpcsQ_ok, hq0_s, hq_adj, hq_opt⟩ :=
    hscQ
  set pcsP := (scanChainM Bstar Rstar Rstar.toArray j 1
    (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.1
    (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2).ret.1
  set spsP := (scanChainM Bstar Rstar Rstar.toArray j 1
    (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.1
    (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2).ret.2
  set pcsQ := (scanChainM Bstar Rstar Rstar.toArray j (-1)
    (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.1
    (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2).ret.1
  set spsQ := (scanChainM Bstar Rstar Rstar.toArray j (-1)
    (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.1
    (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2).ret.2
  set sj := (Rstar.filter (isSplitLine Bstar j)).length
  set stabTotal := Rstar.length - sj
  -- Unfold `antipodalOptimalSegmentM`.
  unfold antipodalOptimalSegmentM
  simp only [heL_eq, heR_eq, listToArrayM, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure,
    TimeM.time_pure, TimeM.time_tick, add_zero, List.size_toArray]
  -- Exact DP invariant by induction on `rem`.
  have hdp_row_inv : ∀ (rem a : ℕ) (hsum : a + rem = spsP.length) (row : List ℕ)
      (hrow_len : row.length = spsP.length + 1)
      (hrow_val : ∀ (b : ℕ) (hb : b ≤ spsP.length),
        row[b]'(by omega) =
          spltCount Bstar Rstar j (pcsP[a]'(by omega)).1.mid (pcsQ[b]'(by omega)).1.mid)
      (best : ChainSubSeg × ChainSubSeg × ℕ),
      let res := dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray stabTotal
        rem a row best
      res.time = (rem + 1) * (spsP.length + 1) + rem * (spsP.length + 1) ∧
      res.ret.2.2 ≤ best.2.2 ∧
      (res.ret = best ∨ ∃ (a' b' : ℕ) (ha' : a' < pcsP.length) (hb' : b' < pcsQ.length),
        res.ret = ((pcsP[a']'ha').1, (pcsQ[b']'hb').1,
          redCrossCount Rstar (pcsP[a']'ha').1.mid (pcsQ[b']'hb').1.mid)) ∧
      (∀ (a' b' : ℕ) (ha0 : a ≤ a') (ha' : a' ≤ spsP.length) (hb' : b' ≤ spsP.length),
        res.ret.2.2 ≤ redCrossCount Rstar (pcsP[a']'(by omega)).1.mid
          (pcsQ[b']'(by omega)).1.mid) := by
    have hcost_eq : ∀ (a' b' : ℕ) (ha' : a' < pcsP.length) (hb' : b' < pcsQ.length),
        spltCount Bstar Rstar j (pcsP[a']'ha').1.mid (pcsQ[b']'hb').1.mid +
          (stabTotal - (pcsP[a']'ha').2 - (pcsQ[b']'hb').2) =
        redCrossCount Rstar (pcsP[a']'ha').1.mid (pcsQ[b']'hb').1.mid := by
      intro a' b' ha' hb'
      have hp_ok := hpcsP_ok _ (List.getElem_mem ha')
      have hq_ok := hpcsQ_ok _ (List.getElem_mem hb')
      have hpm := hp_ok.1.mid_ok; have hqm := hq_ok.1.mid_ok
      rw [hσL] at hpm; rw [hσR] at hqm
      have hrc := redCrossCount_eq_splt_add_stab hm_pos hsort hj hne_slopes hpm.2.1 hqm.2.1
        hpm.2.2 hqm.2.2
      rw [hp_ok.2, hq_ok.2]; exact hrc.2.symm
    intro rem
    induction rem with
    | zero =>
      intro a hsum row hrow_len hrow_val best
      dsimp only
      unfold dpRowsM
      dsimp only
      have hsc := scanRowBestM_spec (pcsP.toArray.getD a (defaultSubSeg, 0)).1
        (pcsP.toArray.getD a (defaultSubSeg, 0)).2 stabTotal pcsQ.toArray 0 row best
      dsimp only at hsc
      obtain ⟨ht, hle, hmem, hmin⟩ := hsc
      have hpcP_a : pcsP.toArray.getD a (defaultSubSeg, 0) = pcsP[a]'(by omega) := by
        rw [array_getD_toArray, list_getD_eq pcsP a _ (by omega)]
      refine ⟨by omega, hle, ?_, ?_⟩
      · rcases hmem with hEq | ⟨k, hk, hEq⟩
        · exact Or.inl hEq
        · right
          have hk' : k ≤ spsP.length := by omega
          have hpcQ_k : pcsQ.toArray.getD (0 + k) (defaultSubSeg, 0) = pcsQ[k]'(by omega) := by
            rw [zero_add, array_getD_toArray, list_getD_eq pcsQ k _ (by omega)]
          refine ⟨a, k, by omega, by omega, ?_⟩
          rw [hEq, hpcP_a, hpcQ_k, hrow_val k hk', hcost_eq a k (by omega) (by omega)]
      · intro a' b' ha0 ha' hb'
        have ha_eq : a' = a := by omega
        subst ha_eq
        have hm := hmin b' (by omega)
        have hpcQ_b : pcsQ.toArray.getD (0 + b') (defaultSubSeg, 0) = pcsQ[b']'(by omega) := by
          rw [zero_add, array_getD_toArray, list_getD_eq pcsQ b' _ (by omega)]
        rw [hpcP_a, hpcQ_b, hrow_val b' hb', hcost_eq a' b' (by omega) (by omega)] at hm
        rw [hpcP_a]; exact hm
    | succ rem ih =>
      intro a hsum row hrow_len hrow_val best
      dsimp only
      unfold dpRowsM
      simp only [TimeM.ret_bind, TimeM.time_bind]
      have hsc := scanRowBestM_spec (pcsP.toArray.getD a (defaultSubSeg, 0)).1
        (pcsP.toArray.getD a (defaultSubSeg, 0)).2 stabTotal pcsQ.toArray 0 row best
      dsimp only at hsc
      obtain ⟨ht_sc, hle_sc, hmem_sc, hmin_sc⟩ := hsc
      have hpcP_a : pcsP.toArray.getD a (defaultSubSeg, 0) = pcsP[a]'(by omega) := by
        rw [array_getD_toArray, list_getD_eq pcsP a _ (by omega)]
      have hpcP_n : pcsP.toArray.getD (a + 1) (defaultSubSeg, 0) = pcsP[a + 1]'(by omega) := by
        rw [array_getD_toArray, list_getD_eq pcsP (a + 1) _ (by omega)]
      have hsps_a : spsP.toArray.getD a 0 = spsP[a]'(by omega) := by
        rw [array_getD_toArray, list_getD_eq spsP a 0 (by omega)]
      obtain ⟨hlt_r, hflip_r, hpres_r⟩ := hp_adj a (by omega)
      have hR_a : Rstar.toArray.getD (spsP.toArray.getD a 0) (0, 0) =
        Rstar[spsP[a]'(by omega)] := by
        rw [hsps_a, array_getD_toArray, list_getD_eq Rstar _ (0, 0) hlt_r]
      have hst := stepSplitRowM_spec (Rstar.toArray.getD (spsP.toArray.getD a 0) (0, 0))
        (pcsP.toArray.getD (a + 1) (defaultSubSeg, 0)).1.mid pcsQ.toArray 0 row
      dsimp only at hst
      obtain ⟨ht_st, hlen_st, hget_st⟩ := hst
      have hrow'_val : ∀ (b : ℕ) (hb : b ≤ spsP.length),
          (stepSplitRowM (Rstar.toArray.getD (spsP.toArray.getD a 0) (0, 0))
            (pcsP.toArray.getD (a +
              1) (defaultSubSeg, 0)).1.mid pcsQ.toArray 0 row).ret[b]'(by omega) =
          spltCount Bstar Rstar j (pcsP[a + 1]'(by omega)).1.mid (pcsQ[b]'(by omega)).1.mid := by
        intro b hb
        have hg := hget_st b (by omega)
        have hpcQ_b : pcsQ.toArray.getD (0 + b) (defaultSubSeg, 0) = pcsQ[b]'(by omega) := by
          rw [zero_add, array_getD_toArray, list_getD_eq pcsQ b _ (by omega)]
        rw [hg, hR_a, hpcP_n, hpcQ_b, hrow_val b hb]
        have hsp_r : isSplitLine Bstar j Rstar[spsP[a]'(by omega)] = true := by
          obtain ⟨_, hsp⟩ := hspsP_mem (spsP[a]'(by omega)) (List.getElem_mem (by omega))
          exact hsp
        have hq_nz : ∀ k : Fin Rstar.length, isSplitLine Bstar j Rstar[k] = true →
            lineSign Rstar[k] (pcsQ[b]'(by omega)).1.mid ≠ 0 := fun k _ ↦
          (hpcsQ_ok _ (List.getElem_mem (by omega))).1.mid_ok.2.2 Rstar[k] (List.getElem_mem k.2)
        exact (spltCount_flip_one hlt_r hsp_r hflip_r hpres_r hq_nz).symm
      set best' := (scanRowBestM (pcsP.toArray.getD a (defaultSubSeg, 0)).1
        (pcsP.toArray.getD a (defaultSubSeg, 0)).2 stabTotal pcsQ.toArray 0 row best).ret
      have hrec := ih (a + 1) (by omega) _ (by omega) hrow'_val best'
      dsimp only at hrec
      obtain ⟨ht_rec, hle_rec, hmem_rec, hmin_rec⟩ := hrec
      refine ⟨by rw [ht_sc, ht_st, ht_rec, hrow_len]; ring, le_trans hle_rec hle_sc, ?_, ?_⟩
      · rcases hmem_rec with hEq | hex
        · rw [hEq]
          rcases hmem_sc with hEq2 | ⟨k, hk, hEq2⟩
          · exact Or.inl hEq2
          · right
            have hpcQ_k : pcsQ.toArray.getD (0 + k) (defaultSubSeg, 0) = pcsQ[k]'(by omega) := by
              rw [zero_add, array_getD_toArray, list_getD_eq pcsQ k _ (by omega)]
            refine ⟨a, k, by omega, by omega, ?_⟩
            rw [hEq2, hpcP_a, hpcQ_k, hrow_val k (by omega), hcost_eq a k (by omega) (by omega)]
        · exact Or.inr hex
      · intro a' b' ha0 ha' hb'
        rcases eq_or_lt_of_le ha0 with rfl | hgt
        · have hm := hmin_sc b' (by omega)
          have hpcQ_b : pcsQ.toArray.getD (0 + b') (defaultSubSeg, 0) = pcsQ[b']'(by omega) := by
            rw [zero_add, array_getD_toArray, list_getD_eq pcsQ b' _ (by omega)]
          rw [hpcP_a, hpcQ_b, hrow_val b' hb', hcost_eq a b' (by omega) (by omega)] at hm
          exact le_trans hle_rec hm
        · exact hmin_rec a' b' (by omega) ha' hb'
  -- Apply `hdp_row_inv` at `(spsP.length, 0, row0, initBest)`.
  unfold solveAntipodalDPM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  have hr0 := initSplitRowM_spec spsP.length
  dsimp only at hr0
  obtain ⟨hr0_t, hr0_len, hr0_get⟩ := hr0
  have hrow0_val : ∀ (b : ℕ) (hb : b ≤ spsP.length),
      (initSplitRowM spsP.length).ret[b]'(by omega) =
        spltCount Bstar Rstar j (pcsP[0]'(by omega)).1.mid (pcsQ[b]'(by omega)).1.mid := by
    intro b hb
    rw [hr0_get b hb]
    have h := spltCount_row0 hspsQ_len hpcsQ_len hspsQ_nd hspsQ_mem
      (fun k hk ↦ (hsplit_u k hk).1) hp0_s hq0_s hq_adj b (by omega)
    rw [h, hspsQ_len, hspsP_len]
  set initBest : ChainSubSeg × ChainSubSeg × ℕ :=
    ((pcsP.toArray.getD 0 (defaultSubSeg, 0)).1, (pcsQ.toArray.getD 0 (defaultSubSeg, 0)).1,
      spsP.length + (Rstar.length - spsP.length) + 1)
  have hstab_eq : Rstar.length - spsP.length = stabTotal := by rw [hspsP_len]
  have hdp := hdp_row_inv spsP.length 0 (by omega) (initSplitRowM spsP.length).ret hr0_len hrow0_val
    initBest
  dsimp only at hdp
  rw [← hstab_eq] at hdp
  obtain ⟨hdp_t, _, hdp_mem, hdp_min⟩ := hdp
  set dpRes := (dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray
    (Rstar.length - spsP.length) spsP.length 0 (initSplitRowM spsP.length).ret initBest).ret
  -- `dpRes` cannot stay at `initBest` because `(0, 0)` has cost `≤ Rstar.length < initBest.2.2`.
  have hle_00 := hdp_min 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _)
  have hrc00_le : redCrossCount Rstar (pcsP[0]'(by omega)).1.mid (pcsQ[0]'(by omega)).1.mid ≤
      Rstar.length := by
    unfold redCrossCount
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hsps_le_R : spsP.length ≤ Rstar.length := by
    rw [hspsP_len]; exact List.length_filter_le _ _
  have hdp_ex : ∃ (aStar bStar : ℕ) (ha : aStar < pcsP.length) (hb : bStar < pcsQ.length),
      dpRes = ((pcsP[aStar]'ha).1, (pcsQ[bStar]'hb).1,
        redCrossCount Rstar (pcsP[aStar]'ha).1.mid (pcsQ[bStar]'hb).1.mid) := by
    rcases hdp_mem with hEq | hex
    · exfalso
      have h1 : dpRes.2.2 = spsP.length + (Rstar.length - spsP.length) + 1 :=
        congrArg (fun x ↦ x.2.2) hEq
      omega
    · exact hex
  obtain ⟨aStar, bStar, haStar, hbStar, hdp_eq⟩ := hdp_ex
  have hP_ok := (hpcsP_ok _ (List.getElem_mem haStar)).1
  have hQ_ok := (hpcsQ_ok _ (List.getElem_mem hbStar)).1
  rw [hσL] at hP_ok; rw [hσR] at hQ_ok
  have hpick := pickNonVertPair_spec hP_ok hQ_ok
  dsimp only at hpick
  have hdp1 : dpRes.1 = (pcsP[aStar]'haStar).1 := congrArg Prod.fst hdp_eq
  have hdp21 : dpRes.2.1 = (pcsQ[bStar]'hbStar).1 := congrArg (fun x ↦ x.2.1) hdp_eq
  have hdp22 : dpRes.2.2 =
      redCrossCount Rstar (pcsP[aStar]'haStar).1.mid (pcsQ[bStar]'hbStar).1.mid :=
    congrArg (fun x ↦ x.2.2) hdp_eq
  have hrc_pick : redCrossCount Rstar (pickNonVertPair dpRes.1 dpRes.2.1).1
      (pickNonVertPair dpRes.1 dpRes.2.1).2 =
      redCrossCount Rstar (pcsP[aStar]'haStar).1.mid (pcsQ[bStar]'hbStar).1.mid := by
    rw [hdp1, hdp21]
    unfold redCrossCount
    congr 1; apply List.filter_congr
    intro k hk
    have hk_lt : k < Rstar.length := List.mem_range.mp hk
    dsimp only; rw [list_getD_eq Rstar k (0, 0) hk_lt]
    have hiff := (hpick.2.2.2.2.2 Rstar[k] (List.getElem_mem hk_lt)).2
    by_cases h1 : lineSign Rstar[k]
      (pickNonVertPair (pcsP[aStar]'haStar).1 (pcsQ[bStar]'hbStar).1).1 *
        lineSign Rstar[k] (pickNonVertPair (pcsP[aStar]'haStar).1 (pcsQ[bStar]'hbStar).1).2 < 0
    · rw [(decProp_eq_true _).mpr h1, (decProp_eq_true _).mpr (hiff.mp h1)]
    · rw [(decProp_eq_false _).mpr h1, (decProp_eq_false _).mpr (fun h ↦ h1 (hiff.mpr h))]
  refine ⟨by rw [hdp1, hdp21]; exact hpick.1,
    by rw [hdp1, hdp21]; exact hpick.2.1,
    by rw [hdp1, hdp21]; exact hpick.2.2.1,
    by rw [hdp1, hdp21]; exact hpick.2.2.2.1,
    by rw [hdp1, hdp21]; exact hpick.2.2.2.2.1,
    by rw [hdp22, hrc_pick], ?_, ?_⟩
  · -- Optimality over all `R*`-avoiding `(p, q)` on `chainP × chainQ`.
    intro e₁ he₁ u₁ hu₁0 hu₁1 e₂ he₂ u₂ hu₂0 hu₂1 hp_av hq_av
    obtain ⟨sP, hsP_mem, hsP_sign⟩ := hwP_comp e₁ he₁ u₁ hu₁0 hu₁1 hp_av
    obtain ⟨sQ, hsQ_mem, hsQ_sign⟩ := hwQ_comp e₂ he₂ u₂ hu₂0 hu₂1 hq_av
    obtain ⟨a, ha, ha_splt, ha_stab⟩ := hp_opt sP hsP_mem
    obtain ⟨b, hb, hb_splt, hb_stab⟩ := hq_opt sQ hsQ_mem
    have hle_ab := hdp_min a b (Nat.zero_le _) (by omega) (by omega)
    rw [hrc_pick, ← hdp22]
    refine le_trans hle_ab ?_
    -- Compare `redCrossCount Rstar pcsP[a].mid pcsQ[b].mid ≤ redCrossCount Rstar sP.mid sQ.mid =
    -- redCrossCount Rstar p q`.
    have hsP_ok := hwP_ok.sub_ok sP hsP_mem
    have hsQ_ok := hwQ_ok.sub_ok sQ hsQ_mem
    have hsPm := hsP_ok.mid_ok; have hsQm := hsQ_ok.mid_ok
    rw [hσL] at hsPm; rw [hσR] at hsQm
    have hp_ok_a := hpcsP_ok _ (List.getElem_mem ha)
    have hq_ok_b := hpcsQ_ok _ (List.getElem_mem hb)
    have hpam := hp_ok_a.1.mid_ok; have hqbm := hq_ok_b.1.mid_ok
    rw [hσL] at hpam; rw [hσR] at hqbm
    have hrc_ab := redCrossCount_eq_splt_add_stab hm_pos hsort hj hne_slopes hpam.2.1 hqbm.2.1
      hpam.2.2 hqbm.2.2
    have hrc_s := redCrossCount_eq_splt_add_stab hm_pos hsort hj hne_slopes hsPm.2.1 hsQm.2.1
      hsPm.2.2 hsQm.2.2
    have hsplt_eq : spltCount Bstar Rstar j (pcsP[a]'ha).1.mid (pcsQ[b]'hb).1.mid =
        spltCount Bstar Rstar j sP.mid sQ.mid :=
      spltCount_congr (fun k hk ↦ by simpa [mul_comm] using ha_splt k hk)
        (fun k hk ↦ by simpa [mul_comm] using hb_splt k hk)
    have hrc_eq_pq : redCrossCount Rstar sP.mid sQ.mid =
        redCrossCount Rstar (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁)
          (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂) := by
      unfold redCrossCount
      congr 1; apply List.filter_congr
      intro k hk
      have hk_lt : k < Rstar.length := List.mem_range.mp hk
      dsimp only; rw [list_getD_eq Rstar k (0, 0) hk_lt]
      have h1 := hsP_sign Rstar[k] (List.getElem_mem hk_lt)
      have h2 := hsQ_sign Rstar[k] (List.getElem_mem hk_lt)
      have hiff : lineSign Rstar[k] sP.mid * lineSign Rstar[k] sQ.mid < 0 ↔
          lineSign Rstar[k] (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁) *
            lineSign Rstar[k] (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂) < 0 := by
        constructor
        · intro h
          have hm : lineSign Rstar[k] sP.mid *
              lineSign Rstar[k]
                (segLerp (getEdge arrB e₂).pStart (getEdge arrB e₂).pEnd u₂) < 0 := by
            rw [mul_comm]
            exact sign_mul_neg_of_pos_neg h2 (by rw [mul_comm]; exact h)
          exact sign_mul_neg_of_pos_neg h1 hm
        · intro h
          have hm : lineSign Rstar[k] (segLerp (getEdge arrB e₁).pStart (getEdge arrB e₁).pEnd u₁) *
              lineSign Rstar[k] sQ.mid < 0 := by
            rw [mul_comm]
            exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact h2) (by rw [mul_comm]; exact h)
          exact sign_mul_neg_of_pos_neg (by rw [mul_comm]; exact h1) hm
      by_cases hc : lineSign Rstar[k] sP.mid * lineSign Rstar[k] sQ.mid < 0
      · rw [(decProp_eq_true _).mpr hc, (decProp_eq_true _).mpr (hiff.mp hc)]
      · rw [(decProp_eq_false _).mpr hc, (decProp_eq_false _).mpr (fun h ↦ hc (hiff.mpr h))]
    rw [hrc_ab.2, ← hrc_eq_pq, hrc_s.2, hsplt_eq, ← hp_ok_a.2, ← hq_ok_b.2]
    omega
  · -- Time bound `≤ 3 * sj² + 15 * mj + 25 * |R*| + 12`.
    rw [hgetL, hgetR]
    set mL := (arrB.faces[(getEdge arrB eL).face]'hfL).edges.length
    set mR := (arrB.faces[(getEdge arrB eR).face]'hfR).edges.length
    have hsp_eq : spsP.length = sj := hspsP_len
    have hsq_eq : spsQ.length = sj := hspsQ_len
    have hdp_bound : (spsP.length + 1) * (spsP.length + 1) + spsP.length * (spsP.length + 1) =
        2 * sj * sj + 3 * sj + 1 := by
      rw [hsp_eq]; ring
    have hstepsP_le : (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2.length ≤
        mL + 2 * Rstar.length := by omega
    have hstepsQ_le : (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2.length ≤
        mR + 2 * Rstar.length := by omega
    have hsj_le : sj ≤ Rstar.length := List.length_filter_le _ _
    have htP_ex' : (extractInnerChainM arrB eL).time ≤ 2 * mL := htP_ex
    have htQ_ex' : (extractInnerChainM arrB eR).time ≤ 2 * mR := htQ_ex
    have hsq_le : 2 * sj * sj ≤ 3 * sj * sj :=
      Nat.mul_le_mul_right sj (by omega : 2 * sj ≤ 3 * sj)
    have hdp_t' : (dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray
        (Rstar.length - spsP.length) spsP.length 0 (initSplitRowM spsP.length).ret initBest).time =
        2 * sj * sj + 3 * sj + 1 := by
      rw [hdp_t, hdp_bound]
    have htot : (extractInnerChainM arrB eL).time + (extractInnerChainM arrB eR).time +
        (walkChainSubSegsM arrB arrBR Bstar.length chainP).time +
        (walkChainSubSegsM arrB arrBR Bstar.length chainQ).time +
        (scanChainM Bstar Rstar Rstar.toArray j 1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2).time +
        (scanChainM Bstar Rstar Rstar.toArray j (-1)
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2).time +
        (pcsP.length + 1) + (spsP.length + 1) + (pcsQ.length + 1) +
        (initSplitRowM spsP.length).time +
        (dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray
          (Rstar.length -
            spsP.length) spsP.length 0 (initSplitRowM spsP.length).ret initBest).time ≤
        3 * sj * sj + 15 * (mL + mR) + 25 * Rstar.length + 12 := by
      rw [hwP_t, hwQ_t, hscP_t, hscQ_t, hr0_t, hdp_t']
      omega
    have heq_goal :
        (extractInnerChainM arrB eL).time + ((extractInnerChainM arrB eR).time +
        ((walkChainSubSegsM arrB arrBR Bstar.length chainP).time +
        ((walkChainSubSegsM arrB arrBR Bstar.length chainQ).time +
        ((scanChainM Bstar Rstar Rstar.toArray j 1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2).time +
        ((scanChainM Bstar Rstar Rstar.toArray j (-1)
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2).time +
        (pcsP.length + 1 + (spsP.length + 1 + (pcsQ.length + 1 +
        ((initSplitRowM spsP.length).time +
        (dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray
          (Rstar.length -
            spsP.length) spsP.length 0 (initSplitRowM spsP.length).ret initBest).time))))))))) =
        (extractInnerChainM arrB eL).time + (extractInnerChainM arrB eR).time +
        (walkChainSubSegsM arrB arrBR Bstar.length chainP).time +
        (walkChainSubSegsM arrB arrBR Bstar.length chainQ).time +
        (scanChainM Bstar Rstar Rstar.toArray j 1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainP).ret.2).time +
        (scanChainM Bstar Rstar Rstar.toArray j (-1)
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.1
          (walkChainSubSegsM arrB arrBR Bstar.length chainQ).ret.2).time +
        (pcsP.length + 1) + (spsP.length + 1) + (pcsQ.length + 1) +
        (initSplitRowM spsP.length).time +
        (dpRowsM Rstar.toArray pcsP.toArray pcsQ.toArray spsP.toArray
          (Rstar.length -
            spsP.length) spsP.length 0 (initSplitRowM spsP.length).ret initBest).time := by ring
    change _ ≤ 3 * sj * sj + 15 * (mL + mR) + 25 * Rstar.length + 12
    rw [heq_goal]; exact htot


end Papers.arxiv_2401_02897
