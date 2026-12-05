module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.ApplicationsExt
public import Papers.arxiv_2404_13486.ApplicationsLCS

import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Witnesses for All Six Headline Results

This module provides unconditional, non-degenerate joint non-vacuity witnesses at scalability
parameter `δ = 1 / 2` for all six headline theorems and corollaries of arXiv:2404.13486:
`thm_main`, `thm_main_ext`, `thm_main_lis`, `cor_main_semilocal_lis`, `cor_main_lcs`, and
`cor_main_semilocal_lcs`. Each witness instantiates concrete non-identity permutations,
strictly rectangular sub-permutations satisfying `IsSubPermInput`, or non-monotone sequences with
verified exact `lisLength` / `Cslib.Algorithms.Lean.EditDistance.lcsLength` values and lossless
word widths (`N + 2 < 2 ^ w`).

## Main results

- `witness_thm_main`: non-degenerate witness for `thm_main` on non-identity `Fin 4` permutations.
- `witness_thm_main_ext`: non-degenerate witness for `thm_main_ext` on rectangular `3 × 4` and
  `4 × 3` strict sub-permutations satisfying `IsSubPermInput`.
- `witness_thm_main_lis`: non-degenerate witness for `thm_main_lis` on `[3, 1, 4, 1, 5]`
  (`lisLength = 3`).
- `witness_cor_main_semilocal_lis`: non-degenerate witness for `cor_main_semilocal_lis` on
  `[3, 1, 4, 1, 5]` and proper subsegment `[1, 5)`.
- `witness_cor_main_lcs`: non-degenerate witness for `cor_main_lcs` on `[1, 2, 3, 2]` and
  `[2, 1, 2, 4]` (`lcsLength = 2`).
- `witness_cor_main_semilocal_lcs`: non-degenerate witness for `cor_main_semilocal_lcs` on
  `[1, 2, 3, 2]` and `[2, 1, 2, 4]` at proper subsegment `B[1..4)`.
-/

public section

namespace Papers.arxiv_2404_13486

section ConcreteCombinatorialValues

private lemma two_pow_gt_of_cw {C_w N w : ℕ} (hCw : 1 ≤ C_w)
    (hw : C_w * (Nat.log 2 (N + 2) + 1) ≤ w) : N + 2 < 2 ^ w := by
  have h1 : Nat.log 2 (N + 2) + 1 ≤ w := le_trans (Nat.le_mul_of_pos_left _ hCw) hw
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2))
    (Nat.pow_le_pow_right (by decide) h1)

private def lisSeq5 (w : ℕ) : Fin 5 → Fin (2 ^ w) :=
  fun i ↦ encodeNatWord w ([3, 1, 4, 1, 5].getD i.val 0)

private lemma lisLength_seq5 {w : ℕ} (hw : 6 < 2 ^ w) :
    lisLength (List.ofFn (lisSeq5 w)) = 3 := by
  have hord : lisLength (List.ofFn (lisSeq5 w)) = lisLength ([3, 1, 4, 1, 5] : List ℕ) := by
    refine lisLength_congr_order (by simp) fun i j hi hj _ ↦ ?_
    simp only [List.getElem_ofFn, lisSeq5, Fin.lt_def]
    have hlt : ∀ k < 5, ([3, 1, 4, 1, 5] : List ℕ).getD k 0 < 2 ^ w := fun k hk ↦ by
      have h5 : ([3, 1, 4, 1, 5] : List ℕ).getD k 0 ≤ 5 := by
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
      omega
    have hi5 : i < 5 := by simpa using hi
    have hj5 : j < 5 := by simpa using hj
    rw [encodeNatWord_val (hlt i hi5), encodeNatWord_val (hlt j hj5)]
    have hget : ∀ (k : ℕ) (hk : k < ([3, 1, 4, 1, 5] : List ℕ).length),
        ([3, 1, 4, 1, 5] : List ℕ).getD k 0 = ([3, 1, 4, 1, 5] : List ℕ)[k]'hk := fun k hk ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hget i (by simpa using hi5), hget j (by simpa using hj5)]
  rw [hord]
  apply le_antisymm
  · refine Nat.le_of_not_lt fun hgt ↦ ?_
    obtain ⟨s, hs_sub, hs_pw, hs_len⟩ := exists_lis_sublist ([3, 1, 4, 1, 5] : List ℕ)
    have h4 : 4 ≤ s.length := by omega
    have hsub4 : List.Sublist (s.take 4) ([3, 1, 4, 1, 5] : List ℕ) :=
      (List.take_sublist 4 s).trans hs_sub
    have hpw4 : (s.take 4).Pairwise (· < ·) := hs_pw.sublist (List.take_sublist 4 s)
    obtain ⟨f, hf⟩ := exists_orderEmb_of_sublist hsub4
    have hlen4 : (s.take 4).length = 4 := by rw [List.length_take]; omega
    let g : Fin 4 → Fin 5 := fun k ↦
      Fin.cast (by decide : ([3, 1, 4, 1, 5] : List ℕ).length = 5) (f (Fin.cast hlen4.symm k))
    have hmono : g 0 < g 1 ∧ g 1 < g 2 ∧ g 2 < g 3 := by
      refine ⟨f.strictMono ?_, f.strictMono ?_, f.strictMono ?_⟩ <;>
        exact Fin.mk_lt_mk.mpr (by decide)
    have hinc : ∀ i j : Fin 4, i < j →
        ([3, 1, 4, 1, 5] : List ℕ).getD (g i).val 0 <
          ([3, 1, 4, 1, 5] : List ℕ).getD (g j).val 0 := fun i j hij ↦ by
      have hi' : i.val < (s.take 4).length := by omega
      have hj' : j.val < (s.take 4).length := by omega
      have hpw_ij := List.pairwise_iff_getElem.mp hpw4 i.val j.val hi' hj' hij
      have hfi := hf (Fin.cast hlen4.symm i)
      have hfj := hf (Fin.cast hlen4.symm j)
      have hgi : (g i).val = (f (Fin.cast hlen4.symm i)).val := rfl
      have hgj : (g j).val = (f (Fin.cast hlen4.symm j)).val := rfl
      rw [hgi, hgj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (f _).isLt, List.getElem?_eq_getElem (f _).isLt,
        Option.getD_some, Option.getD_some, ← hfi, ← hfj]
      exact hpw_ij
    have hno4 : ∀ a b c d : Fin 5, a < b → b < c → c < d →
        ¬(([3, 1, 4, 1, 5] : List ℕ).getD a.val 0 < ([3, 1, 4, 1, 5] : List ℕ).getD b.val 0 ∧
          ([3, 1, 4, 1, 5] : List ℕ).getD b.val 0 < ([3, 1, 4, 1, 5] : List ℕ).getD c.val 0 ∧
          ([3, 1, 4, 1, 5] : List ℕ).getD c.val 0 < ([3, 1, 4, 1, 5] : List ℕ).getD d.val 0) := by
      decide
    exact hno4 (g 0) (g 1) (g 2) (g 3) hmono.1 hmono.2.1 hmono.2.2
      ⟨hinc 0 1 (by decide), hinc 1 2 (by decide), hinc 2 3 (by decide)⟩
  · have hsub : List.Sublist ([1, 4, 5] : List ℕ) [3, 1, 4, 1, 5] :=
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons_cons _ List.Sublist.slnil))))
    have hpw : ([1, 4, 5] : List ℕ).Pairwise (· < ·) := by decide
    exact length_le_lisLength hsub hpw

private lemma lisLength_seq5_subseg {w : ℕ} (hw : 6 < 2 ^ w) :
    lisLength (((List.ofFn (lisSeq5 w)).drop 1).take (5 - 1)) = 3 := by
  have hle : lisLength (((List.ofFn (lisSeq5 w)).drop 1).take (5 - 1)) ≤ 3 := by
    rw [← lisLength_seq5 hw]
    exact lisLength_mono_sublist ((List.take_sublist _ _).trans (List.drop_sublist 1 _))
  have hge : 3 ≤ lisLength (((List.ofFn (lisSeq5 w)).drop 1).take (5 - 1)) := by
    have h1 : (((List.ofFn (lisSeq5 w)).drop 1).take (5 - 1)) =
        [encodeNatWord w 1, encodeNatWord w 4, encodeNatWord w 1, encodeNatWord w 5] := by
      simp [List.ofFn_succ, lisSeq5]
    rw [h1]
    have hsub : List.Sublist
        [encodeNatWord w 1, encodeNatWord w 4, encodeNatWord w 5]
        [encodeNatWord w 1, encodeNatWord w 4, encodeNatWord w 1, encodeNatWord w 5] :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons_cons _ List.Sublist.slnil)))
    have hpw : [encodeNatWord w 1, encodeNatWord w 4, encodeNatWord w 5].Pairwise (· < ·) := by
      refine List.Pairwise.cons (fun x hx ↦ ?_)
        (List.Pairwise.cons (fun x hx ↦ ?_) (List.Pairwise.cons (fun _ h ↦ nomatch h) .nil))
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [Fin.lt_def, encodeNatWord_val (by omega), encodeNatWord_val (by omega)]; omega
        · rcases List.mem_singleton.mp hx with rfl
          rw [Fin.lt_def, encodeNatWord_val (by omega), encodeNatWord_val (by omega)]; omega
      · rcases List.mem_singleton.mp hx with rfl
        rw [Fin.lt_def, encodeNatWord_val (by omega), encodeNatWord_val (by omega)]; omega
    exact length_le_lisLength hsub hpw
  omega

private def lcsSeqA (w : ℕ) : Fin 4 → Fin (2 ^ w) :=
  fun i ↦ encodeNatWord w ([1, 2, 3, 2].getD i.val 0)

private def lcsSeqB (w : ℕ) : Fin 4 → Fin (2 ^ w) :=
  fun i ↦ encodeNatWord w ([2, 1, 2, 4].getD i.val 0)

private lemma lcsLength_concrete_pair {w : ℕ} (hw : 5 < 2 ^ w) :
    Cslib.Algorithms.Lean.EditDistance.lcsLength
      (List.ofFn (lcsSeqA w)) (List.ofFn (lcsSeqB w)) = 2 := by
  let lA : List (Fin (2 ^ w)) :=
    [encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 3, encodeNatWord w 2]
  let lB : List (Fin (2 ^ w)) :=
    [encodeNatWord w 2, encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 4]
  have hA : List.ofFn (lcsSeqA w) = lA := by simp [List.ofFn_succ, lcsSeqA, lA]
  have hB : List.ofFn (lcsSeqB w) = lB := by simp [List.ofFn_succ, lcsSeqB, lB]
  rw [hA, hB]
  apply le_antisymm
  · refine Nat.le_of_not_lt fun hgt ↦ ?_
    obtain ⟨hzA, hzB, hzLen⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec lA lB
    set z := Cslib.Algorithms.Lean.EditDistance.lcs lA lB
    have h3 : 3 ≤ z.length := by omega
    have hlen3 : (z.take 3).length = 3 := by rw [List.length_take]; omega
    obtain ⟨f, hf⟩ := exists_orderEmb_of_sublist ((List.take_sublist 3 z).trans hzA)
    obtain ⟨g, hg⟩ := exists_orderEmb_of_sublist ((List.take_sublist 3 z).trans hzB)
    have hlA_len : lA.length = 4 := rfl
    have hlB_len : lB.length = 4 := rfl
    let f' : Fin 3 → Fin 4 := fun k ↦ Fin.cast hlA_len (f (Fin.cast hlen3.symm k))
    let g' : Fin 3 → Fin 4 := fun k ↦ Fin.cast hlB_len (g (Fin.cast hlen3.symm k))
    have hf_mono : f' 0 < f' 1 ∧ f' 1 < f' 2 :=
      ⟨f.strictMono (Fin.mk_lt_mk.mpr (by decide)), f.strictMono (Fin.mk_lt_mk.mpr (by decide))⟩
    have hg_mono : g' 0 < g' 1 ∧ g' 1 < g' 2 :=
      ⟨g.strictMono (Fin.mk_lt_mk.mpr (by decide)), g.strictMono (Fin.mk_lt_mk.mpr (by decide))⟩
    have hmatch : ∀ k : Fin 3,
        ([1, 2, 3, 2] : List ℕ).getD (f' k).val 0 = ([2, 1, 2, 4] : List ℕ).getD (g' k).val 0 := by
      intro k
      have hEq : lA[(f' k).val]'(by have := (f' k).isLt; omega) =
          lB[(g' k).val]'(by have := (g' k).isLt; omega) :=
        (hf (Fin.cast hlen3.symm k)).symm.trans (hg (Fin.cast hlen3.symm k))
      have hA_el : ∀ (i : Fin 4),
          lA[i.val]'(by have := i.isLt; omega) =
            encodeNatWord w (([1, 2, 3, 2] : List ℕ).getD i.val 0) := fun i ↦ by
        fin_cases i <;> rfl
      have hB_el : ∀ (i : Fin 4),
          lB[i.val]'(by have := i.isLt; omega) =
            encodeNatWord w (([2, 1, 2, 4] : List ℕ).getD i.val 0) := fun i ↦ by
        fin_cases i <;> rfl
      have hEnc : encodeNatWord w (([1, 2, 3, 2] : List ℕ).getD (f' k).val 0) =
          encodeNatWord w (([2, 1, 2, 4] : List ℕ).getD (g' k).val 0) :=
        (hA_el (f' k)).symm.trans (hEq.trans (hB_el (g' k)))
      have hltA : ([1, 2, 3, 2] : List ℕ).getD (f' k).val 0 < 2 ^ w := by
        have : ([1, 2, 3, 2] : List ℕ).getD (f' k).val 0 ≤ 4 := by
          generalize f' k = idx; fin_cases idx <;> decide
        omega
      have hltB : ([2, 1, 2, 4] : List ℕ).getD (g' k).val 0 < 2 ^ w := by
        have : ([2, 1, 2, 4] : List ℕ).getD (g' k).val 0 ≤ 4 := by
          generalize g' k = idx; fin_cases idx <;> decide
        omega
      have hval := congrArg Fin.val hEnc
      rwa [encodeNatWord_val hltA, encodeNatWord_val hltB] at hval
    have hno3 : ∀ a b c d e f0 : Fin 4, a < b → b < c → d < e → e < f0 →
        ¬(([1, 2, 3, 2] : List ℕ).getD a.val 0 = ([2, 1, 2, 4] : List ℕ).getD d.val 0 ∧
          ([1, 2, 3, 2] : List ℕ).getD b.val 0 = ([2, 1, 2, 4] : List ℕ).getD e.val 0 ∧
          ([1, 2, 3, 2] : List ℕ).getD c.val 0 = ([2, 1, 2, 4] : List ℕ).getD f0.val 0) := by
      decide
    exact hno3 (f' 0) (f' 1) (f' 2) (g' 0) (g' 1) (g' 2)
      hf_mono.1 hf_mono.2 hg_mono.1 hg_mono.2 ⟨hmatch 0, hmatch 1, hmatch 2⟩
  · have hsA : List.Sublist [encodeNatWord w 1, encodeNatWord w 2] lA :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil)))
    have hsB : List.Sublist [encodeNatWord w 1, encodeNatWord w 2] lB :=
      List.Sublist.cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil)))
    exact Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hsA hsB

private lemma lcsLength_concrete_subseg {w : ℕ} (hw : 5 < 2 ^ w) :
    Cslib.Algorithms.Lean.EditDistance.lcsLength
      (List.ofFn (lcsSeqA w)) (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1)) = 2 := by
  have hle : Cslib.Algorithms.Lean.EditDistance.lcsLength
      (List.ofFn (lcsSeqA w)) (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1)) ≤ 2 := by
    calc Cslib.Algorithms.Lean.EditDistance.lcsLength
          (List.ofFn (lcsSeqA w)) (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1))
        ≤ Cslib.Algorithms.Lean.EditDistance.lcsLength
            (List.ofFn (lcsSeqA w)) (List.ofFn (lcsSeqB w)) := by
          obtain ⟨hzA, hzB, hzLen⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec
            (List.ofFn (lcsSeqA w)) (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1))
          rw [← hzLen]
          exact Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hzA
            (hzB.trans ((List.take_sublist _ _).trans (List.drop_sublist 1 _)))
      _ = 2 := lcsLength_concrete_pair hw
  have hge : 2 ≤ Cslib.Algorithms.Lean.EditDistance.lcsLength
      (List.ofFn (lcsSeqA w)) (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1)) := by
    have hA : List.ofFn (lcsSeqA w) =
        [encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 3, encodeNatWord w 2] := by
      simp [List.ofFn_succ, lcsSeqA]
    have hB : (((List.ofFn (lcsSeqB w)).drop 1).take (4 - 1)) =
        [encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 4] := by
      simp [List.ofFn_succ, lcsSeqB]
    rw [hA, hB]
    have hsA : List.Sublist [encodeNatWord w 1, encodeNatWord w 2]
        [encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 3, encodeNatWord w 2] :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil)))
    have hsB : List.Sublist [encodeNatWord w 1, encodeNatWord w 2]
        [encodeNatWord w 1, encodeNatWord w 2, encodeNatWord w 4] :=
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))
    exact Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hsA hsB
  omega

end ConcreteCombinatorialValues

section HeadlineWitnesses

/-- **Joint Non-Vacuity Witness for `thm_main`** (`\label{thm:main}`):
at `δ = 1 / 2`, `n = 4`, and minimal lossless `O(log n)` word width `w = C_w * (Nat.log 2 6 + 1)`,
there exist concrete non-identity permutations `σA, σB : Equiv.Perm (Fin 4)` (`σA ≠ 1`, `σB ≠ 1`)
on which the uniform deterministic `R`-round MPC protocol from `thm_main` computes `permBoxdot
σA σB` while respecting the local space bound `s ≤ C_s * ⌈4 ^ (1 - 1 / 2)⌉₊`. -/
theorem witness_thm_main :
    ∃ (R C_m C_s C_w m b s w : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (σA σB : Equiv.Perm (Fin 4)),
      1 ≤ C_w ∧ 4 + 2 < 2 ^ w ∧
      σA ≠ 1 ∧ σB ≠ 1 ∧
      0 < m ∧ 0 < b ∧ 4 ≤ m * b ∧
      m ≤ C_m * ⌈(4 : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∧
      s ≤ C_s * ⌈(4 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
        distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
          distArray b (fun r ↦ encodeNatWord w (σB r).val) u
      (∀ u : Fin m, P.run init R u =
        distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
      P.RespectsSpace init R s := by
  obtain ⟨R, C_m, C_s, C_w, hCw, hmain⟩ := thm_main (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (4 + 2) + 1)
  obtain ⟨m, b, s, P, hm, hb, hmb, hm_le, hs_le, hrun⟩ := hmain 4 (by decide) w le_rfl
  let σA : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let σB : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσA : σA ≠ 1 := fun h ↦ by
    have := Equiv.congr_fun h 0
    exact absurd this (by decide)
  have hσB : σB ≠ 1 := fun h ↦ by
    have := Equiv.congr_fun h 0
    exact absurd this (by decide)
  obtain ⟨hout, hsp⟩ := hrun σA σB
  exact ⟨R, C_m, C_s, C_w, m, b, s, w, P, σA, σB, hCw, two_pow_gt_of_cw hCw le_rfl,
    hσA, hσB, hm, hb, hmb, hm_le, hs_le, hout, hsp⟩

/-- **Joint Non-Vacuity Witness for `thm_main_ext`** (`\label{thm:main_ext}`):
at `δ = 1 / 2` and genuinely rectangular dimensions `(n₁, n₂, n₃) = (3, 4, 3)`, there exist
strict sub-permutations `P_A : Fin 3 ≃. Fin 4` (with an empty row) and `P_B : Fin 4 ≃. Fin 3`
(with an empty row) together with valid distributed inputs `xsA, xsB` satisfying `IsSubPermInput`
on which `thm_main_ext` computes `subPermDistWords b w (boxdot P_A P_B)` within the declared
machine, round, and local-space bounds. -/
theorem witness_thm_main_ext :
    ∃ (R C_m C_s C_w m b s w : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (P_A : Fin 3 ≃. Fin 4) (P_B : Fin 4 ≃. Fin 3)
      (xsA xsB : Fin m → List (WVec w 2)),
      1 ≤ C_w ∧ 4 + 2 < 2 ^ w ∧
      P_A 1 = none ∧ P_A 0 = some 2 ∧ P_B 1 = none ∧ P_B 2 = some 2 ∧
      0 < m ∧ 0 < b ∧ 4 ≤ m * b ∧
      m ≤ C_m * ⌈(4 : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∧
      s ≤ C_s * ⌈(4 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      IsSubPermInput b w P_A xsA ∧ IsSubPermInput b w P_B xsB ∧
      let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
        packPair w ((xsA u).flatMap WVec.toList) ((xsB u).flatMap WVec.toList)
      (∀ u : Fin m, P.run init R u = subPermDistWords b w (boxdot P_A P_B) u) ∧
      P.RespectsSpace init R s := by
  obtain ⟨R, C_m, C_s, C_w, hCw, hmain⟩ := thm_main_ext (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (4 + 2) + 1)
  obtain ⟨m, b, s, P, hm, hb, hmb, hm_le, hs_le, hrun⟩ := hmain 3 4 3 w le_rfl
  let P_A : Fin 3 ≃. Fin 4 :=
    { toFun := fun i ↦ match i.val with | 0 => some 2 | 2 => some 0 | _ => none
      invFun := fun j ↦ match j.val with | 2 => some 0 | 0 => some 2 | _ => none
      inv := by decide }
  let P_B : Fin 4 ≃. Fin 3 :=
    { toFun := fun i ↦ match i.val with | 0 => some 1 | 2 => some 2 | 3 => some 0 | _ => none
      invFun := fun j ↦ match j.val with | 1 => some 0 | 2 => some 2 | 0 => some 3 | _ => none
      inv := by decide }
  have hA_in : IsSubPermInput b w P_A (subPermDistVecs b w P_A) :=
    subPermDistVecs_isSubPermInput (m := m) hb (by omega) P_A
  have hB_in : IsSubPermInput b w P_B (subPermDistVecs b w P_B) :=
    subPermDistVecs_isSubPermInput (m := m) hb (by omega) P_B
  obtain ⟨hout, hsp⟩ := hrun P_A P_B _ _ hA_in hB_in
  exact ⟨R, C_m, C_s, C_w, m, b, s, w, P, P_A, P_B,
    subPermDistVecs b w P_A, subPermDistVecs b w P_B,
    hCw, two_pow_gt_of_cw hCw le_rfl, rfl, rfl, rfl, rfl,
    hm, hb, hmb, hm_le, hs_le, hA_in, hB_in, hout, hsp⟩

/-- **Joint Non-Vacuity Witness for `thm_main_lis`** (`\label{thm:main_lis}`):
at `δ = 1 / 2` and `n = 5`, on the concrete non-monotone sequence `[3, 1, 4, 1, 5]`, the protocol
from `thm_main_lis` computes `[encodeNatWord w 3]` (matching `lisLength = 3`) on every machine in
`R ≤ C_r * (Nat.log 2 7 + 1)` rounds and `s ≤ C_s * ⌈5 ^ (1 - 1 / 2)⌉₊` local space. -/
theorem witness_thm_main_lis :
    ∃ (C_r C_m C_s C_w m b s w R : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (a : Fin 5 → Fin (2 ^ w)),
      1 ≤ C_w ∧ 5 + 2 < 2 ^ w ∧
      lisLength (List.ofFn a) = 3 ∧
      0 < m ∧ 0 < b ∧ 5 ≤ m * b ∧
      R ≤ C_r * (Nat.log 2 (5 + 2) + 1) ∧
      m ≤ C_m * ⌈(5 : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∧
      s ≤ C_s * ⌈(5 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      (∀ u : Fin m, P.run (distArray b a) R u = [encodeNatWord w 3]) ∧
      P.RespectsSpace (distArray b a) R s := by
  obtain ⟨C_r, C_m, C_s, C_w, hCw, hmain⟩ := thm_main_lis (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (5 + 2) + 1)
  have hw7 : 5 + 2 < 2 ^ w := two_pow_gt_of_cw hCw le_rfl
  obtain ⟨m, b, s, R, P, hm, hb, hmb, hR_le, hm_le, hs_le, hrun⟩ := hmain 5 w le_rfl
  obtain ⟨hout, hsp⟩ := hrun (lisSeq5 w)
  have hlis : lisLength (List.ofFn (lisSeq5 w)) = 3 := lisLength_seq5 (by omega)
  exact ⟨C_r, C_m, C_s, C_w, m, b, s, w, R, P, lisSeq5 w, hCw, hw7, hlis,
    hm, hb, hmb, hR_le, hm_le, hs_le, fun u ↦ by rw [hout u, hlis], hsp⟩

/-- **Joint Non-Vacuity Witness for `cor_main_semilocal_lis`** (`\label{cor:main_semilocal_lis}`):
at `δ = 1 / 2` and `n = 5`, on `[3, 1, 4, 1, 5]`, the semi-local LIS protocol outputs the exact
implicit subunit-Monge matrix `M` whose distribution matrix evaluates to `1` on the proper
subsegment `[1, 5)` (`1 + lisLength [1, 4, 1, 5] = 1 + 3 = 4`). -/
theorem witness_cor_main_semilocal_lis :
    ∃ (C_r C_m C_s C_w m b s w R : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (a : Fin 5 → Fin (2 ^ w)),
      1 ≤ C_w ∧ 5 + 2 < 2 ^ w ∧
      0 < m ∧ 0 < b ∧ 5 ≤ m * b ∧
      R ≤ C_r * (Nat.log 2 (5 + 2) + 1) ∧
      m ≤ C_m * ⌈(5 : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∧
      s ≤ C_s * ⌈(5 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      let M := intervalLISMat (tieBreakRank a) 0 5 (by decide)
      (∀ u : Fin m, P.run (distArray b a) R u = subPermDistWords b w M u) ∧
      P.RespectsSpace (distArray b a) R s ∧
      distMatrix (M.toMatrix : Matrix (Fin 5) (Fin 5) ℕ) ⟨1, by decide⟩ ⟨5, by decide⟩ = 1 := by
  obtain ⟨C_r, C_m, C_s, C_w, hCw, hmain⟩ :=
    cor_main_semilocal_lis (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (5 + 2) + 1)
  have hw7 : 5 + 2 < 2 ^ w := two_pow_gt_of_cw hCw le_rfl
  obtain ⟨m, b, s, R, P, hm, hb, hmb, hR_le, hm_le, hs_le, hrun⟩ := hmain 5 w le_rfl
  obtain ⟨hout, hsp, hsemi⟩ := hrun (lisSeq5 w)
  have hsub := hsemi ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have hlis : lisLength (((List.ofFn (lisSeq5 w)).drop 1).take (5 - 1)) = 3 :=
    lisLength_seq5_subseg (by omega)
  have hdist : distMatrix ((intervalLISMat (tieBreakRank (lisSeq5 w)) 0 5 (by decide)).toMatrix :
      Matrix (Fin 5) (Fin 5) ℕ) ⟨1, by decide⟩ ⟨5, by decide⟩ = 1 := by
    dsimp only [] at hsub; rw [hlis] at hsub; omega
  exact ⟨C_r, C_m, C_s, C_w, m, b, s, w, R, P, lisSeq5 w, hCw, hw7,
    hm, hb, hmb, hR_le, hm_le, hs_le, hout, hsp, hdist⟩

/-- **Joint Non-Vacuity Witness for `cor_main_lcs`** (`\label{cor:main_lcs}`):
at `δ = 1 / 2` and `n = 4`, on distinct sequences `A = [1, 2, 3, 2]` and `B = [2, 1, 2, 4]`,
the protocol from `cor_main_lcs` computes `[encodeNatWord w 2]` (matching
`Cslib.Algorithms.Lean.EditDistance.lcsLength = 2`) on every machine within the declared machine,
round, and local-space bounds. -/
theorem witness_cor_main_lcs :
    ∃ (C_r C_m C_s C_w m b s w R : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (A B : Fin 4 → Fin (2 ^ w)),
      1 ≤ C_w ∧ 4 + 2 < 2 ^ w ∧
      Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B) = 2 ∧
      0 < m ∧ 0 < b ∧ 4 ^ 2 ≤ m * b ∧ 5 ≤ m * b ∧
      R ≤ C_r * (Nat.log 2 (4 + 2) + 1) ∧
      m ≤ C_m * ⌈(4 : ℝ) ^ (1 + (1 / 2 : ℝ))⌉₊ ∧
      s ≤ C_s * ⌈(4 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
        packPair w (distArray b A u) (distArray b B u)
      (∀ u : Fin m, P.run init R u = [encodeNatWord w 2]) ∧
      P.RespectsSpace init R s := by
  obtain ⟨C_r, C_m, C_s, C_w, hCw, hmain⟩ := cor_main_lcs (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (4 + 2) + 1)
  have hw6 : 4 + 2 < 2 ^ w := two_pow_gt_of_cw hCw le_rfl
  obtain ⟨m, b, s, R, P, hm, hb, hmb2, hmb1, hR_le, hm_le, hs_le, hrun⟩ := hmain 4 w le_rfl
  obtain ⟨hout, hsp⟩ := hrun (lcsSeqA w) (lcsSeqB w)
  have hlcs : Cslib.Algorithms.Lean.EditDistance.lcsLength
      (List.ofFn (lcsSeqA w)) (List.ofFn (lcsSeqB w)) = 2 :=
    lcsLength_concrete_pair (by omega)
  exact ⟨C_r, C_m, C_s, C_w, m, b, s, w, R, P, lcsSeqA w, lcsSeqB w, hCw, hw6, hlcs,
    hm, hb, hmb2, hmb1, hR_le, hm_le, hs_le, fun u ↦ by rw [hout u, hlcs], hsp⟩

/-- **Joint Non-Vacuity Witness for `cor_main_semilocal_lcs`** (`\label{cor:main_semilocal_lcs}`):
at `δ = 1 / 2` and `n = 4`, on `A = [1, 2, 3, 2]` and `B = [2, 1, 2, 4]`, the semi-local LCS
protocol outputs the exact implicit subunit-Monge matrix `M` and prefix-offset table whose
distribution matrix recovers `lcsLength [1, 2, 3, 2] [1, 2, 4] = 2` on the proper subsegment
`B[1..4)`. -/
theorem witness_cor_main_semilocal_lcs :
    ∃ (C_r C_m C_s C_w m b s w R : ℕ) (P : MPCProtocol m (Fin (2 ^ w)))
      (A B : Fin 4 → Fin (2 ^ w)),
      1 ≤ C_w ∧ 4 + 2 < 2 ^ w ∧
      0 < m ∧ 0 < b ∧ 4 ^ 2 ≤ m * b ∧ 5 ≤ m * b ∧
      R ≤ C_r * (Nat.log 2 (4 + 2) + 1) ∧
      m ≤ C_m * ⌈(4 : ℝ) ^ (1 + (1 / 2 : ℝ))⌉₊ ∧
      s ≤ C_s * ⌈(4 : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ ∧
      let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
        packPair w (distArray b A u) (distArray b B u)
      let M := intervalLISMat (tieBreakRank (hsPad w A B)) 0 (4 ^ 2) (by decide)
      let l' : Fin (4 ^ 2 + 1) := ⟨matchPrefixCount A B 1,
        Nat.lt_succ_of_le (matchPrefixCount_le_sq A B 1)⟩
      let r' : Fin (4 ^ 2 + 1) := ⟨matchPrefixCount A B 4,
        Nat.lt_succ_of_le (matchPrefixCount_le_sq A B 4)⟩
      (∀ u : Fin m, P.run init R u =
        packPair w (subPermDistWords b w M u)
          (distArray b (fun k : Fin 5 ↦ encodeNatWord w (matchPrefixCount A B k.val)) u)) ∧
      P.RespectsSpace init R s ∧
      distMatrix (M.toMatrix : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) ℕ) l' r' + 2 =
        r'.val - l'.val := by
  obtain ⟨C_r, C_m, C_s, C_w, hCw, hmain⟩ :=
    cor_main_semilocal_lcs (1 / 2) (by norm_num) (by norm_num)
  let w := C_w * (Nat.log 2 (4 + 2) + 1)
  have hw6 : 4 + 2 < 2 ^ w := two_pow_gt_of_cw hCw le_rfl
  obtain ⟨m, b, s, R, P, hm, hb, hmb2, hmb1, hR_le, hm_le, hs_le, hrun⟩ := hmain 4 w le_rfl
  obtain ⟨hout, hsp, hsemi⟩ := hrun (lcsSeqA w) (lcsSeqB w)
  have hsub := hsemi ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have hlcs := lcsLength_concrete_subseg (w := w) (by omega)
  dsimp only [] at hsub; rw [hlcs] at hsub
  exact ⟨C_r, C_m, C_s, C_w, m, b, s, w, R, P, lcsSeqA w, lcsSeqB w, hCw, hw6,
    hm, hb, hmb2, hmb1, hR_le, hm_le, hs_le, hout, hsp, hsub⟩

end HeadlineWitnesses

end Papers.arxiv_2404_13486
