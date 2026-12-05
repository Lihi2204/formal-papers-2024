module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.RequisiteResults

import Mathlib.Tactic.Linarith
import Papers.arxiv_2405_17797.MainCasesPart1
import Papers.arxiv_2405_17797.MainCasesPart2

/-!
# Main Theorem for $k$-Anti-Transitive and $(k - 4)$-Free Oriented Graphs ($k \ge 7$)

This module proves the core Section 3 case analysis of Mezher and Daamouch (`arXiv:2405.17797`,
Theorem 3.1) for `7 ≤ k` and `7 ≤ D.minOutDegree`: every finite nonempty `k`-anti-transitive,
`(k - 4)`-free oriented graph `D` with minimum out-degree at least `7` contains a Seymour vertex
(`hasSeymourVertex_of_isKAntiTransitive_and_isMFree_of_seven_le`).

Setting `m = k - 4 ≥ 3`, either `D.minOutDegree - 1 ≤ m` (handled directly by Proposition 2.1,
`hasSeymourVertex_of_isMFree`) or a longest directed path in `D[N^+(v)]` (at a minimum out-degree
vertex `v`) has arc length `ℓ ∈ {m, m + 1, m + 2}` by Lemma 2.2. Cases 1–2 (`ℓ ∈ {m, m + 1}`)
are imported from `Papers.arxiv_2405_17797.MainCasesPart1`, Case 3 Subcase 1 and Claims 2–3 are
imported from `Papers.arxiv_2405_17797.MainCasesPart2`, and this module completes Case 3
Subcase 2 (`r_{m+2} ↛ r_0`) and assembles all cases into the main theorem. Minor expositional
index typos in `main.tex` (lines 198 and 232) are handled directly in the proofs.

## Main declarations

- `hasSeymourVertex_of_isKAntiTransitive_and_isMFree_of_seven_le`

## Source correspondence

- `main.tex` (Section 3, lines 141–292):
  - Case 1 (`ℓ = m`, lines 146–150) and Case 2 (`ℓ = m + 1`, lines 152–187, Claim 1).
  - Case 3 (`ℓ = m + 2`, lines 189–291, Subcase 1, Subcase 2, Claims 2–3).
  - Main Section 3 theorem assembly (Theorem 3.1, lines 141–145).
-/

public section

open Finset Function

namespace Papers.arxiv_2405_17797

section CaseThreeCompletion

variable {V : Type*}

private lemma subset_singleton_of_pair_of_le_one [Fintype V] {D : Digraph V} {R : Set V}
    {x a b : V} (hsub : outNeighborIn D R x ⊆ {a, b}) (hne : a ≠ b)
    (hle : outDegreeIn D R x ≤ 1) (ha : a ∈ outNeighborIn D R x) :
    outNeighborIn D R x ⊆ {a} := by
  intro w hw
  rcases hsub hw with rfl | rfl
  · exact Set.mem_singleton _
  · exfalso
    have hpair : ({a, w} : Set V) ⊆ outNeighborIn D R x := Set.pair_subset ha hw
    have hnc := Set.ncard_le_ncard hpair (Set.toFinite _)
    rw [Set.ncard_pair hne, ← outDegreeIn_def] at hnc
    omega

private lemma adj_both_of_subset_pair_of_eq_two [Fintype V] {D : Digraph V} {R : Set V}
    {x a b : V} (hsub : outNeighborIn D R x ⊆ {a, b}) (heq : outDegreeIn D R x = 2) :
    D.Adj x a ∧ D.Adj x b := by
  constructor
  · by_contra hna
    have hsub1 : outNeighborIn D R x ⊆ {b} := fun w hw ↦ by
      rcases hsub hw with rfl | rfl
      · exact False.elim (hna hw.1)
      · exact Set.mem_singleton _
    have := outDegreeIn_le_one_of_subset_singleton hsub1
    omega
  · by_contra hnb
    have hsub1 : outNeighborIn D R x ⊆ {a} := fun w hw ↦ by
      rcases hsub hw with rfl | rfl
      · exact Set.mem_singleton _
      · exact False.elim (hnb hw.1)
    have := outDegreeIn_le_one_of_subset_singleton hsub1
    omega

private lemma case_three_two_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 3)
    (hnot_close : ¬ D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) :
    HasSeymourVertex D := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub_last : outNeighborIn D R (r (m + 2)) ⊆ {r 1, r 2} := by
    intro w hw
    have hrm2_eq : r (m + 2) = cycAt Q hQ.ne_nil (Q.length - 1) := by simp [r, hQlen]
    rw [hrm2_eq] at hw
    obtain ⟨i, hi, hw_eq⟩ := outNeighborIn_last_subset_head_range hD hQ hQR hQmax hmfree
      (by omega) w hw
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exfalso
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hnot_close
      have h0_eq : cycAt Q hQ.ne_nil 0 = Q[0]'hQ.length_pos := by simp [cycAt_apply]
      have hl_eq : cycAt Q hQ.ne_nil (Q.length - 1) =
          Q[Q.length - 1]'(Nat.sub_lt hQ.length_pos one_pos) := by
        simp [cycAt_apply, Nat.mod_eq_of_lt (Nat.sub_lt hQ.length_pos one_pos)]
      exact hnot_close (hl_eq ▸ h0_eq ▸ hw_eq ▸ hw.1)
    · exact .inl hw_eq
    · exact .inr hw_eq
  have hdeg_in_last_le : outDegreeIn D R (r (m + 2)) ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair hsub_last
  by_cases hex_m1 : ∃ r₃ ∈ R, r₃ ∉ Q ∧ D.Adj (r (m + 1)) r₃
  · obtain ⟨r₃, hr₃R, hr₃Q, hm1_r₃⟩ := hex_m1
    exact ⟨r (m + 2), claim_three_two hD hm3 hk hant hmfree hv hvv hδ hsink hQ hQR hQmax hQlen
      hnot_close hsub_last hr₃R hr₃Q hm1_r₃⟩
  · push Not at hex_m1
    have hsub_m1 : outNeighborIn D R (r (m + 1)) ⊆ {r 0, r 1, r (m + 2)} := by
      intro w ⟨hm1w, hwR⟩
      have hwQ : w ∈ Q := by by_contra hnot; exact hex_m1 w hwR hnot hm1w
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
      have hwi : Q[i]'hi = r i := by simp [r, cycAt_apply, Nat.mod_eq_of_lt hi]
      rw [hwi] at hm1w ⊢
      by_cases hi01 : i = 0 ∨ i = 1
      · rcases hi01 with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · by_cases him2 : i = m + 2
        · subst him2; exact .inr (.inr rfl)
        · by_cases him1 : i = m + 1
          · subst him1; exact False.elim (hD.isLoopless.not_adj_self _ hm1w)
          · exact False.elim (no_backward_chord_of_isMFree hQ hmfree (i := i) (j := m + 1)
              (by omega) (by omega) (by omega) hm1w)
    have hdeg_m1 : outDegreeIn D R (r (m + 1)) ≤ 3 :=
      outDegreeIn_le_three_of_subset_triple hsub_m1
    by_cases hex_r2 : ∃ r₃ ∈ R, r₃ ∉ Q ∧ D.Adj (r 2) r₃
    · obtain ⟨r₃, hr₃R, hr₃Q, hr2_r₃⟩ := hex_r2
      exact ⟨r (m + 2), claim_three_three hD hm3 hk hant hmfree hv hvv hsink hQ hQR hQmax hQlen
        hsub_last hdeg_m1 hr₃R hr₃Q hr2_r₃⟩
    · push Not at hex_r2
      have hsub_r2 : outNeighborIn D R (r 2) ⊆ {r 3, r 4, r 5} := by
        intro w ⟨h2w, hwR⟩
        have hwQ : w ∈ Q := by by_contra hnot; exact hex_r2 w hwR hnot h2w
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
        have hwi : Q[i]'hi = r i := by simp [r, cycAt_apply, Nat.mod_eq_of_lt hi]
        rw [hwi] at h2w ⊢
        by_cases hi345 : i = 3 ∨ i = 4 ∨ i = 5
        · rcases hi345 with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
        · by_cases hi2 : i = 2
          · subst hi2; exact False.elim (hD.isLoopless.not_adj_self _ h2w)
          · by_cases hi_lt2 : i < 2
            · exact False.elim (no_backward_chord_of_isMFree hQ hmfree (i := i) (j := 2)
                hi_lt2 (by omega) (by omega) h2w)
            · exfalso
              have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := i) (len := m + 3 - i)
                (by omega) (by omega)
              rw [show i + (m + 3 - i) - 1 = m + 2 by omega] at hseg
              by_cases hlast_r2 : D.Adj (r (m + 2)) (r 2)
              · have hr2_not : r 2 ∉ rseg Q hQ.ne_nil i (m + 3 - i) :=
                  notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := i) (len := m + 3 - i) (i := 2)
                    (by omega) (by omega)
                have hcyc := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r 2))
                  hseg h2w (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx1) ▸ hx2))
                exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp; omega) hlast_r2
              · have hsub_last1 : outNeighborIn D R (r (m + 2)) ⊆ {r 1} := fun u hu ↦ by
                  rcases hsub_last hu with rfl | rfl
                  · exact Set.mem_singleton _
                  · exact False.elim (hlast_r2 hu.1)
                have hlast_r1 : D.Adj (r (m + 2)) (r 1) :=
                  (outNeighborIn_eq_singleton_of_subset hsub_last1 (hsink _ (hrR (m + 2)))).2.2
                have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (i := 1) (by omega)
                have hr1_not : r 1 ∉ rseg Q hQ.ne_nil i (m + 3 - i) :=
                  notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := i) (len := m + 3 - i) (i := 1)
                    (by omega) (by omega)
                have hr2_not : r 2 ∉ rseg Q hQ.ne_nil i (m + 3 - i) :=
                  notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := i) (len := m + 3 - i) (i := 2)
                    (by omega) (by omega)
                have hdisj : List.Disjoint [r 1, r 2] (rseg Q hQ.ne_nil i (m + 3 - i)) :=
                  fun _ hx1 hx2 ↦ by
                    rcases List.mem_cons.mp hx1 with rfl | hx1'
                    · exact hr1_not hx2
                    · exact hr2_not ((List.mem_singleton.mp hx1') ▸ hx2)
                have hcyc := isDirectedPathFromTo_append (isDirectedPathFromTo_pair hD hr1_r2)
                  hseg h2w hdisj
                exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc
                  (by simp; omega) hlast_r1
      have hdeg_r2 : outDegreeIn D R (r 2) ≤ 3 := outDegreeIn_le_three_of_subset_triple hsub_r2
      obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR 2) (hrR (m + 1))
        (hrR (m + 2)) (by
          change outDegreeIn D R (r 2) + outDegreeIn D R (r (m + 1)) +
            outDegreeIn D R (r (m + 2)) ≤ D.minOutDegree + 1
          omega)
      have hz₁_2 : z₁ ∈ outNeighborCompl D R (r 2) := hz₁.1.1
      have hz₁_m1 : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.1.2
      have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 2)) := hz₁.2
      have hnot_z₁_r3 : ¬ D.Adj z₁ (r 3) := by
        intro h13
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m - 1)
          (by omega) (by omega)
        rw [show 3 + (m - 1) - 1 = m + 1 by omega] at hseg
        have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D z₁) hz₁_m1.1
          fun _ hx1 hx2 ↦ hz₁_m1.2 ((List.mem_singleton.mp hx2) ▸ mem_R_of_mem_rseg hQR hx1)
        exact false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) h13
      have hpos_last : 1 ≤ outDegreeIn D R (r (m + 2)) := hsink _ (hrR (m + 2))
      rcases (by omega : outDegreeIn D R (r (m + 2)) = 1 ∨
          outDegreeIn D R (r (m + 2)) = 2) with hdeg1 | hdeg2
      · have hdeg_last : D.outDegree (r (m + 2)) = D.minOutDegree :=
          (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 2)) hdeg1).1
        have hne12 : r 1 ≠ r 2 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 1) (j := 2)
          (by omega) (by omega)
        by_cases hlast_r1 : D.Adj (r (m + 2)) (r 1)
        · have hsub_last1 := subset_singleton_of_pair_of_le_one hsub_last hne12 hdeg1.le
            ⟨hlast_r1, hrR 1⟩
          have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (i := 1) (by omega)
          have hr2_2nd : r 2 ∈ D.secondOutNeighborSet (r (m + 2)) :=
            secondOutNeighbor_of_subset_singleton hD hlast_r1 hr1_r2 (hrR 2) hne12.symm
              hsub_last1
          by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 2))).ncard ≤ 1
          · exact ⟨r (m + 2), isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1
              hdeg_last.le hle1 hr2_2nd (hD hz₁_2.1)⟩
          · obtain ⟨z₂, hz₂, h12⟩ :=
              exists_compl_adj_of_inter_ge_two_singleton hsub_last1 hle1
            have hz₂_no : ∀ z₃ ∈ outNeighborCompl D R (r (m + 2)), ¬ D.Adj z₂ z₃ := by
              intro z₃ hz₃ h23
              have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 1)
                (by omega) (by omega)
              rw [show 1 + (m + 1) - 1 = m + 1 by omega] at hseg
              have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 1 (m + 1) :=
                notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 1) (len := m + 1) (i := m + 2)
                  (by omega) (by omega)
              have hRpart := isDirectedPathFromTo_append
                (isDirectedPathFromTo_singleton D (r (m + 2))) hseg hlast_r1
                (fun _ hx1 hx2 ↦ hm2_not ((List.mem_singleton.mp hx1) ▸ hx2))
              have hZ := isDirectedPathFromTo_triple hD h12 h23
              have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₁_last.2
                · rcases List.mem_cons.mp hz' with rfl | hz''
                  · exact hz₂.2
                  · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
              have hR_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil 1 (m + 1), x ∈ R :=
                fun x hx ↦ by
                  rcases List.mem_append.mp hx with hx1 | hx2
                  · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
                  · exact mem_R_of_mem_rseg hQR hx2
              exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m1.1 hR_mem hZ_notR
                (by simp; omega) hz₃.1
            have hnot_z₂_r1 : ¬ D.Adj z₂ (r 1) := by
              intro h21
              have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 1)
                (by omega) (by omega)
              rw [show 1 + (m + 1) - 1 = m + 1 by omega] at hseg
              have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 1 (m + 1) :=
                notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 1) (len := m + 1) (i := m + 2)
                  (by omega) (by omega)
              have hZ := isDirectedPathFromTo_pair hD h12
              have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₁_last.2
                · exact (List.mem_singleton.mp hz') ▸ hz₂.2
              have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1
                · exact (List.mem_singleton.mp hz') ▸
                    ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
              exact contra_antiTrans_v_R_Z_R hD hant
                (isDirectedPathFromTo_singleton D (r (m + 2))) hZ hseg (hrR (m + 2))
                hz₁_last.1 h21 (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hrR (m + 2))
                (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR hZ_nev
                (fun _ hx1 hx2 ↦ hm2_not ((List.mem_singleton.mp hx1) ▸ hx2))
                (by simp; omega) (hrR (m + 1))
            exact ⟨r (m + 2), isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_last.le
              (no_out_of_subset_singleton hsub_last1 hnot_z₂_r1 hz₂_no)⟩
        · have hsub_last2 : outNeighborIn D R (r (m + 2)) ⊆ {r 2} := fun w hw ↦ by
            rcases hsub_last hw with rfl | rfl
            · exact False.elim (hlast_r1 hw.1)
            · exact Set.mem_singleton _
          have hlast_r2 : D.Adj (r (m + 2)) (r 2) :=
            (outNeighborIn_eq_singleton_of_subset hsub_last2 hpos_last).2.2
          have hr2_r3 : D.Adj (r 2) (r 3) := cycAt_adj_succ_of_path hQ (i := 2) (by omega)
          have hne32 : r 3 ≠ r 2 := (hD.isLoopless.ne_of_adj hr2_r3).symm
          have hr3_2nd : r 3 ∈ D.secondOutNeighborSet (r (m + 2)) :=
            secondOutNeighbor_of_subset_singleton hD hlast_r2 hr2_r3 (hrR 3) hne32 hsub_last2
          by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 2))).ncard ≤ 1
          · exact ⟨r (m + 2), isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1
              hdeg_last.le hle1 hr3_2nd hnot_z₁_r3⟩
          · obtain ⟨z₂, hz₂, h12⟩ :=
              exists_compl_adj_of_inter_ge_two_singleton hsub_last2 hle1
            have hnot_z₂_r3 : ¬ D.Adj z₂ (r 3) := by
              intro h23
              have hseg1 := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := 2)
                (by omega) (by omega)
              rw [show 1 + 2 - 1 = 2 by omega] at hseg1
              have hseg2 := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
                (by omega) (by omega)
              rw [show 3 + m - 1 = m + 2 by omega] at hseg2
              have hdisj := rseg_disjoint hQ.nodup hQ.ne_nil (a₁ := 1) (len₁ := 2)
                (a₂ := 3) (len₂ := m) (by omega) (by omega)
              have hZ := isDirectedPathFromTo_pair hD h12
              have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₁_last.2
                · exact (List.mem_singleton.mp hz') ▸ hz₂.2
              have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ne_v_of_adj_of_mem_R hD (hrR 2) hz₁_2.1
                · exact (List.mem_singleton.mp hz') ▸
                    ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
              exact contra_antiTrans_v_R_Z_R hD hant hseg1 hZ hseg2 (hrR 1) hz₁_2.1 h23
                (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
                hZ_notR hZ_nev hdisj (by simp; omega) (hrR (m + 2))
            by_cases hle2 : (D.outNeighborSet z₂ ∩ D.outNeighborSet (r (m + 2))).ncard ≤ 1
            · exact ⟨r (m + 2), isSeymourVertex_of_adj_le_one_singleton hD hz₂.1
                hdeg_last.le hle2 hr3_2nd hnot_z₂_r3⟩
            · obtain ⟨z₃, hz₃, h23⟩ :=
                exists_compl_adj_of_inter_ge_two_singleton hsub_last2 hle2
              have hz₃_no : ∀ z₄ ∈ outNeighborCompl D R (r (m + 2)), ¬ D.Adj z₃ z₄ := by
                intro z₄ hz₄ h34
                have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m)
                  (by omega) (by omega)
                rw [show 2 + m - 1 = m + 1 by omega] at hseg
                have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 2 m :=
                  notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 2) (len := m) (i := m + 2)
                    (by omega) (by omega)
                have hRpart := isDirectedPathFromTo_append
                  (isDirectedPathFromTo_singleton D (r (m + 2))) hseg hlast_r2
                  (fun _ hx1 hx2 ↦ hm2_not ((List.mem_singleton.mp hx1) ▸ hx2))
                have hZ := isDirectedPathFromTo_four hD (hmfree.mono (by omega)) h12 h23 h34
                have hZ_notR : ∀ z ∈ [z₁, z₂, z₃, z₄], z ∉ R := fun z hz ↦ by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hz₁_last.2
                  · rcases List.mem_cons.mp hz' with rfl | hz''
                    · exact hz₂.2
                    · rcases List.mem_cons.mp hz'' with rfl | hz'''
                      · exact hz₃.2
                      · exact (List.mem_singleton.mp hz''') ▸ hz₄.2
                have hR_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil 2 m, x ∈ R :=
                  fun x hx ↦ by
                    rcases List.mem_append.mp hx with hx1 | hx2
                    · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
                    · exact mem_R_of_mem_rseg hQR hx2
                exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m1.1 hR_mem hZ_notR
                  (by simp; omega) hz₄.1
              have hnot_z₃_r2 : ¬ D.Adj z₃ (r 2) := by
                intro h32
                have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
                  (by omega) (by omega)
                rw [show 3 + m - 1 = m + 2 by omega] at hseg
                have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 m :=
                  notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 2)
                    (by omega) (by omega)
                have hZ := isDirectedPathFromTo_triple hD h12 h23
                have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hz₁_last.2
                  · rcases List.mem_cons.mp hz' with rfl | hz''
                    · exact hz₂.2
                    · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
                have hZ_nev : ∀ z ∈ [z₁, z₂, z₃], z ≠ v := fun z hz ↦ by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1
                  · rcases List.mem_cons.mp hz' with rfl | hz''
                    · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
                    · exact (List.mem_singleton.mp hz'') ▸
                        ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₃.1
                exact contra_antiTrans_v_R_Z_R hD hant hseg hZ
                  (isDirectedPathFromTo_singleton D (r 2)) (hrR 3) hz₁_last.1 h32
                  (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
                  (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hrR 2) hZ_notR hZ_nev
                  (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx2) ▸ hx1))
                  (by simp; omega) (hrR 2)
              exact ⟨r (m + 2), isSeymourVertex_of_adj_no_out hD hz₃.1 hdeg_last.le
                (no_out_of_subset_singleton hsub_last2 hnot_z₃_r2 hz₃_no)⟩
      · obtain ⟨_, hlast_r2⟩ := adj_both_of_subset_pair_of_eq_two hsub_last hdeg2
        have hnot_r2_r4 : ¬ D.Adj (r 2) (r 4) := by
          intro h24
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 4) (len := m - 1)
            (by omega) (by omega)
          rw [show 4 + (m - 1) - 1 = m + 2 by omega] at hseg
          have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 4 (m - 1) :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 4) (len := m - 1) (i := 2)
              (by omega) (by omega)
          have hcyc := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r 2)) hseg
            h24 (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx1) ▸ hx2))
          exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp; omega) hlast_r2
        have hnot_r2_r5 : ¬ D.Adj (r 2) (r 5) := by
          intro h25
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 5) (len := m - 2)
            (by omega) (by omega)
          rw [show 5 + (m - 2) - 1 = m + 2 by omega] at hseg
          have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 5 (m - 2) :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 5) (len := m - 2) (i := 2)
              (by omega) (by omega)
          have hcyc := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r 2)) hseg
            h25 (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx1) ▸ hx2))
          exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp; omega) hlast_r2
        have hsub_r2_3 : outNeighborIn D R (r 2) ⊆ {r 3} := fun w hw ↦ by
          rcases hsub_r2 hw with rfl | rfl | rfl
          · exact Set.mem_singleton _
          · exact False.elim (hnot_r2_r4 hw.1)
          · exact False.elim (hnot_r2_r5 hw.1)
        obtain ⟨_, hdeg_in_r2, _⟩ :=
          outNeighborIn_eq_singleton_of_subset hsub_r2_3 (hsink (r 2) (hrR 2))
        have hdeg_r2_eq : D.outDegree (r 2) = D.minOutDegree :=
          (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR 2) hdeg_in_r2).1
        by_cases hno₁ : ∀ w, D.Adj (r 2) w → ¬ D.Adj z₁ w
        · exact ⟨r 2, isSeymourVertex_of_adj_no_out hD hz₁_2.1 hdeg_r2_eq.le hno₁⟩
        · obtain ⟨z₂, hz₂, h12⟩ :=
            exists_compl_adj_of_inter_ge_one_singleton hsub_r2_3 hnot_z₁_r3 hno₁
          have hnot_z₂_r3 : ¬ D.Adj z₂ (r 3) := by
            intro h23
            have hseg1 := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := 2)
              (by omega) (by omega)
            rw [show 1 + 2 - 1 = 2 by omega] at hseg1
            have hseg2 := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
              (by omega) (by omega)
            rw [show 3 + m - 1 = m + 2 by omega] at hseg2
            have hdisj := rseg_disjoint hQ.nodup hQ.ne_nil (a₁ := 1) (len₁ := 2)
              (a₂ := 3) (len₂ := m) (by omega) (by omega)
            have hZ := isDirectedPathFromTo_pair hD h12
            have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hz₁_2.2
              · exact (List.mem_singleton.mp hz') ▸ hz₂.2
            have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ne_v_of_adj_of_mem_R hD (hrR 2) hz₁_2.1
              · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR 2) hz₂.1
            exact contra_antiTrans_v_R_Z_R hD hant hseg1 hZ hseg2 (hrR 1) hz₁_2.1 h23
              (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
              hZ_notR hZ_nev hdisj (by simp; omega) (hrR (m + 2))
          by_cases hno₂ : ∀ w, D.Adj (r 2) w → ¬ D.Adj z₂ w
          · exact ⟨r 2, isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_r2_eq.le hno₂⟩
          · obtain ⟨z₃, hz₃, h23⟩ :=
              exists_compl_adj_of_inter_ge_one_singleton hsub_r2_3 hnot_z₂_r3 hno₂
            have hz₃_no : ∀ z₄ ∈ outNeighborCompl D R (r 2), ¬ D.Adj z₃ z₄ := by
              intro z₄ hz₄ h34
              have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m + 1)
                (by omega) (by omega)
              rw [show 2 + (m + 1) - 1 = m + 2 by omega] at hseg
              have hZ := isDirectedPathFromTo_four hD (hmfree.mono (by omega)) h12 h23 h34
              have hZ_notR : ∀ z ∈ [z₁, z₂, z₃, z₄], z ∉ R := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₁_2.2
                · rcases List.mem_cons.mp hz' with rfl | hz''
                  · exact hz₂.2
                  · rcases List.mem_cons.mp hz'' with rfl | hz'''
                    · exact hz₃.2
                    · exact (List.mem_singleton.mp hz''') ▸ hz₄.2
              exact contra_antiTrans_R_Z hant hseg hZ hz₁_last.1
                (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR (by simp; omega) hz₄.1
            have hnot_z₃_r3 : ¬ D.Adj z₃ (r 3) := by
              intro h33
              have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m - 1)
                (by omega) (by omega)
              rw [show 3 + (m - 1) - 1 = m + 1 by omega] at hseg
              have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 3 (m - 1) :=
                notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 3) (len := m - 1) (i := m + 2)
                  (by omega) (by omega)
              have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 (m - 1) :=
                notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m - 1) (i := 2)
                  (by omega) (by omega)
              have hdisj : List.Disjoint [r (m + 2), r 2] (rseg Q hQ.ne_nil 3 (m - 1)) :=
                fun _ hx1 hx2 ↦ by
                  rcases List.mem_cons.mp hx1 with rfl | hx1'
                  · exact hm2_not hx2
                  · exact hr2_not ((List.mem_singleton.mp hx1') ▸ hx2)
              have hL₁_mem : ∀ x ∈ [r (m + 2), r 2], x ∈ R := fun x hx ↦ by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hrR (m + 2)
                · exact (List.mem_singleton.mp hx') ▸ hrR 2
              have hZ := isDirectedPathFromTo_triple hD h12 h23
              have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₁_2.2
                · rcases List.mem_cons.mp hz' with rfl | hz''
                  · exact hz₂.2
                  · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
              have hZ_nev : ∀ z ∈ [z₁, z₂, z₃], z ≠ v := fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ne_v_of_adj_of_mem_R hD (hrR 2) hz₁_2.1
                · rcases List.mem_cons.mp hz' with rfl | hz''
                  · exact ne_v_of_adj_of_mem_R hD (hrR 2) hz₂.1
                  · exact (List.mem_singleton.mp hz'') ▸
                      ne_v_of_adj_of_mem_R hD (hrR 2) hz₃.1
              exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_pair hD hlast_r2)
                hZ hseg (hrR (m + 2)) hz₁_2.1 h33 hL₁_mem
                (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR hZ_nev hdisj
                (by simp; omega) (hrR (m + 1))
            exact ⟨r 2, isSeymourVertex_of_adj_no_out hD hz₃.1 hdeg_r2_eq.le
              (no_out_of_subset_singleton hsub_r2_3 hnot_z₃_r3 hz₃_no)⟩

private lemma case_three_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 3) :
    HasSeymourVertex D := by
  by_cases hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)
  · exact case_three_one_seymour hD hm3 hk hant hmfree hv hvv hδ hQ hQR hQmax hQlen hclose
  · exact case_three_two_seymour hD hm3 hk hant hmfree hv hvv hδ hsink hQ hQR hQmax hQlen hclose

end CaseThreeCompletion

section MainTheorem

variable {V : Type*}

/-- Every finite nonempty `k`-anti-transitive, `(k - 4)`-free oriented graph `D` with `7 ≤ k`
and `7 ≤ D.minOutDegree` has a Seymour vertex. -/
theorem hasSeymourVertex_of_isKAntiTransitive_and_isMFree_of_seven_le [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) {k : ℕ} (hk : 7 ≤ k)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D k) (hmfree : IsMFree D (k - 4)) :
    HasSeymourVertex D := by
  classical
  let m : ℕ := k - 4
  have hm3 : 3 ≤ m := by omega
  have hkm : k = m + 4 := by omega
  by_cases hm_ge : D.minOutDegree - 1 ≤ m
  · exact hasSeymourVertex_of_isMFree hD hmfree hm_ge
  · by_contra hno
    obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
    rw [← Digraph.minOutDegree_def] at hv
    have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
    have hvv : D.secondOutDegree v ≤ D.minOutDegree - 1 := by
      rw [Digraph.isSeymourVertex_iff, hv] at hv_not
      omega
    let R : Set V := D.outNeighborSet v
    have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
    have hR_ne : R.Nonempty := (Set.ncard_pos (Set.toFinite R)).mp (by omega)
    have hsink : ∀ r ∈ R, 1 ≤ outDegreeIn D R r := by
      intro r hr
      by_contra h0
      have hdeg0 : outDegreeIn D R r = 0 := by omega
      have hind0 : (D.induce R).outDegree ⟨r, hr⟩ = 0 := by
        rwa [outDegree_induce_eq_outDegreeIn]
      exact hv_not (seymourVertex_of_outDegree_induce_eq_zero hD hv hind0)
    obtain ⟨Q, hQ, hQR, hQmax⟩ := exists_longest_path_in_R (D := D) R hR_ne
    have hQ_ub : Q.length ≤ m + 3 := by
      let P : List R := Q.attach.map fun x ↦ ⟨x.1, hQR x.1 x.2⟩
      have hP_map : P.map Subtype.val = Q := by simp [P, List.map_attach_eq_pmap]
      have hP_path : (D.induce R).IsDirectedPath P := by
        refine ⟨?_, ?_, ?_⟩
        · intro hnil
          have : P.map Subtype.val = [] := by simp [hnil]
          rw [hP_map] at this
          exact hQ.ne_nil this
        · refine List.Nodup.of_map Subtype.val ?_
          rw [hP_map]
          exact hQ.nodup
        · have hc := hQ.isChain
          rw [← hP_map, List.isChain_map] at hc
          exact hc.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
      have hle := length_le_of_isDirectedPath_induce_outNeighborSet hD (by omega) hant v hP_path
      have hlen : P.length = Q.length := by simp [P]
      omega
    have hQ_lb : m + 1 ≤ Q.length := by
      have hlast_R : Q.getLast hQ.ne_nil ∈ R := hQR _ (List.getLast_mem hQ.ne_nil)
      have hpos := hsink _ hlast_R
      rw [outDegreeIn_def] at hpos
      obtain ⟨w, hlast_w, hwR⟩ :=
        (Set.ncard_pos (Set.toFinite (outNeighborIn D R (Q.getLast hQ.ne_nil)))).mp hpos
      have hwQ : w ∈ Q := by
        by_contra hw_not
        have hQft : D.IsDirectedPathFromTo Q (Q.head hQ.ne_nil) (Q.getLast hQ.ne_nil) :=
          ⟨hQ, List.head?_eq_some_head hQ.ne_nil, List.getLast?_eq_some_getLast hQ.ne_nil⟩
        have hL := isDirectedPathFromTo_append hQft (isDirectedPathFromTo_singleton D w) hlast_w
          fun _ hx1 hx2 ↦ hw_not ((List.mem_singleton.mp hx2) ▸ hx1)
        have hLR : ∀ x ∈ Q ++ [w], x ∈ R := fun x hx ↦ by
          rcases List.mem_append.mp hx with hxQ | hxw
          · exact hQR x hxQ
          · exact (List.mem_singleton.mp hxw) ▸ hwR
        exact false_of_longer_path_in_R hQmax hL hLR (by simp)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
      have hil : i < Q.length - 1 := by
        by_contra hge
        have hieq : i = Q.length - 1 := by omega
        subst hieq
        rw [List.getLast_eq_getElem] at hlast_w
        exact hD.isLoopless.not_adj_self _ hlast_w
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := i) (len := Q.length - i)
        (by omega) (by omega)
      have hhead : cycAt Q hQ.ne_nil i = Q[i]'hi := by
        simp [cycAt_apply, Nat.mod_eq_of_lt hi]
      have htail : cycAt Q hQ.ne_nil (i + (Q.length - i) - 1) = Q.getLast hQ.ne_nil := by
        rw [List.getLast_eq_getElem]
        simp [cycAt_apply, show i + (Q.length - i) - 1 = Q.length - 1 by omega,
          Nat.mod_eq_of_lt (Nat.sub_lt hQ.length_pos one_pos)]
      rw [hhead, htail] at hseg
      have hcyc : D.IsDirectedCycle (rseg Q hQ.ne_nil i (Q.length - i)) := by
        have hh := hseg.2.1
        have hl := hseg.2.2
        rw [List.head?_eq_some_head hseg.1.ne_nil] at hh
        rw [List.getLast?_eq_some_getLast hseg.1.ne_nil] at hl
        refine ⟨hseg.1.ne_nil, hseg.1.nodup, hseg.1.isChain, ?_⟩
        rw [Option.some.inj hh, Option.some.inj hl]
        exact hlast_w
      have hm_lt := hmfree.lt_length_of_cycle hcyc
      simp only [rseg_length] at hm_lt
      omega
    rcases (by omega : Q.length = m + 1 ∨ Q.length = m + 2 ∨ Q.length = m + 3) with
      h1 | h2 | h3
    · exact hno (case_one_seymour hD hm3 hkm hant hmfree hv hvv hδ hsink hQ hQR hQmax h1)
    · exact hno (case_two_seymour hD hm3 hkm hant hmfree hv hvv hδ hsink hQ hQR hQmax h2)
    · exact hno (case_three_seymour hD hm3 hkm hant hmfree hv hvv hδ hsink hQ hQR hQmax h3)

end MainTheorem

end Papers.arxiv_2405_17797
