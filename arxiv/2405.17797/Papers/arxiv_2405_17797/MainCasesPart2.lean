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

public import Papers.arxiv_2405_17797.MainCasesPart1
public import Papers.arxiv_2405_17797.RequisiteResults

import Mathlib.Tactic.Linarith

/-!
# Case 3 Subcase 1 and Claims 3.2–3.3 for $k$-Anti-Transitive, $(k - 4)$-Free Digraphs

This auxiliary module proves Subcase 3.1 (`r_{m+2} → r_0`) and Claims 3.2–3.3 (`\label{cl.2}`
and `\label{cl.3}`) of Case 3 (`ℓ = m + 2`) in Section 3 of Mezher and Daamouch
(`arXiv:2405.17797`, Theorem 3.1) for `Papers.arxiv_2405_17797.MainCases`.

## Main declarations

- `case_three_one_seymour`
- `claim_three_two`
- `claim_three_three`

## Source correspondence

- `main.tex` (Section 3, lines 195–262):
  - Subcase 3.1 (`r_{m+2} → r_0`, lines 195–199).
  - Claim 3.2 (`\label{cl.2}`, lines 207–237).
  - Claim 3.3 (`\label{cl.3}`, lines 240–262).
-/

public section

open Finset Function

namespace Papers.arxiv_2405_17797

section CaseThreeHelpers

variable {V : Type*}

private lemma isDirectedPathFromTo_three_of_notin {D : Digraph V} (hD : D.IsOriented)
    {Q : List V} {a b c : V} (haQ : a ∈ Q) (hcQ : c ∉ Q)
    (hab : D.Adj a b) (hbc : D.Adj b c) :
    D.IsDirectedPathFromTo [a, b, c] a c := by
  have h1 : a ≠ b := hD.isLoopless.ne_of_adj hab
  have h2 : b ≠ c := hD.isLoopless.ne_of_adj hbc
  have h3 : a ≠ c := fun h ↦ hcQ (h ▸ haQ)
  refine ⟨⟨by simp, by simp [h1, h2, h3], ?_⟩, rfl, rfl⟩
  exact List.isChain_cons_cons.mpr
    ⟨hab, List.isChain_cons_cons.mpr ⟨hbc, List.isChain_singleton c⟩⟩

end CaseThreeHelpers

section CaseThreeClaims

variable {V : Type*}

/-- **Subcase 3.1 (`\label{t.main}`, `\ell = m + 2`, `r_{m+2} → r_0`)**: settles Case 3 when
the longest path `Q` of length `m + 2` in `D[N^+(v)]` closes to a directed `(m + 3)`-cycle. -/
lemma case_three_one_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 3)
    (hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) :
    HasSeymourVertex D := by
  let R : Set V := D.outNeighborSet v
  let r₀ : ℕ → V := cycAt Q hQ.ne_nil
  have hr₀R : ∀ i, r₀ i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub₀ : ∀ i, outNeighborIn D R (r₀ i) ⊆ {r₀ (i + 1), r₀ (i + 2), r₀ (i + 3)} := by
    intro i w hw
    obtain ⟨s, hs1, hs2, hEq⟩ := outNeighborIn_cycle_subset hD hQ hQR hQmax hmfree
      (by omega) hQlen hclose i w hw
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
    · exact .inl hEq
    · exact .inr (.inl hEq)
    · exact .inr (.inr hEq)
  have hdeg₀ : ∀ i, outDegreeIn D R (r₀ i) ≤ 3 := fun i ↦
    outDegreeIn_le_three_of_subset_triple (hsub₀ i)
  have hex_two : ∃ i < m + 3, outDegreeIn D R (r₀ i) ≤ 2 := by
    by_contra hnone
    push Not at hnone
    have hadj1 : ∀ i, D.Adj (r₀ i) (r₀ (i + 1)) := fun i ↦ cycAt_adj_succ_of_cycle hQ hclose i
    have hadj2 : ∀ i, D.Adj (r₀ i) (r₀ (i + 2)) := fun i ↦ by
      by_contra hnot
      have hsub2 : outNeighborIn D R (r₀ i) ⊆ {r₀ (i + 1), r₀ (i + 3)} := fun w hw ↦ by
        rcases hsub₀ i hw with rfl | rfl | rfl
        · exact .inl rfl
        · exact False.elim (hnot hw.1)
        · exact .inr rfl
      have hle2 := outDegreeIn_le_two_of_subset_pair hsub2
      have hge3 := hnone (i % (m + 3)) (Nat.mod_lt _ (by omega))
      have hmod_eq : r₀ (i % (m + 3)) = r₀ i := by simp [r₀, cycAt_apply, hQlen]
      rw [hmod_eq] at hge3
      omega
    have hadj3 : ∀ i, D.Adj (r₀ i) (r₀ (i + 3)) := fun i ↦ by
      by_contra hnot
      have hsub2 : outNeighborIn D R (r₀ i) ⊆ {r₀ (i + 1), r₀ (i + 2)} := fun w hw ↦ by
        rcases hsub₀ i hw with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact False.elim (hnot hw.1)
      have hle2 := outDegreeIn_le_two_of_subset_pair hsub2
      have hge3 := hnone (i % (m + 3)) (Nat.mod_lt _ (by omega))
      have hmod_eq : r₀ (i % (m + 3)) = r₀ i := by simp [r₀, cycAt_apply, hQlen]
      rw [hmod_eq] at hge3
      omega
    have hfront := isDirectedPathFromTo_pair hD (hadj3 0)
    have hback := isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := 5) (len := m - 2)
      (by omega) (by omega)
    rw [show 5 + (m - 2) - 1 = m + 2 by omega] at hback
    have hdisj : List.Disjoint [r₀ 0, r₀ 3] (rseg Q hQ.ne_nil 5 (m - 2)) := fun x hx1 hx2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl
      · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 5) (len := m - 2) (i := 0)
          (by omega) (by omega) hx2
      · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 5) (len := m - 2) (i := 3)
          (by omega) (by omega) hx2
    have hcyc := isDirectedPathFromTo_append hfront hback (hadj2 3) hdisj
    have hclose_m : D.Adj (r₀ (m + 2)) (r₀ 0) := by
      have h0_eq : r₀ (m + 2 + 1) = r₀ 0 := by
        simpa [r₀, hQlen] using cycAt_add_length Q hQ.ne_nil 0
      rw [← h0_eq]
      exact hadj1 (m + 2)
    exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp; omega) hclose_m
  obtain ⟨i₀, hi₀, hi₀_le⟩ := hex_two
  let r : ℕ → V := fun j ↦ r₀ (j + i₀ + 1)
  have hrR : ∀ j, r j ∈ R := fun j ↦ hr₀R _
  have hr_per : ∀ j, r (j + (m + 3)) = r j := fun j ↦ by
    simp [r, r₀, cycAt_apply, hQlen, show j + (m + 3) + i₀ + 1 = j + i₀ + 1 + (m + 3) by omega]
  have hsub_all : ∀ j, outNeighborIn D R (r j) ⊆ {r (j + 1), r (j + 2), r (j + 3)} :=
    fun j ↦ by
      have h1 : j + 1 + i₀ + 1 = (j + i₀ + 1) + 1 := by omega
      have h2 : j + 2 + i₀ + 1 = (j + i₀ + 1) + 2 := by omega
      have h3 : j + 3 + i₀ + 1 = (j + i₀ + 1) + 3 := by omega
      simpa [r, h1, h2, h3] using hsub₀ (j + i₀ + 1)
  have hdeg_all : ∀ j, outDegreeIn D R (r j) ≤ 3 := fun j ↦ hdeg₀ (j + i₀ + 1)
  have hdeg_in_last : outDegreeIn D R (r (m + 2)) ≤ 2 := by
    have hrm2_eq : r (m + 2) = r₀ i₀ := by
      simp [r, r₀, cycAt_apply, hQlen, show m + 2 + i₀ + 1 = i₀ + (m + 3) by omega]
    exact hrm2_eq ▸ hi₀_le
  have hdeg_last : D.outDegree (r (m + 2)) ≤ D.minOutDegree + 1 :=
    outDegree_le_succ_of_outDegreeIn_le_two hD hv hvv (hrR (m + 2)) hdeg_in_last
  have hlast_r0 : D.Adj (r (m + 2)) (r 0) := by
    have hr0_eq : r (m + 2 + 1) = r 0 := by simpa [Nat.add_assoc] using hr_per 0
    rw [← hr0_eq]
    simpa [r, r₀, show m + 2 + 1 + i₀ + 1 = m + 2 + i₀ + 1 + 1 by omega] using
      cycAt_adj_succ_of_cycle hQ hclose (m + 2 + i₀ + 1)
  have hsub_last : outNeighborIn D R (r (m + 2)) ⊆ {r 0, r 1, r 2} := by
    have h1 : r (m + 2 + 1) = r 0 := by simpa [Nat.add_assoc] using hr_per 0
    have h2 : r (m + 2 + 2) = r 1 := by
      simpa [show m + 2 + 2 = 1 + (m + 3) by omega] using hr_per 1
    have h3 : r (m + 2 + 3) = r 2 := by
      simpa [show m + 2 + 3 = 2 + (m + 3) by omega] using hr_per 2
    simpa [h1, h2, h3] using hsub_all (m + 2)
  obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR 1) (hrR (m + 1)) (hrR (m + 2))
    (by
      change outDegreeIn D R (r 1) + outDegreeIn D R (r (m + 1)) +
        outDegreeIn D R (r (m + 2)) ≤ D.minOutDegree + 1
      have h1 := hdeg_all 1
      have h2 := hdeg_all (m + 1)
      omega)
  have hz₁_1 : z₁ ∈ outNeighborCompl D R (r 1) := hz₁.1.1
  have hz₁_m1 : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.1.2
  have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 2)) := hz₁.2
  have hB : D.IsDirectedPathFromTo (rseg Q hQ.ne_nil (i₀ + 1) (m + 2)) (r 0) (r (m + 1)) := by
    simpa [r, r₀, show i₀ + 1 + (m + 2) - 1 = m + 1 + i₀ + 1 by omega] using
      isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := i₀ + 1) (len := m + 2)
        (by omega) (by omega)
  have hlast_not : r (m + 2) ∉ rseg Q hQ.ne_nil (i₀ + 1) (m + 2) :=
    notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := i₀ + 1) (len := m + 2)
      (i := m + 2 + i₀ + 1) (by omega) (by omega)
  have hB_mem : ∀ x ∈ rseg Q hQ.ne_nil (i₀ + 1) (m + 2), x ∈ R := fun _ hx ↦
    mem_R_of_mem_rseg hQR hx
  have hz₁_no_compl : ∀ z₂ ∈ outNeighborCompl D R (r (m + 2)), ¬ D.Adj z₁ z₂ := by
    intro z₂ hz₂ h12
    have hRpart := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r (m + 2)))
      hB hlast_r0 (fun _ hx1 hx2 ↦ hlast_not ((List.mem_singleton.mp hx1) ▸ hx2))
    have hZ := isDirectedPathFromTo_pair hD h12
    have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hz₁_last.2
      · exact (List.mem_singleton.mp hz') ▸ hz₂.2
    have hR_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil (i₀ + 1) (m + 2), x ∈ R :=
      fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
        · exact hB_mem x hx2
    exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m1.1 hR_mem hZ_notR (by simp; omega) hz₂.1
  have hnot_r0 : ¬ D.Adj z₁ (r 0) := by
    intro h10
    have hdisj12 : List.Disjoint [r (m + 2)] (rseg Q hQ.ne_nil (i₀ + 1) (m + 2)) :=
      fun _ hx1 hx2 ↦ hlast_not ((List.mem_singleton.mp hx1) ▸ hx2)
    exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D (r (m + 2)))
      (isDirectedPathFromTo_singleton D z₁) hB (hrR (m + 2)) hz₁_last.1 h10
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hrR (m + 2)) hB_mem
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1)
      hdisj12 (by simp; omega) (hrR (m + 1))
  have hnot_r2 : ¬ D.Adj z₁ (r 2) := by
    intro h12
    have hfront_seg : D.IsDirectedPathFromTo (rseg Q hQ.ne_nil (i₀ + 1) 2) (r 0) (r 1) := by
      simpa [r, r₀, show i₀ + 1 + 2 - 1 = 1 + i₀ + 1 by omega] using
        isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := i₀ + 1) (len := 2)
          (by omega) (by omega)
    have hlast_not2 : r (m + 2) ∉ rseg Q hQ.ne_nil (i₀ + 1) 2 :=
      notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := i₀ + 1) (len := 2)
        (i := m + 2 + i₀ + 1) (by omega) (by omega)
    have hL₁ := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r (m + 2)))
      hfront_seg hlast_r0 (fun _ hx1 hx2 ↦ hlast_not2 ((List.mem_singleton.mp hx1) ▸ hx2))
    have hL₂ : D.IsDirectedPathFromTo (rseg Q hQ.ne_nil (2 + i₀ + 1) m) (r 2) (r (m + 1)) := by
      simpa [r, r₀, show 2 + i₀ + 1 + m - 1 = m + 1 + i₀ + 1 by omega] using
        isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := 2 + i₀ + 1) (len := m)
          (by omega) (by omega)
    have hL₁_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil (i₀ + 1) 2, x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
      · exact mem_R_of_mem_rseg hQR hx2
    have hL₂_mem : ∀ x ∈ rseg Q hQ.ne_nil (2 + i₀ + 1) m, x ∈ R := fun _ hx ↦
      mem_R_of_mem_rseg hQR hx
    have hlast_notL2 : r (m + 2) ∉ rseg Q hQ.ne_nil (2 + i₀ + 1) m :=
      notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 2 + i₀ + 1) (len := m)
        (i := m + 2 + i₀ + 1) (by omega) (by omega)
    have hdisj_seg : List.Disjoint (rseg Q hQ.ne_nil (i₀ + 1) 2)
        (rseg Q hQ.ne_nil (2 + i₀ + 1) m) :=
      rseg_disjoint hQ.nodup hQ.ne_nil (a₁ := i₀ + 1) (len₁ := 2) (a₂ := 2 + i₀ + 1) (len₂ := m)
        (by omega) (by omega)
    have hdisj12 : List.Disjoint ([r (m + 2)] ++ rseg Q hQ.ne_nil (i₀ + 1) 2)
        (rseg Q hQ.ne_nil (2 + i₀ + 1) m) := fun x hx1 hx2 ↦ by
      rcases List.mem_append.mp hx1 with hxa | hxb
      · exact hlast_notL2 ((List.mem_singleton.mp hxa) ▸ hx2)
      · exact hdisj_seg hxb hx2
    exact contra_antiTrans_v_R_Z_R hD hant hL₁ (isDirectedPathFromTo_singleton D z₁) hL₂
      (hrR (m + 2)) hz₁_1.1 h12 hL₁_mem hL₂_mem
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1)
      hdisj12 (by simp; omega) (hrR (m + 1))
  have hnot_r1 : ¬ D.Adj z₁ (r 1) := hD hz₁_1.1
  have hno_out : ∀ w, D.Adj (r (m + 2)) w → ¬ D.Adj z₁ w := by
    intro w hw h1w
    by_cases hwR : w ∈ R
    · rcases hsub_last ⟨hw, hwR⟩ with rfl | rfl | rfl
      · exact hnot_r0 h1w
      · exact hnot_r1 h1w
      · exact hnot_r2 h1w
    · exact hz₁_no_compl w ⟨hw, hwR⟩ h1w
  have hr0_r1 : D.Adj (r 0) (r 1) := by
    simpa [r, r₀, show 1 + i₀ + 1 = 0 + i₀ + 1 + 1 by omega] using
      cycAt_adj_succ_of_cycle hQ hclose (0 + i₀ + 1)
  have hr1_r2 : D.Adj (r 1) (r 2) := by
    simpa [r, r₀, show 2 + i₀ + 1 = 1 + i₀ + 1 + 1 by omega] using
      cycAt_adj_succ_of_cycle hQ hclose (1 + i₀ + 1)
  by_cases hlast_r1 : D.Adj (r (m + 2)) (r 1)
  · have hnot_last_r2 : ¬ D.Adj (r (m + 2)) (r 2) := by
      intro hlast_r2
      have h012 : ({r 0, r 1, r 2} : Set V) ⊆ outNeighborIn D R (r (m + 2)) := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hlast_r0, hrR 0⟩
        · exact ⟨hlast_r1, hrR 1⟩
        · exact ⟨hlast_r2, hrR 2⟩
      have hne01 : r 0 ≠ r 1 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0 + i₀ + 1)
        (j := 1 + i₀ + 1) (by omega) (by omega)
      have hne02 : r 0 ≠ r 2 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0 + i₀ + 1)
        (j := 2 + i₀ + 1) (by omega) (by omega)
      have hne12 : r 1 ≠ r 2 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 1 + i₀ + 1)
        (j := 2 + i₀ + 1) (by omega) (by omega)
      have hnc := Set.ncard_le_ncard h012 (Set.toFinite _)
      have h0_not : r 0 ∉ ({r 1, r 2} : Set V) := by simp [hne01, hne02]
      rw [Set.ncard_insert_of_notMem h0_not (Set.toFinite _), Set.ncard_pair hne12,
        ← outDegreeIn_def] at hnc
      omega
    have hr2_2nd : r 2 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r1 hr1_r2 hnot_last_r2
    exact ⟨r (m + 2), isSeymourVertex_of_adj_singleton_zero hD hz₁_last.1 hdeg_last hno_out
      hr2_2nd hnot_r2⟩
  · have hr1_2nd : r 1 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r0 hr0_r1 hlast_r1
    exact ⟨r (m + 2), isSeymourVertex_of_adj_singleton_zero hD hz₁_last.1 hdeg_last hno_out
      hr1_2nd hnot_r1⟩

private lemma claim_three_two_out_subset {D : Digraph V} (hD : D.IsOriented)
    {m : ℕ} (hm3 : 3 ≤ m) (hmfree : IsMFree D m)
    {v : V} {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 3)
    {u : V} (huR : u ∈ D.outNeighborSet v) (huQ : u ∉ Q)
    (hm1u : D.Adj (cycAt Q hQ.ne_nil (m + 1)) u) :
    outNeighborIn D (D.outNeighborSet v) u ⊆ {cycAt Q hQ.ne_nil 1, cycAt Q hQ.ne_nil 2} := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  intro w ⟨huw, hwR⟩
  have hwQ : w ∈ Q := by
    by_contra hw_not
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 2)
      (by omega) (by omega)
    rw [show 0 + (m + 2) - 1 = m + 1 by omega] at hseg
    have hdisj : List.Disjoint (rseg Q hQ.ne_nil 0 (m + 2)) [u, w] := fun x hx1 hx2 ↦ by
      rcases List.mem_cons.mp hx2 with rfl | hx2'
      · exact huQ (mem_Q_of_mem_rseg hx1)
      · exact hw_not ((List.mem_singleton.mp hx2') ▸ mem_Q_of_mem_rseg hx1)
    have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_pair hD huw) hm1u hdisj
    have hLR : ∀ x ∈ rseg Q hQ.ne_nil 0 (m + 2) ++ [u, w], x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact mem_R_of_mem_rseg hQR hx1
      · rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact huR
        · exact (List.mem_singleton.mp hx2') ▸ hwR
    exact false_of_longer_path_in_R hQmax hL hLR (by simp; omega)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
  have hci : Q[i]'hi = r i := by simp [r, cycAt_apply, Nat.mod_eq_of_lt hi]
  rw [hci] at huw ⊢
  by_cases hi0 : i = 0
  · subst hi0
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 3)
      (by omega) (by omega)
    rw [show 0 + (m + 3) - 1 = m + 2 by omega] at hseg
    have hL := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D u) hseg huw
      fun x hx1 hx2 ↦ huQ ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
    have hLR : ∀ x ∈ [u] ++ rseg Q hQ.ne_nil 0 (m + 3), x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (List.mem_singleton.mp hx1) ▸ huR
      · exact mem_R_of_mem_rseg hQR hx2
    exact False.elim (false_of_longer_path_in_R hQmax hL hLR (by simp; omega))
  · by_cases him2 : i = m + 2
    · subst him2
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 2)
        (by omega) (by omega)
      rw [show 0 + (m + 2) - 1 = m + 1 by omega] at hseg
      have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 0 (m + 2) :=
        notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 0) (len := m + 2) (i := m + 2)
          (by omega) (by omega)
      have hdisj : List.Disjoint (rseg Q hQ.ne_nil 0 (m + 2)) [u, r (m + 2)] :=
        fun x hx1 hx2 ↦ by
          rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact huQ (mem_Q_of_mem_rseg hx1)
          · exact hm2_not ((List.mem_singleton.mp hx2') ▸ hx1)
      have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_pair hD huw) hm1u hdisj
      have hLR : ∀ x ∈ rseg Q hQ.ne_nil 0 (m + 2) ++ [u, r (m + 2)], x ∈ R := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact mem_R_of_mem_rseg hQR hx1
        · rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact huR
          · exact (List.mem_singleton.mp hx2') ▸ hrR (m + 2)
      exact False.elim (false_of_longer_path_in_R hQmax hL hLR (by simp; omega))
    · by_cases hi12 : i = 1 ∨ i = 2
      · rcases hi12 with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := i) (len := m + 2 - i)
          (by omega) (by omega)
        rw [show i + (m + 2 - i) - 1 = m + 1 by omega] at hseg
        have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D u) hm1u
          fun x hx1 hx2 ↦ huQ ((List.mem_singleton.mp hx2) ▸ mem_Q_of_mem_rseg hx1)
        exact False.elim (false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) huw)

private lemma claim_three_two_branchA [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    {Q' : List V} (hQ' : D.IsDirectedPath Q') (hQ'R : ∀ x ∈ Q', x ∈ D.outNeighborSet v)
    (hQ'max : ∀ Q'' : List V, D.IsDirectedPath Q'' → (∀ x ∈ Q'', x ∈ D.outNeighborSet v) →
      Q''.length ≤ Q'.length)
    (hQ'len : Q'.length = m + 3)
    (hnot_close : ¬ D.Adj (Q'.getLast hQ'.ne_nil) (Q'.head hQ'.ne_nil))
    (hlast_r1 : D.Adj (cycAt Q' hQ'.ne_nil (m + 2)) (cycAt Q' hQ'.ne_nil 1))
    {r₃ : V} (hr₃R : r₃ ∈ D.outNeighborSet v) (hr₃Q : r₃ ∉ Q')
    (hm1_r₃ : D.Adj (cycAt Q' hQ'.ne_nil (m + 1)) r₃) :
    D.IsSeymourVertex (cycAt Q' hQ'.ne_nil (m + 2)) := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q' hQ'.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ'.ne_nil hQ'R i
  have hsub_last : outNeighborIn D R (r (m + 2)) ⊆ {r 1, r 2} := by
    intro w hw
    have hrm2_eq : r (m + 2) = cycAt Q' hQ'.ne_nil (Q'.length - 1) := by simp [r, hQ'len]
    rw [hrm2_eq] at hw
    obtain ⟨i, hi, hw_eq⟩ := outNeighborIn_last_subset_head_range hD hQ' hQ'R hQ'max hmfree
      (by omega) w hw
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exfalso
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hnot_close
      have h0_eq : cycAt Q' hQ'.ne_nil 0 = Q'[0]'hQ'.length_pos := by simp [cycAt_apply]
      have hl_eq : cycAt Q' hQ'.ne_nil (Q'.length - 1) =
          Q'[Q'.length - 1]'(Nat.sub_lt hQ'.length_pos one_pos) := by
        simp [cycAt_apply, Nat.mod_eq_of_lt (Nat.sub_lt hQ'.length_pos one_pos)]
      exact hnot_close (hl_eq ▸ h0_eq ▸ hw_eq ▸ hw.1)
    · exact .inl hw_eq
    · exact .inr hw_eq
  have hdeg_in_last : outDegreeIn D R (r (m + 2)) ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair hsub_last
  have hdeg_last : D.outDegree (r (m + 2)) ≤ D.minOutDegree + 1 :=
    outDegree_le_succ_of_outDegreeIn_le_two hD hv hvv (hrR (m + 2)) hdeg_in_last
  have hsub_r₃ : outNeighborIn D R r₃ ⊆ {r 1, r 2} :=
    claim_three_two_out_subset hD hm3 hmfree hQ' hQ'R hQ'max hQ'len hr₃R hr₃Q hm1_r₃
  have hdeg_r₃ : outDegreeIn D R r₃ ≤ 2 := outDegreeIn_le_two_of_subset_pair hsub_r₃
  obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_two hD hv hvv (hrR (m + 2)) hr₃R (by
    change outDegreeIn D R (r (m + 2)) + outDegreeIn D R r₃ ≤ D.minOutDegree
    omega)
  have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 2)) := hz₁.1
  have hz₁_r₃ : z₁ ∈ outNeighborCompl D R r₃ := hz₁.2
  have hnot_r1 : ¬ D.Adj z₁ (r 1) := by
    intro h11
    have hseg := isDirectedPathFromTo_rseg_of_path hQ' (a := 1) (len := m + 2)
      (by omega) (by omega)
    rw [show 1 + (m + 2) - 1 = m + 2 by omega] at hseg
    have hdisj : List.Disjoint [r₃] (rseg Q' hQ'.ne_nil 1 (m + 2)) := fun _ hx1 hx2 ↦
      hr₃Q ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
    exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D r₃)
      (isDirectedPathFromTo_singleton D z₁) hseg hr₃R hz₁_r₃.1 h11
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R)
      (fun x hx ↦ mem_R_of_mem_rseg hQ'R hx)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD hr₃R hz₁_r₃.1)
      hdisj (by simp; omega) (hrR (m + 2))
  have hnot_r2 : ¬ D.Adj z₁ (r 2) := by
    intro h12
    have hseg := isDirectedPathFromTo_rseg_of_path hQ' (a := 2) (len := m + 1)
      (by omega) (by omega)
    rw [show 2 + (m + 1) - 1 = m + 2 by omega] at hseg
    have hr1_not : r 1 ∉ rseg Q' hQ'.ne_nil 2 (m + 1) :=
      notMem_rseg_of_lo hQ'.nodup hQ'.ne_nil (a := 2) (len := m + 1) (i := 1)
        (by omega) (by omega)
    have hL₂ := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D (r 1))
      hlast_r1 (fun _ hx1 hx2 ↦ hr1_not ((List.mem_singleton.mp hx2) ▸ hx1))
    have hL₂_mem : ∀ x ∈ rseg Q' hQ'.ne_nil 2 (m + 1) ++ [r 1], x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact mem_R_of_mem_rseg hQ'R hx1
      · exact (List.mem_singleton.mp hx2) ▸ hrR 1
    have hdisj : List.Disjoint [r₃] (rseg Q' hQ'.ne_nil 2 (m + 1) ++ [r 1]) := fun _ hx1 hx2 ↦
      hr₃Q ((List.mem_singleton.mp hx1) ▸ (by
        rcases List.mem_append.mp hx2 with hxa | hxb
        · exact mem_Q_of_mem_rseg hxa
        · exact (List.mem_singleton.mp hxb) ▸ cycAt_mem_Q Q' hQ'.ne_nil 1))
    exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D r₃)
      (isDirectedPathFromTo_singleton D z₁) hL₂ hr₃R hz₁_r₃.1 h12
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R) hL₂_mem
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD hr₃R hz₁_r₃.1)
      hdisj (by simp; omega) (hrR 1)
  have hnot_r3 : ¬ D.Adj z₁ (r 3) := by
    intro h13
    have hseg := isDirectedPathFromTo_rseg_of_path hQ' (a := 3) (len := m)
      (by omega) (by omega)
    rw [show 3 + m - 1 = m + 2 by omega] at hseg
    have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ' (i := 1) (by omega)
    have hr1_not : r 1 ∉ rseg Q' hQ'.ne_nil 3 m :=
      notMem_rseg_of_lo hQ'.nodup hQ'.ne_nil (a := 3) (len := m) (i := 1) (by omega) (by omega)
    have hr2_not : r 2 ∉ rseg Q' hQ'.ne_nil 3 m :=
      notMem_rseg_of_lo hQ'.nodup hQ'.ne_nil (a := 3) (len := m) (i := 2) (by omega) (by omega)
    have hdisj12 : List.Disjoint (rseg Q' hQ'.ne_nil 3 m) [r 1, r 2] := fun x hx1 hx2 ↦ by
      rcases List.mem_cons.mp hx2 with rfl | hx2'
      · exact hr1_not hx1
      · exact hr2_not ((List.mem_singleton.mp hx2') ▸ hx1)
    have hL₂ := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_pair hD hr1_r2)
      hlast_r1 hdisj12
    have hL₂_mem : ∀ x ∈ rseg Q' hQ'.ne_nil 3 m ++ [r 1, r 2], x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact mem_R_of_mem_rseg hQ'R hx1
      · rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact hrR 1
        · exact (List.mem_singleton.mp hx2') ▸ hrR 2
    have hdisj : List.Disjoint [r₃] (rseg Q' hQ'.ne_nil 3 m ++ [r 1, r 2]) := fun _ hx1 hx2 ↦
      hr₃Q ((List.mem_singleton.mp hx1) ▸ (by
        rcases List.mem_append.mp hx2 with hxa | hxb
        · exact mem_Q_of_mem_rseg hxa
        · rcases List.mem_cons.mp hxb with rfl | hxb'
          · exact cycAt_mem_Q Q' hQ'.ne_nil 1
          · exact (List.mem_singleton.mp hxb') ▸ cycAt_mem_Q Q' hQ'.ne_nil 2))
    exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D r₃)
      (isDirectedPathFromTo_singleton D z₁) hL₂ hr₃R hz₁_r₃.1 h13
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R) hL₂_mem
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD hr₃R hz₁_r₃.1)
      hdisj (by simp; omega) (hrR 2)
  have hz₁_no_compl : ∀ z₂ ∈ outNeighborCompl D R (r (m + 2)), ¬ D.Adj z₁ z₂ := by
    intro z₂ hz₂ h12
    have hseg := isDirectedPathFromTo_rseg_of_path hQ' (a := 1) (len := m + 1)
      (by omega) (by omega)
    rw [show 1 + (m + 1) - 1 = m + 1 by omega] at hseg
    have hm2_not : r (m + 2) ∉ rseg Q' hQ'.ne_nil 1 (m + 1) :=
      notMem_rseg_of_hi hQ'.nodup hQ'.ne_nil (a := 1) (len := m + 1) (i := m + 2)
        (by omega) (by omega)
    have hR1 := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r (m + 2)))
      hseg hlast_r1 (fun _ hx1 hx2 ↦ hm2_not ((List.mem_singleton.mp hx1) ▸ hx2))
    have hr3_not : r₃ ∉ [r (m + 2)] ++ rseg Q' hQ'.ne_nil 1 (m + 1) := fun hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hr₃Q ((List.mem_singleton.mp hx1) ▸ cycAt_mem_Q Q' hQ'.ne_nil (m + 2))
      · exact hr₃Q (mem_Q_of_mem_rseg hx2)
    have hRpart := isDirectedPathFromTo_append hR1 (isDirectedPathFromTo_singleton D r₃) hm1_r₃
      (fun _ hx1 hx2 ↦ hr3_not ((List.mem_singleton.mp hx2) ▸ hx1))
    have hZ := isDirectedPathFromTo_pair hD h12
    have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hz₁_last.2
      · exact (List.mem_singleton.mp hz') ▸ hz₂.2
    have hR_mem : ∀ x ∈ ([r (m + 2)] ++ rseg Q' hQ'.ne_nil 1 (m + 1)) ++ [r₃], x ∈ R :=
      fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hxa | hxb
          · exact (List.mem_singleton.mp hxa) ▸ hrR (m + 2)
          · exact mem_R_of_mem_rseg hQ'R hxb
        · exact (List.mem_singleton.mp hx2) ▸ hr₃R
    exact contra_antiTrans_R_Z hant hRpart hZ hz₁_r₃.1 hR_mem hZ_notR (by simp; omega) hz₂.1
  have hno_out := no_out_of_subset_pair hsub_last hnot_r1 hnot_r2 hz₁_no_compl
  have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ' (i := 1) (by omega)
  have hr2_r3 : D.Adj (r 2) (r 3) := cycAt_adj_succ_of_path hQ' (i := 2) (by omega)
  by_cases hlast_r2 : D.Adj (r (m + 2)) (r 2)
  · have hnot_last_r3 : ¬ D.Adj (r (m + 2)) (r 3) := by
      intro h3
      have hne13 : r 1 ≠ r 3 := cycAt_ne_of_lt hQ'.nodup hQ'.ne_nil (i := 1) (j := 3)
        (by omega) (by omega)
      have hne23 : r 2 ≠ r 3 := cycAt_ne_of_lt hQ'.nodup hQ'.ne_nil (i := 2) (j := 3)
        (by omega) (by omega)
      rcases hsub_last ⟨h3, hrR 3⟩ with h | h
      · exact hne13.symm h
      · exact hne23.symm h
    have hr3_2nd : r 3 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r2 hr2_r3 hnot_last_r3
    exact isSeymourVertex_of_adj_singleton_zero hD hz₁_last.1 hdeg_last hno_out hr3_2nd hnot_r3
  · have hr2_2nd : r 2 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r1 hr1_r2 hlast_r2
    exact isSeymourVertex_of_adj_singleton_zero hD hz₁_last.1 hdeg_last hno_out hr2_2nd hnot_r2

private lemma claim_three_two_non_r1 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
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
    (hsub_last : outNeighborIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 2)) ⊆
      {cycAt Q hQ.ne_nil 1, cycAt Q hQ.ne_nil 2})
    (hnot_last_r1 : ¬ D.Adj (cycAt Q hQ.ne_nil (m + 2)) (cycAt Q hQ.ne_nil 1))
    {w : V} (hwR : w ∈ D.outNeighborSet v) (hwQ : w ∉ Q)
    (hm1_w : D.Adj (cycAt Q hQ.ne_nil (m + 1)) w) (hw_r1 : D.Adj w (cycAt Q hQ.ne_nil 1)) :
    D.IsSeymourVertex (cycAt Q hQ.ne_nil (m + 2)) := by
  let R : Set V := D.outNeighborSet v
  let X : Set V := D.secondOutNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub_last2 : outNeighborIn D R (r (m + 2)) ⊆ {r 2} := fun y hy ↦ by
    rcases hsub_last hy with rfl | rfl
    · exact False.elim (hnot_last_r1 hy.1)
    · exact Set.mem_singleton _
  obtain ⟨hlast_in, hdeg_in_last, hlast_r2⟩ :=
    outNeighborIn_eq_singleton_of_subset hsub_last2 (hsink _ (hrR (m + 2)))
  have hdeg_last : D.outDegree (r (m + 2)) = D.minOutDegree :=
    (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 2)) hdeg_in_last).1
  by_contra hnot_sey
  have h2deg_last : D.secondOutDegree (r (m + 2)) ≤ D.minOutDegree - 1 := by
    change ¬ D.IsSeymourVertex (r (m + 2)) at hnot_sey
    rw [Digraph.isSeymourVertex_iff, hdeg_last] at hnot_sey; omega
  have hcompl_last : outNeighborCompl D R (r (m + 2)) = X := by
    have hsub := outNeighborCompl_subset_secondOutNeighborSet hD (hrR (m + 2))
    have hpart := outDegreeIn_add_outDegreeCompl D R (r (m + 2))
    rw [hdeg_in_last, hdeg_last, outDegreeCompl_def] at hpart
    have hX_le : X.ncard ≤ D.minOutDegree - 1 := by rwa [← D.secondOutDegree_def]
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hXcard : X.ncard = D.minOutDegree - 1 := by
    have hpart := outDegreeIn_add_outDegreeCompl D R (r (m + 2))
    rw [hdeg_in_last, hdeg_last, outDegreeCompl_def, hcompl_last] at hpart
    omega
  have hsub_w := claim_three_two_out_subset hD hm3 hmfree hQ hQR hQmax hQlen hwR hwQ hm1_w
  have hdeg_in_w : outDegreeIn D R w ≤ 2 := outDegreeIn_le_two_of_subset_pair hsub_w
  have hcompl_w_sub : outNeighborCompl D R w ⊆ X :=
    outNeighborCompl_subset_secondOutNeighborSet hD hwR
  have hdiff_w : (X \ outNeighborCompl D R w).ncard ≤ 1 := by
    have hpart := outDegreeIn_add_outDegreeCompl D R w
    have hmin_w := D.minOutDegree_le w
    have hpartX := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (outNeighborCompl D R w)
      (Set.toFinite _)
    rw [Set.inter_eq_right.mpr hcompl_w_sub, ← outDegreeCompl_def] at hpartX
    omega
  let Sin : Set V := {z₂ ∈ X | ∃ z₁ ∈ X, D.Adj z₁ z₂}
  have hSin_sub : Sin ⊆ X \ outNeighborCompl D R w := by
    rintro z₂ ⟨hz₂X, z₁, hz₁X, hz₁₂⟩
    refine ⟨hz₂X, fun hz₂C ↦ ?_⟩
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 2)
      (by omega) (by omega)
    rw [show 1 + (m + 2) - 1 = m + 2 by omega] at hseg
    have hz₁_last : D.Adj (r (m + 2)) z₁ := ((Set.ext_iff.mp hcompl_last z₁).mpr hz₁X).1
    have hZ := isDirectedPathFromTo_pair hD hz₁₂
    have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
      rcases List.mem_cons.mp hz with hzz₁ | hz'
      · exact hzz₁ ▸ ((Set.ext_iff.mp hcompl_last z₁).mpr hz₁X).2
      · exact (List.mem_singleton.mp hz') ▸ hz₂C.2
    have hdisj : List.Disjoint ([w] ++ rseg Q hQ.ne_nil 1 (m + 2)) [z₁, z₂] := fun x hx1 hx2 ↦ by
      rcases List.mem_append.mp hx1 with hxw | hxq
      · have hxw' : x = w := List.mem_singleton.mp hxw
        subst hxw'
        rcases List.mem_cons.mp hx2 with hxz₁ | hx2'
        · exact ((Set.ext_iff.mp hcompl_last z₁).mpr hz₁X).2 (hxz₁ ▸ hwR)
        · exact hz₂C.2 ((List.mem_singleton.mp hx2') ▸ hwR)
      · exact hZ_notR x hx2 (mem_R_of_mem_rseg hQR hxq)
    have hL₁ := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D w) hseg hw_r1
      fun _ hx1 hx2 ↦ hwQ ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
    have hL := isDirectedPathFromTo_append hL₁ hZ hz₁_last hdisj
    exact false_of_isDirectedPathFromTo_antiTrans hant hL (by simp; omega) hz₂C.1
  have hSin_le : Sin.ncard ≤ 1 :=
    (Set.ncard_le_ncard hSin_sub (Set.toFinite _)).trans hdiff_w
  have hex_sink : ∃ zStar ∈ X, ∀ y ∈ X, ¬ D.Adj zStar y := by
    by_cases hSin0 : Sin = ∅
    · obtain ⟨zStar, hzStar⟩ := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
      refine ⟨zStar, hzStar, fun y hy hadj ↦ ?_⟩
      have hySin : y ∈ Sin := ⟨hy, zStar, hzStar, hadj⟩
      rw [hSin0] at hySin
      exact hySin
    · have hSin_pos : 0 < Sin.ncard := (Set.ncard_pos (Set.toFinite Sin)).mpr
        (Set.nonempty_iff_ne_empty.mpr hSin0)
      obtain ⟨zStar, hzStar_eq⟩ := Set.ncard_eq_one.mp (by omega : Sin.ncard = 1)
      have hzStar_mem : zStar ∈ Sin := hzStar_eq ▸ Set.mem_singleton zStar
      refine ⟨zStar, hzStar_mem.1, fun y hy hadj ↦ ?_⟩
      by_cases hyz : y = zStar
      · subst hyz; exact hD.isLoopless.not_adj_self _ hadj
      · have hySin : y ∈ Sin := ⟨hy, zStar, hzStar_mem.1, hadj⟩
        rw [hzStar_eq] at hySin
        exact hyz hySin
  obtain ⟨zStar, hzStarX, hzStar_no⟩ := hex_sink
  have hzStar_last : D.Adj (r (m + 2)) zStar := ((Set.ext_iff.mp hcompl_last zStar).mpr hzStarX).1
  have hzStar_sub : D.outNeighborSet zStar \ {r 2} ⊆ D.secondOutNeighborSet (r (m + 2)) := by
    intro y ⟨hy1, hy2⟩
    refine (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
      ⟨⟨zStar, hzStar_last, hy1⟩, fun hlast_y ↦ ?_⟩
    by_cases hyR : y ∈ R
    · exact hy2 (hsub_last2 ⟨hlast_y, hyR⟩)
    · have hyX : y ∈ X := by
        rw [← hcompl_last]
        exact ⟨hlast_y, hyR⟩
      exact hzStar_no y hyX hy1
  have hnc_zStar := Set.ncard_le_ncard hzStar_sub (Set.toFinite _)
  rw [← D.secondOutDegree_def] at hnc_zStar
  have hpart_zStar := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (D.outNeighborSet zStar) ({r 2} : Set V) (Set.toFinite _)
  rw [← D.outDegree_def] at hpart_zStar
  have hzStar_deg := D.minOutDegree_le zStar
  have hzStar_r2 : D.Adj zStar (r 2) := by
    by_contra hnot
    have hinter0 : D.outNeighborSet zStar ∩ ({r 2} : Set V) = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hy rfl; exact hnot hy
    rw [hinter0, Set.ncard_empty, zero_add] at hpart_zStar
    omega
  have hinter_r2 : D.outNeighborSet zStar ∩ ({r 2} : Set V) = {r 2} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hzStar_r2)
  rw [hinter_r2, Set.ncard_singleton] at hpart_zStar
  have hsec_eq : D.outNeighborSet zStar \ {r 2} = D.secondOutNeighborSet (r (m + 2)) :=
    Set.eq_of_subset_of_ncard_le hzStar_sub (by rw [← D.secondOutDegree_def]; omega)
      (Set.toFinite _)
  have hr2_r3 : D.Adj (r 2) (r 3) := cycAt_adj_succ_of_path hQ (i := 2) (by omega)
  have hne23 : r 2 ≠ r 3 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 2) (j := 3)
    (by omega) (by omega)
  have hr3_sec : r 3 ∈ D.secondOutNeighborSet (r (m + 2)) :=
    secondOutNeighbor_of_subset_singleton hD hlast_r2 hr2_r3 (hrR 3) hne23.symm hsub_last2
  have hzStar_r3 : D.Adj zStar (r 3) := ((Set.ext_iff.mp hsec_eq (r 3)).mpr hr3_sec).1
  have hex_z₀ : ∃ z₀ ∈ X, D.Adj (r 2) z₀ := by
    by_contra hno_z₀
    push Not at hno_z₀
    have hr2_sub : D.outNeighborSet (r 2) ⊆ D.secondOutNeighborSet (r (m + 2)) := by
      intro u hu
      refine (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
        ⟨⟨r 2, hlast_r2, hu⟩, fun hlast_u ↦ ?_⟩
      by_cases huR : u ∈ R
      · exact hD.isLoopless.not_adj_self (r 2) ((hsub_last2 ⟨hlast_u, huR⟩) ▸ hu)
      · exact hno_z₀ u (hcompl_last ▸ ⟨hlast_u, huR⟩) hu
    have hnc_r2 := Set.ncard_le_ncard hr2_sub (Set.toFinite _)
    rw [← D.outDegree_def, ← D.secondOutDegree_def] at hnc_r2
    have hmin_r2 := D.minOutDegree_le (r 2)
    omega
  obtain ⟨z₀, hz₀X, hr2_z₀⟩ := hex_z₀
  have hz₀_ne_zStar : z₀ ≠ zStar := fun h ↦ hD hzStar_r2 (h ▸ hr2_z₀)
  have hlast_z₀ : D.Adj (r (m + 2)) z₀ := ((Set.ext_iff.mp hcompl_last z₀).mpr hz₀X).1
  have hzStar_notR : zStar ∉ R := ((Set.ext_iff.mp hcompl_last zStar).mpr hzStarX).2
  have hz₀_notR : z₀ ∉ R := ((Set.ext_iff.mp hcompl_last z₀).mpr hz₀X).2
  have hL₁ := isDirectedPathFromTo_pair hD hzStar_last
  have hL₂ := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m - 1) (by omega) (by omega)
  rw [show 3 + (m - 1) - 1 = m + 1 by omega] at hL₂
  have hdisj12 : List.Disjoint [r (m + 2), zStar] (rseg Q hQ.ne_nil 3 (m - 1)) :=
    fun x hx1 hx2 ↦ by
      rcases List.mem_cons.mp hx1 with rfl | hx1'
      · exact notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 3) (len := m - 1) (i := m + 2)
          (by omega) (by omega) hx2
      · exact hzStar_notR ((List.mem_singleton.mp hx1') ▸ mem_R_of_mem_rseg hQR hx2)
  have hL₁₂ := isDirectedPathFromTo_append hL₁ hL₂ hzStar_r3 hdisj12
  have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (i := 1) (by omega)
  have hne_w_r1 : w ≠ r 1 := hD.isLoopless.ne_of_adj hw_r1
  have hne_w_r2 : w ≠ r 2 := fun h ↦ hwQ (h ▸ cycAt_mem_Q Q hQ.ne_nil 2)
  have hne_r1_r2 : r 1 ≠ r 2 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 1) (j := 2)
    (by omega) (by omega)
  have hne_w_z₀ : w ≠ z₀ := fun h ↦ hz₀_notR (h ▸ hwR)
  have hne_r1_z₀ : r 1 ≠ z₀ := fun h ↦ hz₀_notR (h ▸ hrR 1)
  have hne_r2_z₀ : r 2 ≠ z₀ := hD.isLoopless.ne_of_adj hr2_z₀
  have hL₃ : D.IsDirectedPathFromTo [w, r 1, r 2, z₀] w z₀ := by
    refine ⟨⟨by simp, by simp [hne_w_r1, hne_w_r2, hne_w_z₀, hne_r1_r2, hne_r1_z₀, hne_r2_z₀],
      ?_⟩, rfl, rfl⟩
    exact List.isChain_cons_cons.mpr ⟨hw_r1, List.isChain_cons_cons.mpr
      ⟨hr1_r2, List.isChain_cons_cons.mpr ⟨hr2_z₀, List.isChain_singleton z₀⟩⟩⟩
  have hdisj123 : List.Disjoint ([r (m + 2), zStar] ++ rseg Q hQ.ne_nil 3 (m - 1))
      [w, r 1, r 2, z₀] := fun x hx1 hx2 ↦ by
    have hx1R_or : x ∈ R ∨ x = zStar := by
      rcases List.mem_append.mp hx1 with hxa | hxb
      · rcases List.mem_cons.mp hxa with rfl | hxa'
        · exact .inl (hrR (m + 2))
        · exact .inr (List.mem_singleton.mp hxa')
      · exact .inl (mem_R_of_mem_rseg hQR hxb)
    rcases List.mem_cons.mp hx2 with rfl | hx2'
    · rcases List.mem_append.mp hx1 with hxa | hxb
      · rcases List.mem_cons.mp hxa with hxm2 | hxz
        · exact hwQ (hxm2 ▸ cycAt_mem_Q Q hQ.ne_nil (m + 2))
        · exact hzStar_notR ((List.mem_singleton.mp hxz) ▸ hwR)
      · exact hwQ (mem_Q_of_mem_rseg hxb)
    · rcases List.mem_cons.mp hx2' with rfl | hx2''
      · rcases List.mem_append.mp hx1 with hxa | hxb
        · rcases List.mem_cons.mp hxa with hxm2 | hxz
          · exact cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 1) (j := m + 2)
              (by omega) (by omega) hxm2
          · exact hzStar_notR ((List.mem_singleton.mp hxz) ▸ hrR 1)
        · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m - 1) (i := 1)
            (by omega) (by omega) hxb
      · rcases List.mem_cons.mp hx2'' with rfl | hx2'''
        · rcases List.mem_append.mp hx1 with hxa | hxb
          · rcases List.mem_cons.mp hxa with hxm2 | hxz
            · exact cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 2) (j := m + 2)
                (by omega) (by omega) hxm2
            · exact hzStar_notR ((List.mem_singleton.mp hxz) ▸ hrR 2)
          · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m - 1) (i := 2)
              (by omega) (by omega) hxb
        · have hx_z₀ : x = z₀ := List.mem_singleton.mp hx2'''
          subst hx_z₀
          rcases hx1R_or with hxR | hxz
          · exact hz₀_notR hxR
          · exact hz₀_ne_zStar hxz
  have hL := isDirectedPathFromTo_append hL₁₂ hL₃ hm1_w hdisj123
  exact false_of_isDirectedPathFromTo_antiTrans hant hL (by simp; omega) hlast_z₀

/-- **Claim 3.2**: in Case 3 Subcase 2 (`r_{m+2} ↛ r_0`), if `r_{m+1}` has an
out-neighbor `r₃ ∈ R \ Q`, then `r_{m+2}` is a Seymour vertex. -/
lemma claim_three_two [Fintype V] {D : Digraph V} (hD : D.IsOriented)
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
    (hnot_close : ¬ D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil))
    (hsub_last : outNeighborIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 2)) ⊆
      {cycAt Q hQ.ne_nil 1, cycAt Q hQ.ne_nil 2})
    {r₃ : V} (hr₃R : r₃ ∈ D.outNeighborSet v) (hr₃Q : r₃ ∉ Q)
    (hm1_r₃ : D.Adj (cycAt Q hQ.ne_nil (m + 1)) r₃) :
    D.IsSeymourVertex (cycAt Q hQ.ne_nil (m + 2)) := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  by_cases hex_r1 : ∃ w ∈ outNeighborIn D R (r (m + 1)), w ≠ r 0 ∧ D.Adj w (r 1)
  · obtain ⟨w, ⟨hm1_w, hwR⟩, hw_ne0, hw_r1⟩ := hex_r1
    by_cases hwQ : w ∈ Q
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
      have hwi : Q[i]'hi = r i := by simp [r, cycAt_apply, Nat.mod_eq_of_lt hi]
      rw [hwi] at hm1_w hw_ne0 hw_r1
      have him2 : i = m + 2 := by
        by_contra hne
        by_cases hi0 : i = 0
        · subst hi0; exact hw_ne0 rfl
        · by_cases hi1 : i = 1
          · subst hi1; exact hD.isLoopless.not_adj_self _ hw_r1
          · by_cases him1 : i = m + 1
            · subst him1; exact hD.isLoopless.not_adj_self _ hm1_w
            · exact no_backward_chord_of_isMFree hQ hmfree (i := i) (j := m + 1)
                (by omega) (by omega) (by omega) hm1_w
      subst him2
      exact claim_three_two_branchA hD hm3 hk hant hmfree hv hvv hδ hQ hQR hQmax
        hQlen hnot_close hw_r1 hr₃R hr₃Q hm1_r₃
    · by_cases hlast_r1 : D.Adj (r (m + 2)) (r 1)
      · exact claim_three_two_branchA hD hm3 hk hant hmfree hv hvv hδ hQ hQR hQmax
          hQlen hnot_close hlast_r1 hr₃R hr₃Q hm1_r₃
      · exact claim_three_two_non_r1 hD hm3 hk hant hmfree hv hvv hδ hsink hQ hQR hQmax
          hQlen hsub_last hlast_r1 hwR hwQ hm1_w hw_r1
  · push Not at hex_r1
    have hnot_last_r1 : ¬ D.Adj (r (m + 2)) (r 1) := by
      have hm1_m2 : D.Adj (r (m + 1)) (r (m + 2)) :=
        cycAt_adj_succ_of_path hQ (i := m + 1) (by omega)
      have hne0 : r (m + 2) ≠ r 0 := (cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0) (j := m + 2)
        (by omega) (by omega)).symm
      exact hex_r1 (r (m + 2)) ⟨hm1_m2, hrR (m + 2)⟩ hne0
    have hnot_r₃_r1 : ¬ D.Adj r₃ (r 1) :=
      hex_r1 r₃ ⟨hm1_r₃, hr₃R⟩ fun h ↦ hr₃Q (h ▸ cycAt_mem_Q Q hQ.ne_nil 0)
    have hsub_last2 : outNeighborIn D R (r (m + 2)) ⊆ {r 2} := fun w hw ↦ by
      rcases hsub_last hw with rfl | rfl
      · exact False.elim (hnot_last_r1 hw.1)
      · exact Set.mem_singleton _
    obtain ⟨_, hdeg_in_last, hlast_r2⟩ :=
      outNeighborIn_eq_singleton_of_subset hsub_last2 (hsink _ (hrR (m + 2)))
    have hdeg_last : D.outDegree (r (m + 2)) = D.minOutDegree :=
      (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 2)) hdeg_in_last).1
    have hsub_r₃ : outNeighborIn D R r₃ ⊆ {r 2} := fun w hw ↦ by
      rcases claim_three_two_out_subset hD hm3 hmfree hQ hQR hQmax hQlen hr₃R hr₃Q hm1_r₃
          hw with rfl | rfl
      · exact False.elim (hnot_r₃_r1 hw.1)
      · exact Set.mem_singleton _
    obtain ⟨_, hdeg_in_r₃, _⟩ := outNeighborIn_eq_singleton_of_subset hsub_r₃ (hsink r₃ hr₃R)
    have hdeg_m1 : outDegreeIn D R (r (m + 1)) + 2 ≤ D.minOutDegree := by
      have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
      have hne : r m ≠ r (m + 1) :=
        cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := m) (j := m + 1) (by omega) (by omega)
      have hm_m1 : D.Adj (r m) (r (m + 1)) := cycAt_adj_succ_of_path hQ (i := m) (by omega)
      have hle := outDegreeIn_le_sub_two (hrR m) (hrR (m + 1)) hne (hD hm_m1)
        (hD.isLoopless.not_adj_self _)
      omega
    obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR (m + 1)) (hrR (m + 2)) hr₃R (by
      change outDegreeIn D R (r (m + 1)) + outDegreeIn D R (r (m + 2)) +
        outDegreeIn D R r₃ ≤ D.minOutDegree + 1
      rw [hdeg_in_last, hdeg_in_r₃]
      omega)
    have hz₁_m1 : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.1.1
    have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 2)) := hz₁.1.2
    have hz₁_r₃ : z₁ ∈ outNeighborCompl D R r₃ := hz₁.2
    have hnot_r3 : ¬ D.Adj z₁ (r 3) := by
      intro h13
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m - 1)
        (by omega) (by omega)
      rw [show 3 + (m - 1) - 1 = m + 1 by omega] at hseg
      have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D z₁) hz₁_m1.1
        fun _ hx1 hx2 ↦ hz₁_m1.2 ((List.mem_singleton.mp hx2) ▸ mem_R_of_mem_rseg hQR hx1)
      exact false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) h13
    have hr2_r3 : D.Adj (r 2) (r 3) := cycAt_adj_succ_of_path hQ (i := 2) (by omega)
    have hne_32 : r 3 ≠ r 2 := (hD.isLoopless.ne_of_adj hr2_r3).symm
    have hr3_2nd : r 3 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_subset_singleton hD hlast_r2 hr2_r3 (hrR 3) hne_32 hsub_last2
    by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 2))).ncard ≤ 1
    · exact isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1 hdeg_last.le hle1
        hr3_2nd hnot_r3
    · obtain ⟨z₂, hz₂, h12⟩ := exists_compl_adj_of_inter_ge_two_singleton hsub_last2 hle1
      have hz₂_no : ∀ z₃ ∈ outNeighborCompl D R (r (m + 2)), ¬ D.Adj z₂ z₃ := by
        intro z₃ hz₃ h23
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m)
          (by omega) (by omega)
        rw [show 2 + m - 1 = m + 1 by omega] at hseg
        have hm2_not : r (m + 2) ∉ rseg Q hQ.ne_nil 2 m :=
          notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 2) (len := m) (i := m + 2)
            (by omega) (by omega)
        have hR1 := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r (m + 2)))
          hseg hlast_r2 (fun _ hx1 hx2 ↦ hm2_not ((List.mem_singleton.mp hx1) ▸ hx2))
        have hr3_not : r₃ ∉ [r (m + 2)] ++ rseg Q hQ.ne_nil 2 m := fun hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hr₃Q ((List.mem_singleton.mp hx1) ▸ cycAt_mem_Q Q hQ.ne_nil (m + 2))
          · exact hr₃Q (mem_Q_of_mem_rseg hx2)
        have hRpart := isDirectedPathFromTo_append hR1 (isDirectedPathFromTo_singleton D r₃)
          hm1_r₃ (fun _ hx1 hx2 ↦ hr3_not ((List.mem_singleton.mp hx2) ▸ hx1))
        have hZ := isDirectedPathFromTo_triple hD h12 h23
        have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hz₁_last.2
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · exact hz₂.2
            · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
        have hR_mem : ∀ x ∈ ([r (m + 2)] ++ rseg Q hQ.ne_nil 2 m) ++ [r₃], x ∈ R :=
          fun x hx ↦ by
            rcases List.mem_append.mp hx with hx1 | hx2
            · rcases List.mem_append.mp hx1 with hxa | hxb
              · exact (List.mem_singleton.mp hxa) ▸ hrR (m + 2)
              · exact mem_R_of_mem_rseg hQR hxb
            · exact (List.mem_singleton.mp hx2) ▸ hr₃R
        exact contra_antiTrans_R_Z hant hRpart hZ hz₁_r₃.1 hR_mem hZ_notR
          (by simp; omega) hz₃.1
      have hnot_z₂_r3 : ¬ D.Adj z₂ (r 3) := by
        intro h23
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
          (by omega) (by omega)
        rw [show 3 + m - 1 = m + 2 by omega] at hseg
        have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 m :=
          notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 2) (by omega) (by omega)
        have hL₂ := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D (r 2))
          hlast_r2 (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx2) ▸ hx1))
        have hL₂_mem : ∀ x ∈ rseg Q hQ.ne_nil 3 m ++ [r 2], x ∈ R := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact mem_R_of_mem_rseg hQR hx1
          · exact (List.mem_singleton.mp hx2) ▸ hrR 2
        have hdisj : List.Disjoint [r₃] (rseg Q hQ.ne_nil 3 m ++ [r 2]) := fun _ hx1 hx2 ↦
          hr₃Q ((List.mem_singleton.mp hx1) ▸ (by
            rcases List.mem_append.mp hx2 with hxa | hxb
            · exact mem_Q_of_mem_rseg hxa
            · exact (List.mem_singleton.mp hxb) ▸ cycAt_mem_Q Q hQ.ne_nil 2))
        have hZ := isDirectedPathFromTo_pair hD h12
        have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hz₁_last.2
          · exact (List.mem_singleton.mp hz') ▸ hz₂.2
        have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ne_v_of_adj_of_mem_R hD hr₃R hz₁_r₃.1
          · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
        exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D r₃) hZ hL₂
          hr₃R hz₁_r₃.1 h23 (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R) hL₂_mem
          hZ_notR hZ_nev hdisj (by simp; omega) (hrR 2)
      have hle1_z₂ := ncard_inter_le_one_of_subset_singleton hsub_last2 hz₂_no
      exact isSeymourVertex_of_adj_le_one_singleton hD hz₂.1 hdeg_last.le hle1_z₂
        hr3_2nd hnot_z₂_r3

/-- **Claim 3.3**: in Case 3 Subcase 2 (`r_{m+2} ↛ r_0`), assuming
`N^+_{R \setminus B}(r_{m+1}) = ∅`, if `r_2` has an out-neighbor `r₃ ∈ R \ Q`, then `r_{m+2}` is
a Seymour vertex. -/
lemma claim_three_three [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 3)
    (hsub_last : outNeighborIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 2)) ⊆
      {cycAt Q hQ.ne_nil 1, cycAt Q hQ.ne_nil 2})
    (hdeg_m1 : outDegreeIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 1)) ≤ 3)
    {r₃ : V} (hr₃R : r₃ ∈ D.outNeighborSet v) (hr₃Q : r₃ ∉ Q)
    (hr2_r₃ : D.Adj (cycAt Q hQ.ne_nil 2) r₃) :
    D.IsSeymourVertex (cycAt Q hQ.ne_nil (m + 2)) := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hdeg_in_last : outDegreeIn D R (r (m + 2)) ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair hsub_last
  have hdeg_last : D.outDegree (r (m + 2)) ≤ D.minOutDegree + 1 :=
    outDegree_le_succ_of_outDegreeIn_le_two hD hv hvv (hrR (m + 2)) hdeg_in_last
  have hnot_r₃_r0 : ¬ D.Adj r₃ (r 0) := by
    intro h30
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 3)
      (by omega) (by omega)
    rw [show 0 + (m + 3) - 1 = m + 2 by omega] at hseg
    have hL := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D r₃) hseg h30
      fun _ hx1 hx2 ↦ hr₃Q ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
    have hLR : ∀ x ∈ [r₃] ++ rseg Q hQ.ne_nil 0 (m + 3), x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact (List.mem_singleton.mp hx1) ▸ hr₃R
      · exact mem_R_of_mem_rseg hQR hx2
    exact false_of_longer_path_in_R hQmax hL hLR (by simp; omega)
  have hnot_r₃_r3 : ¬ D.Adj r₃ (r 3) := by
    intro h33
    have hseg1 := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := 3) (by omega) (by omega)
    rw [show 0 + 3 - 1 = 2 by omega] at hseg1
    have hseg2 := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m) (by omega) (by omega)
    rw [show 3 + m - 1 = m + 2 by omega] at hseg2
    have hv_not1 : v ∉ rseg Q hQ.ne_nil 0 3 := fun hx ↦
      hD.isLoopless.not_adj_self v (mem_R_of_mem_rseg hQR hx)
    have hvR1 := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D v) hseg1 (hrR 0)
      fun _ hx1 hx2 ↦ hv_not1 ((List.mem_singleton.mp hx1) ▸ hx2)
    have hr3_nev : r₃ ≠ v := ne_v_of_adj_of_mem_R hD (hrR 2) hr2_r₃
    have hr3_not1 : r₃ ∉ [v] ++ rseg Q hQ.ne_nil 0 3 := fun hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hr3_nev (List.mem_singleton.mp hx1)
      · exact hr₃Q (mem_Q_of_mem_rseg hx2)
    have hvR1r3 := isDirectedPathFromTo_append hvR1 (isDirectedPathFromTo_singleton D r₃) hr2_r₃
      fun _ hx1 hx2 ↦ hr3_not1 ((List.mem_singleton.mp hx2) ▸ hx1)
    have hdisj : List.Disjoint (([v] ++ rseg Q hQ.ne_nil 0 3) ++ [r₃])
        (rseg Q hQ.ne_nil 3 m) := fun x hx1 hx2 ↦ by
      rcases List.mem_append.mp hx1 with hx1' | hxr
      · rcases List.mem_append.mp hx1' with hxv | hxseg
        · exact hD.isLoopless.not_adj_self v
            ((List.mem_singleton.mp hxv) ▸ mem_R_of_mem_rseg hQR hx2)
        · exact rseg_disjoint hQ.nodup hQ.ne_nil (a₁ := 0) (len₁ := 3) (a₂ := 3) (len₂ := m)
            (by omega) (by omega) hxseg hx2
      · exact hr₃Q ((List.mem_singleton.mp hxr) ▸ mem_Q_of_mem_rseg hx2)
    have hL := isDirectedPathFromTo_append hvR1r3 hseg2 h33 hdisj
    exact false_of_isDirectedPathFromTo_antiTrans hant hL (by simp; omega) (hrR (m + 2))
  have hdeg_r₃ : outDegreeIn D R r₃ + 4 ≤ D.minOutDegree := by
    have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
    have hne02 : r 0 ≠ r 2 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0) (j := 2)
      (by omega) (by omega)
    have hne03 : r 0 ≠ r 3 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0) (j := 3)
      (by omega) (by omega)
    have hne23 : r 2 ≠ r 3 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 2) (j := 3)
      (by omega) (by omega)
    have hne0r : r 0 ≠ r₃ := fun h ↦ hr₃Q (h ▸ cycAt_mem_Q Q hQ.ne_nil 0)
    have hne2r : r 2 ≠ r₃ := fun h ↦ hr₃Q (h ▸ cycAt_mem_Q Q hQ.ne_nil 2)
    have hne3r : r 3 ≠ r₃ := fun h ↦ hr₃Q (h ▸ cycAt_mem_Q Q hQ.ne_nil 3)
    have hle := outDegreeIn_le_sub_four (hrR 0) (hrR 2) (hrR 3) hr₃R hne02 hne03 hne0r hne23
      hne2r hne3r hnot_r₃_r0 (hD hr2_r₃) hnot_r₃_r3 (hD.isLoopless.not_adj_self _)
    omega
  have hdeg_m1' : outDegreeIn D R (r (m + 1)) ≤ 3 := hdeg_m1
  obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR (m + 1)) (hrR (m + 2)) hr₃R (by
    change outDegreeIn D R (r (m + 1)) + outDegreeIn D R (r (m + 2)) +
      outDegreeIn D R r₃ ≤ D.minOutDegree + 1
    omega)
  have hz₁_m1 : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.1.1
  have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 2)) := hz₁.1.2
  have hz₁_r₃ : z₁ ∈ outNeighborCompl D R r₃ := hz₁.2
  have hnot_z₁_r1 : ¬ D.Adj z₁ (r 1) := by
    intro h11
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m) (by omega) (by omega)
    rw [show 3 + m - 1 = m + 2 by omega] at hseg
    have hr1_not : r 1 ∉ rseg Q hQ.ne_nil 3 m :=
      notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 1) (by omega) (by omega)
    have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 m :=
      notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 2) (by omega) (by omega)
    have hL₂_0 := isDirectedPathFromTo_three_of_notin hD (cycAt_mem_Q Q hQ.ne_nil 1) hr₃Q
      (cycAt_adj_succ_of_path hQ (i := 1) (by omega)) hr2_r₃
    have hdisj : List.Disjoint (rseg Q hQ.ne_nil 3 m) [r 1, r 2, r₃] := fun x hx1 hx2 ↦ by
      rcases List.mem_cons.mp hx2 with rfl | hx2'
      · exact hr1_not hx1
      · rcases List.mem_cons.mp hx2' with rfl | hx2''
        · exact hr2_not hx1
        · exact hr₃Q ((List.mem_singleton.mp hx2'') ▸ mem_Q_of_mem_rseg hx1)
    have hL₂_mem : ∀ x ∈ [r 1, r 2, r₃], x ∈ R := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrR 1
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hrR 2
        · exact (List.mem_singleton.mp hx'') ▸ hr₃R
    exact contra_antiTrans_v_R_Z_R hD hant hseg (isDirectedPathFromTo_singleton D z₁) hL₂_0
      (hrR 3) hz₁_last.1 h11 (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hL₂_mem
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
      (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1)
      hdisj (by simp; omega) hr₃R
  by_cases hlast_r2 : D.Adj (r (m + 2)) (r 2)
  · have hr2_r3 : D.Adj (r 2) (r 3) := cycAt_adj_succ_of_path hQ (i := 2) (by omega)
    have hnot_last_r3 : ¬ D.Adj (r (m + 2)) (r 3) := by
      intro h3
      have hne13 : r 1 ≠ r 3 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 1) (j := 3)
        (by omega) (by omega)
      have hne23 : r 2 ≠ r 3 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 2) (j := 3)
        (by omega) (by omega)
      rcases hsub_last ⟨h3, hrR 3⟩ with h | h
      · exact hne13.symm h
      · exact hne23.symm h
    have hr3_2nd : r 3 ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r2 hr2_r3 hnot_last_r3
    have hnot_last_r₃ : ¬ D.Adj (r (m + 2)) r₃ := fun h ↦ by
      rcases hsub_last ⟨h, hr₃R⟩ with h1 | h2
      · exact hr₃Q (h1 ▸ cycAt_mem_Q Q hQ.ne_nil 1)
      · exact hr₃Q (h2 ▸ cycAt_mem_Q Q hQ.ne_nil 2)
    have hr₃_2nd : r₃ ∈ D.secondOutNeighborSet (r (m + 2)) :=
      secondOutNeighbor_of_not_adj hD hlast_r2 hr2_r₃ hnot_last_r₃
    have hne_3_r₃ : r 3 ≠ r₃ := fun h ↦ hr₃Q (h ▸ cycAt_mem_Q Q hQ.ne_nil 3)
    have hnot_z₁_r₃ : ¬ D.Adj z₁ r₃ := by
      intro h1r
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 2)
        (by omega) (by omega)
      rw [show 1 + (m + 2) - 1 = m + 2 by omega] at hseg
      have hdisj : List.Disjoint (rseg Q hQ.ne_nil 1 (m + 2)) [r₃] := fun _ hx1 hx2 ↦
        hr₃Q ((List.mem_singleton.mp hx2) ▸ mem_Q_of_mem_rseg hx1)
      exact contra_antiTrans_v_R_Z_R hD hant hseg (isDirectedPathFromTo_singleton D z₁)
        (isDirectedPathFromTo_singleton D r₃) (hrR 1) hz₁_last.1 h1r
        (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R)
        (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hz₁_last.2)
        (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1)
        hdisj (by simp; omega) hr₃R
    have hnot_z₁_r3 : ¬ D.Adj z₁ (r 3) := by
      intro h13
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m - 1)
        (by omega) (by omega)
      rw [show 3 + (m - 1) - 1 = m + 1 by omega] at hseg
      have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D z₁) hz₁_m1.1
        fun _ hx1 hx2 ↦ hz₁_m1.2 ((List.mem_singleton.mp hx2) ▸ mem_R_of_mem_rseg hQR hx1)
      exact false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) h13
    by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 2))).ncard ≤ 1
    · exact isSeymourVertex_of_adj_le_one_pair hD hz₁_last.1 hdeg_last hle1 hr3_2nd hr₃_2nd
        hne_3_r₃ hnot_z₁_r3 hnot_z₁_r₃
    · obtain ⟨z₂, hz₂, h12⟩ :=
        exists_compl_adj_of_inter_ge_two_pair hsub_last hnot_z₁_r1 hle1
      have hnot_z₂_r₃ : ¬ D.Adj z₂ r₃ := by
        intro h2r
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 1)
          (by omega) (by omega)
        rw [show 1 + (m + 1) - 1 = m + 1 by omega] at hseg
        have hdisj : List.Disjoint (rseg Q hQ.ne_nil 1 (m + 1)) [r₃] := fun _ hx1 hx2 ↦
          hr₃Q ((List.mem_singleton.mp hx2) ▸ mem_Q_of_mem_rseg hx1)
        have hZ := isDirectedPathFromTo_pair hD h12
        have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hz₁_last.2
          · exact (List.mem_singleton.mp hz') ▸ hz₂.2
        have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₁_m1.1
          · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
        exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_singleton D r₃)
          (hrR 1) hz₁_m1.1 h2r (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
          (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R) hZ_notR hZ_nev hdisj
          (by simp; omega) hr₃R
      by_cases hno₂ : ∀ w, D.Adj (r (m + 2)) w → ¬ D.Adj z₂ w
      · exact isSeymourVertex_of_adj_singleton_zero hD hz₂.1 hdeg_last hno₂ hr₃_2nd hnot_z₂_r₃
      · have hnot_z₂_r1 : ¬ D.Adj z₂ (r 1) := by
          intro h21
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 4) (len := m - 1)
            (by omega) (by omega)
          rw [show 4 + (m - 1) - 1 = m + 2 by omega] at hseg
          have hr1_not : r 1 ∉ rseg Q hQ.ne_nil 4 (m - 1) :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 4) (len := m - 1) (i := 1)
              (by omega) (by omega)
          have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 4 (m - 1) :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 4) (len := m - 1) (i := 2)
              (by omega) (by omega)
          have hL₂_0 := isDirectedPathFromTo_three_of_notin hD (cycAt_mem_Q Q hQ.ne_nil 1) hr₃Q
            (cycAt_adj_succ_of_path hQ (i := 1) (by omega)) hr2_r₃
          have hdisj : List.Disjoint (rseg Q hQ.ne_nil 4 (m - 1)) [r 1, r 2, r₃] :=
            fun x hx1 hx2 ↦ by
              rcases List.mem_cons.mp hx2 with rfl | hx2'
              · exact hr1_not hx1
              · rcases List.mem_cons.mp hx2' with rfl | hx2''
                · exact hr2_not hx1
                · exact hr₃Q ((List.mem_singleton.mp hx2'') ▸ mem_Q_of_mem_rseg hx1)
          have hL₂_mem : ∀ x ∈ [r 1, r 2, r₃], x ∈ R := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hrR 1
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact hrR 2
              · exact (List.mem_singleton.mp hx'') ▸ hr₃R
          have hZ := isDirectedPathFromTo_pair hD h12
          have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hz₁_last.2
            · exact (List.mem_singleton.mp hz') ▸ hz₂.2
          have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1
            · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
          exact contra_antiTrans_v_R_Z_R hD hant hseg hZ hL₂_0 (hrR 4) hz₁_last.1 h21
            (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hL₂_mem hZ_notR hZ_nev hdisj
            (by simp; omega) hr₃R
        have hnot_z₂_r2 : ¬ D.Adj z₂ (r 2) := by
          intro h22
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
            (by omega) (by omega)
          rw [show 3 + m - 1 = m + 2 by omega] at hseg
          have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 m :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 2)
              (by omega) (by omega)
          have hdisj : List.Disjoint (rseg Q hQ.ne_nil 3 m) [r 2, r₃] := fun x hx1 hx2 ↦ by
            rcases List.mem_cons.mp hx2 with rfl | hx2'
            · exact hr2_not hx1
            · exact hr₃Q ((List.mem_singleton.mp hx2') ▸ mem_Q_of_mem_rseg hx1)
          have hL₂_mem : ∀ x ∈ [r 2, r₃], x ∈ R := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hrR 2
            · exact (List.mem_singleton.mp hx') ▸ hr₃R
          have hZ := isDirectedPathFromTo_pair hD h12
          have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hz₁_last.2
            · exact (List.mem_singleton.mp hz') ▸ hz₂.2
          have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1
            · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
          exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_pair hD hr2_r₃)
            (hrR 3) hz₁_last.1 h22 (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hL₂_mem
            hZ_notR hZ_nev hdisj (by simp; omega) hr₃R
        obtain ⟨z₃, hz₃, h23⟩ :=
          exists_compl_adj_of_inter_ge_one_pair hsub_last hnot_z₂_r1 hnot_z₂_r2 hno₂
        have hnot_z₃_r1 : ¬ D.Adj z₃ (r 1) := by
          intro h31
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
            (by omega) (by omega)
          rw [show 3 + m - 1 = m + 2 by omega] at hseg
          have hr1_not : r 1 ∉ rseg Q hQ.ne_nil 3 m :=
            notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 1)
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
          exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_singleton D (r 1))
            (hrR 3) hz₁_last.1 h31 (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
            (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hrR 1) hZ_notR hZ_nev
            (fun _ hx1 hx2 ↦ hr1_not ((List.mem_singleton.mp hx2) ▸ hx1))
            (by simp; omega) (hrR 1)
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
          exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_singleton D (r 2))
            (hrR 3) hz₁_last.1 h32 (fun _ hx ↦ mem_R_of_mem_rseg hQR hx)
            (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hrR 2) hZ_notR hZ_nev
            (fun _ hx1 hx2 ↦ hr2_not ((List.mem_singleton.mp hx2) ▸ hx1))
            (by simp; omega) (hrR 2)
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
          have hR_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil 2 m, x ∈ R := fun x hx ↦ by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
            · exact mem_R_of_mem_rseg hQR hx2
          exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m1.1 hR_mem hZ_notR
            (by simp; omega) hz₄.1
        have hnot_z₃_r3 : ¬ D.Adj z₃ (r 3) := by
          intro h33
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
            (by omega) (by omega)
          rw [show 3 + m - 1 = m + 2 by omega] at hseg
          have hZ := isDirectedPathFromTo_triple hD h12 h23
          have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hz₁_last.2
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact hz₂.2
              · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
          have hZ_nev : ∀ z ∈ [z₁, z₂, z₃], z ≠ v := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ne_v_of_adj_of_mem_R hD hr₃R hz₁_r₃.1
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
              · exact (List.mem_singleton.mp hz'') ▸
                  ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₃.1
          have hdisj : List.Disjoint [r₃] (rseg Q hQ.ne_nil 3 m) := fun _ hx1 hx2 ↦
            hr₃Q ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
          exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D r₃) hZ hseg
            hr₃R hz₁_r₃.1 h33 (fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hr₃R)
            (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR hZ_nev hdisj
            (by simp; omega) (hrR (m + 2))
        exact isSeymourVertex_of_adj_singleton_zero hD hz₃.1 hdeg_last
          (no_out_of_subset_pair hsub_last hnot_z₃_r1 hnot_z₃_r2 hz₃_no) hr3_2nd hnot_z₃_r3
  · have hsub_last1 : outNeighborIn D R (r (m + 2)) ⊆ {r 1} := fun w hw ↦ by
      rcases hsub_last hw with rfl | rfl
      · exact Set.mem_singleton _
      · exact False.elim (hlast_r2 hw.1)
    obtain ⟨_, hdeg_in_last, hlast_r1⟩ :=
      outNeighborIn_eq_singleton_of_subset hsub_last1 (hsink _ (hrR (m + 2)))
    have hdeg_last1 : D.outDegree (r (m + 2)) = D.minOutDegree :=
      (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 2)) hdeg_in_last).1
    by_cases hno₁ : ∀ w, D.Adj (r (m + 2)) w → ¬ D.Adj z₁ w
    · exact isSeymourVertex_of_adj_no_out hD hz₁_last.1 hdeg_last1.le hno₁
    · obtain ⟨z₂, hz₂, h12⟩ :=
        exists_compl_adj_of_inter_ge_one_singleton hsub_last1 hnot_z₁_r1 hno₁
      have hnot_z₂_r1 : ¬ D.Adj z₂ (r 1) := by
        intro h21
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 3) (len := m)
          (by omega) (by omega)
        rw [show 3 + m - 1 = m + 2 by omega] at hseg
        have hr1_not : r 1 ∉ rseg Q hQ.ne_nil 3 m :=
          notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 1) (by omega) (by omega)
        have hr2_not : r 2 ∉ rseg Q hQ.ne_nil 3 m :=
          notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 3) (len := m) (i := 2) (by omega) (by omega)
        have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (i := 1) (by omega)
        have hdisj : List.Disjoint (rseg Q hQ.ne_nil 3 m) [r 1, r 2] := fun x hx1 hx2 ↦ by
          rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact hr1_not hx1
          · exact hr2_not ((List.mem_singleton.mp hx2') ▸ hx1)
        have hL₂_mem : ∀ x ∈ [r 1, r 2], x ∈ R := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hrR 1
          · exact (List.mem_singleton.mp hx') ▸ hrR 2
        have hZ := isDirectedPathFromTo_pair hD h12
        have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hz₁_last.2
          · exact (List.mem_singleton.mp hz') ▸ hz₂.2
        have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₁_last.1
          · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 2)) hz₂.1
        exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_pair hD hr1_r2)
          (hrR 3) hz₁_last.1 h21 (fun _ hx ↦ mem_R_of_mem_rseg hQR hx) hL₂_mem
          hZ_notR hZ_nev hdisj (by simp; omega) (hrR 2)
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
        have hR_mem : ∀ x ∈ [r (m + 2)] ++ rseg Q hQ.ne_nil 1 (m + 1), x ∈ R := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 2)
          · exact mem_R_of_mem_rseg hQR hx2
        exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m1.1 hR_mem hZ_notR
          (by simp; omega) hz₃.1
      exact isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_last1.le
        (no_out_of_subset_singleton hsub_last1 hnot_z₂_r1 hz₂_no)

end CaseThreeClaims

end Papers.arxiv_2405_17797
