module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.DualTreeCovers

import Mathlib.Tactic.Linarith

/-!
# Combinatorial upper bounds for contiguous boundary guarding (Section 2)

This module formalizes Section 2 of *Contiguous Boundary Guarding* (`arXiv:2412.15053`):

* **Lemma 1 (`cover_lemma`, `main.tex:155-164`)**: for every simple polygon with `n ≥ 8` vertices,
  either (1) one vertex covers `6` consecutive edges, (2) two vertices cover `7` consecutive edges,
  or (3) two vertices cover two disjoint chains of `4` consecutive edges each (`8` edges total).
* **Theorem 1 upper bound (`contiguous_guard_upper_bound`, `main.tex:192-196`)**: every simple
  polygon with `n ≥ 4` vertices can be contiguously guarded by at most `⌊(n - 2) / 2⌋` vertex
  guards, hence `optGuardNumber poly ≤ (n - 2) / 2`.
* **Sharpness note at `n = 8` (`eight_gon_two_guards`)**: every simple `8`-gon admits a contiguous
  guarding of size at most `2 < 3 = ⌊(8 - 2) / 2⌋`, witnessing that the tightness statement in
  `main.tex:195` holds for `n ∈ {4, 5}` and infinitely many even and odd `n` (specifically
  `n = 4k + 2` and `n = 4k + 3`, constructed in `LowerBound.lean`), rather than every even `n ≥ 4`.

## Main results

* `Papers.arxiv_2412_15053.cover_lemma`: Lemma 1 (`main.tex:155-164`).
* `Papers.arxiv_2412_15053.contiguous_guard_upper_bound`: Theorem 1 upper bound
  (`main.tex:192-196`).
* `Papers.arxiv_2412_15053.eight_gon_two_guards`: every simple `8`-gon is guarded by `≤ 2`
  contiguous vertex guards.
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Lemma 1 (`cover_lemma`, `main.tex:155-164`) -/

/-- Helper: given disjoint 4-arc `A` and 3-arc `B` (`n ≥ 8`), plus an edge `e` adjacent to `B`
that is covered together with `B` by `v_B`, either `e ∈ A` (so `A ∪ B` is `7` consecutive edges
covered by `v_A, v_B`) or `e ∉ A` (so `A` and `B ∪ {e}` are two disjoint `4`-arcs). -/
private theorem combine_four_and_three_plus_one {n : ℕ} [NeZero n] (_hn : 8 ≤ n)
    {poly : Polygon ℂ n} {vA vB sA sB : Fin n}
    (hdisj : Disjoint (cyclicEdgeArc n sA 4) (cyclicEdgeArc n sB 3))
    (hcovA : VertexCoversEdges poly vA (cyclicEdgeArc n sA 4))
    (hcovB : VertexCoversEdges poly vB (cyclicEdgeArc n (prevVertex sB) 4) ∨
      VertexCoversEdges poly vB (cyclicEdgeArc n sB 4)) :
    (∃ v₁ v₂ start : Fin n, ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ = 7 ∧
        VertexCoversEdges poly v₁ (cyclicEdgeArc n start k₁) ∧
        VertexCoversEdges poly v₂ (cyclicEdgeArc n (shiftFin start k₁) k₂)) ∨
      (∃ v₁ v₂ s₁ s₂ : Fin n, Disjoint (cyclicEdgeArc n s₁ 4) (cyclicEdgeArc n s₂ 4) ∧
        VertexCoversEdges poly v₁ (cyclicEdgeArc n s₁ 4) ∧
        VertexCoversEdges poly v₂ (cyclicEdgeArc n s₂ 4)) := by
  rcases hcovB with hleft | hright
  · by_cases hmem : prevVertex sB ∈ cyclicEdgeArc n sA 4
    · obtain ⟨j, hj, hj_eq⟩ := mem_cyclicEdgeArc_iff.mp hmem
      have hj3 : j = 3 := by
        by_contra hne
        have hnext_mem : sB ∈ cyclicEdgeArc n sA 4 := by
          rw [← nextVertex_prevVertex sB, ← hj_eq, ← shiftFin_succ]
          exact mem_cyclicEdgeArc_iff.mpr ⟨j + 1, by omega, rfl⟩
        exact Finset.disjoint_left.mp hdisj hnext_mem
          (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero sB⟩)
      have hsB_eq : shiftFin sA 4 = sB := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, shiftFin_succ, ← hj3, hj_eq, nextVertex_prevVertex]
      left
      refine ⟨vA, vB, sA, 4, 3, by omega, by omega, rfl, hcovA, ?_⟩
      rw [hsB_eq]
      refine hleft.subset ?_
      rw [← cyclicEdgeArc_cons_left]
      exact Finset.subset_insert _ _
    · right
      refine ⟨vA, vB, sA, prevVertex sB, ?_, hcovA, hleft⟩
      rw [← cyclicEdgeArc_cons_left]
      exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩
  · by_cases hmem : shiftFin sB 3 ∈ cyclicEdgeArc n sA 4
    · obtain ⟨j, hj, hj_eq⟩ := mem_cyclicEdgeArc_iff.mp hmem
      have hj0 : j = 0 := by
        by_contra hne
        have hprev_mem : shiftFin sB 2 ∈ cyclicEdgeArc n sA 4 := by
          have : shiftFin sA (j - 1) = shiftFin sB 2 := by
            have h1 : nextVertex (shiftFin sA (j - 1)) = nextVertex (shiftFin sB 2) := by
              rw [← shiftFin_succ, show j - 1 + 1 = j by omega, hj_eq, ← shiftFin_succ]
            exact (finRotate n).injective h1
          exact this ▸ mem_cyclicEdgeArc_iff.mpr ⟨j - 1, by omega, rfl⟩
        exact Finset.disjoint_left.mp hdisj hprev_mem
          (mem_cyclicEdgeArc_iff.mpr ⟨2, by omega, rfl⟩)
      have hsA_eq : shiftFin sB 3 = sA := by rw [← hj_eq, hj0, shiftFin_zero]
      left
      refine ⟨vB, vA, sB, 3, 4, by omega, by omega, rfl, ?_, by rw [hsA_eq]; exact hcovA⟩
      refine hright.subset ?_
      rw [← cyclicEdgeArc_snoc_right sB 3]
      exact Finset.subset_insert _ _
    · right
      refine ⟨vA, vB, sA, sB, ?_, hcovA, hright⟩
      rw [← cyclicEdgeArc_snoc_right sB 3]
      exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩

/-- **Lemma 1 (`cover_lemma`, `main.tex:155-164`)**: For any simple polygon `poly` with `n ≥ 8`
vertices, at least one of the following holds:
1. Some vertex covers `6` consecutive edges of `∂P`.
2. Two vertices cover `7` consecutive edges of `∂P` (partitioned into two contiguous arcs).
3. Two vertices cover a total of `8` edges of `∂P`, split into two disjoint chains of `4`
   consecutive edges each. -/
theorem cover_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hn : 8 ≤ n) :
    (∃ v start : Fin n, VertexCoversEdges poly v (cyclicEdgeArc n start 6)) ∨
    (∃ v₁ v₂ start : Fin n, ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ = 7 ∧
      VertexCoversEdges poly v₁ (cyclicEdgeArc n start k₁) ∧
      VertexCoversEdges poly v₂ (cyclicEdgeArc n (shiftFin start k₁) k₂)) ∨
    (∃ v₁ v₂ s₁ s₂ : Fin n, Disjoint (cyclicEdgeArc n s₁ 4) (cyclicEdgeArc n s₂ 4) ∧
      VertexCoversEdges poly v₁ (cyclicEdgeArc n s₁ 4) ∧
      VertexCoversEdges poly v₂ (cyclicEdgeArc n s₂ 4)) := by
  classical
  obtain ⟨T⟩ := exists_polygonTriangulation n poly hs (by omega)
  have hdeg3 : ∀ t : Fin (n - 2), T.dual.degree t ≤ 3 := fun t => by
    have := T.degree_add_owned t; omega
  have hcard6 : 6 ≤ Fintype.card (Fin (n - 2)) := by rw [Fintype.card_fin]; omega
  obtain ⟨p, p', q', q, hp_p', hp_q', hp_q, hp'_q', hp'_q, hq'_q, hadj_pp', hadj_q'q,
    hdeg_p, hdeg_q, hdeg_p'_ge, hdeg_q'_ge, ⟨r, hadj_rp', hr_p, hr_q, hp'_3⟩,
    ⟨r', hadj_r'q', hr'_q, hr'_p, hq'_3⟩⟩ :=
    tree_diameter_ge_three_ends T.dual_isTree hcard6 hdeg3
  have hp'_cases : T.dual.degree p' = 3 ∨ T.dual.degree p' = 2 := by
    have := hdeg3 p'; omega
  have hq'_cases : T.dual.degree q' = 3 ∨ T.dual.degree q' = 2 := by
    have := hdeg3 q'; omega
  rcases hp'_cases with hp3 | hp2 <;> rcases hq'_cases with hq3 | hq2
  · obtain ⟨p'', hp'p'', hdeg_p'', hp''_p, hp''_r, hp''_q', hp''_q⟩ := hp'_3 hp3
    obtain ⟨q'', hq'q'', hdeg_q'', hq''_q, hq''_r', hq''_p', hq''_p⟩ := hq'_3 hq3
    have hp''_q'' : p'' ≠ q'' := by
      intro heq; subst heq
      have h1 : p' ∈ T.dual.neighborFinset p'' :=
        (T.dual.mem_neighborFinset p'' p').mpr hp'p''.symm
      have h2 : q' ∈ T.dual.neighborFinset p'' :=
        (T.dual.mem_neighborFinset p'' q').mpr hq'q''.symm
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdeg_p''
      rw [ha, Finset.mem_singleton] at h1 h2
      exact hp'_q' (h1.trans h2.symm)
    obtain ⟨sP, hiffP, hcovP⟩ := deg3_cherry_cover (by omega) T hadj_rp' hadj_pp'.symm hp'p''
      hr_p (Ne.symm hp''_r) (Ne.symm hp''_p) hdeg_p hdeg_p'' hp3
    obtain ⟨sQ, hiffQ, hcovQ⟩ := deg3_cherry_cover (by omega) T hadj_r'q' hadj_q'q hq'q''
      hr'_q (Ne.symm hq''_r') (Ne.symm hq''_q) hdeg_q hdeg_q'' hq3
    have hdisj : Disjoint (cyclicEdgeArc n sP 4) (cyclicEdgeArc n sQ 4) := by
      refine Finset.disjoint_left.mpr fun e heP heQ => ?_
      rcases (hiffP e).mpr heP with h1 | h1 <;> rcases (hiffQ e).mpr heQ with h2 | h2
      · exact hp_q (h1.symm.trans h2)
      · exact hq''_p (h2.symm.trans h1)
      · exact hp''_q (h1.symm.trans h2)
      · exact hp''_q'' (h1.symm.trans h2)
    exact Or.inr (Or.inr ⟨shiftFin sP 2, shiftFin sQ 2, sP, sQ, hdisj, hcovP, hcovQ⟩)
  · obtain ⟨p'', hp'p'', hdeg_p'', hp''_p, hp''_r, hp''_q', hp''_q⟩ := hp'_3 hp3
    obtain ⟨sP, hiffP, hcovP⟩ := deg3_cherry_cover (by omega) T hadj_rp' hadj_pp'.symm hp'p''
      hr_p (Ne.symm hp''_r) (Ne.symm hp''_p) hdeg_p hdeg_p'' hp3
    obtain ⟨sQ, hiffQ, hcovQ⟩ := deg2_tail_cover (by omega) T hadj_r'q' hadj_q'q hr'_q
      hdeg_q hq2
    have hdisj : Disjoint (cyclicEdgeArc n sP 4) (cyclicEdgeArc n sQ 3) := by
      refine Finset.disjoint_left.mpr fun e heP heQ => ?_
      rcases (hiffP e).mpr heP with h1 | h1 <;> rcases (hiffQ e).mpr heQ with h2 | h2
      · exact hp_q (h1.symm.trans h2)
      · exact hp_q' (h1.symm.trans h2)
      · exact hp''_q (h1.symm.trans h2)
      · exact hp''_q' (h1.symm.trans h2)
    rcases hcovQ with ⟨_, _, _, hQleft⟩ | ⟨_, _, _, hQright⟩
    · exact Or.inr (combine_four_and_three_plus_one hn hdisj hcovP (Or.inl hQleft))
    · exact Or.inr (combine_four_and_three_plus_one hn hdisj hcovP (Or.inr hQright))
  · obtain ⟨q'', hq'q'', hdeg_q'', hq''_q, hq''_r', hq''_p', hq''_p⟩ := hq'_3 hq3
    obtain ⟨sQ, hiffQ, hcovQ⟩ := deg3_cherry_cover (by omega) T hadj_r'q' hadj_q'q hq'q''
      hr'_q (Ne.symm hq''_r') (Ne.symm hq''_q) hdeg_q hdeg_q'' hq3
    obtain ⟨sP, hiffP, hcovP⟩ := deg2_tail_cover (by omega) T hadj_rp' hadj_pp'.symm hr_p
      hdeg_p hp2
    have hdisj : Disjoint (cyclicEdgeArc n sQ 4) (cyclicEdgeArc n sP 3) := by
      refine Finset.disjoint_left.mpr fun e heQ heP => ?_
      rcases (hiffQ e).mpr heQ with h1 | h1 <;> rcases (hiffP e).mpr heP with h2 | h2
      · exact hp_q (h2.symm.trans h1)
      · exact hp'_q (h2.symm.trans h1)
      · exact hq''_p (h1.symm.trans h2)
      · exact hq''_p' (h1.symm.trans h2)
    rcases hcovP with ⟨_, _, _, hPleft⟩ | ⟨_, _, _, hPright⟩
    · exact Or.inr (combine_four_and_three_plus_one hn hdisj hcovQ (Or.inl hPleft))
    · exact Or.inr (combine_four_and_three_plus_one hn hdisj hcovQ (Or.inr hPright))
  · obtain ⟨sP, hiffP, hcovP⟩ := deg2_tail_cover (by omega) T hadj_rp' hadj_pp'.symm hr_p
      hdeg_p hp2
    obtain ⟨sQ, hiffQ, hcovQ⟩ := deg2_tail_cover (by omega) T hadj_r'q' hadj_q'q hr'_q
      hdeg_q hq2
    have hdisj3 : Disjoint (cyclicEdgeArc n sP 3) (cyclicEdgeArc n sQ 3) := by
      refine Finset.disjoint_left.mpr fun e heP heQ => ?_
      rcases (hiffP e).mpr heP with h1 | h1 <;> rcases (hiffQ e).mpr heQ with h2 | h2
      · exact hp_q (h1.symm.trans h2)
      · exact hp_q' (h1.symm.trans h2)
      · exact hp'_q (h1.symm.trans h2)
      · exact hp'_q' (h1.symm.trans h2)
    have htwo_three : ∀ (vP vQ : Fin n) (eP eQ : Fin n)
        (hP3 : VertexCoversEdges poly vP (cyclicEdgeArc n sP 3))
        (hQ3 : VertexCoversEdges poly vQ (cyclicEdgeArc n sQ 3))
        (hP4 : (eP = prevVertex sP ∧ vP = sP ∧
            VertexCoversEdges poly vP (cyclicEdgeArc n (prevVertex sP) 4)) ∨
          (eP = shiftFin sP 3 ∧ vP = shiftFin sP 3 ∧
            VertexCoversEdges poly vP (cyclicEdgeArc n sP 4)))
        (hQ4 : (eQ = prevVertex sQ ∧ vQ = sQ ∧
            VertexCoversEdges poly vQ (cyclicEdgeArc n (prevVertex sQ) 4)) ∨
          (eQ = shiftFin sQ 3 ∧ vQ = shiftFin sQ 3 ∧
            VertexCoversEdges poly vQ (cyclicEdgeArc n sQ 4))),
        (∃ v start : Fin n, VertexCoversEdges poly v (cyclicEdgeArc n start 6)) ∨
        (∃ v₁ v₂ start : Fin n, ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ = 7 ∧
          VertexCoversEdges poly v₁ (cyclicEdgeArc n start k₁) ∧
          VertexCoversEdges poly v₂ (cyclicEdgeArc n (shiftFin start k₁) k₂)) ∨
        (∃ v₁ v₂ s₁ s₂ : Fin n, Disjoint (cyclicEdgeArc n s₁ 4) (cyclicEdgeArc n s₂ 4) ∧
          VertexCoversEdges poly v₁ (cyclicEdgeArc n s₁ 4) ∧
          VertexCoversEdges poly v₂ (cyclicEdgeArc n s₂ 4)) := by
      intro vP vQ eP eQ hP3 hQ3 hP4 hQ4
      have habut : ∀ {s₁ s₂ : Fin n}, Disjoint (cyclicEdgeArc n s₁ 3) (cyclicEdgeArc n s₂ 3) →
          (prevVertex s₁ ∈ cyclicEdgeArc n s₂ 3 → shiftFin s₂ 3 = s₁) ∧
          (shiftFin s₁ 3 ∈ cyclicEdgeArc n s₂ 3 → shiftFin s₁ 3 = s₂) := by
        intro s₁ s₂ hd
        refine ⟨fun hmem => ?_, fun hmem => ?_⟩
        · obtain ⟨j, hj, hj_eq⟩ := mem_cyclicEdgeArc_iff.mp hmem
          have hj2 : j = 2 := by
            by_contra hne
            have h1 : s₁ ∈ cyclicEdgeArc n s₂ 3 := by
              rw [← nextVertex_prevVertex s₁, ← hj_eq, ← shiftFin_succ]
              exact mem_cyclicEdgeArc_iff.mpr ⟨j + 1, by omega, rfl⟩
            exact Finset.disjoint_left.mp hd
              (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s₁⟩) h1
          rw [show (3 : ℕ) = 2 + 1 by rfl, shiftFin_succ, ← hj2, hj_eq, nextVertex_prevVertex]
        · obtain ⟨j, hj, hj_eq⟩ := mem_cyclicEdgeArc_iff.mp hmem
          have hj0 : j = 0 := by
            by_contra hne
            have h1 : shiftFin s₁ 2 ∈ cyclicEdgeArc n s₂ 3 := by
              have heq : shiftFin s₂ (j - 1) = shiftFin s₁ 2 := by
                have h2 : nextVertex (shiftFin s₂ (j - 1)) = nextVertex (shiftFin s₁ 2) := by
                  rw [← shiftFin_succ, show j - 1 + 1 = j by omega, hj_eq, ← shiftFin_succ]
                exact (finRotate n).injective h2
              exact heq ▸ mem_cyclicEdgeArc_iff.mpr ⟨j - 1, by omega, rfl⟩
            exact Finset.disjoint_left.mp hd
              (mem_cyclicEdgeArc_iff.mpr ⟨2, by omega, rfl⟩) h1
          rw [← hj_eq, hj0, shiftFin_zero]
      by_cases hv : vP = vQ
      · subst hv
        rcases hP4 with ⟨_, hvp, _⟩ | ⟨_, hvp, _⟩ <;> rcases hQ4 with ⟨_, hvq, _⟩ | ⟨_, hvq, _⟩
        · exfalso
          have hs_eq : sP = sQ := hvp.symm.trans hvq
          exact Finset.disjoint_left.mp hdisj3
            (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
            (hs_eq ▸ mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
        · left
          have hs_eq : shiftFin sQ 3 = sP := hvq.symm.trans hvp
          refine ⟨vP, sQ, ?_⟩
          rw [show (6 : ℕ) = 3 + 3 by rfl, ← cyclicEdgeArc_concat, hs_eq]
          exact hQ3.union hP3
        · left
          have hs_eq : shiftFin sP 3 = sQ := hvp.symm.trans hvq
          refine ⟨vP, sP, ?_⟩
          rw [show (6 : ℕ) = 3 + 3 by rfl, ← cyclicEdgeArc_concat, hs_eq]
          exact hP3.union hQ3
        · exfalso
          have hsh : shiftFin sP 3 = shiftFin sQ 3 := hvp.symm.trans hvq
          have hs_eq : sP = sQ := by
            have h1 : shiftFin (shiftFin sP 3) (n - 3) = shiftFin (shiftFin sQ 3) (n - 3) :=
              congrArg (fun x => shiftFin x (n - 3)) hsh
            rw [shiftFin_add, shiftFin_add, show 3 + (n - 3) = n by omega,
              shiftFin_self_n', shiftFin_self_n'] at h1
            exact h1
          exact Finset.disjoint_left.mp hdisj3
            (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
            (hs_eq ▸ mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
      · by_cases hePB : eP ∈ cyclicEdgeArc n sQ 3
        · rcases hP4 with ⟨heP, hvp, _⟩ | ⟨heP, hvp, _⟩
          · rw [heP] at hePB
            have hsQ3 : shiftFin sQ 3 = sP := (habut hdisj3).1 hePB
            rcases hQ4 with ⟨_, _, hQ4'⟩ | ⟨_, hvq, _⟩
            · right; left
              refine ⟨vQ, vP, prevVertex sQ, 4, 3, by omega, by omega, rfl, hQ4', ?_⟩
              rw [shiftFin_prevVertex, hsQ3]; exact hP3
            · exact False.elim (hv (hvp.trans (hsQ3.symm.trans hvq.symm)))
          · rw [heP] at hePB
            have hsP3 : shiftFin sP 3 = sQ := (habut hdisj3).2 hePB
            rcases hQ4 with ⟨_, hvq, _⟩ | ⟨_, _, hQ4'⟩
            · exact False.elim (hv (hvp.trans (hsP3.trans hvq.symm)))
            · right; left
              exact ⟨vP, vQ, sP, 3, 4, by omega, by omega, rfl, hP3,
                by rw [hsP3]; exact hQ4'⟩
        · by_cases heQA : eQ ∈ cyclicEdgeArc n sP 3
          · rcases hQ4 with ⟨heQ, hvq, _⟩ | ⟨heQ, hvq, _⟩
            · rw [heQ] at heQA
              have hsP3 : shiftFin sP 3 = sQ := (habut hdisj3.symm).1 heQA
              rcases hP4 with ⟨_, _, hP4'⟩ | ⟨_, hvp, _⟩
              · right; left
                refine ⟨vP, vQ, prevVertex sP, 4, 3, by omega, by omega, rfl, hP4', ?_⟩
                rw [shiftFin_prevVertex, hsP3]; exact hQ3
              · exact False.elim (hv (hvp.trans (hsP3.trans hvq.symm)))
            · rw [heQ] at heQA
              have hsQ3 : shiftFin sQ 3 = sP := (habut hdisj3.symm).2 heQA
              rcases hP4 with ⟨_, hvp, _⟩ | ⟨_, _, hP4'⟩
              · exact False.elim (hv (hvp.trans (hsQ3.symm.trans hvq.symm)))
              · right; left
                exact ⟨vQ, vP, sQ, 3, 4, by omega, by omega, rfl, hQ3,
                  by rw [hsQ3]; exact hP4'⟩
          · by_cases heq : eP = eQ
            · right; left
              rcases hP4 with ⟨heP, _, hP4'⟩ | ⟨heP, _, hP4'⟩ <;>
                rcases hQ4 with ⟨heQ, _, hQ4'⟩ | ⟨heQ, _, hQ4'⟩
              · exfalso
                have hs_eq : sP = sQ :=
                  (finRotate n).symm.injective (heP.symm.trans (heq.trans heQ))
                exact Finset.disjoint_left.mp hdisj3
                  (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
                  (hs_eq ▸ mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
              · have h4 : shiftFin sQ 4 = sP := by
                  rw [show (4 : ℕ) = 3 + 1 by rfl, shiftFin_succ, ← heQ, ← heq, heP,
                    nextVertex_prevVertex]
                exact ⟨vQ, vP, sQ, 4, 3, by omega, by omega, rfl, hQ4',
                  by rw [h4]; exact hP3⟩
              · have h4 : shiftFin sP 4 = sQ := by
                  rw [show (4 : ℕ) = 3 + 1 by rfl, shiftFin_succ, ← heP, heq, heQ,
                    nextVertex_prevVertex]
                exact ⟨vP, vQ, sP, 4, 3, by omega, by omega, rfl, hP4',
                  by rw [h4]; exact hQ3⟩
              · exfalso
                have h1 : shiftFin sP 3 = shiftFin sQ 3 := heP.symm.trans (heq.trans heQ)
                have hs_eq : sP = sQ := by
                  have h2 : shiftFin (shiftFin sP 3) (n - 3) = shiftFin (shiftFin sQ 3) (n - 3) :=
                    congrArg (fun x => shiftFin x (n - 3)) h1
                  rw [shiftFin_add, shiftFin_add, show 3 + (n - 3) = n by omega,
                    shiftFin_self_n', shiftFin_self_n'] at h2
                  exact h2
                exact Finset.disjoint_left.mp hdisj3
                  (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
                  (hs_eq ▸ mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero _⟩)
            · right; right
              rcases hP4 with ⟨heP, _, hP4'⟩ | ⟨heP, _, hP4'⟩ <;>
                rcases hQ4 with ⟨heQ, _, hQ4'⟩ | ⟨heQ, _, hQ4'⟩
              · rw [heP] at hePB heq; rw [heQ] at heQA heq
                refine ⟨vP, vQ, prevVertex sP, prevVertex sQ, ?_, hP4', hQ4'⟩
                rw [← cyclicEdgeArc_cons_left, ← cyclicEdgeArc_cons_left]
                exact Finset.disjoint_insert_left.mpr
                  ⟨by simp [heq, hePB], Finset.disjoint_insert_right.mpr ⟨heQA, hdisj3⟩⟩
              · rw [heP] at hePB heq; rw [heQ] at heQA heq
                refine ⟨vP, vQ, prevVertex sP, sQ, ?_, hP4', hQ4'⟩
                rw [← cyclicEdgeArc_cons_left sP 3, ← cyclicEdgeArc_snoc_right sQ 3]
                exact Finset.disjoint_insert_left.mpr
                  ⟨by simp [heq, hePB], Finset.disjoint_insert_right.mpr ⟨heQA, hdisj3⟩⟩
              · rw [heP] at hePB heq; rw [heQ] at heQA heq
                refine ⟨vP, vQ, sP, prevVertex sQ, ?_, hP4', hQ4'⟩
                rw [← cyclicEdgeArc_snoc_right sP 3, ← cyclicEdgeArc_cons_left sQ 3]
                exact Finset.disjoint_insert_left.mpr
                  ⟨by simp [heq, hePB], Finset.disjoint_insert_right.mpr ⟨heQA, hdisj3⟩⟩
              · rw [heP] at hePB heq; rw [heQ] at heQA heq
                refine ⟨vP, vQ, sP, sQ, ?_, hP4', hQ4'⟩
                rw [← cyclicEdgeArc_snoc_right sP 3, ← cyclicEdgeArc_snoc_right sQ 3]
                exact Finset.disjoint_insert_left.mpr
                  ⟨by simp [heq, hePB], Finset.disjoint_insert_right.mpr ⟨heQA, hdisj3⟩⟩
    rcases hcovP with ⟨_, _, _, hP4⟩ | ⟨_, _, _, hP4⟩ <;>
      rcases hcovQ with ⟨_, _, _, hQ4⟩ | ⟨_, _, _, hQ4⟩
    · exact htwo_three sP sQ (prevVertex sP) (prevVertex sQ)
        (hP4.subset (by rw [← cyclicEdgeArc_cons_left sP 3]; exact Finset.subset_insert _ _))
        (hQ4.subset (by rw [← cyclicEdgeArc_cons_left sQ 3]; exact Finset.subset_insert _ _))
        (Or.inl ⟨rfl, rfl, hP4⟩) (Or.inl ⟨rfl, rfl, hQ4⟩)
    · exact htwo_three sP (shiftFin sQ 3) (prevVertex sP) (shiftFin sQ 3)
        (hP4.subset (by rw [← cyclicEdgeArc_cons_left sP 3]; exact Finset.subset_insert _ _))
        (hQ4.subset (by rw [← cyclicEdgeArc_snoc_right sQ 3]; exact Finset.subset_insert _ _))
        (Or.inl ⟨rfl, rfl, hP4⟩) (Or.inr ⟨rfl, rfl, hQ4⟩)
    · exact htwo_three (shiftFin sP 3) sQ (shiftFin sP 3) (prevVertex sQ)
        (hP4.subset (by rw [← cyclicEdgeArc_snoc_right sP 3]; exact Finset.subset_insert _ _))
        (hQ4.subset (by rw [← cyclicEdgeArc_cons_left sQ 3]; exact Finset.subset_insert _ _))
        (Or.inr ⟨rfl, rfl, hP4⟩) (Or.inl ⟨rfl, rfl, hQ4⟩)
    · exact htwo_three (shiftFin sP 3) (shiftFin sQ 3) (shiftFin sP 3) (shiftFin sQ 3)
        (hP4.subset (by rw [← cyclicEdgeArc_snoc_right sP 3]; exact Finset.subset_insert _ _))
        (hQ4.subset (by rw [← cyclicEdgeArc_snoc_right sQ 3]; exact Finset.subset_insert _ _))
        (Or.inr ⟨rfl, rfl, hP4⟩) (Or.inr ⟨rfl, rfl, hQ4⟩)

/-! ### Theorem 1 upper bound (`main.tex:192-196`) and `n = 8` two-guard theorem -/

/-- **Theorem 1 upper bound (`main.tex:192-196`)**: The boundary of every simple polygon with
`n ≥ 4` vertices can be covered contiguously by at most `⌊(n - 2) / 2⌋` vertex guards, so
`optGuardNumber poly ≤ (n - 2) / 2`. -/
theorem contiguous_guard_upper_bound {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hn : 4 ≤ n) :
    (∃ Γ : ContiguousGuarding poly ((n - 2) / 2),
      ∀ i : Fin ((n - 2) / 2), IsVertexGuard (Γ.guards i)) ∧
    optGuardNumber poly ≤ (n - 2) / 2 := by
  suffices h : ∃ Γ : ContiguousGuarding poly ((n - 2) / 2),
      ∀ i : Fin ((n - 2) / 2), IsVertexGuard (Γ.guards i) by
    exact ⟨h, by rw [optGuardNumber_eq]; exact Nat.sInf_le ⟨h.choose⟩⟩
  by_cases hn8 : 8 ≤ n
  · rcases cover_lemma hs hn8 with
      ⟨v, start, hcov6⟩ | ⟨v₁, v₂, start, k₁, k₂, hk1, hk2, hk12, hcov1, hcov2⟩ |
      ⟨v₁, v₂, s₁, s₂, hdisj, hcov1, hcov2⟩
    · let g0 := guardOfVertexArc poly v start 6 (by omega) (by omega) hcov6
      obtain ⟨L, hLlen, hLv, hLcov⟩ :=
        chain_cover_list poly (n - 6) (shiftFin start 6) (by omega)
      refine guarding_of_list_cover poly (g0 :: L) (by simp) (by simp [hLlen]; omega)
        (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hmem
          · exact guardOfVertexArc_isVertexGuard poly v start 6 (by omega) (by omega) hcov6
          · exact hLv g hmem)
        (fun e x hx => ?_)
      by_cases he : e ∈ cyclicEdgeArc n start 6
      · exact ⟨g0, List.mem_cons_self,
          edgeSet_subset_guardOfVertexArc_arc poly v start 6 (by omega) (by omega) hcov6 he hx⟩
      · have he' : e ∈ cyclicEdgeArc n (shiftFin start 6) (n - 6) := by
          rw [← cyclicEdgeArc_compl start (by omega)]; exact Finset.mem_compl.mpr he
        obtain ⟨g, hgL, hxg⟩ := hLcov e he' x hx
        exact ⟨g, List.mem_cons_of_mem g0 hgL, hxg⟩
    · let g₁ := guardOfVertexArc poly v₁ start k₁ hk1 (by omega) hcov1
      let g₂ := guardOfVertexArc poly v₂ (shiftFin start k₁) k₂ hk2 (by omega) hcov2
      obtain ⟨L, hLlen, hLv, hLcov⟩ :=
        chain_cover_list poly (n - 7) (shiftFin start 7) (by omega)
      refine guarding_of_list_cover poly (g₁ :: g₂ :: L) (by simp) (by simp [hLlen]; omega)
        (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hmem
          · exact guardOfVertexArc_isVertexGuard poly v₁ start k₁ hk1 (by omega) hcov1
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact guardOfVertexArc_isVertexGuard poly v₂ (shiftFin start k₁) k₂
                hk2 (by omega) hcov2
            · exact hLv g hmem')
        (fun e x hx => ?_)
      by_cases he1 : e ∈ cyclicEdgeArc n start k₁
      · exact ⟨g₁, List.mem_cons_self,
          edgeSet_subset_guardOfVertexArc_arc poly v₁ start k₁ hk1 (by omega) hcov1 he1 hx⟩
      · by_cases he2 : e ∈ cyclicEdgeArc n (shiftFin start k₁) k₂
        · exact ⟨g₂, List.mem_cons_of_mem g₁ List.mem_cons_self,
            edgeSet_subset_guardOfVertexArc_arc poly v₂ (shiftFin start k₁) k₂ hk2 (by omega)
              hcov2 he2 hx⟩
        · have he7 : e ∉ cyclicEdgeArc n start 7 := by
            rw [← hk12, ← cyclicEdgeArc_concat, Finset.mem_union]; tauto
          have he' : e ∈ cyclicEdgeArc n (shiftFin start 7) (n - 7) := by
            rw [← cyclicEdgeArc_compl start (by omega)]; exact Finset.mem_compl.mpr he7
          obtain ⟨g, hgL, hxg⟩ := hLcov e he' x hx
          exact ⟨g, List.mem_cons_of_mem g₁ (List.mem_cons_of_mem g₂ hgL), hxg⟩
    · set d := (s₂.val + n - s₁.val) % n
      have hd_shift : shiftFin s₁ d = s₂ := by
        ext; simp only [shiftFin_eq, d]
        have h1 : s₁.val < n := s₁.isLt; have h2 : s₂.val < n := s₂.isLt
        by_cases h : s₁.val ≤ s₂.val
        · have hm : (s₂.val + n - s₁.val) % n = s₂.val - s₁.val := by
            rw [show s₂.val + n - s₁.val = (s₂.val - s₁.val) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, show s₁.val + (s₂.val - s₁.val) = s₂.val by omega, Nat.mod_eq_of_lt h2]
        · have hm : (s₂.val + n - s₁.val) % n = s₂.val + n - s₁.val := Nat.mod_eq_of_lt (by omega)
          rw [hm, show s₁.val + (s₂.val + n - s₁.val) = s₂.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hd_lt : d < n := Nat.mod_lt _ (NeZero.pos n)
      have hd_ge4 : 4 ≤ d := by
        by_contra hlt; push Not at hlt
        exact Finset.disjoint_left.mp hdisj
          (hd_shift ▸ mem_cyclicEdgeArc_iff.mpr ⟨d, by omega, rfl⟩)
          (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s₂⟩)
      have hd_le : d + 4 ≤ n := by
        by_contra hgt; push Not at hgt
        have hmem : s₁ ∈ cyclicEdgeArc n s₂ 4 := by
          rw [mem_cyclicEdgeArc_iff]
          refine ⟨n - d, by omega, ?_⟩
          rw [← hd_shift, shiftFin_add, show d + (n - d) = n by omega, shiftFin_self_n']
        exact Finset.disjoint_left.mp hdisj
          (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s₁⟩) hmem
      set n₁ := d - 4
      set n₂ := n - d - 4
      let g₁ := guardOfVertexArc poly v₁ s₁ 4 (by omega) (by omega) hcov1
      let g₂ := guardOfVertexArc poly v₂ s₂ 4 (by omega) (by omega) hcov2
      obtain ⟨L₁, hL1len, hL1v, hL1cov⟩ :=
        chain_cover_list poly n₁ (shiftFin s₁ 4) (by omega)
      obtain ⟨L₂, hL2len, hL2v, hL2cov⟩ :=
        chain_cover_list poly n₂ (shiftFin s₂ 4) (by omega)
      refine guarding_of_list_cover poly (g₁ :: g₂ :: (L₁ ++ L₂)) (by simp)
        (by simp [hL1len, hL2len, n₁, n₂]; omega)
        (fun g hg => by
          simp only [List.mem_cons, List.mem_append] at hg
          rcases hg with rfl | rfl | h1 | h2
          · exact guardOfVertexArc_isVertexGuard poly v₁ s₁ 4 (by omega) (by omega) hcov1
          · exact guardOfVertexArc_isVertexGuard poly v₂ s₂ 4 (by omega) (by omega) hcov2
          · exact hL1v g h1
          · exact hL2v g h2)
        (fun e x hx => ?_)
      have he_all : e ∈ cyclicEdgeArc n s₁ n := by rw [cyclicEdgeArc_univ]; exact Finset.mem_univ e
      obtain ⟨j, hj, rfl⟩ := mem_cyclicEdgeArc_iff.mp he_all
      by_cases hj4 : j < 4
      · exact ⟨g₁, List.mem_cons_self,
          edgeSet_subset_guardOfVertexArc_arc poly v₁ s₁ 4 (by omega) (by omega) hcov1
            (mem_cyclicEdgeArc_iff.mpr ⟨j, hj4, rfl⟩) hx⟩
      · by_cases hjd : j < d
        · have he1 : shiftFin s₁ j ∈ cyclicEdgeArc n (shiftFin s₁ 4) n₁ := by
            rw [mem_cyclicEdgeArc_iff]
            refine ⟨j - 4, by omega, ?_⟩
            rw [shiftFin_add, show 4 + (j - 4) = j by omega]
          obtain ⟨g, hg, hxg⟩ := hL1cov _ he1 x hx
          exact ⟨g, List.mem_cons_of_mem g₁ (List.mem_cons_of_mem g₂
            (List.mem_append_left L₂ hg)), hxg⟩
        · by_cases hjd4 : j < d + 4
          · have he2 : shiftFin s₁ j ∈ cyclicEdgeArc n s₂ 4 := by
              rw [mem_cyclicEdgeArc_iff]
              refine ⟨j - d, by omega, ?_⟩
              rw [← hd_shift, shiftFin_add, show d + (j - d) = j by omega]
            exact ⟨g₂, List.mem_cons_of_mem g₁ List.mem_cons_self,
              edgeSet_subset_guardOfVertexArc_arc poly v₂ s₂ 4 (by omega) (by omega) hcov2 he2 hx⟩
          · have he3 : shiftFin s₁ j ∈ cyclicEdgeArc n (shiftFin s₂ 4) n₂ := by
              rw [mem_cyclicEdgeArc_iff]
              refine ⟨j - (d + 4), by omega, ?_⟩
              rw [← hd_shift, shiftFin_add, shiftFin_add,
                show d + (4 + (j - (d + 4))) = j by omega]
            obtain ⟨g, hg, hxg⟩ := hL2cov _ he3 x hx
            exact ⟨g, List.mem_cons_of_mem g₁ (List.mem_cons_of_mem g₂
              (List.mem_append_right L₁ hg)), hxg⟩
  · classical
    obtain ⟨T⟩ := exists_polygonTriangulation n poly hs (by omega)
    have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv⟩ := common_vertex_of_small_subtree T Finset.univ
        (by decide) (by decide) (fun u _ w _ =>
          let ⟨p⟩ := T.dual_isTree.connected u w
          ⟨p, fun _ _ => Finset.mem_univ _⟩)
      have hcov : VertexCoversEdges poly v (cyclicEdgeArc 4 0 4) :=
        vertexCoversEdges_iff.mpr fun e _ x hx =>
          T.sees_of_mem_verts (hv _ (Finset.mem_univ _)) rfl hx
      let g := guardOfVertexArc poly v 0 4 (by omega) le_rfl hcov
      exact guarding_of_list_cover poly [g] (by simp) le_rfl
        (fun g' hg' => by
          rw [List.mem_singleton.mp hg']
          exact guardOfVertexArc_isVertexGuard poly v 0 4 (by omega) le_rfl hcov)
        (fun e x hx => ⟨g, List.mem_singleton_self g,
          edgeSet_subset_guardOfVertexArc_arc poly v 0 4 (by omega) le_rfl hcov
            (by rw [cyclicEdgeArc_univ]; exact Finset.mem_univ e) hx⟩)
    · obtain ⟨v, hv⟩ := common_vertex_of_small_subtree T Finset.univ
        (by decide) (by decide) (fun u _ w _ =>
          let ⟨p⟩ := T.dual_isTree.connected u w
          ⟨p, fun _ _ => Finset.mem_univ _⟩)
      have hcov : VertexCoversEdges poly v (cyclicEdgeArc 5 0 5) :=
        vertexCoversEdges_iff.mpr fun e _ x hx =>
          T.sees_of_mem_verts (hv _ (Finset.mem_univ _)) rfl hx
      let g := guardOfVertexArc poly v 0 5 (by omega) le_rfl hcov
      exact guarding_of_list_cover poly [g] (by simp) le_rfl
        (fun g' hg' => by
          rw [List.mem_singleton.mp hg']
          exact guardOfVertexArc_isVertexGuard poly v 0 5 (by omega) le_rfl hcov)
        (fun e x hx => ⟨g, List.mem_singleton_self g,
          edgeSet_subset_guardOfVertexArc_arc poly v 0 5 (by omega) le_rfl hcov
            (by rw [cyclicEdgeArc_univ]; exact Finset.mem_univ e) hx⟩)
    · obtain ⟨l, hl⟩ := exists_degree_one_of_isTree T.dual_isTree (by decide)
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (by rw [T.dual.card_neighborFinset_eq_degree l, hl]; omega)
      have hadj : T.dual.Adj u l := ((T.dual.mem_neighborFinset l u).mp hu).symm
      have hside_l :
        (@Finset.filter _ ((T.dual.deleteEdges {s(u,
          l)}).Reachable l) (Classical.decPred _) Finset.univ).card = 1 := by
        have hf :
          (@Finset.filter _ ((T.dual.deleteEdges {s(u,
            l)}).Reachable l) (Classical.decPred _) Finset.univ) = {l} := by
          ext w; simp [reachable_deleteEdge_of_degree_one hadj hl]
        rw [hf, Finset.card_singleton]
      have hsum := card_deleteEdge_sides T.dual_isTree hadj
      rw [Fintype.card_fin] at hsum
      exact two_guards_of_balanced_cut T hadj (by omega) (by omega)
    · obtain ⟨l, hl⟩ := exists_degree_one_of_isTree T.dual_isTree (by decide)
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (by rw [T.dual.card_neighborFinset_eq_degree l, hl]; omega)
      have hadj_ul : T.dual.Adj u l := ((T.dual.mem_neighborFinset l u).mp hu).symm
      have hdeg_u_le : T.dual.degree u ≤ 3 := by have := T.degree_add_owned u; omega
      have hdeg_u_ge : 2 ≤ T.dual.degree u := by
        by_contra hlt; push Not at hlt
        have h1 : T.dual.degree u = 1 := by
          have hpos : 0 < T.dual.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨l, (T.dual.mem_neighborFinset u l).mpr hadj_ul⟩
          omega
        have hsum := card_deleteEdge_sides T.dual_isTree hadj_ul
        have h1l :
          (@Finset.filter _ ((T.dual.deleteEdges {s(u,
            l)}).Reachable l) (Classical.decPred _) Finset.univ).card = 1 := by
          have hf :
            (@Finset.filter _ ((T.dual.deleteEdges {s(u,
              l)}).Reachable l) (Classical.decPred _) Finset.univ) = {l} := by
            ext w; simp [reachable_deleteEdge_of_degree_one hadj_ul hl]
          rw [hf, Finset.card_singleton]
        have h1u :
          (@Finset.filter _ ((T.dual.deleteEdges {s(l,
            u)}).Reachable u) (Classical.decPred _) Finset.univ).card = 1 := by
          have hf :
            (@Finset.filter _ ((T.dual.deleteEdges {s(l,
              u)}).Reachable u) (Classical.decPred _) Finset.univ) = {u} := by
            ext w; simp [reachable_deleteEdge_of_degree_one hadj_ul.symm h1]
          rw [hf, Finset.card_singleton]
        rw [Fintype.card_fin] at hsum; omega
      have hsum_u := sum_branch_sizes T.dual_isTree u
      rw [Fintype.card_fin] at hsum_u
      have hex_b : ∃ b ∈ T.dual.neighborFinset u,
          2 ≤ (@Finset.filter _ ((T.dual.deleteEdges {s(u,
            b)}).Reachable b) (Classical.decPred _) Finset.univ).card ∧
          (@Finset.filter _ ((T.dual.deleteEdges {s(u,
            b)}).Reachable b) (Classical.decPred _) Finset.univ).card ≤ 3 := by
        by_contra hnone; push Not at hnone
        have hle1 : ∀ b ∈ T.dual.neighborFinset u,
              (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                b)}).Reachable b) (Classical.decPred _) Finset.univ).card ≤ 1 := by
          intro b hb
          have h1 :
            (@Finset.filter _ ((T.dual.deleteEdges {s(u,
              b)}).Reachable b) (Classical.decPred _) Finset.univ).card ≤ 3 := by
            have hle_sum :
              (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                b)}).Reachable b) (Classical.decPred _) Finset.univ).card +
                  (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                    l)}).Reachable l) (Classical.decPred _) Finset.univ).card ≤ 4 := by
              by_cases hbl : b = l
              · rw [hbl]
                have h1l :
                  (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                    l)}).Reachable l) (Classical.decPred _) Finset.univ).card =
                      1 := by
                  have hf :
                    (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                      l)}).Reachable l) (Classical.decPred _) Finset.univ) = {l} := by
                    ext w; simp [reachable_deleteEdge_of_degree_one hadj_ul hl]
                  rw [hf, Finset.card_singleton]
                omega
              · have hsub : ({b, l} : Finset _) ⊆ T.dual.neighborFinset u := by
                  intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hx | hx
                  · rw [hx]; exact hb
                  · rw [hx]; exact (T.dual.mem_neighborFinset u l).mpr hadj_ul
                have := Finset.sum_le_sum_of_subset (f := fun x =>
                  (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                    x)}).Reachable x) (Classical.decPred _) Finset.univ).card) hsub
                rw [Finset.sum_pair hbl] at this; omega
            have hl_pos : 1 ≤
                  (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                    l)}).Reachable l) (Classical.decPred _) Finset.univ).card :=
              Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, .refl l⟩⟩
            omega
          by_contra hgt; push Not at hgt
          exact (hnone b hb hgt).not_ge h1
        have hsum_le : (∑ b ∈ T.dual.neighborFinset u,
              (@Finset.filter _ ((T.dual.deleteEdges {s(u,
                b)}).Reachable b) (Classical.decPred _) Finset.univ).card) ≤
            T.dual.degree u := by
          calc _ ≤ ∑ _b ∈ T.dual.neighborFinset u, 1 := Finset.sum_le_sum hle1
            _ = (T.dual.neighborFinset u).card := by simp
            _ = T.dual.degree u := SimpleGraph.card_neighborFinset_eq_degree _ _
        omega
      obtain ⟨b, hb_mem, hb2, hb3⟩ := hex_b
      have hadj_ub : T.dual.Adj u b := (T.dual.mem_neighborFinset u b).mp hb_mem
      have hsum := card_deleteEdge_sides T.dual_isTree hadj_ub
      rw [Fintype.card_fin] at hsum
      exact two_guards_of_balanced_cut T hadj_ub hb3 (by omega)

/-- **Formalization note (`main.tex:195`)**: Every simple `8`-gon can be contiguously guarded by at
most `2` vertex guards (strictly fewer than `⌊(8 - 2) / 2⌋ = 3`). Thus the upper bound
`⌊(n - 2) / 2⌋` of Theorem 1 is NOT tight at `n = 8`. -/
theorem eight_gon_two_guards {poly : Polygon ℂ 8} (hs : poly.IsSimple ℝ) :
    (∃ Γ : ContiguousGuarding poly 2, ∀ i : Fin 2, IsVertexGuard (Γ.guards i)) ∧
    optGuardNumber poly ≤ 2 := by
  suffices h : ∃ Γ : ContiguousGuarding poly 2, ∀ i : Fin 2, IsVertexGuard (Γ.guards i) by
    exact ⟨h, by rw [optGuardNumber_eq]; exact Nat.sInf_le ⟨h.choose⟩⟩
  classical
  obtain ⟨T⟩ := exists_polygonTriangulation 8 poly hs (by omega)
  have hdeg3 : ∀ t : Fin 6, T.dual.degree t ≤ 3 := fun t => by
    have := T.degree_add_owned t; omega
  by_cases hbal : ∃ t u : Fin 6, T.dual.Adj t u ∧
        ((@Finset.filter _ ((T.dual.deleteEdges {s(t,
          u)}).Reachable u) (Classical.decPred _) Finset.univ).card = 3)
  · obtain ⟨t, u, hadj, h3⟩ := hbal
    have hsum := card_deleteEdge_sides T.dual_isTree hadj
    rw [Fintype.card_fin] at hsum
    exact two_guards_of_balanced_cut T hadj (by omega) (by omega)
  · push Not at hbal
    have hex_deg3 : ∃ c : Fin 6, T.dual.degree c = 3 := by
      by_contra hno3; push Not at hno3
      have hdeg2 : ∀ v : Fin 6, T.dual.degree v ≤ 2 := fun v => by
        have := hdeg3 v; have := hno3 v; omega
      obtain ⟨v₀, hv₀⟩ := exists_degree_one_of_isTree T.dual_isTree (by decide)
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp
        (by rw [T.dual.card_neighborFinset_eq_degree v₀, hv₀]; omega)
      have h01 : T.dual.Adj v₀ v₁ := (T.dual.mem_neighborFinset v₀ v₁).mp hv₁
      have hside0 :
        (@Finset.filter _ ((T.dual.deleteEdges {s(v₁,
          v₀)}).Reachable v₀) (Classical.decPred _) Finset.univ).card = 1 := by
        have hf :
          (@Finset.filter _ ((T.dual.deleteEdges {s(v₁,
            v₀)}).Reachable v₀) (Classical.decPred _) Finset.univ) = {v₀} := by
          ext w; simp [reachable_deleteEdge_of_degree_one h01.symm hv₀]
        rw [hf, Finset.card_singleton]
      have hdeg1 : T.dual.degree v₁ = 2 := by
        have hsum := card_deleteEdge_sides T.dual_isTree h01.symm
        rw [Fintype.card_fin] at hsum
        have hge2 : 2 ≤ T.dual.degree v₁ := by
          by_contra hlt; push Not at hlt
          have h1 : T.dual.degree v₁ = 1 := by
            have hpos : 0 < T.dual.degree v₁ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v₀, (T.dual.mem_neighborFinset v₁ v₀).mpr h01.symm⟩
            omega
          have hside1 :
            (@Finset.filter _ ((T.dual.deleteEdges {s(v₀,
              v₁)}).Reachable v₁) (Classical.decPred _) Finset.univ).card = 1 := by
            have hf :
              (@Finset.filter _ ((T.dual.deleteEdges {s(v₀,
                v₁)}).Reachable v₁) (Classical.decPred _) Finset.univ) = {v₁} := by
              ext w; simp [reachable_deleteEdge_of_degree_one h01 h1]
            rw [hf, Finset.card_singleton]
          omega
        have := hdeg2 v₁; omega
      have hcard_er : (T.dual.neighborFinset v₁ \ {v₀}).card = 1 := by
        have hsub : ({v₀} : Finset _) ⊆ T.dual.neighborFinset v₁ :=
          Finset.singleton_subset_iff.mpr ((T.dual.mem_neighborFinset v₁ v₀).mpr h01.symm)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton, hdeg1]
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < (T.dual.neighborFinset v₁ \ {v₀}).card)
      rw [Finset.mem_sdiff, T.dual.mem_neighborFinset, Finset.mem_singleton] at hv₂
      obtain ⟨h12, hv₂0⟩ := hv₂
      have hside12 :
        (@Finset.filter _ ((T.dual.deleteEdges {s(v₂,
          v₁)}).Reachable v₁) (Classical.decPred _) Finset.univ).card = 2 := by
        have hsum1 := sum_branch_sizes T.dual_isTree v₁
        have hpair : T.dual.neighborFinset v₁ = {v₀, v₂} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx
            · rw [hx]; exact (T.dual.mem_neighborFinset v₁ v₀).mpr h01.symm
            · rw [hx]; exact (T.dual.mem_neighborFinset v₁ v₂).mpr h12
          · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair (Ne.symm hv₂0)]
            exact le_of_eq hdeg1
        rw [hpair, Finset.sum_pair (Ne.symm hv₂0), Fintype.card_fin] at hsum1
        have hsum2 := card_deleteEdge_sides T.dual_isTree h12
        rw [Fintype.card_fin] at hsum2
        omega
      have hdeg2_v₂ : T.dual.degree v₂ = 2 := by
        have hge2 : 2 ≤ T.dual.degree v₂ := by
          by_contra hlt; push Not at hlt
          have h1 : T.dual.degree v₂ = 1 := by
            have hpos : 0 < T.dual.degree v₂ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v₁, (T.dual.mem_neighborFinset v₂ v₁).mpr h12.symm⟩
            omega
          have hside2 :
            (@Finset.filter _ ((T.dual.deleteEdges {s(v₁,
              v₂)}).Reachable v₂) (Classical.decPred _) Finset.univ).card = 1 := by
            have hf :
              (@Finset.filter _ ((T.dual.deleteEdges {s(v₁,
                v₂)}).Reachable v₂) (Classical.decPred _) Finset.univ) = {v₂} := by
              ext w; simp [reachable_deleteEdge_of_degree_one h12 h1]
            rw [hf, Finset.card_singleton]
          have hsum2 := card_deleteEdge_sides T.dual_isTree h12
          rw [Fintype.card_fin] at hsum2; omega
        have := hdeg2 v₂; omega
      have hcard_er2 : (T.dual.neighborFinset v₂ \ {v₁}).card = 1 := by
        have hsub : ({v₁} : Finset _) ⊆ T.dual.neighborFinset v₂ :=
          Finset.singleton_subset_iff.mpr ((T.dual.mem_neighborFinset v₂ v₁).mpr h12.symm)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton, hdeg2_v₂]
      obtain ⟨v₃, hv₃⟩ :=
        Finset.card_pos.mp (by omega : 0 < (T.dual.neighborFinset v₂ \ {v₁}).card)
      rw [Finset.mem_sdiff, T.dual.mem_neighborFinset, Finset.mem_singleton] at hv₃
      obtain ⟨h23, hv₃1⟩ := hv₃
      have hsum2 := sum_branch_sizes T.dual_isTree v₂
      have hpair2 : T.dual.neighborFinset v₂ = {v₁, v₃} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact (T.dual.mem_neighborFinset v₂ v₁).mpr h12.symm
          · rw [hx]; exact (T.dual.mem_neighborFinset v₂ v₃).mpr h23
        · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair (Ne.symm hv₃1)]
          exact le_of_eq hdeg2_v₂
      rw [hpair2, Finset.sum_pair (Ne.symm hv₃1), Fintype.card_fin] at hsum2
      exact hbal v₂ v₃ h23 (by omega)
    obtain ⟨c, hc_deg⟩ := hex_deg3
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, hnbr_c⟩ :=
      Finset.card_eq_three.mp (SimpleGraph.card_neighborFinset_eq_degree T.dual c ▸ hc_deg)
    let sz : Fin 6 → ℕ := fun b =>
      (@Finset.filter _ ((T.dual.deleteEdges {s(c,
        b)}).Reachable b) (Classical.decPred _) Finset.univ).card
    have hcb₁ : T.dual.Adj c b₁ :=
      (T.dual.mem_neighborFinset c b₁).mp (hnbr_c ▸ by simp)
    have hcb₂ : T.dual.Adj c b₂ :=
      (T.dual.mem_neighborFinset c b₂).mp (hnbr_c ▸ by simp)
    have hcb₃ : T.dual.Adj c b₃ :=
      (T.dual.mem_neighborFinset c b₃).mp (hnbr_c ▸ by simp)
    have hsz_pos : ∀ b : Fin 6, 1 ≤ sz b := fun b =>
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, .refl b⟩⟩
    have hsum_c := sum_branch_sizes T.dual_isTree c
    rw [hnbr_c, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
      Fintype.card_fin] at hsum_c
    have hsz_ne3 : sz b₁ ≠ 3 ∧ sz b₂ ≠ 3 ∧ sz b₃ ≠ 3 :=
      ⟨hbal c b₁ hcb₁, hbal c b₂ hcb₂, hbal c b₃ hcb₃⟩
    have hsz_cases : (sz b₁ = 1 ∧ sz b₂ = 2 ∧ sz b₃ = 2) ∨
        (sz b₂ = 1 ∧ sz b₁ = 2 ∧ sz b₃ = 2) ∨
        (sz b₃ = 1 ∧ sz b₁ = 2 ∧ sz b₂ = 2) := by
      have p1 := hsz_pos b₁; have p2 := hsz_pos b₂; have p3 := hsz_pos b₃
      change sz b₁ + (sz b₂ + sz b₃) + 1 = 6 at hsum_c
      omega
    have hsolve_Y : ∀ (u₁ u₂ u₃ : Fin 6), u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        T.dual.Adj c u₁ → T.dual.Adj c u₂ → T.dual.Adj c u₃ →
        sz u₁ = 1 → sz u₂ = 2 → sz u₃ = 2 →
        ∃ Γ : ContiguousGuarding poly 2, ∀ i : Fin 2, IsVertexGuard (Γ.guards i) := by
      intro u₁ u₂ u₃ hu12 hu13 hu23 hcu1 hcu2 hcu3 hsz1 hsz2 hsz3
      have hc_owned : ∀ e : Fin 8, T.edgeOwner e ≠ c := fun e he => by
        have h3 := T.degree_add_owned c
        have hpos : 0 < (Finset.univ.filter fun e' : Fin 8 => T.edgeOwner e' = c).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
        omega
      have hbranch2 : ∀ {u : Fin 6}, T.dual.Adj c u → sz u = 2 →
          ∃ s : Fin 8,
            (∀ e : Fin 8, (T.dual.deleteEdges {s(c, u)}).Reachable u (T.edgeOwner e) ↔
              e ∈ cyclicEdgeArc 8 s 3) ∧
            s ∈ T.verts c ∧ shiftFin s 3 ∈ T.verts c ∧
            (VertexCoversEdges poly s (cyclicEdgeArc 8 s 3) ∨
              VertexCoversEdges poly (shiftFin s 3) (cyclicEdgeArc 8 s 3)) := by
        intro u hcu hszu
        obtain ⟨s, len, _, _, hiff, hcard, hs_c, hs_u, he_c, he_u⟩ := T.cut_arc hcu
        have hlen3 : len = 3 := by change sz u + 1 = len at hcard; omega
        subst hlen3
        let S := Finset.univ.filter ((T.dual.deleteEdges {s(c, u)}).Reachable u)
        have hScard : S.card = 2 := hszu
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl u⟩
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem huS, hScard]; omega : 0 < (S.erase u).card)
        obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw_mem
        have hS_eq : S = {u, w} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx <;> rwa [hx]
          · rw [Finset.card_pair (Ne.symm hwu), hScard]
        have huw : T.dual.Adj u w := by
          obtain ⟨p, hp⟩ := deleteEdge_side_connected u w (.refl u) (Finset.mem_filter.mp hwS).2
          cases p with
          | nil => exact False.elim (hwu rfl)
          | @cons _ z _ h1 _ =>
            have hz : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hp z (by simp)⟩
            rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact False.elim (h1.ne rfl)
            · exact h1
        have hleaf_w : T.dual.degree w = 1 := by
          have hsub : T.dual.neighborFinset w = {u} := by
            ext z
            rw [T.dual.mem_neighborFinset, Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun h => h ▸ huw.symm⟩
            have hzw_ne : s(w, z) ≠ s(c, u) := by
              intro heq
              simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at heq
              rcases heq with ⟨hwc, _⟩ | ⟨hwu', _⟩
              · exact (deleteEdge_side_compl T.dual_isTree hcu c).mp (.refl c)
                  (hwc ▸ (Finset.mem_filter.mp hwS).2)
              · exact hwu hwu'
            have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z,
              (Finset.mem_filter.mp hwS).2.trans
                (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hz, hzw_ne⟩))⟩
            rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
            exact hzS.resolve_right hz.ne'
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
        have hcw : c ≠ w := fun h =>
          (deleteEdge_side_compl T.dual_isTree hcu c).mp (.refl c)
            (h ▸ (Finset.mem_filter.mp hwS).2)
        have hdeg_u : T.dual.degree u = 2 := by
          have hsub : T.dual.neighborFinset u = {c, w} := by
            ext z
            rw [T.dual.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun h => h.elim (fun h => h ▸ hcu.symm) (fun h => h ▸ huw)⟩
            by_cases hzc : z = c
            · exact Or.inl hzc
            · right
              have hzu_ne : s(u, z) ≠ s(c, u) := by
                intro heq
                simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at heq
                rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hcu.ne' h1
                · exact hzc h2
              have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z,
                SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hz, hzu_ne⟩)⟩
              rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
              exact hzS.resolve_left hz.ne'
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_pair hcw]
        obtain ⟨s', hiff', hcov'⟩ := deg2_tail_cover (by omega) T hcu huw hcw hleaf_w hdeg_u
        have heq_arc : cyclicEdgeArc 8 s' 3 = cyclicEdgeArc 8 s 3 := by
          ext e
          rw [← hiff' e, ← hiff e]
          have : T.edgeOwner e ∈ S ↔ T.edgeOwner e = u ∨ T.edgeOwner e = w := by
            rw [hS_eq, Finset.mem_insert, Finset.mem_singleton]
          simpa [S, or_comm] using this.symm
        have hs'_eq : s' = s := by
          have h0 : s' ∈ cyclicEdgeArc 8 s 3 :=
            heq_arc ▸ mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s'⟩
          have h2 : shiftFin s' 2 ∈ cyclicEdgeArc 8 s 3 :=
            heq_arc ▸ mem_cyclicEdgeArc_iff.mpr ⟨2, by omega, rfl⟩
          obtain ⟨k0, hk0, hsk0⟩ := mem_cyclicEdgeArc_iff.mp h0
          obtain ⟨k2, hk2, hsk2⟩ := mem_cyclicEdgeArc_iff.mp h2
          rw [← hsk0, shiftFin_add] at hsk2
          have hm := shiftFin_inj_mod s (by omega) (by omega) hsk2
          have hk0_0 : k0 = 0 := by omega
          rw [← hsk0, hk0_0, shiftFin_zero]
        subst s'
        refine ⟨s, hiff, hs_c, he_c, ?_⟩
        rcases hcov' with ⟨_, _, _, hc4⟩ | ⟨_, _, _, hc4⟩
        · exact Or.inl (hc4.subset (by
            rw [← cyclicEdgeArc_cons_left s 3]; exact Finset.subset_insert _ _))
        · exact Or.inr (hc4.subset (by
            rw [← cyclicEdgeArc_snoc_right s 3]; exact Finset.subset_insert _ _))
      obtain ⟨s₁, len₁, _, _, hiff₁, hcard₁, hs₁_c, hs₁_u1, he₁_c, he₁_u1⟩ := T.cut_arc hcu1
      have hlen₁ : len₁ = 2 := by change sz u₁ + 1 = len₁ at hcard₁; omega
      subst hlen₁
      have hsing1 : Finset.univ.filter ((T.dual.deleteEdges {s(c, u₁)}).Reachable u₁) = {u₁} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, .refl u₁⟩
        · rw [Finset.card_singleton]; exact le_of_eq hsz1
      have hcov₁_s : VertexCoversEdges poly s₁ (cyclicEdgeArc 8 s₁ 2) :=
        vertexCoversEdges_iff.mpr fun e he x hx => by
          have hown : T.edgeOwner e = u₁ := Finset.mem_singleton.mp
            (hsing1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff₁ e).mpr he⟩)
          exact T.sees_of_mem_verts hs₁_u1 hown hx
      have hcov₁_e : VertexCoversEdges poly (shiftFin s₁ 2) (cyclicEdgeArc 8 s₁ 2) :=
        vertexCoversEdges_iff.mpr fun e he x hx => by
          have hown : T.edgeOwner e = u₁ := Finset.mem_singleton.mp
            (hsing1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff₁ e).mpr he⟩)
          exact T.sees_of_mem_verts he₁_u1 hown hx
      obtain ⟨s₂, hiff₂, hs₂_c, he₂_c, hcov₂⟩ := hbranch2 hcu2 hsz2
      obtain ⟨s₃, hiff₃, hs₃_c, he₃_c, hcov₃⟩ := hbranch2 hcu3 hsz3
      have hpart : ∀ e : Fin 8, e ∈ cyclicEdgeArc 8 s₁ 2 ∨ e ∈ cyclicEdgeArc 8 s₂ 3 ∨
          e ∈ cyclicEdgeArc 8 s₃ 3 := by
        intro e
        have hne_c : T.edgeOwner e ≠ c := hc_owned e
        obtain ⟨p, hp⟩ := T.dual_isTree.connected.exists_isPath c (T.edgeOwner e)
        cases p with
        | nil => exact False.elim (hne_c rfl)
        | @cons _ b _ hcb q =>
          have hc_not_q : c ∉ q.support := by
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hr_b : (T.dual.deleteEdges {s(c, b)}).Reachable b (T.edgeOwner e) := by
            have hsub : ∀ ed ∈ q.edges, ed ∈ (T.dual.deleteEdges {s(c, b)}).edgeSet := by
              intro ed hed
              rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
              refine ⟨q.edges_subset_edgeSet hed, fun h => ?_⟩
              rw [h] at hed
              exact hc_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hed)
            exact (q.transfer _ hsub).reachable
          have hnbr_u : T.dual.neighborFinset c = {u₁, u₂, u₃} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx | hx
              · rw [hx]; exact (T.dual.mem_neighborFinset c u₁).mpr hcu1
              · rw [hx]; exact (T.dual.mem_neighborFinset c u₂).mpr hcu2
              · rw [hx]; exact (T.dual.mem_neighborFinset c u₃).mpr hcu3
            · rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23,
                SimpleGraph.card_neighborFinset_eq_degree, hc_deg]
          have hsnd_mem : b ∈ ({u₁, u₂, u₃} : Finset _) :=
            hnbr_u ▸ (T.dual.mem_neighborFinset c b).mpr hcb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsnd_mem
          rcases hsnd_mem with h1 | h2 | h3
          · rw [h1] at hr_b; exact Or.inl ((hiff₁ e).mp hr_b)
          · rw [h2] at hr_b; exact Or.inr (Or.inl ((hiff₂ e).mp hr_b))
          · rw [h3] at hr_b; exact Or.inr (Or.inr ((hiff₃ e).mp hr_b))
      have hdisj12 : Disjoint (cyclicEdgeArc 8 s₁ 2) (cyclicEdgeArc 8 s₂ 3) := by
        refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
        have h1 := (hiff₁ e).mpr he1; have h2 := (hiff₂ e).mpr he2
        obtain ⟨q₁, hq₁⟩ := h1.exists_isPath
        obtain ⟨q₂, hq₂⟩ := h2.exists_isPath
        have hc1 : c ∉ q₁.support := fun hc =>
          (SimpleGraph.isBridge_iff.mp
            (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp T.dual_isTree.isAcyclic hcu1))
            (q₁.takeUntil c hc).reachable.symm
        have hc2 : c ∉ q₂.support := fun hc =>
          (SimpleGraph.isBridge_iff.mp
            (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp T.dual_isTree.isAcyclic hcu2))
            (q₂.takeUntil c hc).reachable.symm
        let p₁ : T.dual.Walk c (T.edgeOwner e) :=
          .cons hcu1 (q₁.mapLe (SimpleGraph.deleteEdges_le _))
        let p₂ : T.dual.Walk c (T.edgeOwner e) :=
          .cons hcu2 (q₂.mapLe (SimpleGraph.deleteEdges_le _))
        have hp₁ : p₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
          ⟨hq₁.mapLe _, by simpa using hc1⟩
        have hp₂ : p₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
          ⟨hq₂.mapLe _, by simpa using hc2⟩
        have heq := T.dual_isTree.isAcyclic.subsingleton_path c (T.edgeOwner e) |>.elim
          ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        have hsnd : u₁ = u₂ := by
          have h := congrArg (fun x : T.dual.Path c (T.edgeOwner e) => x.1.snd) heq
          simpa [p₁, p₂] using h
        exact hu12 hsnd
      have horder : (s₂ = shiftFin s₁ 2 ∧ s₃ = shiftFin s₁ 5) ∨
          (s₃ = shiftFin s₁ 2 ∧ s₂ = shiftFin s₁ 5) := by
        have hcompl1 : (cyclicEdgeArc 8 s₁ 2)ᶜ = cyclicEdgeArc 8 (shiftFin s₁ 2) 6 :=
          cyclicEdgeArc_compl s₁ (by omega)
        have hsub2 : cyclicEdgeArc 8 s₂ 3 ⊆ cyclicEdgeArc 8 (shiftFin s₁ 2) 6 := by
          rw [← hcompl1]
          intro e he
          exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj12 he)
        have h2_in : s₂ ∈ cyclicEdgeArc 8 (shiftFin s₁ 2) 6 :=
          hsub2 (mem_cyclicEdgeArc_iff.mpr ⟨0, by omega, shiftFin_zero s₂⟩)
        obtain ⟨k, hk, hsk⟩ := mem_cyclicEdgeArc_iff.mp h2_in
        have h2_end : shiftFin s₂ 2 ∈ cyclicEdgeArc 8 (shiftFin s₁ 2) 6 :=
          hsub2 (mem_cyclicEdgeArc_iff.mpr ⟨2, by omega, rfl⟩)
        obtain ⟨k2, hk2, hsk2⟩ := mem_cyclicEdgeArc_iff.mp h2_end
        rw [← hsk] at hsk2
        rw [shiftFin_add (shiftFin s₁ 2) k 2] at hsk2
        have hm := shiftFin_inj_mod (shiftFin s₁ 2) (by omega) (by omega) hsk2
        have hk03 : k = 0 ∨ k = 3 := by
          by_contra hmid
          have hk12 : k = 1 ∨ k = 2 := by omega
          have he_a : shiftFin s₁ 2 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 2 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 2 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [← hsk, shiftFin_add, shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          have he_b : shiftFin s₁ 7 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 7 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 7 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [← hsk, shiftFin_add, shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          obtain ⟨j1, hj1, h1e⟩ := mem_cyclicEdgeArc_iff.mp he_a
          obtain ⟨j2, hj2, h2e⟩ := mem_cyclicEdgeArc_iff.mp he_b
          have hdiff : shiftFin (shiftFin s₃ j1) 5 = shiftFin s₃ j2 := by
            rw [h1e, shiftFin_add, ← h2e]
          rw [shiftFin_add] at hdiff
          have hsub := shiftFin_inj_mod s₃ (by omega) (by omega) hdiff
          omega
        rcases hk03 with rfl | rfl
        · left
          rw [shiftFin_zero] at hsk
          refine ⟨hsk.symm, ?_⟩
          have hmem5 : shiftFin s₁ 5 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 5 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 5 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [← hsk, mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          have hmem7 : shiftFin s₁ 7 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 7 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 7 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [← hsk, mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          obtain ⟨j5, hj5, he5⟩ := mem_cyclicEdgeArc_iff.mp hmem5
          obtain ⟨j7, hj7, he7⟩ := mem_cyclicEdgeArc_iff.mp hmem7
          have hdiff : shiftFin s₃ (j5 + 2) = shiftFin s₃ j7 := by
            rw [← shiftFin_add, he5, shiftFin_add, ← he7]
          have hj5_0 : j5 = 0 := by
            have := shiftFin_inj_mod s₃ (by omega) (by omega) hdiff; omega
          rw [hj5_0, shiftFin_zero] at he5; exact he5
        · right
          rw [shiftFin_add] at hsk
          refine ⟨?_, hsk.symm⟩
          have hmem2 : shiftFin s₁ 2 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 2 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 2 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [← hsk, mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          have hmem4 : shiftFin s₁ 4 ∈ cyclicEdgeArc 8 s₃ 3 := by
            have hnot1 : shiftFin s₁ 4 ∉ cyclicEdgeArc 8 s₁ 2 := by
              rw [mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            have hnot2 : shiftFin s₁ 4 ∉ cyclicEdgeArc 8 s₂ 3 := by
              rw [← hsk, mem_cyclicEdgeArc_iff]; rintro ⟨j, hj, hje⟩
              rw [shiftFin_add] at hje
              have := shiftFin_inj_mod s₁ (by omega) (by omega) hje; omega
            exact ((hpart _).resolve_left hnot1).resolve_left hnot2
          obtain ⟨j2, hj2, he2⟩ := mem_cyclicEdgeArc_iff.mp hmem2
          obtain ⟨j4, hj4, he4⟩ := mem_cyclicEdgeArc_iff.mp hmem4
          have hdiff : shiftFin s₃ (j2 + 2) = shiftFin s₃ j4 := by
            rw [← shiftFin_add, he2, shiftFin_add, ← he4]
          have hj2_0 : j2 = 0 := by
            have := shiftFin_inj_mod s₃ (by omega) (by omega) hdiff; omega
          rw [hj2_0, shiftFin_zero] at he2; exact he2
      have hguard2 : ∀ (v₁ v₂ a : Fin 8) (k : ℕ), 1 ≤ k → k ≤ 7 →
          VertexCoversEdges poly v₁ (cyclicEdgeArc 8 a k) →
          VertexCoversEdges poly v₂ (cyclicEdgeArc 8 (shiftFin a k) (8 - k)) →
          ∃ Γ : ContiguousGuarding poly 2, ∀ i : Fin 2, IsVertexGuard (Γ.guards i) := by
        intro v₁ v₂ a k hk1 hk7 hc1 hc2
        let g₁ := guardOfVertexArc poly v₁ a k hk1 (by omega) hc1
        let g₂ := guardOfVertexArc poly v₂ (shiftFin a k) (8 - k) (by omega) (by omega) hc2
        refine guarding_of_list_cover poly [g₁, g₂] (by simp) le_rfl
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact guardOfVertexArc_isVertexGuard poly v₁ a k hk1 (by omega) hc1
            · exact guardOfVertexArc_isVertexGuard poly v₂ (shiftFin a k) (8 - k)
                (by omega) (by omega) hc2)
          (fun e x hx => ?_)
        by_cases he : e ∈ cyclicEdgeArc 8 a k
        · exact ⟨g₁, by simp,
            edgeSet_subset_guardOfVertexArc_arc poly v₁ a k hk1 (by omega) hc1 he hx⟩
        · have he' : e ∈ cyclicEdgeArc 8 (shiftFin a k) (8 - k) := by
            rw [← cyclicEdgeArc_compl a (by omega)]; exact Finset.mem_compl.mpr he
          exact ⟨g₂, by simp,
            edgeSet_subset_guardOfVertexArc_arc poly v₂ (shiftFin a k) (8 - k)
              (by omega) (by omega) hc2 he' hx⟩
      rcases horder with ⟨hs2, hs3⟩ | ⟨hs3, hs2⟩
      · rw [hs2] at hcov₂; rw [hs3] at hcov₃
        have h3_end : shiftFin (shiftFin s₁ 5) 3 = s₁ := by
          rw [shiftFin_add, shiftFin_self_n']
        have h2_end : shiftFin (shiftFin s₁ 2) 3 = shiftFin s₁ 5 := by rw [shiftFin_add]
        rcases hcov₂ with h2L | h2R
        · have hc12 : VertexCoversEdges poly (shiftFin s₁ 2) (cyclicEdgeArc 8 s₁ 5) := by
            rw [show (5 : ℕ) = 2 + 3 by rfl, ← cyclicEdgeArc_concat]
            exact hcov₁_e.union h2L
          rcases hcov₃ with h3L | h3R
          · exact hguard2 (shiftFin s₁ 2) (shiftFin s₁ 5) s₁ 5 (by omega) (by omega) hc12 h3L
          · exact hguard2 (shiftFin s₁ 2) (shiftFin (shiftFin s₁ 5) 3) s₁ 5 (by omega) (by omega)
              hc12 h3R
        · rcases hcov₃ with h3L | h3R
          · have hc23 : VertexCoversEdges poly (shiftFin s₁ 5)
                (cyclicEdgeArc 8 (shiftFin s₁ 2) 6) := by
              rw [show (6 : ℕ) = 3 + 3 by rfl, ← cyclicEdgeArc_concat, shiftFin_add]
              exact (h2_end ▸ h2R).union h3L
            refine hguard2 (shiftFin s₁ 5) s₁ (shiftFin s₁ 2) 6 (by omega) (by omega) hc23 ?_
            rw [shiftFin_add, shiftFin_self_n']; exact hcov₁_s
          · have hc31 : VertexCoversEdges poly s₁ (cyclicEdgeArc 8 (shiftFin s₁ 5) 5) := by
              rw [show (5 : ℕ) = 3 + 2 by rfl, ← cyclicEdgeArc_concat, h3_end]
              exact (h3_end ▸ h3R).union hcov₁_s
            refine hguard2 s₁ (shiftFin s₁ 5) (shiftFin s₁ 5) 5 (by omega) (by omega) hc31 ?_
            rw [shiftFin_add, show 5 + 5 = 8 + 2 by rfl, ← shiftFin_add, shiftFin_self_n']
            exact h2_end ▸ h2R
      · rw [hs2] at hcov₂; rw [hs3] at hcov₃
        have h2_end : shiftFin (shiftFin s₁ 5) 3 = s₁ := by
          rw [shiftFin_add, shiftFin_self_n']
        have h3_end : shiftFin (shiftFin s₁ 2) 3 = shiftFin s₁ 5 := by rw [shiftFin_add]
        rcases hcov₃ with h3L | h3R
        · have hc13 : VertexCoversEdges poly (shiftFin s₁ 2) (cyclicEdgeArc 8 s₁ 5) := by
            rw [show (5 : ℕ) = 2 + 3 by rfl, ← cyclicEdgeArc_concat]
            exact hcov₁_e.union h3L
          rcases hcov₂ with h2L | h2R
          · exact hguard2 (shiftFin s₁ 2) (shiftFin s₁ 5) s₁ 5 (by omega) (by omega) hc13 h2L
          · exact hguard2 (shiftFin s₁ 2) (shiftFin (shiftFin s₁ 5) 3) s₁ 5 (by omega) (by omega)
              hc13 h2R
        · rcases hcov₂ with h2L | h2R
          · have hc32 : VertexCoversEdges poly (shiftFin s₁ 5)
                (cyclicEdgeArc 8 (shiftFin s₁ 2) 6) := by
              rw [show (6 : ℕ) = 3 + 3 by rfl, ← cyclicEdgeArc_concat, shiftFin_add]
              exact (h3_end ▸ h3R).union h2L
            refine hguard2 (shiftFin s₁ 5) s₁ (shiftFin s₁ 2) 6 (by omega) (by omega) hc32 ?_
            rw [shiftFin_add, shiftFin_self_n']; exact hcov₁_s
          · have hc21 : VertexCoversEdges poly s₁ (cyclicEdgeArc 8 (shiftFin s₁ 5) 5) := by
              rw [show (5 : ℕ) = 3 + 2 by rfl, ← cyclicEdgeArc_concat, h2_end]
              exact (h2_end ▸ h2R).union hcov₁_s
            refine hguard2 s₁ (shiftFin s₁ 5) (shiftFin s₁ 5) 5 (by omega) (by omega) hc21 ?_
            rw [shiftFin_add, show 5 + 5 = 8 + 2 by rfl, ← shiftFin_add, shiftFin_self_n']
            exact h3_end ▸ h3R
    rcases hsz_cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsolve_Y b₁ b₂ b₃ h12 h13 h23 hcb₁ hcb₂ hcb₃ h1 h2 h3
    · exact hsolve_Y b₂ b₁ b₃ h12.symm h23 h13 hcb₂ hcb₁ hcb₃ h1 h2 h3
    · exact hsolve_Y b₃ b₁ b₂ h13.symm h23.symm h12 hcb₃ hcb₁ hcb₂ h1 h2 h3

end Papers.arxiv_2412_15053
