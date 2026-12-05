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

import Mathlib.Tactic.FinCases
import Papers.arxiv_2405_17797.MainCases
import Papers.arxiv_2405_17797.MinDegreeBound
import Papers.arxiv_2405_17797.SmallAntiTransitive

/-!
# Main Theorems for $k$-Anti-Transitive and $(k - 4)$-Free Oriented Graphs

This module assembles the final main results of Mezher and Daamouch (`arXiv:2405.17797`,
Sections 1–3) from the verified minimum-outdegree bound (`MinDegreeBound`, Theorem 1.1 /
`\label{t.1}`), the small anti-transitivity cases (`SmallAntiTransitive`, `1 ≤ k ≤ 6`), the
Section 3 case analysis (`MainCases`, `7 ≤ k` and `7 ≤ δ^+`), and the Section 2 Caccetta–Häggkvist
reduction (`RequisiteResults`, Proposition 2.2 / `\label{p.2}`), together with concrete non-vacuity
witnesses:

1. **Seymour vertices for small anti-transitivity (`1 ≤ k ≤ 6`)**:
   `hasSeymourVertex_of_isKAntiTransitive_of_le_six` combines Kaneko–Locke (`δ^+ ≤ 6`) with
   `hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le` (`δ^+ ≥ 7`).
2. **Theorem 3.1**:
   `hasSeymourVertex_of_isKAntiTransitive_and_isMFree` proves that every finite nonempty
   `k`-anti-transitive, `(k - 4)`-free oriented graph (`k ≥ 1`) has a Seymour vertex.
3. **Caccetta–Häggkvist semidegree triangle corollaries (`Corollary 3.1` and `1 ≤ k ≤ 6`)**:
   `exists_cycle_length_three_of_isSevenAntiTransitive` and
   `exists_cycle_length_three_of_isKAntiTransitive_of_le_six` prove that every finite nonempty
   `7`-anti-transitive (or `k`-anti-transitive with `1 ≤ k ≤ 6`) oriented graph on `n` vertices with
   minimum out-degree and minimum in-degree both at least `n / 3` contains a triangle `C_3`.
4. **Intended-domain non-vacuity witnesses**:
   explicit verification on the directed blowup `C_8[E_7]` (`56` vertices, `δ^+ = 7`,
   `7`-anti-transitive with length-`7` directed paths, `3`-free) and on `C_3[E_2]` (`6` vertices,
   `δ^+ = δ^- = 2 = 6 / 3`, `7`-anti-transitive with an explicit directed triangle).

## Main declarations

- `hasSeymourVertex_of_isKAntiTransitive_of_le_six`
- `hasSeymourVertex_of_isKAntiTransitive_and_isMFree`
- `exists_cycle_length_three_of_isKAntiTransitive_of_le_six`
- `exists_cycle_length_three_of_isSevenAntiTransitive`
- `exists_fin_fiftySix_kSeven_antiTransitive_mThree_free_witness`
- `exists_fin_six_kSeven_antiTransitive_caccetta_haggkvist_witness`

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 66–76`) & Section 2 (`lines 116, 132`):
    `hasSeymourVertex_of_isKAntiTransitive_of_le_six`,
    `exists_cycle_length_three_of_isKAntiTransitive_of_le_six`.
  - Theorem 3.1 (`\label{t.main}`, `lines 137–145`):
    `hasSeymourVertex_of_isKAntiTransitive_and_isMFree`.
  - Corollary 3.1 (`lines 296–299`):
    `exists_cycle_length_three_of_isSevenAntiTransitive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17797

section MainResults

variable {V : Type*}

/-- Every finite nonempty `k`-anti-transitive oriented graph with `1 ≤ k ≤ 6` has a Seymour
vertex. -/
theorem hasSeymourVertex_of_isKAntiTransitive_of_le_six [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsOriented) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hant : IsKAntiTransitive D k) :
    HasSeymourVertex D := by
  by_cases hδ : D.minOutDegree ≤ 6
  · exact hasSeymourVertex_of_minOutDegree_le_six hD hδ
  · exact hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le
      hD hk1 hk6 (by omega) hant

/-- **Theorem 3.1**: Let `D` be a finite nonempty oriented graph and `k ≥ 1`. If
`D` is both `k`-anti-transitive and `(k - 4)`-free, then `D` has a Seymour vertex. -/
theorem hasSeymourVertex_of_isKAntiTransitive_and_isMFree [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsOriented) {k : ℕ} (hk : 1 ≤ k) (hant : IsKAntiTransitive D k)
    (hmfree : IsMFree D (k - 4)) :
    HasSeymourVertex D := by
  by_cases hk6 : k ≤ 6
  · exact hasSeymourVertex_of_isKAntiTransitive_of_le_six hD hk hk6 hant
  · by_cases hδ : D.minOutDegree ≤ 6
    · exact hasSeymourVertex_of_minOutDegree_le_six hD hδ
    · exact hasSeymourVertex_of_isKAntiTransitive_and_isMFree_of_seven_le
        hD (by omega) (by omega) hant hmfree

/-- Every finite nonempty `k`-anti-transitive oriented graph (`1 ≤ k ≤ 6`) on `n` vertices whose
minimum out-degree and minimum in-degree are both at least `n / 3` contains a directed triangle
`C_3`. -/
theorem exists_cycle_length_three_of_isKAntiTransitive_of_le_six [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hant : IsKAntiTransitive D k)
    (hout : (Fintype.card V : ℝ) / 3 ≤ (D.minOutDegree : ℝ))
    (hin : (Fintype.card V : ℝ) / 3 ≤ (D.minInDegree : ℝ)) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = 3 :=
  exists_cycle_length_three_of_hasSeymourVertex hD hout hin
    (hasSeymourVertex_of_isKAntiTransitive_of_le_six hD hk1 hk6 hant)

/-- **Corollary 3.1**: Let `D` be a finite nonempty `7`-anti-transitive oriented graph on `n`
vertices. If the minimum out-degree and the minimum in-degree of `D` are both at least `n / 3`,
then `D` contains a directed triangle `C_3`. -/
theorem exists_cycle_length_three_of_isSevenAntiTransitive [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) (hant : IsKAntiTransitive D 7)
    (hout : (Fintype.card V : ℝ) / 3 ≤ (D.minOutDegree : ℝ))
    (hin : (Fintype.card V : ℝ) / 3 ≤ (D.minInDegree : ℝ)) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = 3 := by
  by_cases hmfree : IsMFree D 3
  · have hsey := hasSeymourVertex_of_isKAntiTransitive_and_isMFree hD (by decide : 1 ≤ 7) hant
      (by simpa using hmfree)
    exact exists_cycle_length_three_of_hasSeymourVertex hD hout hin hsey
  · rw [isMFree_iff] at hmfree
    push Not at hmfree
    obtain ⟨C, hC, hlen⟩ := hmfree
    have h2 := (isMFree_two_of_isOriented hD).lt_length_of_cycle hC
    exact ⟨C, hC, by omega⟩

end MainResults

section NonVacuityWitnesses

private def cycleBlowup (ℓ b : ℕ) : Digraph (Fin ℓ × Fin b) where
  Adj p q := (p.1.val + 1) % ℓ = q.1.val

private lemma cycleBlowup_adj {ℓ b : ℕ} (p q : Fin ℓ × Fin b) :
    (cycleBlowup ℓ b).Adj p q ↔ (p.1.val + 1) % ℓ = q.1.val :=
  .rfl

private lemma cycleBlowup_chain_fst {ℓ b : ℕ} {P : List (Fin ℓ × Fin b)}
    (hchain : P.IsChain (cycleBlowup ℓ b).Adj) :
    ∀ i (hi : i < P.length),
      (P[i]'hi).1.val = ((P[0]'(by omega)).1.val + i) % ℓ := by
  intro i hi
  induction i with
  | zero => simp [Nat.mod_eq_of_lt (P[0]'(by omega)).1.isLt]
  | succ j ih =>
    have hj : j < P.length := by omega
    have hadj : (cycleBlowup ℓ b).Adj (P[j]'hj) (P[j + 1]'hi) :=
      List.isChain_iff_getElem.mp hchain j hi
    rw [cycleBlowup_adj] at hadj
    rw [← hadj, ih hj, Nat.mod_add_mod, add_assoc]

private lemma cycleBlowup_outDegree {b : ℕ} (p : Fin 8 × Fin b) :
    (cycleBlowup 8 b).outDegree p = b := by
  classical
  let a' : Fin 8 := ⟨(p.1.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
  have hfilt : (Finset.univ.filter fun q : Fin 8 × Fin b ↦ (cycleBlowup 8 b).Adj p q) =
      Finset.univ.image fun y : Fin b ↦ (a', y) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      cycleBlowup_adj, Prod.ext_iff, a']
    exact ⟨fun h ↦ ⟨q.2, Fin.ext h, rfl⟩, fun ⟨_, ha, hb⟩ ↦ by rw [← ha]⟩
  rw [(cycleBlowup 8 b).outDegree_eq_card_filter, hfilt, Finset.card_image_of_injective _
    (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_univ, Fintype.card_fin]

private lemma cycleBlowup3_deg {b : ℕ} (p : Fin 3 × Fin b) :
    (cycleBlowup 3 b).outDegree p = b ∧ (cycleBlowup 3 b).inDegree p = b := by
  classical
  let aOut : Fin 3 := ⟨(p.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let aIn : Fin 3 := ⟨(p.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  have hout : (Finset.univ.filter fun q : Fin 3 × Fin b ↦ (cycleBlowup 3 b).Adj p q) =
      Finset.univ.image fun y : Fin b ↦ (aOut, y) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      cycleBlowup_adj, Prod.ext_iff, aOut]
    exact ⟨fun h ↦ ⟨q.2, Fin.ext h, rfl⟩, fun ⟨_, ha, hb⟩ ↦ by rw [← ha]⟩
  have hin : (Finset.univ.filter fun q : Fin 3 × Fin b ↦ (cycleBlowup 3 b).Adj q p) =
      Finset.univ.image fun y : Fin b ↦ (aIn, y) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      cycleBlowup_adj, Prod.ext_iff, aIn]
    refine ⟨fun h ↦ ⟨q.2, Fin.ext ?_, rfl⟩, fun ⟨_, ha, hb⟩ ↦ ?_⟩
    · have hq := q.1.isLt; have hp := p.1.isLt; dsimp only [aIn]; omega
    · have hq := q.1.isLt; have hp := p.1.isLt
      have ha' : (p.1.val + 2) % 3 = q.1.val := congrArg Fin.val ha
      omega
  refine ⟨?_, ?_⟩
  · rw [(cycleBlowup 3 b).outDegree_eq_card_filter, hout, Finset.card_image_of_injective _
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_univ, Fintype.card_fin]
  · rw [(cycleBlowup 3 b).inDegree_eq_card_filter, hin, Finset.card_image_of_injective _
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_univ, Fintype.card_fin]

/-- **Intended-domain non-vacuity witness for Theorem 3.1**: on the `56`-vertex
cyclic blowup `C_8[E_7]` (`Fin 8 × Fin 7`), `D ≠ ⊥`, `D` is oriented, `D.minOutDegree = 7`, `D`
is `7`-anti-transitive with an explicit directed path of length `7`, `D` is `3`-free
(`(7 - 4)`-free), and `D` has a Seymour vertex. -/
theorem exists_fin_fiftySix_kSeven_antiTransitive_mThree_free_witness :
    ∃ D : Digraph (Fin 8 × Fin 7),
      D ≠ ⊥ ∧
      D.IsOriented ∧
      D.minOutDegree = 7 ∧
      IsKAntiTransitive D 7 ∧
      (∃ P : List (Fin 8 × Fin 7), D.IsDirectedPath P ∧ P.length = 8) ∧
      IsMFree D 3 ∧
      HasSeymourVertex D := by
  let D : Digraph (Fin 8 × Fin 7) := cycleBlowup 8 7
  have hne_bot : D ≠ ⊥ := by
    intro h
    have hadj : D.Adj (0, 0) (1, 0) := by simp [D, cycleBlowup_adj]
    rw [h] at hadj
    exact hadj
  have hD : D.IsOriented := fun p q hpq hqp ↦ by
    rw [cycleBlowup_adj] at hpq hqp
    have hp := p.1.isLt
    have hq := q.1.isLt
    omega
  have hδ : D.minOutDegree = 7 := by
    refine Nat.le_antisymm ?_ (D.le_minOutDegree_iff.mpr fun p ↦ ?_)
    · exact (D.minOutDegree_le (0, 0)).trans_eq (cycleBlowup_outDegree (0, 0))
    · exact (cycleBlowup_outDegree p).ge
  have hant : IsKAntiTransitive D 7 := by
    rintro u v ⟨P, hP, hlen⟩ hadj
    have hidx := cycleBlowup_chain_fst (ℓ := 8) (b := 7) hP.1.isChain 7 (by omega)
    have h0 : P[0]'(by omega) = u := by
      have := hP.2.1
      rw [List.head?_eq_some_head hP.1.ne_nil, List.head_eq_getElem_zero] at this
      exact Option.some.inj this
    have h7 : P[7]'(by omega) = v := by
      have := hP.2.2
      rw [List.getLast?_eq_some_getLast hP.1.ne_nil, List.getLast_eq_getElem] at this
      simpa [hlen] using Option.some.inj this
    rw [h0, h7] at hidx
    rw [cycleBlowup_adj] at hadj
    have hu := u.1.isLt
    have hv := v.1.isLt
    omega
  have hpath7 : ∃ P : List (Fin 8 × Fin 7), D.IsDirectedPath P ∧ P.length = 8 := by
    let P : List (Fin 8 × Fin 7) := (List.finRange 8).map fun i ↦ (i, 0)
    refine ⟨P, ⟨?_, ?_, ?_⟩, by simp [P]⟩
    · simp [P]
    · exact (List.nodup_finRange 8).map fun _ _ h ↦ (Prod.ext_iff.mp h).1
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hi8 : i + 1 < 8 := by simpa [P] using hi
      simp only [P, List.getElem_map, List.getElem_finRange, D, cycleBlowup_adj]
      exact Nat.mod_eq_of_lt hi8
  have hmfree : IsMFree D 3 := by
    rintro ⟨C, hC, hlen⟩
    have hpos : 0 < C.length := hC.isDirectedPath.length_pos
    have hidx := cycleBlowup_chain_fst (ℓ := 8) (b := 7) hC.isChain
      (C.length - 1) (by omega)
    have hclose := hC.adj_getLast_head
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, cycleBlowup_adj] at hclose
    rw [hidx, Nat.mod_add_mod, show (C[0]'hpos).1.val + (C.length - 1) + 1 =
      (C[0]'hpos).1.val + C.length by omega] at hclose
    have h0lt := (C[0]'hpos).1.isLt
    omega
  exact ⟨D, hne_bot, hD, hδ, hant, hpath7, hmfree,
    hasSeymourVertex_of_isKAntiTransitive_and_isMFree hD (by decide : 1 ≤ 7) hant
      (by simpa using hmfree)⟩

/-- **Intended-domain non-vacuity witness for Corollary 3.1**: on the `6`-vertex cyclic blowup
`C_3[E_2]` (`Fin 3 × Fin 2`), `D ≠ ⊥`, `D` is oriented, `D` is `7`-anti-transitive,
`D.minOutDegree ≥ 6 / 3` and `D.minInDegree ≥ 6 / 3`, and `D` contains a directed triangle `C_3`. -/
theorem exists_fin_six_kSeven_antiTransitive_caccetta_haggkvist_witness :
    ∃ D : Digraph (Fin 3 × Fin 2),
      D ≠ ⊥ ∧
      D.IsOriented ∧
      IsKAntiTransitive D 7 ∧
      (Fintype.card (Fin 3 × Fin 2) : ℝ) / 3 ≤ (D.minOutDegree : ℝ) ∧
      (Fintype.card (Fin 3 × Fin 2) : ℝ) / 3 ≤ (D.minInDegree : ℝ) ∧
      (∃ C : List (Fin 3 × Fin 2), D.IsDirectedCycle C ∧ C.length = 3) := by
  let D : Digraph (Fin 3 × Fin 2) := cycleBlowup 3 2
  have hne_bot : D ≠ ⊥ := by
    intro h
    have hadj : D.Adj (0, 0) (1, 0) := by simp [D, cycleBlowup_adj]
    rw [h] at hadj
    exact hadj
  have hD : D.IsOriented := fun p q hpq hqp ↦ by
    rw [cycleBlowup_adj] at hpq hqp
    have hp := p.1.isLt
    have hq := q.1.isLt
    omega
  have hant : IsKAntiTransitive D 7 := by
    rintro u v ⟨P, hP, hlen⟩
    have hle := hP.1.nodup.length_le_card
    have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
    omega
  have hout : (Fintype.card (Fin 3 × Fin 2) : ℝ) / 3 ≤ (D.minOutDegree : ℝ) := by
    rw [D.real_le_minOutDegree_iff]
    intro p
    have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
    rw [hcard, (cycleBlowup3_deg p).1]
    norm_num
  have hin : (Fintype.card (Fin 3 × Fin 2) : ℝ) / 3 ≤ (D.minInDegree : ℝ) := by
    rw [D.real_le_minInDegree_iff]
    intro p
    have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
    rw [hcard, (cycleBlowup3_deg p).2]
    norm_num
  exact ⟨D, hne_bot, hD, hant, hout, hin,
    exists_cycle_length_three_of_isSevenAntiTransitive hD hant hout hin⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_17797
