module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Papers.arxiv_2405_15353.Defs

/-!
# Edge-Sharing Approximation and Supremum Equality

Approximation of general connected-set sharing moves by finite sequences of edge-sharing moves on
arbitrary simple graphs `G : SimpleGraph V` (finite or infinite), together with the equality of
edge-sharing and general-sharing supremum achievable weights $w^*(x)$ and $(w, v)$-optimal move
sequences, formalizing Section 1 (`lines 307–308`), Section 3, and Section 4 (`line 867`) of J.
P. Gollin, K. Hendrey, H. Huang, T. Huynh,
B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu, *Sharing tea on a graph* (`arXiv:2405.15353v2`).

All declarations live in `namespace Papers.arxiv_2405_15353`.

## Main declarations

- `Papers.arxiv_2405_15353.exists_isEdgeShareReachable_approx_shareOn`,
  `Papers.arxiv_2405_15353.exists_isEdgeShareReachable_approx_of_isShareReachable`: every sharing
  move and every share-reachable weight distribution can be uniformly approximated to arbitrary
  precision by edge-sharing moves on any finite or infinite graph.
- `Papers.arxiv_2405_15353.maxEdgeWeightENNReal`, `Papers.arxiv_2405_15353.maxWeightENNReal`,
  `Papers.arxiv_2405_15353.maxEdgeWeight`, `Papers.arxiv_2405_15353.maxWeight`,
  `Papers.arxiv_2405_15353.maxEdgeWeightENNReal_eq_maxWeightENNReal`,
  `Papers.arxiv_2405_15353.maxEdgeWeight_eq_maxWeight`: supremum achievable weight $w^*(x)$ and
  equality between edge-sharing and general sharing suprema.
- `Papers.arxiv_2405_15353.IsOptimalSeq`: $(w, v)$-optimal finite sequences of sharing moves.

## Source correspondence

- `arXivVersion2.tex`:
  - §1 Introduction (`lines 307–308`): edge-sharing approximation of sharing moves.
  - §3 The multiple source approach (`\label{eq:wstarreach}`,
    `lines 420–435`): `maxEdgeWeight`, `maxWeight`, `maxEdgeWeightENNReal_eq_maxWeightENNReal`,
    `maxEdgeWeight_eq_maxWeight`.
  - §4 Optimal sequences (`line 867`): `IsOptimalSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 4. Edge-Sharing Approximation and Supremum Equality -/

section Approximation

variable {V : Type*}

private noncomputable def applyEdgePairs (L : List (V × V)) (u : V → ℝ≥0) : V → ℝ≥0 :=
  L.foldl (fun v p ↦ shareOn {p.1, p.2} v) u

private def sqEnergy (F : Finset V) (u : V → ℝ≥0) : ℝ := ∑ x ∈ F, (u x : ℝ) ^ 2

private lemma sqEnergy_nonneg (F : Finset V) (u : V → ℝ≥0) : 0 ≤ sqEnergy F u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma abs_shareOn_pair_sub_self_le {a b : V} (hab : a ≠ b) (u : V → ℝ≥0) (z : V) :
    |(shareOn {a, b} u z : ℝ) - (u z : ℝ)| ≤ |(u a : ℝ) - (u b : ℝ)| := by
  by_cases hza : z = a
  · subst hza
    rw [shareOn_pair_left hab]; push_cast
    have hEq : ((u z : ℝ) + (u b : ℝ)) / 2 - (u z : ℝ) = -((u z : ℝ) - (u b : ℝ)) / 2 := by ring
    rw [hEq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg ((u z : ℝ) - (u b : ℝ))]
  · by_cases hzb : z = b
    · subst hzb
      rw [shareOn_pair_right hab]; push_cast
      have hEq : ((u a : ℝ) + (u z : ℝ)) / 2 - (u z : ℝ) = ((u a : ℝ) - (u z : ℝ)) / 2 := by ring
      rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg ((u a : ℝ) - (u z : ℝ))]
    · rw [shareOn_pair_of_ne hza hzb, sub_self, abs_zero]
      exact abs_nonneg _

private lemma sqEnergy_sub_shareOn_pair {F : Finset V} {a b : V}
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (u : V → ℝ≥0) :
    sqEnergy F u - sqEnergy F (shareOn {a, b} u) = ((u a : ℝ) - (u b : ℝ)) ^ 2 / 2 := by
  classical
  have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsplit : ∀ g : V → ℝ,
      ∑ x ∈ F, g x = g a + (g b + ∑ x ∈ (F.erase a).erase b, g x) := fun g ↦ by
    rw [← Finset.add_sum_erase F g ha, ← Finset.add_sum_erase (F.erase a) g hb']
  rw [sqEnergy, sqEnergy, hsplit, hsplit]
  have hrest : ∑ x ∈ (F.erase a).erase b, (shareOn {a, b} u x : ℝ) ^ 2 =
      ∑ x ∈ (F.erase a).erase b, (u x : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [shareOn_pair_of_ne hxa hxb]
  rw [hrest, shareOn_pair_left hab, shareOn_pair_right hab]; push_cast; ring

private lemma applyEdgePairs_props {G : SimpleGraph V} {F : Finset V}
    {L : List (V × V)} (hL : ∀ p ∈ L, p.1 ∈ F ∧ p.2 ∈ F ∧ G.Adj p.1 p.2) (u : V → ℝ≥0) :
    IsEdgeShareReachable G u (applyEdgePairs L u) ∧
      (∀ z ∉ F, applyEdgePairs L u z = u z) ∧
      finsetWeight (applyEdgePairs L u) F = finsetWeight u F ∧
      sqEnergy F (applyEdgePairs L u) ≤ sqEnergy F u := by
  classical
  induction L generalizing u with
  | nil => exact ⟨IsEdgeShareReachable.refl u, fun _ _ ↦ rfl, rfl, le_rfl⟩
  | cons p L ih =>
    obtain ⟨hp1, hp2, hadj⟩ := hL p List.mem_cons_self
    obtain ⟨hreach, hout, hsum, hsq⟩ :=
      ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) (shareOn {p.1, p.2} u)
    refine ⟨(IsEdgeSharingStep.isEdgeShareReachable ⟨p.1, p.2, hadj, rfl⟩).trans hreach,
      ?_, ?_, ?_⟩
    · intro z hz
      rw [applyEdgePairs, List.foldl_cons, ← applyEdgePairs, hout z hz]
      exact shareOn_pair_of_ne (fun h ↦ hz (by rwa [h])) (fun h ↦ hz (by rwa [h])) u
    · rw [applyEdgePairs, List.foldl_cons, ← applyEdgePairs, hsum]
      have hsub : (({p.1, p.2} : Finset V) : Set V) ⊆ (F : Set V) := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
      simpa using finsetWeight_shareOn_subset hsub u
    · rw [applyEdgePairs, List.foldl_cons, ← applyEdgePairs]
      have hdrop := sqEnergy_sub_shareOn_pair hp1 hp2 hadj.ne u
      have hnonneg : 0 ≤ ((u p.1 : ℝ) - (u p.2 : ℝ)) ^ 2 / 2 := by positivity
      linarith

private lemma abs_sub_le_of_sqEnergy_drop_lt {G : SimpleGraph V} {F : Finset V}
    {L : List (V × V)} (hL : ∀ p ∈ L, p.1 ∈ F ∧ p.2 ∈ F ∧ G.Adj p.1 p.2) {u : V → ℝ≥0}
    {τ : ℝ} (hτ : 0 < τ) (hdrop : sqEnergy F u - sqEnergy F (applyEdgePairs L u) < τ ^ 2 / 2) :
    ∀ p ∈ L, |(u p.1 : ℝ) - (u p.2 : ℝ)| ≤ (2 * (L.length : ℝ) + 1) * τ := by
  induction L generalizing u with
  | nil => intro p hp; cases hp
  | cons q L ih =>
    obtain ⟨hq1, hq2, hadj⟩ := hL q List.mem_cons_self
    have hL' : ∀ r ∈ L, r.1 ∈ F ∧ r.2 ∈ F ∧ G.Adj r.1 r.2 :=
      fun r hr ↦ hL r (List.mem_cons_of_mem q hr)
    let u' := shareOn {q.1, q.2} u
    have hstep : sqEnergy F u - sqEnergy F u' = ((u q.1 : ℝ) - (u q.2 : ℝ)) ^ 2 / 2 :=
      sqEnergy_sub_shareOn_pair hq1 hq2 hadj.ne u
    have hrest_nonneg : 0 ≤ sqEnergy F u' - sqEnergy F (applyEdgePairs L u') := by
      linarith [(applyEdgePairs_props hL' u').2.2.2]
    have hstep_nonneg : 0 ≤ ((u q.1 : ℝ) - (u q.2 : ℝ)) ^ 2 / 2 := by positivity
    have hsum_drop : sqEnergy F u - sqEnergy F (applyEdgePairs (q :: L) u) =
        (sqEnergy F u - sqEnergy F u') + (sqEnergy F u' - sqEnergy F (applyEdgePairs L u')) := by
      change sqEnergy F u - sqEnergy F (applyEdgePairs L u') = _; ring
    have hq_sq : ((u q.1 : ℝ) - (u q.2 : ℝ)) ^ 2 < τ ^ 2 := by linarith
    have hq_abs : |(u q.1 : ℝ) - (u q.2 : ℝ)| ≤ τ := by
      have habs : |(u q.1 : ℝ) - (u q.2 : ℝ)| < |τ| := sq_lt_sq.mp hq_sq
      rwa [abs_of_pos hτ] at habs |> le_of_lt
    have hdrop' : sqEnergy F u' - sqEnergy F (applyEdgePairs L u') < τ ^ 2 / 2 := by linarith
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hlen : (0 : ℝ) ≤ 2 * ((p :: L).length : ℝ) := by positivity
      nlinarith
    · have hih := ih hL' hdrop' p hp'
      have hc1 : |(u p.1 : ℝ) - (u' p.1 : ℝ)| ≤ τ := by
        rw [abs_sub_comm]
        exact (abs_shareOn_pair_sub_self_le hadj.ne u p.1).trans hq_abs
      have hc2 : |(u' p.2 : ℝ) - (u p.2 : ℝ)| ≤ τ :=
        (abs_shareOn_pair_sub_self_le hadj.ne u p.2).trans hq_abs
      have htri1 : |(u p.1 : ℝ) - (u' p.2 : ℝ)| ≤
          |(u p.1 : ℝ) - (u' p.1 : ℝ)| + |(u' p.1 : ℝ) - (u' p.2 : ℝ)| := abs_sub_le _ _ _
      have htri2 : |(u p.1 : ℝ) - (u p.2 : ℝ)| ≤
          |(u p.1 : ℝ) - (u' p.2 : ℝ)| + |(u' p.2 : ℝ) - (u p.2 : ℝ)| := abs_sub_le _ _ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma abs_sub_le_walk_length {W : Type*} {H : SimpleGraph W} (f : W → ℝ) {η : ℝ}
    (hedg : ∀ a b : W, H.Adj a b → |f a - f b| ≤ η) {x y : W} (p : H.Walk x y) :
    |f x - f y| ≤ (p.length : ℝ) * η := by
  induction p with
  | nil => simp
  | @cons u v w hadj rest ih =>
    have h1 : |f u - f v| ≤ η := hedg u v hadj
    have htri : |f u - f w| ≤ |f u - f v| + |f v - f w| := abs_sub_le (f u) (f v) (f w)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every single sharing move `T : SharingMove G` on any (finite or infinite) simple graph `G` can
be uniformly approximated within any `ε > 0` by a finite sequence of edge-sharing moves inside `T`,
leaving weights outside `T` unchanged. -/
theorem exists_isEdgeShareReachable_approx_shareOn {G : SimpleGraph V} (T : SharingMove G)
    (w : V → ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V → ℝ≥0, IsEdgeShareReachable G w u ∧ (∀ z ∉ T.1, u z = w z) ∧
      ∀ z : V, |(u z : ℝ) - (shareOn T.1 w z : ℝ)| < ε := by
  classical
  let F : Finset V := T.finite.toFinset
  have hF_coe : (F : Set V) = T.1 := T.finite.coe_toFinset
  have hF_mem : ∀ x : V, x ∈ F ↔ x ∈ T.1 := fun x ↦ T.finite.mem_toFinset
  have hF_pos : 0 < F.card :=
    Finset.card_pos.mpr (let ⟨x, hx⟩ := T.nonempty; ⟨x, (hF_mem x).mpr hx⟩)
  let es : List (V × V) := ((F ×ˢ F).filter fun p ↦ G.Adj p.1 p.2).toList
  have hes : ∀ p ∈ es, p.1 ∈ F ∧ p.2 ∈ F ∧ G.Adj p.1 p.2 := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    exact ⟨(Finset.mem_product.mp hp'.1).1, (Finset.mem_product.mp hp'.1).2, hp'.2⟩
  let η : ℝ := ε / ((F.card : ℝ) + 1)
  have hη : 0 < η := by positivity
  let τ : ℝ := η / (2 * (es.length : ℝ) + 1)
  have hτ : 0 < τ := by positivity
  let round : (V → ℝ≥0) → (V → ℝ≥0) := applyEdgePairs es
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (sqEnergy F w / (τ ^ 2 / 2))
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_bound : sqEnergy F w / (N : ℝ) < τ ^ 2 / 2 := by
    have hτ2 : 0 < τ ^ 2 / 2 := by positivity
    rw [div_lt_iff₀ hN_pos]
    have hlt : sqEnergy F w / (τ ^ 2 / 2) < (N : ℝ) := by
      calc sqEnergy F w / (τ ^ 2 / 2) < (N₀ : ℝ) := hN₀
        _ < (N₀ : ℝ) + 1 := lt_add_one _
        _ = (N : ℝ) := by simp [N]
    linarith [(div_lt_iff₀ hτ2).mp hlt]
  have hiter : ∀ k : ℕ, IsEdgeShareReachable G w (round^[k] w) ∧
      (∀ z ∉ F, (round^[k] w) z = w z) ∧
      finsetWeight (round^[k] w) F = finsetWeight w F := by
    intro k
    induction k with
    | zero => exact ⟨IsEdgeShareReachable.refl w, fun _ _ ↦ rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hr, hout, hsum, _⟩ := applyEdgePairs_props hes (round^[k] w)
      exact ⟨ih.1.trans hr, fun z hz ↦ (hout z hz).trans (ih.2.1 z hz), hsum.trans ih.2.2⟩
  have hexists_k : ∃ k ∈ Finset.range N,
      sqEnergy F (round^[k] w) - sqEnergy F (round (round^[k] w)) ≤ sqEnergy F w / (N : ℝ) := by
    by_contra! hgt
    have htel : ∑ k ∈ Finset.range N,
        (sqEnergy F (round^[k] w) - sqEnergy F (round^[k + 1] w)) =
          sqEnergy F w - sqEnergy F (round^[N] w) := by
      simpa using Finset.sum_range_sub' (fun k ↦ sqEnergy F (round^[k] w)) N
    have hsum_gt : ∑ _k ∈ Finset.range N, (sqEnergy F w / (N : ℝ)) <
        ∑ k ∈ Finset.range N, (sqEnergy F (round^[k] w) - sqEnergy F (round^[k + 1] w)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N₀)) ?_
      intro k hk
      rw [Function.iterate_succ_apply']
      exact hgt k hk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne', htel]
      at hsum_gt
    linarith [sqEnergy_nonneg F (round^[N] w)]
  obtain ⟨k, _, hk⟩ := hexists_k
  let u := round^[k] w
  obtain ⟨hreach_u, hout_u, hsum_u⟩ := hiter k
  have hdrop_u : sqEnergy F u - sqEnergy F (applyEdgePairs es u) < τ ^ 2 / 2 :=
    lt_of_le_of_lt hk hN_bound
  have hedg_es : ∀ p ∈ es, |(u p.1 : ℝ) - (u p.2 : ℝ)| ≤ η := fun p hp ↦
    (abs_sub_le_of_sqEnergy_drop_lt hes hτ hdrop_u p hp).trans_eq
      (mul_div_cancel₀ η (by positivity))
  have hpair : ∀ x ∈ F, ∀ y ∈ F, |(u x : ℝ) - (u y : ℝ)| ≤ (F.card : ℝ) * η := by
    let _ : Fintype T.1 := Fintype.ofFinset F (fun z ↦ hF_mem z)
    have hcard_eq : Fintype.card T.1 = F.card :=
      Fintype.card_ofFinset F (fun z ↦ hF_mem z)
    intro x hx y hy
    let x' : T.1 := ⟨x, (hF_mem x).mp hx⟩
    let y' : T.1 := ⟨y, (hF_mem y).mp hy⟩
    obtain ⟨q, hq_path⟩ := T.connected.exists_isPath x' y'
    have hq_len : q.length ≤ F.card := by
      have hlt := hq_path.length_lt
      omega
    have hedg_ind : ∀ a b : T.1, (G.induce T.1).Adj a b → |(u a.1 : ℝ) - (u b.1 : ℝ)| ≤ η := by
      intro a b hab
      refine hedg_es (a.1, b.1) ?_
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(hF_mem a.1).mpr a.2, (hF_mem b.1).mpr b.2⟩, induce_adj.mp hab⟩
    calc |(u x : ℝ) - (u y : ℝ)|
        ≤ (q.length : ℝ) * η := abs_sub_le_walk_length (fun a : T.1 ↦ (u a.1 : ℝ)) hedg_ind q
      _ ≤ (F.card : ℝ) * η := by gcongr
  refine ⟨u, hreach_u, fun z hz ↦ hout_u z (fun h ↦ hz ((hF_mem z).mp h)), ?_⟩
  intro z
  by_cases hz : z ∈ T.1
  · have hzF : z ∈ F := (hF_mem z).mpr hz
    have hcard_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF_pos
    have hshare : (shareOn T.1 w z : ℝ) = (∑ y ∈ F, (u y : ℝ)) / (F.card : ℝ) := by
      rw [← hF_coe, shareOn_coe_finset_apply_of_mem w hzF]
      push_cast
      rw [← coe_finsetWeight, ← hsum_u, coe_finsetWeight]
    have huz : (u z : ℝ) = (∑ _y ∈ F, (u z : ℝ)) / (F.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
    rw [hshare, huz, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_pos]
    have hle : (|∑ y ∈ F, ((u z : ℝ) - (u y : ℝ))|) / (F.card : ℝ) ≤ (F.card : ℝ) * η := by
      rw [div_le_iff₀ hcard_pos]
      calc |∑ y ∈ F, ((u z : ℝ) - (u y : ℝ))|
          ≤ ∑ y ∈ F, |(u z : ℝ) - (u y : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ F, (F.card : ℝ) * η := Finset.sum_le_sum fun y hy ↦ hpair z hzF y hy
        _ = (F.card : ℝ) * η * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hstrict : (F.card : ℝ) * η < ε := by
      have hden : (0 : ℝ) < (F.card : ℝ) + 1 := add_pos hcard_pos zero_lt_one
      have h1 : (F.card : ℝ) * η = ε * ((F.card : ℝ) / ((F.card : ℝ) + 1)) := by dsimp [η]; ring
      rw [h1]
      exact mul_lt_of_lt_one_right hε ((div_lt_one hden).mpr (lt_add_one _))
    exact lt_of_le_of_lt hle hstrict
  · have hu_eq : u z = w z := hout_u z (fun h ↦ hz ((hF_mem z).mp h))
    rw [hu_eq, shareOn_apply_of_notMem w hz, sub_self, abs_zero]
    exact hε

/-- Every share-reachable weight distribution `w'` on any (finite or infinite) simple graph `G`
can be uniformly approximated within any `ε > 0` by an edge-share-reachable distribution `u`. -/
theorem exists_isEdgeShareReachable_approx_of_isShareReachable {G : SimpleGraph V}
    {w w' : V → ℝ≥0} (h : IsShareReachable G w w') {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V → ℝ≥0, IsEdgeShareReachable G w u ∧ ∀ z : V, |(u z : ℝ) - (w' z : ℝ)| < ε := by
  rw [isShareReachable_iff_reflTransGen] at h
  induction h generalizing ε with
  | refl => exact ⟨w, IsEdgeShareReachable.refl w, fun z ↦ by simp [hε]⟩
  | @tail w₁ w₂ _ hstep ih =>
    rcases hstep with ⟨T, rfl⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨u₁, hu₁_reach, hu₁_approx⟩ := ih hε2
    obtain ⟨u₂, hu₂_reach, _, hu₂_approx⟩ := exists_isEdgeShareReachable_approx_shareOn T u₁ hε2
    refine ⟨u₂, hu₁_reach.trans hu₂_reach, fun z ↦ ?_⟩
    have hcontr : |(shareOn T.1 u₁ z : ℝ) - (shareOn T.1 w₁ z : ℝ)| ≤ ε / 2 := by
      rw [coe_shareOn_apply, coe_shareOn_apply]
      exact abs_shareOnReal_sub_le (fun x ↦ (hu₁_approx x).le) z
    calc |(u₂ z : ℝ) - (shareOn T.1 w₁ z : ℝ)|
        ≤ |(u₂ z : ℝ) - (shareOn T.1 u₁ z : ℝ)| +
            |(shareOn T.1 u₁ z : ℝ) - (shareOn T.1 w₁ z : ℝ)| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hu₂_approx z) hcontr
      _ = ε := add_halves ε

/-- Extended nonnegative supremum
$\sup \{ u(x) \mid u \text{ edge-reachable from } w \} \in [0, \infty]$ at vertex `x`. -/
noncomputable def maxEdgeWeightENNReal (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : ℝ≥0∞ :=
  ⨆ u ∈ edgeShareReachableSet G w, (u x : ℝ≥0∞)
lemma maxEdgeWeightENNReal_def (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxEdgeWeightENNReal G w x = ⨆ u ∈ edgeShareReachableSet G w, (u x : ℝ≥0∞) := rfl

/-- Extended nonnegative supremum
$\sup \{ u(x) \mid u \text{ reachable from } w \} \in [0, \infty]$ at vertex `x`. -/
noncomputable def maxWeightENNReal (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : ℝ≥0∞ :=
  ⨆ u ∈ shareReachableSet G w, (u x : ℝ≥0∞)
lemma maxWeightENNReal_def (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxWeightENNReal G w x = ⨆ u ∈ shareReachableSet G w, (u x : ℝ≥0∞) := rfl

/-- Real supremum $w^*(x) = \sup \{ u(x) \mid u \text{ edge-reachable from } w \} \in \mathbb{R}$
at vertex `x`. -/
noncomputable def maxEdgeWeight (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : ℝ :=
  sSup ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' edgeShareReachableSet G w)
lemma maxEdgeWeight_def (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxEdgeWeight G w x = sSup ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' edgeShareReachableSet G w) := rfl

/-- Real supremum $w^*(x) = \sup \{ u(x) \mid u \text{ reachable from } w \} \in \mathbb{R}$
at vertex `x`. -/
noncomputable def maxWeight (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : ℝ :=
  sSup ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)
lemma maxWeight_def (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxWeight G w x = sSup ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) := rfl

lemma le_maxEdgeWeightENNReal_of_isEdgeShareReachable {G : SimpleGraph V} {w u : V → ℝ≥0}
    (h : IsEdgeShareReachable G w u) (x : V) : (u x : ℝ≥0∞) ≤ maxEdgeWeightENNReal G w x :=
  le_iSup₂_of_le u h le_rfl

lemma le_maxWeightENNReal_of_isShareReachable {G : SimpleGraph V} {w u : V → ℝ≥0}
    (h : IsShareReachable G w u) (x : V) : (u x : ℝ≥0∞) ≤ maxWeightENNReal G w x :=
  le_iSup₂_of_le u h le_rfl

lemma maxWeightENNReal_le_iff {G : SimpleGraph V} {w : V → ℝ≥0} {x : V} {c : ℝ≥0∞} :
    maxWeightENNReal G w x ≤ c ↔ ∀ u ∈ shareReachableSet G w, (u x : ℝ≥0∞) ≤ c := iSup₂_le_iff

lemma maxWeightENNReal_le_totalWeightENNReal (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxWeightENNReal G w x ≤ totalWeightENNReal w := by
  rw [maxWeightENNReal_le_iff]
  intro u hu
  rw [← hu.totalWeightENNReal_eq]
  exact le_totalWeightENNReal u x

/-- On any (finite or infinite) simple graph `G`, the supremum weight achievable at `x` by
edge-sharing moves equals the supremum weight achievable by general sharing moves in `[0, ∞]`. -/
theorem maxEdgeWeightENNReal_eq_maxWeightENNReal (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxEdgeWeightENNReal G w x = maxWeightENNReal G w x := by
  apply le_antisymm
  · exact iSup₂_le fun u hu ↦ le_maxWeightENNReal_of_isShareReachable hu.isShareReachable x
  · refine iSup₂_le fun w' hw' ↦ ?_
    by_cases htop : maxEdgeWeightENNReal G w x = ⊤
    · simp [htop]
    · lift maxEdgeWeightENNReal G w x to ℝ≥0 using htop with m hm
      rw [ENNReal.coe_le_coe]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      have hε : 0 < (w' x : ℝ) - (c : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hc)
      obtain ⟨u, hu_reach, hu_approx⟩ :=
        exists_isEdgeShareReachable_approx_of_isShareReachable hw' hε
      have hlt : (c : ℝ) < (u x : ℝ) := by linarith [(abs_lt.mp (hu_approx x)).1]
      have hcu : c ≤ u x := (NNReal.coe_lt_coe.mp hlt).le
      have hum : (u x : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
        rw [hm]; exact le_maxEdgeWeightENNReal_of_isEdgeShareReachable hu_reach x
      exact hcu.trans (ENNReal.coe_le_coe.mp hum)

/-- Pointwise evaluation at `x` is bounded above on `shareReachableSet G w` if and only if it is
bounded above on `edgeShareReachableSet G w`. -/
theorem bddAbove_eval_shareReachableSet_iff_bddAbove_eval_edgeShareReachableSet
    (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) ↔
      BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' edgeShareReachableSet G w) := by
  constructor
  · exact BddAbove.mono (Set.image_mono (edgeShareReachableSet_subset_shareReachableSet G w))
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨u, hu_reach, hu_approx⟩ :=
      exists_isEdgeShareReachable_approx_of_isShareReachable hw' zero_lt_one
    have huB : (u x : ℝ) ≤ B := hB ⟨u, hu_reach, rfl⟩
    linarith [(abs_lt.mp (hu_approx x)).1]

lemma maxWeightENNReal_ne_top_iff_bddAbove (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxWeightENNReal G w x ≠ ⊤ ↔
      BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) := by
  constructor
  · intro hne
    lift maxWeightENNReal G w x to ℝ≥0 using hne with m hm
    refine ⟨(m : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hum : (u x : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      rw [hm]; exact le_maxWeightENNReal_of_isShareReachable hu x
    exact_mod_cast ENNReal.coe_le_coe.mp hum
  · rintro ⟨B, hB⟩
    have hle : maxWeightENNReal G w x ≤ ENNReal.ofReal B := by
      rw [maxWeightENNReal_le_iff]
      intro u hu
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hB ⟨u, hu, rfl⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

lemma bddAbove_eval_shareReachableSet_of_totalWeightENNReal_ne_top {G : SimpleGraph V}
    {w : V → ℝ≥0} (hw : totalWeightENNReal w ≠ ⊤) (x : V) :
    BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) := by
  rw [← maxWeightENNReal_ne_top_iff_bddAbove]
  exact ne_top_of_le_ne_top hw (maxWeightENNReal_le_totalWeightENNReal G w x)

lemma maxWeightENNReal_ne_top_of_finite [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxWeightENNReal G w x ≠ ⊤ :=
  ne_top_of_le_ne_top (totalWeightENNReal_ne_top_of_finite w)
    (maxWeightENNReal_le_totalWeightENNReal G w x)

/-- On a finite graph, pointwise evaluation at `x` is bounded above on `shareReachableSet G w`. -/
theorem bddAbove_eval_shareReachableSet_of_finite [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0)
    (x : V) : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) :=
  (maxWeightENNReal_ne_top_iff_bddAbove G w x).mp (maxWeightENNReal_ne_top_of_finite G w x)

/-- Whenever `w` is bounded above (`BddAbove (Set.range w)`), pointwise evaluation at `x` is
bounded above on `shareReachableSet G w` (even on infinite graphs with infinite total weight). -/
theorem bddAbove_eval_shareReachableSet_of_bddAbove (G : SimpleGraph V) {w : V → ℝ≥0}
    (hw : BddAbove (Set.range w)) (x : V) :
    BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) := by
  rcases hw with ⟨B, hB⟩
  refine ⟨(B : ℝ), ?_⟩
  rintro _ ⟨u, ⟨ms, rfl⟩, rfl⟩
  exact_mod_cast applyMoves_le_of_forall_le ms (fun y ↦ hB ⟨y, rfl⟩) x

lemma maxWeight_nonneg (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : 0 ≤ maxWeight G w x := by
  rw [maxWeight]
  by_cases hB : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)
  · exact (NNReal.coe_nonneg (w x)).trans
      (le_csSup hB ⟨w, self_mem_shareReachableSet G w, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hB]

lemma maxEdgeWeight_nonneg (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) : 0 ≤ maxEdgeWeight G w x := by
  rw [maxEdgeWeight]
  by_cases hB : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' edgeShareReachableSet G w)
  · exact (NNReal.coe_nonneg (w x)).trans
      (le_csSup hB ⟨w, self_mem_edgeShareReachableSet G w, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hB]

lemma le_maxWeight_of_isShareReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsShareReachable G w w') {x : V}
    (hbdd : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)) :
    (w' x : ℝ) ≤ maxWeight G w x := le_csSup hbdd ⟨w', h, rfl⟩

lemma le_maxWeight_of_isShareReachable_of_finite [Finite V] {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsShareReachable G w w') (x : V) : (w' x : ℝ) ≤ maxWeight G w x :=
  le_maxWeight_of_isShareReachable h (bddAbove_eval_shareReachableSet_of_finite G w x)

lemma maxWeight_le_iff {G : SimpleGraph V} {w : V → ℝ≥0} {x : V}
    (hbdd : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)) {c : ℝ} :
    maxWeight G w x ≤ c ↔ ∀ u ∈ shareReachableSet G w, (u x : ℝ) ≤ c := by
  rw [maxWeight, csSup_le_iff hbdd ⟨(w x : ℝ), w, self_mem_shareReachableSet G w, rfl⟩]; simp

/-- On any (finite or infinite) simple graph `G`, the real supremum `maxEdgeWeight G w x` over
edge-share-reachable distributions equals `maxWeight G w x` over share-reachable distributions. -/
theorem maxEdgeWeight_eq_maxWeight (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    maxEdgeWeight G w x = maxWeight G w x := by
  have hiff := bddAbove_eval_shareReachableSet_iff_bddAbove_eval_edgeShareReachableSet G w x
  by_cases hB : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)
  · have hBe := hiff.mp hB
    apply le_antisymm
    · exact csSup_le_csSup hB ⟨(w x : ℝ), w, self_mem_edgeShareReachableSet G w, rfl⟩
        (Set.image_mono (edgeShareReachableSet_subset_shareReachableSet G w))
    · rw [maxWeight_le_iff hB]
      intro w' hw'
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨u, hu_reach, hu_approx⟩ :=
        exists_isEdgeShareReachable_approx_of_isShareReachable hw' hε
      have hu_sup : (u x : ℝ) ≤ maxEdgeWeight G w x := le_csSup hBe ⟨u, hu_reach, rfl⟩
      linarith [(abs_lt.mp (hu_approx x)).1]
  · have hBe := hiff.not.mp hB
    rw [maxEdgeWeight, maxWeight, Real.sSup_of_not_bddAbove hBe, Real.sSup_of_not_bddAbove hB]

/-- Whenever `maxWeightENNReal G w x ≠ ⊤`, `ENNReal.ofReal (maxWeight G w x)` recovers
`maxWeightENNReal G w x`. -/
theorem ennreal_ofReal_maxWeight_eq_maxWeightENNReal {G : SimpleGraph V} {w : V → ℝ≥0} {x : V}
    (h : maxWeightENNReal G w x ≠ ⊤) :
    ENNReal.ofReal (maxWeight G w x) = maxWeightENNReal G w x := by
  have hB := (maxWeightENNReal_ne_top_iff_bddAbove G w x).mp h
  apply le_antisymm
  · lift maxWeightENNReal G w x to ℝ≥0 using h with m hm
    have hle : maxWeight G w x ≤ (m : ℝ) := by
      rw [maxWeight_le_iff hB]
      intro u hu
      have hum : (u x : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
        rw [hm]; exact le_maxWeightENNReal_of_isShareReachable hu x
      exact_mod_cast ENNReal.coe_le_coe.mp hum
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
  · rw [maxWeightENNReal_le_iff]
    intro u hu
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_maxWeight_of_isShareReachable hu hB)

/-- A finite sequence `ms : List (SharingMove G)` of sharing moves is `(w, v)`-optimal if applying
`ms` to `w` achieves the supremum weight `maxWeightENNReal G w v` at `v`. -/
def IsOptimalSeq (G : SimpleGraph V) (w : V → ℝ≥0) (v : V) (ms : List (SharingMove G)) : Prop :=
  ((applyMoves G ms w v : ℝ≥0) : ℝ≥0∞) = maxWeightENNReal G w v

lemma isOptimalSeq_def (G : SimpleGraph V) (w : V → ℝ≥0) (v : V) (ms : List (SharingMove G)) :
    IsOptimalSeq G w v ms ↔
      ((applyMoves G ms w v : ℝ≥0) : ℝ≥0∞) = maxWeightENNReal G w v := Iff.rfl

@[simp, grind =]
theorem isOptimalSeq_iff_forall_le {G : SimpleGraph V} {w : V → ℝ≥0} {v : V}
    {ms : List (SharingMove G)} :
    IsOptimalSeq G w v ms ↔ ∀ w' ∈ shareReachableSet G w, w' v ≤ applyMoves G ms w v := by
  rw [IsOptimalSeq, le_antisymm_iff]
  have hle : ((applyMoves G ms w v : ℝ≥0) : ℝ≥0∞) ≤ maxWeightENNReal G w v :=
    le_maxWeightENNReal_of_isShareReachable ⟨ms, rfl⟩ v
  simp [hle, maxWeightENNReal_le_iff]

/-- Under `maxWeightENNReal G w v ≠ ⊤`, `ms` is `(w, v)`-optimal if and only if
`(applyMoves G ms w v : ℝ) = maxWeight G w v`. -/
theorem isOptimalSeq_iff_apply_eq_maxWeight {G : SimpleGraph V} {w : V → ℝ≥0} {v : V}
    {ms : List (SharingMove G)} (h : maxWeightENNReal G w v ≠ ⊤) :
    IsOptimalSeq G w v ms ↔ (applyMoves G ms w v : ℝ) = maxWeight G w v := by
  rw [IsOptimalSeq, ← ennreal_ofReal_maxWeight_eq_maxWeightENNReal h, ← ENNReal.ofReal_coe_nnreal]
  constructor
  · intro heq
    have h1 := congr_arg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal (NNReal.coe_nonneg _),
      ENNReal.toReal_ofReal (maxWeight_nonneg G w v)] at h1
  · intro heq; rw [heq]

/-- On a finite graph, `ms` is `(w, v)`-optimal if and only if
`(applyMoves G ms w v : ℝ) = maxWeight G w v`. -/
theorem isOptimalSeq_iff_apply_eq_maxWeight_of_finite [Finite V] {G : SimpleGraph V}
    {w : V → ℝ≥0} {v : V} {ms : List (SharingMove G)} :
    IsOptimalSeq G w v ms ↔ (applyMoves G ms w v : ℝ) = maxWeight G w v :=
  isOptimalSeq_iff_apply_eq_maxWeight (maxWeightENNReal_ne_top_of_finite G w v)

end Approximation

end Papers.arxiv_2405_15353
