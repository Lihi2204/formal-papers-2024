module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07424.OneSaturatedClaim12

/-!
# Bad Sets and Claims 3–5 for `1`-Saturated Subcubic Graphs

This module formalizes Section 2, Claims 3–5 of Maidoun
Mortada and Olivier Togni, *Further Results and Questions on $S$-Packing Coloring of Subcubic
Graphs* (`arXiv:2407.07424`, *Discrete Mathematics*, 2025): properties of bad sets `W` maximizing
`γ(W)`, distance lower bounds (`dist > 3`) in `W`, and replacement of lonely weak bad `3`-vertices.
-/

public section

namespace Papers.arxiv_2407_07424

open SimpleGraph
/-! ### 5. Bad Sets, `γ(W)`, and Claims 3–5 -/

section BadSetsAndClaims13to15

variable {V : Type*}

private lemma isP12Vertex_complNbrs_card [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : IsP12Vertex G S u) :
    (complNbrs G S u).card = 1 := by
  rcases hu with h | ⟨h, _⟩ <;> exact h.2.2

private lemma isP12Vertex_notMem [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : IsP12Vertex G S u) :
    u ∉ S := by
  rcases hu with h | ⟨h, _⟩ <;> exact h.1

private lemma isP12Vertex_badNbr_and_invol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsP12Vertex G S u) :
    IsP12Vertex G S (badNbr G S u) ∧ badNbr G S (badNbr G S u) = u := by
  rcases hu with hu_wk | ⟨hu_2, hnot_mid⟩
  · obtain ⟨hu'_2, hinv⟩ := badNbr_of_weakBadThree hG hmin hS hu_wk
    refine ⟨Or.inr ⟨hu'_2, ?_⟩, hinv⟩
    rw [hinv]
    intro hmid
    exact absurd (hu_wk.2.2.symm.trans hmid.2.2) (by decide)
  · have hu'_bad := badNbr_of_badTwo hG hmin hS hu_2
    rcases hu'_bad with hu'_2 | hu'_wk | hu'_mid
    · have hinv : badNbr G S (badNbr G S u) = u :=
        (eq_badNbr_of_adj_notMem hu'_2.2.2 (adj_badNbr hu_2.2.2).symm hu_2.1).symm
      refine ⟨Or.inr ⟨hu'_2, ?_⟩, hinv⟩
      rw [hinv]
      intro hmid
      exact absurd (hu_2.2.1.2.symm.trans hmid.2.1.2) (by decide)
    · have hinv : badNbr G S (badNbr G S u) = u :=
        (eq_badNbr_of_adj_notMem hu'_wk.2.2 (adj_badNbr hu_2.2.2).symm hu_2.1).symm
      exact ⟨Or.inl hu'_wk, hinv⟩
    · exact absurd hu'_mid hnot_mid

private lemma badNbr_ne_of_isP12Vertex [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : IsP12Vertex G S u) :
    badNbr G S u ≠ u :=
  badNbr_ne (isP12Vertex_complNbrs_card hu)

/-- A *bad set* `W : Finset V` of `S` in `arXiv:2407.07424` Section 2: a subset of
$\mathcal{P}_{1,2}$-vertices containing exactly one vertex from each maximal path of type
$\mathcal{P}_1$ or $\mathcal{P}_2$ in $G[\overline{S}]$. -/
@[expose] def IsBadSet [Fintype V] (G : SimpleGraph V) (S W : Finset V) : Prop :=
  (∀ u ∈ W, IsP12Vertex G S u) ∧
    ∀ u : V, IsP12Vertex G S u → (u ∈ W ↔ badNbr G S u ∉ W)

private lemma exists_isBadSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) :
    ∃ W : Finset V, IsBadSet G S W := by
  classical
  have hind : ∀ n : ℕ, ∀ A : Finset V,
      A.card = n →
      (∀ u ∈ A, IsP12Vertex G S u ∧ badNbr G S u ∈ A) →
      ∃ W : Finset V, W ⊆ A ∧ ∀ u ∈ A, (u ∈ W ↔ badNbr G S u ∉ W) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hcard hclosed
      by_cases hempty : A = ∅
      · subst hempty
        exact ⟨∅, Finset.empty_subset _, fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩
      · obtain ⟨u, huA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨huP, hu'A⟩ := hclosed u huA
        obtain ⟨hu'P, hinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS huP
        have hu'ne : badNbr G S u ≠ u := badNbr_ne_of_isP12Vertex huP
        let A' := (A.erase u).erase (badNbr G S u)
        have hA'sub : A' ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hA'lt : A'.card < n := by
          rw [← hcard]
          have h1 : A'.card < (A.erase u).card :=
            Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨hu'ne, hu'A⟩)
          have h2 : (A.erase u).card < A.card := Finset.card_erase_lt_of_mem huA
          omega
        have hA'closed : ∀ x ∈ A', IsP12Vertex G S x ∧ badNbr G S x ∈ A' := by
          intro x hx
          have hxA : x ∈ A := hA'sub hx
          obtain ⟨hxP, hx'A⟩ := hclosed x hxA
          obtain ⟨_, hxinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS hxP
          have hxu : x ≠ u := fun h ↦ by simp [A', h] at hx
          have hxu' : x ≠ badNbr G S u := fun h ↦ by simp [A', h] at hx
          have hx'u : badNbr G S x ≠ u := fun h ↦ hxu' (by rw [← h, hxinv])
          have hx'u' : badNbr G S x ≠ badNbr G S u := fun h ↦ hxu (by rw [← hxinv, h, hinv])
          exact ⟨hxP, Finset.mem_erase.mpr ⟨hx'u', Finset.mem_erase.mpr ⟨hx'u, hx'A⟩⟩⟩
        obtain ⟨W', hW'A', hW'iff⟩ := ih A'.card hA'lt A' rfl hA'closed
        refine ⟨insert u W', Finset.insert_subset huA (hW'A'.trans hA'sub), fun x hxA ↦ ?_⟩
        simp only [Finset.mem_insert]
        by_cases hxu : x = u
        · subst hxu
          have hu'not : badNbr G S x ∉ W' := fun hm ↦ by
            have := hW'A' hm
            simp [A'] at this
          refine ⟨fun _ hmem ↦ ?_, fun _ ↦ Or.inl rfl⟩
          rcases hmem with h1 | h2
          · exact hu'ne h1
          · exact hu'not h2
        · by_cases hxu' : x = badNbr G S u
          · subst hxu'
            rw [hinv]
            have hxnot : badNbr G S u ∉ W' := fun hm ↦ by
              have := hW'A' hm
              simp [A'] at this
            refine ⟨fun hmem ↦ ?_, fun hnot ↦ absurd (Or.inl rfl) hnot⟩
            rcases hmem with h1 | h2
            · exact absurd h1 hxu
            · exact absurd h2 hxnot
          · have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hxu', Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩
            have hx'u : badNbr G S x ≠ u := fun h ↦ hxu' (by
              obtain ⟨hxP, _⟩ := hclosed x hxA
              obtain ⟨_, hxinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS hxP
              rw [← h, hxinv])
            have hiff := hW'iff x hxA'
            refine ⟨fun hmem hmem' ↦ ?_, fun hnot ↦ ?_⟩
            · rcases hmem with rfl | hxW'
              · exact hxu rfl
              · rcases hmem' with h1 | hx'W'
                · exact hx'u h1
                · exact (hiff.mp hxW') hx'W'
            · exact Or.inr (hiff.mpr fun hx'W' ↦ hnot (Or.inr hx'W'))
  let A0 := Finset.univ.filter fun u ↦ IsP12Vertex G S u
  obtain ⟨W, hWA0, hWiff⟩ := hind A0.card A0 rfl fun u hu ↦ by
    have huP : IsP12Vertex G S u := (Finset.mem_filter.mp hu).2
    exact ⟨huP, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isP12Vertex_badNbr_and_invol hG hmin hS huP).1⟩⟩
  refine ⟨W, fun u huW ↦ (Finset.mem_filter.mp (hWA0 huW)).2, fun u huP ↦
    hWiff u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩)⟩

lemma IsBadSet.no_adj [Fintype V] {G : SimpleGraph V} {S W : Finset V}
    (hW : IsBadSet G S W) {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    ¬ G.Adj u v := by
  intro hadj
  have huP := hW.1 u hu
  have hvP := hW.1 v hv
  have hv_eq : v = badNbr G S u :=
    eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card huP) hadj (isP12Vertex_notMem hvP)
  have hu'_not : badNbr G S u ∉ W := ((hW.2 u huP).mp hu)
  exact hu'_not (hv_eq ▸ hv)

lemma IsBadSet.at_most_one_badSibling [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {W : Finset V} (hW : IsBadSet G S W)
    {z u v : V} (hz : IsBadVertex G S z) (huW : u ∈ W) (hvW : v ∈ W)
    (hu : IsBadSibling G S z u) (hv : IsBadSibling G S z v) :
    u = v := by
  by_contra huv
  exact hW.no_adj huW hvW
    (badSibling_adj_of_ne hG hmin hS hz hu hv (hW.1 u huW) (hW.1 v hvW) huv)

private lemma IsBadSet.swap [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {W : Finset V} (hW : IsBadSet G S W)
    {u : V} (huW : u ∈ W) :
    IsBadSet G S (insert (badNbr G S u) (W.erase u)) := by
  have huP := hW.1 u huW
  obtain ⟨hu'P, hinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS huP
  have hu'ne : badNbr G S u ≠ u := badNbr_ne_of_isP12Vertex huP
  refine ⟨fun x hx ↦ ?_, fun x hxP ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | ⟨_, hxW⟩
    · exact hu'P
    · exact hW.1 x hxW
  · obtain ⟨_, hxinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS hxP
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxu : x = u
    · subst hxu
      refine ⟨fun hmem _ ↦ ?_, fun hnot ↦ False.elim (hnot (Or.inl rfl))⟩
      rcases hmem with h1 | ⟨h2, _⟩
      · exact hu'ne h1.symm
      · exact h2 rfl
    · by_cases hxu' : x = badNbr G S u
      · subst hxu'
        rw [hinv]
        refine ⟨fun _ hmem ↦ ?_, fun _ ↦ Or.inl rfl⟩
        rcases hmem with h1 | ⟨h2, _⟩
        · exact hxu h1.symm
        · exact h2 rfl
      · have hx'u : badNbr G S x ≠ u := fun h ↦ hxu' (by rw [← h, hxinv])
        have hx'u' : badNbr G S x ≠ badNbr G S u := fun h ↦ hxu (by rw [← hxinv, h, hinv])
        have hiff := hW.2 x hxP
        refine ⟨fun hmem hmem' ↦ ?_, fun hnot ↦ ?_⟩
        · rcases hmem with h1 | ⟨_, hxW⟩
          · exact hxu' h1
          · rcases hmem' with h2 | ⟨_, hx'W⟩
            · exact hx'u' h2
            · exact (hiff.mp hxW) hx'W
        · exact Or.inr ⟨hxu, hiff.mpr fun hx'W ↦ hnot (Or.inr ⟨hx'u, hx'W⟩)⟩

/-- `u` is a *sib* of the bad set `W` if `u ∈ W` and `u` has a bad sibling in `W`. -/
@[expose] def IsSibIn [Fintype V] (G : SimpleGraph V) (S W : Finset V) (u : V) : Prop :=
  u ∈ W ∧ ∃ v ∈ W, IsBadSibling G S u v

/-- `u` is a *lonely vertex* of the bad set `W` if `u ∈ W` and `u` has no bad sibling in `W`. -/
@[expose] def IsLonelyIn [Fintype V] (G : SimpleGraph V) (S W : Finset V) (u : V) : Prop :=
  u ∈ W ∧ ¬ ∃ v ∈ W, IsBadSibling G S u v

/-- The parameter `γ(W)` counting the number of sibs of a bad set `W`. -/
noncomputable def gammaCount [Fintype V] (G : SimpleGraph V) (S W : Finset V) : ℕ := by
  classical
  exact (W.filter fun u ↦ IsSibIn G S W u).card

/-- Unfolding lemma for `gammaCount`. -/
lemma gammaCount_def [Fintype V] (G : SimpleGraph V) (S W : Finset V)
    [DecidablePred fun u ↦ IsSibIn G S W u] :
    gammaCount G S W = (W.filter fun u ↦ IsSibIn G S W u).card := by
  unfold gammaCount
  convert rfl

lemma AreSiblings.symm {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : AreSiblings G S u v) :
    AreSiblings G S v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun hadj ↦ h.2.2.2.1 hadj.symm,
    let ⟨x, hxu, hxv⟩ := h.2.2.2.2; ⟨x, hxv, hxu⟩⟩

/-- Existence of a bad set maximizing `gammaCount G S`. -/
theorem exists_max_gammaCount_isBadSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) :
    ∃ B : Finset V, IsBadSet G S B ∧
      ∀ W : Finset V, IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B := by
  classical
  let badSets := Finset.univ.filter fun W : Finset V ↦ IsBadSet G S W
  obtain ⟨W0, hW0⟩ := exists_isBadSet hG hmin hS
  have hne : badSets.Nonempty := ⟨W0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW0⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_mem_eq_sup badSets hne (gammaCount G S)
  refine ⟨B, (Finset.mem_filter.mp hBmem).2, fun W hW ↦ ?_⟩
  have hWmem : W ∈ badSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩
  have hle := Finset.le_sup (f := gammaCount G S) hWmem
  omega

private lemma claim13_lonely_badNbr_no_badSibling [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {B : Finset V}
    (hB : IsBadSet G S B)
    (hBmax : ∀ W : Finset V, IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B)
    {u : V} (hu : IsLonelyIn G S B u) :
    ∀ z ∈ B, ¬ IsBadSibling G S (badNbr G S u) z := by
  classical
  have huP := hB.1 u hu.1
  set u' := badNbr G S u
  have hu'notB : u' ∉ B := (hB.2 u huP).mp hu.1
  intro z hzB hsib
  have hzu : z ≠ u := fun h ↦ by
    subst h
    exact hsib.1.2.2.2.1 (adj_badNbr (isP12Vertex_complNbrs_card huP)).symm
  let B' := insert u' (B.erase u)
  have hB' : IsBadSet G S B' := hB.swap hG hmin hS hu.1
  have hsub : insert u' (B.filter fun x ↦ IsSibIn G S B x) ⊆
      B'.filter fun x ↦ IsSibIn G S B' x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | ⟨hxB, hxW, y, hyB, hxy⟩
    · refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, z, ?_, hsib⟩
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzB⟩)
    · have hxu : x ≠ u := fun h ↦ hu.2 ⟨y, hyB, h ▸ hxy⟩
      have hyu : y ≠ u := fun h ↦
        hu.2 ⟨x, hxB, ⟨(h ▸ hxy).1.symm, isP12Vertex_isBadVertex (hB.1 x hxB)⟩⟩
      have hxB' : x ∈ B' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxB⟩)
      have hyB' : y ∈ B' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyu, hyB⟩)
      exact ⟨hxB', hxB', y, hyB', hxy⟩
  have hlt : gammaCount G S B < gammaCount G S B' := by
    have hu'_not_mem : u' ∉ (B.filter fun x ↦ IsSibIn G S B x) := fun hm ↦
      hu'notB (Finset.mem_filter.mp hm).1
    have h1 : gammaCount G S B = (B.filter fun x ↦ IsSibIn G S B x).card := by
      simp only [gammaCount]
    have h2 : gammaCount G S B' = (B'.filter fun x ↦ IsSibIn G S B' x).card := by
      simp only [gammaCount]
    rw [h1, h2]
    calc (B.filter fun x ↦ IsSibIn G S B x).card
        < (insert u' (B.filter fun x ↦ IsSibIn G S B x)).card :=
          (Finset.card_insert_of_notMem hu'_not_mem).symm ▸ Nat.lt_succ_self _
      _ ≤ (B'.filter fun x ↦ IsSibIn G S B' x).card := Finset.card_le_card hsub
  have hle := hBmax B' hB'
  omega

/-- **Claim 1.3** of `arXiv:2407.07424`: for a bad set `B` maximizing `γ(B)` and
any two distinct lonely vertices `u, v` of `B`, the bad neighbor of `u` has no bad sibling in `B`,
the bad neighbors of `u` and `v` are not siblings, and `edist_G(u, v) > 3`. -/
theorem claim13_lonely_dist [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {B : Finset V}
    (hB : IsBadSet G S B)
    (hBmax : ∀ W : Finset V, IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B)
    {u v : V} (hu : IsLonelyIn G S B u) (hv : IsLonelyIn G S B v) (huv : u ≠ v) :
    (∀ z ∈ B, ¬ IsBadSibling G S (badNbr G S u) z) ∧
    ¬ AreSiblings G S (badNbr G S u) (badNbr G S v) ∧
    (3 : ℕ∞) < G.edist u v := by
  classical
  have huP := hB.1 u hu.1
  have hvP := hB.1 v hv.1
  set u' := badNbr G S u
  set v' := badNbr G S v
  obtain ⟨hu'P, hinv_u⟩ := isP12Vertex_badNbr_and_invol hG hmin hS huP
  obtain ⟨hv'P, hinv_v⟩ := isP12Vertex_badNbr_and_invol hG hmin hS hvP
  have hu'notB : u' ∉ B := (hB.2 u huP).mp hu.1
  have hv'notB : v' ∉ B := (hB.2 v hvP).mp hv.1
  have hpart1 : ∀ z ∈ B, ¬ IsBadSibling G S u' z :=
    claim13_lonely_badNbr_no_badSibling hG hmin hS hB hBmax hu
  have hpart2 : ¬ AreSiblings G S u' v' := by
    intro hsib
    have hu'v' : u' ≠ v' := hsib.2.2.1
    have hu'v : u' ≠ v := fun h ↦ hu'notB (h ▸ hv.1)
    have hv'u : v' ≠ u := fun h ↦ hv'notB (h ▸ hu.1)
    let B1 := insert u' (B.erase u)
    have hB1 : IsBadSet G S B1 := hB.swap hG hmin hS hu.1
    have hvB1 : v ∈ B1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv.1⟩)
    let B2 := insert v' (B1.erase v)
    have hB2 : IsBadSet G S B2 := hB1.swap hG hmin hS hvB1
    have hu'B2 : u' ∈ B2 :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu'v, Finset.mem_insert_self _ _⟩)
    have hv'B2 : v' ∈ B2 := Finset.mem_insert_self _ _
    have hsub : insert u' (B.filter fun x ↦ IsSibIn G S B x) ⊆
        B2.filter fun x ↦ IsSibIn G S B2 x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨hxB, hxW, y, hyB, hxy⟩
      · exact ⟨hu'B2, hu'B2, v', hv'B2, ⟨hsib, isP12Vertex_isBadVertex hv'P⟩⟩
      · have hxu : x ≠ u := fun h ↦ hu.2 ⟨y, hyB, h ▸ hxy⟩
        have hxv : x ≠ v := fun h ↦ hv.2 ⟨y, hyB, h ▸ hxy⟩
        have hyu : y ≠ u := fun h ↦
          hu.2 ⟨x, hxB, ⟨(h ▸ hxy).1.symm, isP12Vertex_isBadVertex (hB.1 x hxB)⟩⟩
        have hyv : y ≠ v := fun h ↦
          hv.2 ⟨x, hxB, ⟨(h ▸ hxy).1.symm, isP12Vertex_isBadVertex (hB.1 x hxB)⟩⟩
        have hxB2 : x ∈ B2 := Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hxv, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxB⟩)⟩)
        have hyB2 : y ∈ B2 := Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hyv, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyu, hyB⟩)⟩)
        exact ⟨hxB2, hxB2, y, hyB2, hxy⟩
    have hlt : gammaCount G S B < gammaCount G S B2 := by
      have hu'_not_mem : u' ∉ (B.filter fun x ↦ IsSibIn G S B x) := fun hm ↦
        hu'notB (Finset.mem_filter.mp hm).1
      have h1 : gammaCount G S B = (B.filter fun x ↦ IsSibIn G S B x).card := by
        simp only [gammaCount]
      have h2 : gammaCount G S B2 = (B2.filter fun x ↦ IsSibIn G S B2 x).card := by
        simp only [gammaCount]
      rw [h1, h2]
      calc (B.filter fun x ↦ IsSibIn G S B x).card
          < (insert u' (B.filter fun x ↦ IsSibIn G S B x)).card :=
            (Finset.card_insert_of_notMem hu'_not_mem).symm ▸ Nat.lt_succ_self _
        _ ≤ (B2.filter fun x ↦ IsSibIn G S B2 x).card := Finset.card_le_card hsub
    have hle := hBmax B2 hB2
    omega
  refine ⟨hpart1, hpart2, ?_⟩
  refine edist_gt_three_compl hG hmin hS (isP12Vertex_notMem huP) (isP12Vertex_notMem hvP) huv
    (hB.no_adj hu.1 hv.1) ?_ ?_ ?_
  · rintro x ⟨hux, hxv⟩
    by_cases hxS : x ∈ S
    · exact hu.2 ⟨v, hv.1, ⟨⟨isP12Vertex_notMem huP, isP12Vertex_notMem hvP, huv,
        hB.no_adj hu.1 hv.1, x, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩,
        ⟨hxS, isP12Vertex_notMem hvP, hxv⟩⟩, isP12Vertex_isBadVertex hvP⟩⟩
    · have hxu' : x = u' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card huP) hux hxS
      have hxv' : x = v' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hvP) hxv.symm hxS
      have heq : badNbr G S u = badNbr G S v := hxu'.symm.trans hxv'
      exact huv (by rw [← hinv_u, heq, hinv_v])
  · intro x hx y hy hxy
    rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card huP), Finset.mem_singleton] at hx
    subst hx
    obtain ⟨hvy, hyS⟩ := (mem_inNbrs G S v y).mp hy
    have hu'v : u' ≠ v := fun h ↦ hu'notB (h ▸ hv.1)
    have hnu'v : ¬ G.Adj u' v := fun hadj ↦ by
      have hv_eq : v = badNbr G S u' :=
        eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu'P) hadj (isP12Vertex_notMem hvP)
      rw [hinv_u] at hv_eq
      exact huv hv_eq.symm
    exact hpart1 v hv.1 ⟨⟨isP12Vertex_notMem hu'P, isP12Vertex_notMem hvP, hu'v, hnu'v,
      y, ⟨hyS, isP12Vertex_notMem hu'P, hxy.symm⟩, ⟨hyS, isP12Vertex_notMem hvP, hvy.symm⟩⟩,
      isP12Vertex_isBadVertex hvP⟩
  · intro x hx y hy hxy
    rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card hvP), Finset.mem_singleton] at hy
    subst hy
    obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
    have hv'u : v' ≠ u := fun h ↦ hv'notB (h ▸ hu.1)
    have hnv'u : ¬ G.Adj v' u := fun hadj ↦ by
      have hu_eq : u = badNbr G S v' :=
        eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv'P) hadj (isP12Vertex_notMem huP)
      rw [hinv_v] at hu_eq
      exact huv hu_eq
    have hpart1_v : ∀ z ∈ B, ¬ IsBadSibling G S v' z :=
      claim13_lonely_badNbr_no_badSibling hG hmin hS hB hBmax hv
    exact hpart1_v u hu.1 ⟨⟨isP12Vertex_notMem hv'P, isP12Vertex_notMem huP, hv'u, hnv'u,
      x, ⟨hxS, isP12Vertex_notMem hv'P, hxy⟩, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩⟩,
      isP12Vertex_isBadVertex huP⟩

/-- Construct `B'` from a `γ`-maximizing bad set `B` by replacing every lonely weak bad
`3`-vertex `u ∈ B` by its bad `2`-neighbor `badNbr G S u`. -/
noncomputable def replaceLonelyThree [Fintype V] (G : SimpleGraph V)
    (S B : Finset V) : Finset V := by
  classical
  let L := B.filter fun u ↦ IsLonelyIn G S B u ∧ IsWeakBadThree G S u
  exact (B \ L) ∪ L.image (badNbr G S)

/-- Replacing a lonely weak bad `3`-vertex in a bad set yields a bad set of the same cardinality. -/
theorem replaceLonelyThree_spec [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {B : Finset V}
    (hB : IsBadSet G S B) (hBmax : ∀ W : Finset V,
      IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B) :
    let B' := replaceLonelyThree G S B
    IsBadSet G S B' ∧
    (∀ W : Finset V, IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B') ∧
    (∀ u : V, IsLonelyIn G S B' u → IsBadTwo G S u) := by
  classical
  let L := B.filter fun u ↦ IsLonelyIn G S B u ∧ IsWeakBadThree G S u
  have hB'_eq : replaceLonelyThree G S B = (B \ L) ∪ L.image (badNbr G S) := by
    simp only [replaceLonelyThree, L]
  set B' := replaceLonelyThree G S B
  have hLB : L ⊆ B := Finset.filter_subset _ _
  have hL_prop : ∀ u ∈ L, IsLonelyIn G S B u ∧ IsWeakBadThree G S u ∧ IsP12Vertex G S u ∧
      IsBadTwo G S (badNbr G S u) ∧ IsP12Vertex G S (badNbr G S u) ∧
      badNbr G S (badNbr G S u) = u ∧ badNbr G S u ∉ B := fun u huL ↦ by
    have huB : u ∈ B := hLB huL
    obtain ⟨hulon, huwk⟩ := (Finset.mem_filter.mp huL).2
    have huP : IsP12Vertex G S u := Or.inl huwk
    obtain ⟨hu'2, hinv⟩ := badNbr_of_weakBadThree hG hmin hS huwk
    obtain ⟨hu'P, _⟩ := isP12Vertex_badNbr_and_invol hG hmin hS huP
    exact ⟨hulon, huwk, huP, hu'2, hu'P, hinv, (hB.2 u huP).mp huB⟩
  have hB'_badSet : IsBadSet G S B' := by
    refine ⟨fun x hx ↦ ?_, fun x hxP ↦ ?_⟩
    · rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hx
      rcases hx with ⟨hxB, _⟩ | ⟨u, huL, rfl⟩
      · exact hB.1 x hxB
      · exact (hL_prop u huL).2.2.2.2.1
    · obtain ⟨hx'P, hxinv⟩ := isP12Vertex_badNbr_and_invol hG hmin hS hxP
      by_cases hxL : x ∈ L
      · obtain ⟨_, _, _, _, _, _, hx'notB⟩ := hL_prop x hxL
        have hxnotB' : x ∉ B' := by
          rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
          rintro (⟨_, h⟩ | ⟨u, huL, hux⟩)
          · exact h hxL
          · have hu'_notB := (hL_prop u huL).2.2.2.2.2.2
            rw [hux] at hu'_notB
            exact hu'_notB (hLB hxL)
        have hx'B' : badNbr G S x ∈ B' := by
          rw [hB'_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxL)
        tauto
      · by_cases hx'L : badNbr G S x ∈ L
        · obtain ⟨_, _, _, _, _, hx'inv, hxnotB⟩ := hL_prop (badNbr G S x) hx'L
          rw [hxinv] at hxnotB
          have hx'notB' : badNbr G S x ∉ B' := by
            rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
            rintro (⟨_, h⟩ | ⟨u, huL, hux⟩)
            · exact h hx'L
            · have hu'_eq := (hL_prop u huL).2.2.2.2.2.1
              rw [hux, hxinv] at hu'_eq
              rw [hu'_eq] at hxnotB
              exact hxnotB (hLB huL)
          have hxB' : x ∈ B' := by
            rw [hB'_eq, ← hxinv]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx'L)
          tauto
        · have hx_iff : x ∈ B' ↔ x ∈ B := by
            rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
            refine ⟨?_, fun hxB ↦ Or.inl ⟨hxB, hxL⟩⟩
            rintro (⟨hxB, _⟩ | ⟨u, huL, rfl⟩)
            · exact hxB
            · obtain ⟨_, _, _, _, _, hinv_u, _⟩ := hL_prop u huL
              rw [hinv_u] at hx'L
              exact absurd huL hx'L
          have hx'_iff : badNbr G S x ∈ B' ↔ badNbr G S x ∈ B := by
            rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
            refine ⟨?_, fun hx'B ↦ Or.inl ⟨hx'B, hx'L⟩⟩
            rintro (⟨hx'B, _⟩ | ⟨u, huL, hux⟩)
            · exact hx'B
            · have hu'_eq := (hL_prop u huL).2.2.2.2.2.1
              rw [hux, hxinv] at hu'_eq
              rw [hu'_eq] at hxL
              exact absurd huL hxL
          have hiff := hB.2 x hxP
          tauto
  have hsib_iff : ∀ x : V, IsSibIn G S B' x ↔ IsSibIn G S B x := by
    intro x
    refine ⟨fun ⟨hxB', y, hyB', hxy⟩ ↦ ?_, fun ⟨hxB, y, hyB, hxy⟩ ↦ ?_⟩
    · have hx_not_img : x ∉ L.image (badNbr G S) := by
        rw [Finset.mem_image]
        rintro ⟨u, huL, rfl⟩
        obtain ⟨hulon, _, _, _, _, _, _⟩ := hL_prop u huL
        rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hyB'
        rcases hyB' with ⟨hyB, _⟩ | ⟨v, hvL, rfl⟩
        · exact claim13_lonely_badNbr_no_badSibling hG hmin hS hB hBmax hulon y hyB hxy
        · obtain ⟨hvlon, _, _, _, _, _, _⟩ := hL_prop v hvL
          by_cases huv : u = v
          · subst huv; exact hxy.1.2.2.1 rfl
          · exact (claim13_lonely_dist hG hmin hS hB hBmax hulon hvlon huv).2.1 hxy.1
      have hy_not_img : y ∉ L.image (badNbr G S) := by
        rw [Finset.mem_image]
        rintro ⟨v, hvL, rfl⟩
        obtain ⟨hvlon, _, _, _, _, _, _⟩ := hL_prop v hvL
        rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hxB'
        rcases hxB' with ⟨hxB, _⟩ | ⟨u, huL, rfl⟩
        · exact claim13_lonely_badNbr_no_badSibling hG hmin hS hB hBmax hvlon x hxB
            ⟨hxy.1.symm, isP12Vertex_isBadVertex (hB.1 x hxB)⟩
        · obtain ⟨hulon, _, _, _, _, _, _⟩ := hL_prop u huL
          by_cases huv : u = v
          · subst huv; exact hxy.1.2.2.1 rfl
          · exact (claim13_lonely_dist hG hmin hS hB hBmax hulon hvlon huv).2.1 hxy.1
      have hxB : x ∈ B := by
        rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff] at hxB'
        rcases hxB' with ⟨hxB, _⟩ | himg
        · exact hxB
        · exact absurd himg hx_not_img
      have hyB : y ∈ B := by
        rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff] at hyB'
        rcases hyB' with ⟨hyB, _⟩ | himg
        · exact hyB
        · exact absurd himg hy_not_img
      exact ⟨hxB, y, hyB, hxy⟩
    · have hxnotL : x ∉ L := fun hm ↦ (hL_prop x hm).1.2 ⟨y, hyB, hxy⟩
      have hynotL : y ∉ L := fun hm ↦ (hL_prop y hm).1.2 ⟨x, hxB,
        ⟨hxy.1.symm, isP12Vertex_isBadVertex (hB.1 x hxB)⟩⟩
      have hxB' : x ∈ B' := by
        rw [hB'_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxB, hxnotL⟩)
      have hyB' : y ∈ B' := by
        rw [hB'_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyB, hynotL⟩)
      exact ⟨hxB', y, hyB', hxy⟩
  have hgamma_eq : gammaCount G S B' = gammaCount G S B := by
    have hset_eq : (B'.filter fun x ↦ IsSibIn G S B' x) = (B.filter fun x ↦ IsSibIn G S B x) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨(hsib_iff x).mp h |>.1, (hsib_iff x).mp h⟩,
        fun ⟨_, h⟩ ↦ ⟨(hsib_iff x).mpr h |>.1, (hsib_iff x).mpr h⟩⟩
    simp only [gammaCount]
    exact congrArg Finset.card hset_eq
  refine ⟨hB'_badSet, fun W hW ↦ hgamma_eq ▸ hBmax W hW, fun u hulon' ↦ ?_⟩
  have huP := hB'_badSet.1 u hulon'.1
  rcases huP with hu_wk | ⟨hu_2, _⟩
  · exfalso
    have huB' := hulon'.1
    rw [hB'_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at huB'
    rcases huB' with ⟨huB, hunotL⟩ | ⟨v, hvL, rfl⟩
    · have hulon : IsLonelyIn G S B u :=
        ⟨huB, fun h ↦ hulon'.2 ((hsib_iff u).mpr ⟨huB, h⟩).2⟩
      exact hunotL (Finset.mem_filter.mpr ⟨huB, hulon, hu_wk⟩)
    · obtain ⟨_, _, _, hu'2, _, _, _⟩ := hL_prop v hvL
      exact absurd (hu_wk.2.1.2.symm.trans hu'2.2.1.2) (by omega)
  · exact hu_2

/-- **Claim 1.4** of `arXiv:2407.07424`: for a `γ`-maximizing bad set `B'`
whose lonely vertices are all `2`-vertices, `edist_G(u, v) > 3` whenever:
1. `u` and `v` are non-sibling sibs of `B'` (`u ≠ v`),
2. `u` and `v` are distinct mid bad `3`-vertices in `V \ S`, or
3. `u` is a mid bad `3`-vertex in `V \ S` and `v` is a `2`-sib of `B'` (for `3`-sibs, see
   `errata_claim14_part3_counterexample` in `Witnesses.lean` and `README.md`). -/
theorem claim14_dist_gt_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {B' : Finset V}
    (hB' : IsBadSet G S B') :
    (∀ {u v : V}, IsSibIn G S B' u → IsSibIn G S B' v → u ≠ v → ¬ AreSiblings G S u v →
      (3 : ℕ∞) < G.edist u v) ∧
    (∀ {u v : V}, IsMidBadThree G S u → IsMidBadThree G S v → u ≠ v →
      (3 : ℕ∞) < G.edist u v) ∧
    (∀ {u v : V}, IsMidBadThree G S u → IsSibIn G S B' v → IsBadTwo G S v →
      (3 : ℕ∞) < G.edist u v) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `u, v` are non-sibling sibs of `B'`
    intro u v hu hv huv hnsib
    have huP := hB'.1 u hu.1
    have hvP := hB'.1 v hv.1
    set u' := badNbr G S u
    set v' := badNbr G S v
    obtain ⟨hu'P, hinv_u⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 huP
    obtain ⟨hv'P, hinv_v⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 hvP
    have hu'notB' : u' ∉ B' := (hB'.2 u huP).mp hu.1
    have hv'notB' : v' ∉ B' := (hB'.2 v hvP).mp hv.1
    refine edist_gt_three_compl hG hmin hS.1 (isP12Vertex_notMem huP) (isP12Vertex_notMem hvP)
      huv (hB'.no_adj hu.1 hv.1) ?_ ?_ ?_
    · rintro x ⟨hux, hxv⟩
      by_cases hxS : x ∈ S
      · exact hnsib ⟨isP12Vertex_notMem huP, isP12Vertex_notMem hvP, huv,
          hB'.no_adj hu.1 hv.1, x, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩,
          ⟨hxS, isP12Vertex_notMem hvP, hxv⟩⟩
      · have hxu' : x = u' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card huP) hux hxS
        have hxv' : x = v' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hvP) hxv.symm hxS
        have heq : badNbr G S u = badNbr G S v := hxu'.symm.trans hxv'
        exact huv (by rw [← hinv_u, heq, hinv_v])
    · intro x hx y hy hxy
      rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card huP),
        Finset.mem_singleton] at hx
      subst hx
      obtain ⟨hvy, hyS⟩ := (mem_inNbrs G S v y).mp hy
      have hu'v : u' ≠ v := fun h ↦ hu'notB' (h ▸ hv.1)
      have hnu'v : ¬ G.Adj u' v := fun hadj ↦ by
        have hv_eq : v = badNbr G S u' :=
          eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu'P) hadj (isP12Vertex_notMem hvP)
        rw [hinv_u] at hv_eq
        exact huv hv_eq.symm
      have hvu'_sib : IsBadSibling G S v u' :=
        ⟨⟨isP12Vertex_notMem hvP, isP12Vertex_notMem hu'P, hu'v.symm, fun h ↦ hnu'v h.symm,
          y, ⟨hyS, isP12Vertex_notMem hvP, hvy.symm⟩, ⟨hyS, isP12Vertex_notMem hu'P, hxy.symm⟩⟩,
          isP12Vertex_isBadVertex hu'P⟩
      obtain ⟨w, hwB', hvw_sib⟩ := hv.2
      have hu'w : u' ≠ w := fun h ↦ hu'notB' (h ▸ hwB')
      have hadj_u'w : G.Adj u' w :=
        badSibling_adj_of_ne hG hmin hS (isP12Vertex_isBadVertex hvP) hvu'_sib hvw_sib
          hu'P (hB'.1 w hwB') hu'w
      have hw_eq : w = badNbr G S u' :=
        eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu'P) hadj_u'w
          (isP12Vertex_notMem (hB'.1 w hwB'))
      rw [hinv_u] at hw_eq
      subst hw_eq
      exact hnsib hvw_sib.1.symm
    · intro x hx y hy hxy
      rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card hvP),
        Finset.mem_singleton] at hy
      subst hy
      obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
      have hv'u : v' ≠ u := fun h ↦ hv'notB' (h ▸ hu.1)
      have hnv'u : ¬ G.Adj v' u := fun hadj ↦ by
        have hu_eq : u = badNbr G S v' :=
          eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv'P) hadj (isP12Vertex_notMem huP)
        rw [hinv_v] at hu_eq
        exact huv hu_eq
      have huv'_sib : IsBadSibling G S u v' :=
        ⟨⟨isP12Vertex_notMem huP, isP12Vertex_notMem hv'P, hv'u.symm, fun h ↦ hnv'u h.symm,
          x, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩, ⟨hxS, isP12Vertex_notMem hv'P, hxy⟩⟩,
          isP12Vertex_isBadVertex hv'P⟩
      obtain ⟨w, hwB', huw_sib⟩ := hu.2
      have hv'w : v' ≠ w := fun h ↦ hv'notB' (h ▸ hwB')
      have hadj_v'w : G.Adj v' w :=
        badSibling_adj_of_ne hG hmin hS (isP12Vertex_isBadVertex huP) huv'_sib huw_sib
          hv'P (hB'.1 w hwB') hv'w
      have hw_eq : w = badNbr G S v' :=
        eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv'P) hadj_v'w
          (isP12Vertex_notMem (hB'.1 w hwB'))
      rw [hinv_v] at hw_eq
      subst hw_eq
      exact hnsib huw_sib.1
  · -- Part 2: `u, v` are distinct mid bad 3-vertices
    intro u v hu hv huv
    refine edist_gt_three_compl hG hmin hS.1 hu.1 hv.1 huv
      (claim11_no_adj_three_vertices_in_compl hG hmin hS.1 hu.1 hv.1 hu.2.1 hv.2.1) ?_ ?_ ?_
    · rintro x ⟨hux, hxv⟩
      by_cases hxS : x ∈ S
      · exact midBadThree_no_badSibling hG hmin hS.1 hu ⟨v, ⟨hu.1, hv.1, huv,
          claim11_no_adj_three_vertices_in_compl hG hmin hS.1 hu.1 hv.1 hu.2.1 hv.2.1,
          x, ⟨hxS, hu.1, hux.symm⟩, ⟨hxS, hv.1, hxv⟩⟩, Or.inr (Or.inr hv)⟩
      · obtain ⟨u1, u2, _, _, hsetu, _, _, hbu1, hbu2⟩ := midBadThree_complNbrs hG hmin hS.1 hu
        obtain ⟨v1, v2, _, _, hsetv, _, _, hbv1, hbv2⟩ := midBadThree_complNbrs hG hmin hS.1 hv
        have hxu : x ∈ complNbrs G S u := (mem_complNbrs G S u x).mpr ⟨hux, hxS⟩
        have hxv' : x ∈ complNbrs G S v := (mem_complNbrs G S v x).mpr ⟨hxv.symm, hxS⟩
        rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hxu
        rw [hsetv, Finset.mem_insert, Finset.mem_singleton] at hxv'
        have hbx_u : badNbr G S x = u := by rcases hxu with rfl | rfl <;> assumption
        have hbx_v : badNbr G S x = v := by rcases hxv' with rfl | rfl <;> assumption
        exact huv (hbx_u.symm.trans hbx_v)
    · intro x hx y hy hxy
      obtain ⟨u1, u2, _, _, hsetu, hu1_2, hu2_2, hbu1, hbu2⟩ :=
        midBadThree_complNbrs hG hmin hS.1 hu
      rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨hvy, hyS⟩ := (mem_inNbrs G S v y).mp hy
      have hx_props : IsBadTwo G S x ∧ badNbr G S x = u := by
        rcases hx with rfl | rfl
        · exact ⟨hu1_2, hbu1⟩
        · exact ⟨hu2_2, hbu2⟩
      have hxv : x ≠ v := fun h ↦ absurd (hx_props.1.2.1.2.symm.trans (h ▸ hv.2.1.2)) (by omega)
      have hnxv : ¬ G.Adj x v := fun hadj ↦ by
        have hv_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj hv.1
        rw [hx_props.2] at hv_eq
        exact huv hv_eq.symm
      exact midBadThree_no_badSibling hG hmin hS.1 hv ⟨x, ⟨hv.1, hx_props.1.1, hxv.symm,
        fun h ↦ hnxv h.symm, y, ⟨hyS, hv.1, hvy.symm⟩, ⟨hyS, hx_props.1.1, hxy.symm⟩⟩,
        Or.inl hx_props.1⟩
    · intro x hx y hy hxy
      obtain ⟨v1, v2, _, _, hsetv, hv1_2, hv2_2, hbv1, hbv2⟩ :=
        midBadThree_complNbrs hG hmin hS.1 hv
      rw [hsetv, Finset.mem_insert, Finset.mem_singleton] at hy
      obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
      have hy_props : IsBadTwo G S y ∧ badNbr G S y = v := by
        rcases hy with rfl | rfl
        · exact ⟨hv1_2, hbv1⟩
        · exact ⟨hv2_2, hbv2⟩
      have hyu : y ≠ u := fun h ↦ absurd (hy_props.1.2.1.2.symm.trans (h ▸ hu.2.1.2)) (by omega)
      have hnyu : ¬ G.Adj y u := fun hadj ↦ by
        have hu_eq := eq_badNbr_of_adj_notMem hy_props.1.2.2 hadj hu.1
        rw [hy_props.2] at hu_eq
        exact huv hu_eq
      exact midBadThree_no_badSibling hG hmin hS.1 hu ⟨y, ⟨hu.1, hy_props.1.1, hyu.symm,
        fun h ↦ hnyu h.symm, x, ⟨hxS, hu.1, hux.symm⟩, ⟨hxS, hy_props.1.1, hxy⟩⟩,
        Or.inl hy_props.1⟩
  · -- Part 3: `u` is mid bad 3-vertex, `v` is 2-sib of `B'`
    intro u v hu hv hv2
    have hvP := hB'.1 v hv.1
    set v' := badNbr G S v
    obtain ⟨hv'P, hinv_v⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 hvP
    have huv : u ≠ v := fun h ↦ absurd (hu.2.1.2.symm.trans (h ▸ hv2.2.1.2)) (by omega)
    have hnuv : ¬ G.Adj u v := fun hadj ↦ by
      have hu_eq : u = badNbr G S v := eq_badNbr_of_adj_notMem hv2.2.2 hadj.symm hu.1
      rcases hvP with h | ⟨_, hnot_mid⟩
      · exact absurd (hv2.2.1.2.symm.trans h.2.1.2) (by omega)
      · rw [← hu_eq] at hnot_mid; exact hnot_mid hu
    refine edist_gt_three_compl hG hmin hS.1 hu.1 hv2.1 huv hnuv ?_ ?_ ?_
    · rintro x ⟨hux, hxv⟩
      by_cases hxS : x ∈ S
      · exact midBadThree_no_badSibling hG hmin hS.1 hu ⟨v, ⟨hu.1, hv2.1, huv,
          hnuv, x, ⟨hxS, hu.1, hux.symm⟩, ⟨hxS, hv2.1, hxv⟩⟩, Or.inl hv2⟩
      · have hxv' : x = v' := eq_badNbr_of_adj_notMem hv2.2.2 hxv.symm hxS
        subst hxv'
        have hv'u : v' ∈ complNbrs G S u := (mem_complNbrs G S u v').mpr ⟨hux, hxS⟩
        obtain ⟨u1, u2, _, _, hsetu, _, _, hbu1, hbu2⟩ := midBadThree_complNbrs hG hmin hS.1 hu
        rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hv'u
        have hbv'_u : badNbr G S v' = u := by rcases hv'u with rfl | rfl <;> assumption
        rw [hinv_v] at hbv'_u
        exact huv hbv'_u.symm
    · intro x hx y hy hxy
      obtain ⟨u1, u2, _, _, hsetu, hu1_2, hu2_2, hbu1, hbu2⟩ :=
        midBadThree_complNbrs hG hmin hS.1 hu
      rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨hvy, hyS⟩ := (mem_inNbrs G S v y).mp hy
      have hx_props : IsBadTwo G S x ∧ badNbr G S x = u := by
        rcases hx with rfl | rfl
        · exact ⟨hu1_2, hbu1⟩
        · exact ⟨hu2_2, hbu2⟩
      have hxv : x ≠ v := fun h ↦ by
        rw [← h] at hvP
        rcases hvP with hwk | ⟨_, hnot_mid⟩
        · exact absurd (hx_props.1.2.1.2.symm.trans hwk.2.1.2) (by omega)
        · rw [hx_props.2] at hnot_mid; exact hnot_mid hu
      have hnxv : ¬ G.Adj x v := fun hadj ↦ by
        have hv_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj hv2.1
        rw [hx_props.2] at hv_eq
        exact huv hv_eq.symm
      have hvx_sib : IsBadSibling G S v x :=
        ⟨⟨hv2.1, hx_props.1.1, hxv.symm, fun h ↦ hnxv h.symm,
          y, ⟨hyS, hv2.1, hvy.symm⟩, ⟨hyS, hx_props.1.1, hxy.symm⟩⟩, Or.inl hx_props.1⟩
      obtain ⟨w, hwB', hvw_sib⟩ := hv.2
      have hxw : x ≠ w := fun h ↦ by
        subst h
        rcases hB'.1 x hwB' with h | ⟨_, hnot_mid⟩
        · exact absurd (hx_props.1.2.1.2.symm.trans h.2.1.2) (by omega)
        · rw [hx_props.2] at hnot_mid; exact hnot_mid hu
      have hadj_xw : G.Adj x w :=
        badTwo_badSibling_adj_of_ne hG hmin hS hv2 hvx_sib hvw_sib hxw
      have hw_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj_xw
        (isP12Vertex_notMem (hB'.1 w hwB'))
      rw [hx_props.2] at hw_eq
      rw [hw_eq] at hwB'
      rcases hB'.1 u hwB' with h | ⟨h, _⟩
      · exact absurd (hu.2.2.symm.trans h.2.2) (by omega)
      · exact absurd (hu.2.1.2.symm.trans h.2.1.2) (by omega)
    · intro x hx y hy hxy
      rw [complNbrs_eq_singleton_badNbr hv2.2.2, Finset.mem_singleton] at hy
      subst hy
      obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
      have hv'u : v' ≠ u := fun h ↦ by
        subst h
        rcases hv'P with h | ⟨h, _⟩
        · exact absurd (hu.2.2.symm.trans h.2.2) (by omega)
        · exact absurd (hu.2.1.2.symm.trans h.2.1.2) (by omega)
      have hnv'u : ¬ G.Adj v' u := fun hadj ↦ by
        have hu_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv'P) hadj hu.1
        rw [hinv_v] at hu_eq
        exact huv hu_eq
      exact midBadThree_no_badSibling hG hmin hS.1 hu ⟨v', ⟨hu.1, isP12Vertex_notMem hv'P,
        hv'u.symm,
        fun h ↦ hnv'u h.symm, x, ⟨hxS, hu.1, hux.symm⟩, ⟨hxS, isP12Vertex_notMem hv'P, hxy⟩⟩,
        isP12Vertex_isBadVertex hv'P⟩

/-- **Claim 1.5** of `arXiv:2407.07424`: if `u` and `v` are sibling sibs of
`B'`, then either `u` or `v` is at distance greater than `3` from every lonely vertex of `B'`. -/
theorem claim15_twin_dist_lonely [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {B' : Finset V}
    (hB' : IsBadSet G S B')
    (hB'max : ∀ W : Finset V, IsBadSet G S W → gammaCount G S W ≤ gammaCount G S B')
    {u v : V} (hu : IsSibIn G S B' u) (hv : IsSibIn G S B' v) (huv_sib : AreSiblings G S u v) :
    (∀ w : V, IsLonelyIn G S B' w → (3 : ℕ∞) < G.edist u w) ∨
    (∀ w : V, IsLonelyIn G S B' w → (3 : ℕ∞) < G.edist v w) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨u'', hu''lon, hu_le⟩, ⟨v'', hv''lon, hv_le⟩⟩ := hnot
  have huP := hB'.1 u hu.1
  have hvP := hB'.1 v hv.1
  have hu''P := hB'.1 u'' hu''lon.1
  have hv''P := hB'.1 v'' hv''lon.1
  set u' := badNbr G S u
  set v' := badNbr G S v
  set u''_nbr := badNbr G S u''
  set v''_nbr := badNbr G S v''
  obtain ⟨hu'P, hinv_u⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 huP
  obtain ⟨hv'P, hinv_v⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 hvP
  obtain ⟨hu''nbrP, hinv_u''⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 hu''P
  obtain ⟨hv''nbrP, hinv_v''⟩ := isP12Vertex_badNbr_and_invol hG hmin hS.1 hv''P
  have hu'notB' : u' ∉ B' := (hB'.2 u huP).mp hu.1
  have hv'notB' : v' ∉ B' := (hB'.2 v hvP).mp hv.1
  have hu'_sib_u'' : AreSiblings G S u' u'' := by
    have hu_ne_u'' : u ≠ u'' := fun h ↦ hu''lon.2 (h ▸ hu.2)
    have hnuu'' : ¬ G.Adj u u'' := hB'.no_adj hu.1 hu''lon.1
    have hex : ¬ (∀ x ∈ complNbrs G S u, ∀ y ∈ inNbrs G S u'', ¬ G.Adj x y) := by
      intro hall
      apply hu_le.not_gt
      refine edist_gt_three_compl hG hmin hS.1 (isP12Vertex_notMem huP)
        (isP12Vertex_notMem hu''P) hu_ne_u'' hnuu'' ?_ hall ?_
      · rintro x ⟨hux, hxu''⟩
        by_cases hxS : x ∈ S
        · have huu''_sib : IsBadSibling G S u u'' :=
            ⟨⟨isP12Vertex_notMem huP, isP12Vertex_notMem hu''P, hu_ne_u'', hnuu'',
              x, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩, ⟨hxS, isP12Vertex_notMem hu''P, hxu''⟩⟩,
              isP12Vertex_isBadVertex hu''P⟩
          have hv_eq := hB'.at_most_one_badSibling hG hmin hS (isP12Vertex_isBadVertex huP)
            hv.1 hu''lon.1 ⟨huv_sib, isP12Vertex_isBadVertex hvP⟩ huu''_sib
          exact hu''lon.2 (hv_eq ▸ hv.2)
        · have hxu' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card huP) hux hxS
          have hxu''n := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu''P) hxu''.symm hxS
          exact hu_ne_u'' (by rw [← hinv_u, ← hxu', hxu''n, hinv_u''])
      · intro x hx y hy hxy
        rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card hu''P),
          Finset.mem_singleton] at hy
        subst hy
        obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
        have h_ne : u ≠ u''_nbr := fun h ↦ by
          have : u''_nbr ∉ B' := (hB'.2 u'' hu''P).mp hu''lon.1
          exact this (h ▸ hu.1)
        have hn_adj : ¬ G.Adj u u''_nbr := fun hadj ↦ by
          have heq : badNbr G S u'' = badNbr G S u :=
            eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card huP) hadj
              (isP12Vertex_notMem hu''nbrP)
          exact hu_ne_u'' (by rw [← hinv_u, ← heq, hinv_u''])
        have hu_sib_n : IsBadSibling G S u u''_nbr :=
          ⟨⟨isP12Vertex_notMem huP, isP12Vertex_notMem hu''nbrP, h_ne, hn_adj,
            x, ⟨hxS, isP12Vertex_notMem huP, hux.symm⟩, ⟨hxS, isP12Vertex_notMem hu''nbrP, hxy⟩⟩,
            isP12Vertex_isBadVertex hu''nbrP⟩
        have hv_ne_n : v ≠ u''_nbr := fun h ↦ by
          have : u''_nbr ∉ B' := (hB'.2 u'' hu''P).mp hu''lon.1
          exact this (h ▸ hv.1)
        have hadj_vn := badSibling_adj_of_ne hG hmin hS (isP12Vertex_isBadVertex huP)
          ⟨huv_sib, isP12Vertex_isBadVertex hvP⟩ hu_sib_n hvP hu''nbrP hv_ne_n
        have hv_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu''nbrP) hadj_vn.symm
          (isP12Vertex_notMem hvP)
        rw [hinv_u''] at hv_eq
        exact hu''lon.2 (hv_eq ▸ hv.2)
    push Not at hex
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card huP), Finset.mem_singleton] at hx
    subst hx
    obtain ⟨hu''y, hyS⟩ := (mem_inNbrs G S u'' y).mp hy
    have hu'u'' : u' ≠ u'' := fun h ↦ hu'notB' (h ▸ hu''lon.1)
    have hnu'u'' : ¬ G.Adj u' u'' := fun hadj ↦ by
      have heq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu'P) hadj
        (isP12Vertex_notMem hu''P)
      rw [hinv_u] at heq
      exact hu_ne_u'' heq.symm
    exact ⟨isP12Vertex_notMem hu'P, isP12Vertex_notMem hu''P, hu'u'', hnu'u'',
      y, ⟨hyS, isP12Vertex_notMem hu'P, hxy.symm⟩, ⟨hyS, isP12Vertex_notMem hu''P, hu''y.symm⟩⟩
  have hv'_sib_v'' : AreSiblings G S v' v'' := by
    have hv_ne_v'' : v ≠ v'' := fun h ↦ hv''lon.2 (h ▸ hv.2)
    have hnvv'' : ¬ G.Adj v v'' := hB'.no_adj hv.1 hv''lon.1
    have hex : ¬ (∀ x ∈ complNbrs G S v, ∀ y ∈ inNbrs G S v'', ¬ G.Adj x y) := by
      intro hall
      apply hv_le.not_gt
      refine edist_gt_three_compl hG hmin hS.1 (isP12Vertex_notMem hvP)
        (isP12Vertex_notMem hv''P) hv_ne_v'' hnvv'' ?_ hall ?_
      · rintro x ⟨hvx, hxv''⟩
        by_cases hxS : x ∈ S
        · have hvv''_sib : IsBadSibling G S v v'' :=
            ⟨⟨isP12Vertex_notMem hvP, isP12Vertex_notMem hv''P, hv_ne_v'', hnvv'',
              x, ⟨hxS, isP12Vertex_notMem hvP, hvx.symm⟩, ⟨hxS, isP12Vertex_notMem hv''P, hxv''⟩⟩,
              isP12Vertex_isBadVertex hv''P⟩
          have hu_eq := hB'.at_most_one_badSibling hG hmin hS (isP12Vertex_isBadVertex hvP)
            hu.1 hv''lon.1 ⟨huv_sib.symm, isP12Vertex_isBadVertex huP⟩ hvv''_sib
          exact hv''lon.2 (hu_eq ▸ hu.2)
        · have hxv' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hvP) hvx hxS
          have hxv''n := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv''P) hxv''.symm hxS
          exact hv_ne_v'' (by rw [← hinv_v, ← hxv', hxv''n, hinv_v''])
      · intro x hx y hy hxy
        rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card hv''P),
          Finset.mem_singleton] at hy
        subst hy
        obtain ⟨hvx, hxS⟩ := (mem_inNbrs G S v x).mp hx
        have h_ne : v ≠ v''_nbr := fun h ↦ by
          have : v''_nbr ∉ B' := (hB'.2 v'' hv''P).mp hv''lon.1
          exact this (h ▸ hv.1)
        have hn_adj : ¬ G.Adj v v''_nbr := fun hadj ↦ by
          have heq : badNbr G S v'' = badNbr G S v :=
            eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hvP) hadj
              (isP12Vertex_notMem hv''nbrP)
          exact hv_ne_v'' (by rw [← hinv_v, ← heq, hinv_v''])
        have hv_sib_n : IsBadSibling G S v v''_nbr :=
          ⟨⟨isP12Vertex_notMem hvP, isP12Vertex_notMem hv''nbrP, h_ne, hn_adj,
            x, ⟨hxS, isP12Vertex_notMem hvP, hvx.symm⟩, ⟨hxS, isP12Vertex_notMem hv''nbrP, hxy⟩⟩,
            isP12Vertex_isBadVertex hv''nbrP⟩
        have hu_ne_n : u ≠ v''_nbr := fun h ↦ by
          have : v''_nbr ∉ B' := (hB'.2 v'' hv''P).mp hv''lon.1
          exact this (h ▸ hu.1)
        have hadj_un := badSibling_adj_of_ne hG hmin hS (isP12Vertex_isBadVertex hvP)
          ⟨huv_sib.symm, isP12Vertex_isBadVertex huP⟩ hv_sib_n huP hv''nbrP hu_ne_n
        have hu_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv''nbrP) hadj_un.symm
          (isP12Vertex_notMem huP)
        rw [hinv_v''] at hu_eq
        exact hv''lon.2 (hu_eq ▸ hu.2)
    push Not at hex
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card hvP), Finset.mem_singleton] at hx
    subst hx
    obtain ⟨hv''y, hyS⟩ := (mem_inNbrs G S v'' y).mp hy
    have hv'v'' : v' ≠ v'' := fun h ↦ hv'notB' (h ▸ hv''lon.1)
    have hnv'v'' : ¬ G.Adj v' v'' := fun hadj ↦ by
      have heq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hv'P) hadj
        (isP12Vertex_notMem hv''P)
      rw [hinv_v] at heq
      exact hv_ne_v'' heq.symm
    exact ⟨isP12Vertex_notMem hv'P, isP12Vertex_notMem hv''P, hv'v'', hnv'v'',
      y, ⟨hyS, isP12Vertex_notMem hv'P, hxy.symm⟩, ⟨hyS, isP12Vertex_notMem hv''P, hv''y.symm⟩⟩
  have hu'v' : u' ≠ v' := fun h ↦ by
    have h' : badNbr G S u = badNbr G S v := h
    exact huv_sib.2.2.1 (by rw [← hinv_u, h', hinv_v])
  have hu''v'' : u'' ≠ v'' := fun h ↦ by
    subst h
    have hadj := badSibling_adj_of_ne hG hmin hS (isP12Vertex_isBadVertex hu''P)
      ⟨hu'_sib_u''.symm, isP12Vertex_isBadVertex hu'P⟩
      ⟨hv'_sib_v''.symm, isP12Vertex_isBadVertex hv'P⟩ hu'P hv'P hu'v'
    have hv'_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card hu'P) hadj
      (isP12Vertex_notMem hv'P)
    rw [hinv_u] at hv'_eq
    exact hv'notB' (hv'_eq ▸ hu.1)
  have huv : u ≠ v := huv_sib.2.2.1
  have hu'v : u' ≠ v := fun h ↦ hu'notB' (h ▸ hv.1)
  let B1 := insert u' (B'.erase u)
  have hB1 : IsBadSet G S B1 := hB'.swap hG hmin hS.1 hu.1
  have hvB1 : v ∈ B1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv.1⟩)
  let B2 := insert v' (B1.erase v)
  have hB2 : IsBadSet G S B2 := hB1.swap hG hmin hS.1 hvB1
  have hu'B2 : u' ∈ B2 :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu'v, Finset.mem_insert_self _ _⟩)
  have hv'B2 : v' ∈ B2 := Finset.mem_insert_self _ _
  have hu''B2 : u'' ∈ B2 := by
    have hu''u : u'' ≠ u := fun h ↦ hu''lon.2 (h ▸ hu.2)
    have hu''v : u'' ≠ v := fun h ↦ hu''lon.2 (h ▸ hv.2)
    exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hu''v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu''u,
        hu''lon.1⟩)⟩)
  have hv''B2 : v'' ∈ B2 := by
    have hv''u : v'' ≠ u := fun h ↦ hv''lon.2 (h ▸ hu.2)
    have hv''v : v'' ≠ v := fun h ↦ hv''lon.2 (h ▸ hv.2)
    exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hv''v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv''u,
        hv''lon.1⟩)⟩)
  let f : V → V := fun x ↦ if x = u then u' else if x = v then v' else x
  have hsub : insert u'' ((B'.filter fun x ↦ IsSibIn G S B' x).image f) ⊆
      B2.filter fun x ↦ IsSibIn G S B2 x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | ⟨a, ⟨haB', _, y, hyB', hay⟩, rfl⟩
    · exact ⟨hu''B2, hu''B2, u', hu'B2, ⟨hu'_sib_u''.symm, isP12Vertex_isBadVertex hu'P⟩⟩
    · by_cases hau : a = u
      · subst hau
        simp only [f, ↓reduceIte]
        exact ⟨hu'B2, hu'B2, u'', hu''B2, ⟨hu'_sib_u'', isP12Vertex_isBadVertex hu''P⟩⟩
      · by_cases hav : a = v
        · subst hav
          simp only [f, huv.symm, ↓reduceIte]
          exact ⟨hv'B2, hv'B2, v'', hv''B2, ⟨hv'_sib_v'', isP12Vertex_isBadVertex hv''P⟩⟩
        · have hf_eq : f a = a := by simp [f, hau, hav]
          rw [hf_eq]
          have hyu : y ≠ u := fun h ↦ hav (hB'.at_most_one_badSibling hG hmin hS
            (isP12Vertex_isBadVertex huP) hv.1 haB'
            ⟨huv_sib, isP12Vertex_isBadVertex hvP⟩
            ⟨(h ▸ hay.1).symm, isP12Vertex_isBadVertex (hB'.1 a haB')⟩).symm
          have hyv : y ≠ v := fun h ↦ hau (hB'.at_most_one_badSibling hG hmin hS
            (isP12Vertex_isBadVertex hvP) hu.1 haB'
            ⟨huv_sib.symm, isP12Vertex_isBadVertex huP⟩
            ⟨(h ▸ hay.1).symm, isP12Vertex_isBadVertex (hB'.1 a haB')⟩).symm
          have haB2 : a ∈ B2 := Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hav, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hau,
              haB'⟩)⟩)
          have hyB2 : y ∈ B2 := Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hyv, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyu,
              hyB'⟩)⟩)
          exact ⟨haB2, haB2, y, hyB2, hay⟩
  have hinj : Set.InjOn f ((B'.filter fun x ↦ IsSibIn G S B' x) : Set V) := by
    intro a ha b hb hfab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    have hfa_cases : (a = u ∧ f a = u') ∨ (a = v ∧ f a = v') ∨ (f a = a ∧ a ≠ u ∧ a ≠ v) := by
      by_cases hau : a = u
      · left; exact ⟨hau, by simp [f, hau]⟩
      · by_cases hav : a = v
        · right; left; exact ⟨hav, by simp [f, hav, huv.symm]⟩
        · right; right; exact ⟨by simp [f, hau, hav], hau, hav⟩
    have hfb_cases : (b = u ∧ f b = u') ∨ (b = v ∧ f b = v') ∨ (f b = b ∧ b ≠ u ∧ b ≠ v) := by
      by_cases hbu : b = u
      · left; exact ⟨hbu, by simp [f, hbu]⟩
      · by_cases hbv : b = v
        · right; left; exact ⟨hbv, by simp [f, hbv, huv.symm]⟩
        · right; right; exact ⟨by simp [f, hbu, hbv], hbu, hbv⟩
    rcases hfa_cases with ⟨hau, hfa⟩ | ⟨hav, hfa⟩ | ⟨hfa, hau, hav⟩ <;>
      rcases hfb_cases with ⟨hbu, hfb⟩ | ⟨hbv, hfb⟩ | ⟨hfb, hbu, hbv⟩
    · exact hau.trans hbu.symm
    · exact absurd (hfa.symm.trans (hfab.trans hfb)) hu'v'
    · exact absurd (hfa.symm.trans (hfab.trans hfb)) (fun h ↦ hu'notB' (h ▸ hb.1))
    · exact absurd (hfb.symm.trans (hfab.symm.trans hfa)) hu'v'
    · exact hav.trans hbv.symm
    · exact absurd (hfa.symm.trans (hfab.trans hfb)) (fun h ↦ hv'notB' (h ▸ hb.1))
    · exact absurd (hfb.symm.trans (hfab.symm.trans hfa)) (fun h ↦ hu'notB' (h ▸ ha.1))
    · exact absurd (hfb.symm.trans (hfab.symm.trans hfa)) (fun h ↦ hv'notB' (h ▸ ha.1))
    · exact hfa.symm.trans (hfab.trans hfb)
  have hu''_not_img : u'' ∉ (B'.filter fun x ↦ IsSibIn G S B' x).image f := by
    rw [Finset.mem_image]
    rintro ⟨a, ha, hfa⟩
    have ha_sib := (Finset.mem_filter.mp ha).2
    by_cases hau : a = u
    · simp only [f, hau, ↓reduceIte] at hfa
      exact hu'notB' (hfa ▸ hu''lon.1)
    · by_cases hav : a = v
      · have hfv : f a = v' := by simp [f, hav, huv.symm]
        rw [hfv] at hfa
        exact hv'notB' (hfa ▸ hu''lon.1)
      · have hf_eq : f a = a := by simp [f, hau, hav]
        rw [hf_eq] at hfa
        subst hfa
        exact hu''lon.2 ha_sib.2
  have hlt : gammaCount G S B' < gammaCount G S B2 := by
    have h1 : gammaCount G S B' = (B'.filter fun x ↦ IsSibIn G S B' x).card := by
      simp only [gammaCount]
    have h2 : gammaCount G S B2 = (B2.filter fun x ↦ IsSibIn G S B2 x).card := by
      simp only [gammaCount]
    rw [h1, h2]
    calc (B'.filter fun x ↦ IsSibIn G S B' x).card
        = ((B'.filter fun x ↦ IsSibIn G S B' x).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ < (insert u'' ((B'.filter fun x ↦ IsSibIn G S B' x).image f)).card :=
          (Finset.card_insert_of_notMem hu''_not_img).symm ▸ Nat.lt_succ_self _
      _ ≤ (B2.filter fun x ↦ IsSibIn G S B2 x).card := Finset.card_le_card hsub
  have hle := hB'max B2 hB2
  omega

lemma badTwo_inNbrs_eq_of_mem [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x y : V} (hx2 : IsBadTwo G S x) (hyS : y ∈ S) (hxy : G.Adj x y) :
    inNbrs G S x = {y} := by
  classical
  have hsum := inNbrs_card_add_complNbrs_card G S x
  have hdeg : G.degree x = 2 := isKVertex_iff_degree_eq.mp hx2.2.1
  have hin1 : (inNbrs G S x).card = 1 := by have := hx2.2.2; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hin1
  have hy : y ∈ inNbrs G S x := (mem_inNbrs G S x y).mpr ⟨hxy, hyS⟩
  rw [hz, Finset.mem_singleton] at hy
  subst hy
  exact hz

lemma phiWeight20_triple_le [DecidableEq V] (G : SimpleGraph V) (a b c : V) (hbc : b ≠ c) :
    phiWeight20 G ({a, b, c} : Finset V) ≤
      vertexWeight20 G a + vertexWeight20 G b + vertexWeight20 G c := by
  by_cases ha : a ∈ ({b, c} : Finset V)
  · have heq : ({a, b, c} : Finset V) = {b, c} := Finset.insert_eq_of_mem ha
    rw [heq, phiWeight20_def, Finset.sum_pair hbc]
    omega
  · simp only [phiWeight20_def, Finset.sum_insert ha, Finset.sum_pair hbc]
    omega

lemma weakBadThree_inNbrs_pair_of_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} {v y : V} (hv_wk : IsWeakBadThree G S v) (hy : y ∈ inNbrs G S v) :
    ∃ y2 : V, y2 ≠ y ∧ y2 ∈ S ∧ G.Adj v y2 ∧ inNbrs G S v = {y, y2} ∧
      vertexWeight20 G y + vertexWeight20 G y2 ≤ 27 ∧
      (IsKVertex G 3 y ∨ IsKVertex G 3 y2 → vertexWeight20 G y + vertexWeight20 G y2 = 27) := by
  classical
  have hsum := inNbrs_card_add_complNbrs_card G S v
  have hdeg : G.degree v = 3 := isKVertex_iff_degree_eq.mp hv_wk.2.1
  have hin2 : (inNbrs G S v).card = 2 := by have := hv_wk.2.2; omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hin2
  have hy_ab : y = a ∨ y = b := by
    have hm : y ∈ ({a, b} : Finset V) := hset ▸ hy
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨y2, hy2_ne, hpair⟩ : ∃ y2 : V, y2 ≠ y ∧ inNbrs G S v = {y, y2} := by
    rcases hy_ab with rfl | rfl
    · exact ⟨b, hab.symm, hset⟩
    · exact ⟨a, hab, by rw [hset, Finset.pair_comm]⟩
  obtain ⟨hvy2, hy2S⟩ := (mem_inNbrs G S v y2).mp (by rw [hpair]; simp)
  obtain ⟨hvy, _⟩ := (mem_inNbrs G S v y).mp hy
  have hnot_both3 : ¬ (IsKVertex G 3 y ∧ IsKVertex G 3 y2) := fun ⟨hy3, hy2_3⟩ ↦
    hy2_ne (unique_three_neighbor_of_one_saturated hG hv_wk.2.1 hy3 hy2_3 hvy hvy2).symm
  have hw_adj3 : ∀ {z : V}, G.Adj v z →
      (IsKVertex G 3 z → vertexWeight20 G z = 20) ∧
      (¬ IsKVertex G 3 z → vertexWeight20 G z = 7) := fun {z} hvz ↦ by
    refine ⟨fun hz3 ↦ vertexWeight20_eq_twenty_of_adj_three hz3 hv_wk.2.1 hvz.symm, fun hnz3 ↦ ?_⟩
    have hle := (isSubcubic_iff_degree_le_three.mp hG.1) z
    have hge := hmin z
    have hne3 : G.degree z ≠ 3 := fun h3 ↦ hnz3 (isKVertex_iff_degree_eq.mpr h3)
    exact vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr (by omega))
  refine ⟨y2, hy2_ne, hy2S, hvy2, hpair, ?_, ?_⟩
  · by_cases hy3 : IsKVertex G 3 y <;> by_cases hy2_3 : IsKVertex G 3 y2
    · exact absurd ⟨hy3, hy2_3⟩ hnot_both3
    · have := (hw_adj3 hvy).1 hy3; have := (hw_adj3 hvy2).2 hy2_3; omega
    · have := (hw_adj3 hvy).2 hy3; have := (hw_adj3 hvy2).1 hy2_3; omega
    · have := (hw_adj3 hvy).2 hy3; have := (hw_adj3 hvy2).2 hy2_3; omega
  · intro hor
    rcases hor with hy3 | hy2_3
    · have hy2_not3 : ¬ IsKVertex G 3 y2 := fun h ↦ hnot_both3 ⟨hy3, h⟩
      have := (hw_adj3 hvy).1 hy3; have := (hw_adj3 hvy2).2 hy2_not3; omega
    · have hy_not3 : ¬ IsKVertex G 3 y := fun h ↦ hnot_both3 ⟨h, hy2_3⟩
      have := (hw_adj3 hvy).2 hy_not3; have := (hw_adj3 hvy2).1 hy2_3; omega

lemma isP12Vertex_notMem_local [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : IsP12Vertex G S u) : u ∉ S := by
  rcases hu with h | ⟨h, _⟩ <;> exact h.1

lemma isP12Vertex_complNbrs_card_local [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {u : V} (hu : IsP12Vertex G S u) : (complNbrs G S u).card = 1 := by
  rcases hu with h | ⟨h, _⟩ <;> exact h.2.2

lemma isP12Vertex_badNbr_invol_local [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsP12Vertex G S u) :
    IsP12Vertex G S (badNbr G S u) ∧ badNbr G S (badNbr G S u) = u := by
  rcases hu with hu_wk | ⟨hu_2, hnot_mid⟩
  · obtain ⟨hu'_2, hinv⟩ := badNbr_of_weakBadThree hG hmin hS hu_wk
    refine ⟨Or.inr ⟨hu'_2, ?_⟩, hinv⟩
    rw [hinv]; intro hmid; exact absurd (hu_wk.2.2.symm.trans hmid.2.2) (by decide)
  · rcases badNbr_of_badTwo hG hmin hS hu_2 with hu'_2 | hu'_wk | hu'_mid
    · have hinv : badNbr G S (badNbr G S u) = u :=
        (eq_badNbr_of_adj_notMem hu'_2.2.2 (adj_badNbr hu_2.2.2).symm hu_2.1).symm
      refine ⟨Or.inr ⟨hu'_2, ?_⟩, hinv⟩
      rw [hinv]; intro hmid; exact absurd (hu_2.2.1.2.symm.trans hmid.2.1.2) (by decide)
    · have hinv : badNbr G S (badNbr G S u) = u :=
        (eq_badNbr_of_adj_notMem hu'_wk.2.2 (adj_badNbr hu_2.2.2).symm hu_2.1).symm
      exact ⟨Or.inl hu'_wk, hinv⟩
    · exact absurd hu'_mid hnot_mid

lemma midBadThree_edist_le_three_imp_exists_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u v : V}
    (hu : IsMidBadThree G S u) (hvP : IsP12Vertex G S v) (hdist : G.edist u v ≤ 3) :
    ∃ x ∈ complNbrs G S u, ∃ y ∈ inNbrs G S v, G.Adj x y := by
  classical
  by_contra! hno
  set v' := badNbr G S v
  obtain ⟨hv'P, hinv_v⟩ := isP12Vertex_badNbr_invol_local hG hmin hS hvP
  have huv : u ≠ v := fun h ↦ by
    subst h
    rcases hvP with h | ⟨h, _⟩
    · exact absurd (hu.2.2.symm.trans h.2.2) (by omega)
    · exact absurd (hu.2.1.2.symm.trans h.2.1.2) (by omega)
  have hnuv : ¬ G.Adj u v := fun hadj ↦ by
    rcases hvP with hv_wk | ⟨hv_2, hnot_mid⟩
    · exact claim11_no_adj_three_vertices_in_compl hG hmin hS hu.1 hv_wk.1 hu.2.1 hv_wk.2.1 hadj
    · have hu_eq := eq_badNbr_of_adj_notMem hv_2.2.2 hadj.symm hu.1
      rw [← hu_eq] at hnot_mid; exact hnot_mid hu
  have hgt := edist_gt_three_compl hG hmin hS hu.1 (isP12Vertex_notMem_local hvP) huv hnuv
    (fun x ⟨hux, hxv⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact midBadThree_no_badSibling hG hmin hS hu ⟨v, ⟨hu.1, isP12Vertex_notMem_local hvP,
          huv, hnuv, x, ⟨hxS, hu.1, hux.symm⟩, ⟨hxS, isP12Vertex_notMem_local hvP, hxv⟩⟩,
          isP12Vertex_isBadVertex hvP⟩
      · have hxv' : x = v' :=
          eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hvP) hxv.symm hxS
        subst hxv'
        have hv'u : v' ∈ complNbrs G S u := (mem_complNbrs G S u v').mpr ⟨hux, hxS⟩
        obtain ⟨u1, u2, _, _, hsetu, _, _, hbu1, hbu2⟩ := midBadThree_complNbrs hG hmin hS hu
        rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hv'u
        have hbv'_u : badNbr G S v' = u := by rcases hv'u with rfl | rfl <;> assumption
        rw [hinv_v] at hbv'_u
        exact huv hbv'_u.symm)
    (fun x hx y hy hxy ↦ hno x hx y hy hxy)
    (fun x hx y hy hxy ↦ by
      rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card_local hvP),
        Finset.mem_singleton] at hy
      subst hy
      obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
      have hv'u : v' ≠ u := fun h ↦ by
        subst h
        rcases hv'P with h | ⟨h, _⟩
        · exact absurd (hu.2.2.symm.trans h.2.2) (by omega)
        · exact absurd (hu.2.1.2.symm.trans h.2.1.2) (by omega)
      have hnv'u : ¬ G.Adj v' u := fun hadj ↦ by
        have hu_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hv'P) hadj hu.1
        rw [hinv_v] at hu_eq; exact huv hu_eq
      exact midBadThree_no_badSibling hG hmin hS hu ⟨v', ⟨hu.1, isP12Vertex_notMem_local hv'P,
        hv'u.symm, fun h ↦ hnv'u h.symm, x, ⟨hxS, hu.1, hux.symm⟩,
        ⟨hxS, isP12Vertex_notMem_local hv'P, hxy⟩⟩, isP12Vertex_isBadVertex hv'P⟩)
  exact not_lt_of_ge hdist hgt

lemma lonely_edist_le_three_imp_exists_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {B' : Finset V} (hB' : IsBadSet G S B')
    {v z : V} (hv : IsSibIn G S B' v) (hz : IsLonelyIn G S B' z) (hdist : G.edist v z ≤ 3) :
    (∃ y ∈ inNbrs G S v, G.Adj y (badNbr G S z)) ∨
    (∃ yz ∈ inNbrs G S z, G.Adj (badNbr G S v) yz) := by
  classical
  by_contra! hno
  have hvP := hB'.1 v hv.1
  have hzP := hB'.1 z hz.1
  set v' := badNbr G S v
  set z' := badNbr G S z
  obtain ⟨_, hinv_v⟩ := isP12Vertex_badNbr_invol_local hG hmin hS.1 hvP
  obtain ⟨_, hinv_z⟩ := isP12Vertex_badNbr_invol_local hG hmin hS.1 hzP
  have hvz : v ≠ z := fun h ↦ hz.2 ⟨hv.2.choose, hv.2.choose_spec.1, h ▸ hv.2.choose_spec.2⟩
  have hgt := edist_gt_three_compl hG hmin hS.1 (isP12Vertex_notMem_local hvP)
    (isP12Vertex_notMem_local hzP) hvz (IsBadSet.no_adj hB' hv.1 hz.1)
    (fun x ⟨hvx, hxz⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact hz.2 ⟨v, hv.1, ⟨⟨isP12Vertex_notMem_local hzP, isP12Vertex_notMem_local hvP,
          hvz.symm, fun h ↦ IsBadSet.no_adj hB' hv.1 hz.1 h.symm, x,
          ⟨hxS, isP12Vertex_notMem_local hzP, hxz⟩,
          ⟨hxS, isP12Vertex_notMem_local hvP, hvx.symm⟩⟩, isP12Vertex_isBadVertex hvP⟩⟩
      · have hxv' : x = v' :=
          eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hvP) hvx hxS
        have hxz' : x = z' :=
          eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hzP) hxz.symm hxS
        have heq : badNbr G S v = badNbr G S z := hxv'.symm.trans hxz'
        exact hvz (by rw [← hinv_v, heq, hinv_z]))
    (fun x hx y hy hxy ↦ by
      rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card_local hvP),
        Finset.mem_singleton] at hx
      subst hx
      exact hno.2 y hy hxy)
    (fun x hx y hy hxy ↦ by
      rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card_local hzP),
        Finset.mem_singleton] at hy
      subst hy
      exact hno.1 x hx hxy)
  exact not_lt_of_ge hdist hgt

end BadSetsAndClaims13to15

end Papers.arxiv_2407_07424
