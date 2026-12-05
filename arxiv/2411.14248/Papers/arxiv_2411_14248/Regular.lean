module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Javier-Nol, Christian Rubio-Montiel,
   Ingrid Torres-Ramos, "The dib-chromatic number of digraphs", arXiv:2411.14248,
   https://arxiv.org/abs/2411.14248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14248.WeakDistance
public import PaperLib.Combinatorics.Digraph.ExpanderMixing

/-!
# Section 4: The `dib`-Chromatic Number on Regular Digraphs

This module formalizes Section 4 (*On regular digraphs*) of Nahid Y. Javier-Nol, Christian
Rubio-Montiel, and Ingrid Torres-Ramos, *"The dib-chromatic number of digraphs"*
(`arXiv:2411.14248v1`), building on `Papers.arxiv_2411_14248.WeakDistance`:

- **Repaired Theorem 14**:
  - `dib_eq_minMaxDegree_add_one_of_disjoint_bases` (arbitrary loopless digraphs with
    `Disjoint (Set.range u) (Set.range v)`), and
  - `IsOriented.dib_eq_minMaxDegree_add_one_of_bases` (oriented digraphs with arbitrary,
    possibly overlapping positive and negative bases).
- **Theorem 15**: Upper bound `1 + 2r + 2r(2r - 1) + 2r(2r - 1)²` on the
  closed weak `3`-ball in an `r`-regular loopless digraph (`card_closedWeakBall_three_le`),
  deducing `dib(D) = r + 1` for all `r`-regular loopless digraphs (`r ≥ 2`) of order
  `n ≥ 8 r³ (2r + 1)` (`IsRegularOfDegree.dib_eq_add_one`) and for all oriented `r`-regular digraphs
  (`r ≥ 2`) of order `n ≥ 8 r⁴` (`IsRegularOfDegree.dib_eq_add_one_of_isOriented`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_14248

private theorem BColorable.le_dib {V : Type*} [Finite V] {D : Digraph V} {k : ℕ}
    (h : BColorable D k) : k ≤ dib D :=
  le_csSup (bddAbove_bColorable D) h

/-! ### Repaired Theorem 14: Distance-`≥ 4` Positive and Negative Bases -/

section Theorem14Repaired

variable {V : Type*}

private noncomputable def equivComplSingleton {Δ : ℕ} {N : Finset V} (hcard : N.card = Δ)
    (i : Fin (Δ + 1)) : N ≃ {j : Fin (Δ + 1) // j ≠ i} := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_coe, hcard, Fintype.card_subtype_compl]
  simp

/-- **Repaired Theorem 14a (disjoint bases)**: If a finite loopless digraph `D`
with `Δ = minMaxDegree D` admits disjoint `(Δ + 1)`-element sets `B⁺ = {u_0, …, u_Δ}` (each of
out-degree `Δ`) and `B⁻ = {v_0, …, v_Δ}` (each of in-degree `Δ`) at pairwise weak distance
`d(x, y) ≥ 4` for all distinct `x, y ∈ B⁺ ∪ B⁻`, then `dib(D) = Δ + 1`. -/
theorem dib_eq_minMaxDegree_add_one_of_disjoint_bases [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (u v : Fin (minMaxDegree D + 1) ↪ V)
    (hdisj_uv : Disjoint (Set.range u) (Set.range v))
    (hout : ∀ i : Fin (minMaxDegree D + 1), D.outDegree (u i) = minMaxDegree D)
    (hin : ∀ i : Fin (minMaxDegree D + 1), D.inDegree (v i) = minMaxDegree D)
    (hdist : ∀ x ∈ Set.range u ∪ Set.range v,
      ∀ y ∈ Set.range u ∪ Set.range v, x ≠ y → 4 ≤ weakEdist D x y) :
    dib D = minMaxDegree D + 1 := by
  classical
  let Δ := minMaxDegree D
  let outN (x : V) : Finset V := Finset.univ.filter (fun z ↦ D.Adj x z)
  let inN (x : V) : Finset V := Finset.univ.filter (fun z ↦ D.Adj z x)
  have hout_card (i : Fin (Δ + 1)) : (outN (u i)).card = Δ := by
    rw [← D.outDegree_eq_card_filter]; exact hout i
  have hin_card (i : Fin (Δ + 1)) : (inN (v i)).card = Δ := by
    rw [← D.inDegree_eq_card_filter]; exact hin i
  let ϕ : ∀ i : Fin (Δ + 1), outN (u i) ≃ {j : Fin (Δ + 1) // j ≠ i} :=
    fun i ↦ equivComplSingleton (hout_card i) i
  let ψ : ∀ i : Fin (Δ + 1), inN (v i) ≃ {j : Fin (Δ + 1) // j ≠ i} :=
    fun i ↦ equivComplSingleton (hin_card i) i
  let starOut (i : Fin (Δ + 1)) : Finset V := insert (u i) (outN (u i))
  let starIn (i : Fin (Δ + 1)) : Finset V := insert (v i) (inN (v i))
  have hstarOut_sub (i : Fin (Δ + 1)) : (starOut i : Set V) ⊆ closedWeakNeighborhood D (u i) := by
    intro x hx
    simp only [starOut, outN, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hadj
    · exact mem_closedWeakNeighborhood_self D _
    · exact outNeighbor_mem_closedWeakNeighborhood hadj
  have hstarIn_sub (i : Fin (Δ + 1)) : (starIn i : Set V) ⊆ closedWeakNeighborhood D (v i) := by
    intro x hx
    simp only [starIn, inN, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hadj
    · exact mem_closedWeakNeighborhood_self D _
    · exact inNeighbor_mem_closedWeakNeighborhood hadj
  have hu_mem_B (i : Fin (Δ + 1)) : u i ∈ Set.range u ∪ Set.range v :=
    Or.inl ⟨i, rfl⟩
  have hv_mem_B (i : Fin (Δ + 1)) : v i ∈ Set.range u ∪ Set.range v :=
    Or.inr ⟨i, rfl⟩
  have huv_ne (i j : Fin (Δ + 1)) : u i ≠ v j := fun heq ↦
    Set.disjoint_left.mp hdisj_uv ⟨i, rfl⟩ (heq ▸ (⟨j, rfl⟩ : v j ∈ Set.range v))
  have hdisj_out_out {i₁ i₂ : Fin (Δ + 1)} (hne : i₁ ≠ i₂) :
      Disjoint (starOut i₁) (starOut i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h4 := hdist _ (hu_mem_B i₁) _ (hu_mem_B i₂) (u.injective.ne hne)
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarOut_sub i₁ hx1) (hstarOut_sub i₂ hx2)
  have hdisj_in_in {i₁ i₂ : Fin (Δ + 1)} (hne : i₁ ≠ i₂) :
      Disjoint (starIn i₁) (starIn i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h4 := hdist _ (hv_mem_B i₁) _ (hv_mem_B i₂) (v.injective.ne hne)
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarIn_sub i₁ hx1) (hstarIn_sub i₂ hx2)
  have hdisj_out_in (i₁ i₂ : Fin (Δ + 1)) : Disjoint (starOut i₁) (starIn i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h4 := hdist _ (hu_mem_B i₁) _ (hv_mem_B i₂) (huv_ne i₁ i₂)
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarOut_sub i₁ hx1) (hstarIn_sub i₂ hx2)
  let S₀ : Finset V := (Finset.univ.biUnion starOut) ∪ (Finset.univ.biUnion starIn)
  let colOut (i : Fin (Δ + 1)) (x : V) : Fin (Δ + 1) :=
    if hx : x ∈ outN (u i) then (ϕ i ⟨x, hx⟩).1 else i
  let colIn (i : Fin (Δ + 1)) (x : V) : Fin (Δ + 1) :=
    if hx : x ∈ inN (v i) then (ψ i ⟨x, hx⟩).1 else i
  let c₀ : V → Fin (Δ + 1) := fun x ↦
    if h1 : ∃ i, x ∈ starOut i then colOut (Classical.choose h1) x
    else if h2 : ∃ i, x ∈ starIn i then colIn (Classical.choose h2) x
    else ⟨0, Nat.zero_lt_succ Δ⟩
  have hc₀_starOut {i : Fin (Δ + 1)} {x : V} (hx : x ∈ starOut i) : c₀ x = colOut i x := by
    have hex : ∃ j, x ∈ starOut j := ⟨i, hx⟩
    dsimp only [c₀]
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_out_out hne) (Classical.choose_spec hex) hx
    rw [hch]
  have hc₀_starIn {i : Fin (Δ + 1)} {x : V} (hx : x ∈ starIn i) : c₀ x = colIn i x := by
    have hnot : ¬ ∃ j, x ∈ starOut j := fun ⟨j, hj⟩ ↦
      Finset.disjoint_left.mp (hdisj_out_in j i) hj hx
    have hex : ∃ j, x ∈ starIn j := ⟨i, hx⟩
    dsimp only [c₀]
    rw [dite_eq_right hnot, dite_eq_left hex]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_in_in hne) (Classical.choose_spec hex) hx
    rw [hch]
  have hacyc₀ : ∀ j : Fin (Δ + 1), (D.induce {x : V | x ∈ S₀ ∧ c₀ x = j}).IsAcyclic := by
    intro j
    rw [Digraph.isAcyclic_iff]
    intro a ha
    obtain ⟨b, hadj, _⟩ := TransGen.head'_iff.mp ha
    rw [Digraph.induce_adj] at hadj
    obtain ⟨haS, hac⟩ := a.2
    obtain ⟨hbS, hbc⟩ := b.2
    have hcol_eq : c₀ a.1 = c₀ b.1 := hac.trans hbc.symm
    have hmem_star (x : V) (hx : x ∈ S₀) :
        (∃ i, x ∈ starOut i) ∨ (∃ i, x ∈ starIn i) := by
      rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hx
      rcases hx with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
    rcases hmem_star a.1 haS with ⟨i₁, ha1⟩ | ⟨i₁, ha1⟩ <;>
    rcases hmem_star b.1 hbS with ⟨i₂, hb2⟩ | ⟨i₂, hb2⟩
    · by_cases hi : i₁ = i₂
      · subst hi
        rw [hc₀_starOut ha1, hc₀_starOut hb2] at hcol_eq
        dsimp only [colOut] at hcol_eq
        by_cases ha_out : a.1 ∈ outN (u i₁) <;>
        by_cases hb_out : b.1 ∈ outN (u i₁)
        · rw [dite_eq_left ha_out, dite_eq_left hb_out] at hcol_eq
          exact hD.ne_of_adj hadj
            (congrArg (Subtype.val : outN (u i₁) → V) ((ϕ i₁).injective (Subtype.ext hcol_eq)))
        · rw [dite_eq_left ha_out, dite_eq_right hb_out] at hcol_eq
          exact (ϕ i₁ ⟨a.1, ha_out⟩).2 hcol_eq
        · rw [dite_eq_right ha_out, dite_eq_left hb_out] at hcol_eq
          exact (ϕ i₁ ⟨b.1, hb_out⟩).2 hcol_eq.symm
        · have ha_u : a.1 = u i₁ := (Finset.mem_insert.mp ha1).resolve_right ha_out
          have hb_u : b.1 = u i₁ := (Finset.mem_insert.mp hb2).resolve_right hb_out
          exact hD.ne_of_adj hadj (ha_u.trans hb_u.symm)
      · have h4 := hdist _ (hu_mem_B i₁) _ (hu_mem_B i₂) (u.injective.ne hi)
        exact not_adj_of_four_le_weakEdist h4 (hstarOut_sub i₁ ha1) (hstarOut_sub i₂ hb2) hadj
    · exact not_adj_of_four_le_weakEdist (hdist _ (hu_mem_B i₁) _ (hv_mem_B i₂) (huv_ne i₁ i₂))
        (hstarOut_sub i₁ ha1) (hstarIn_sub i₂ hb2) hadj
    · exact not_adj_of_four_le_weakEdist
        (weakEdist_comm D _ _ ▸ hdist _ (hu_mem_B i₂) _ (hv_mem_B i₁) (huv_ne i₂ i₁))
        (hstarIn_sub i₁ ha1) (hstarOut_sub i₂ hb2) hadj
    · by_cases hi : i₁ = i₂
      · subst hi
        rw [hc₀_starIn ha1, hc₀_starIn hb2] at hcol_eq
        dsimp only [colIn] at hcol_eq
        by_cases ha_in : a.1 ∈ inN (v i₁) <;>
        by_cases hb_in : b.1 ∈ inN (v i₁)
        · rw [dite_eq_left ha_in, dite_eq_left hb_in] at hcol_eq
          exact hD.ne_of_adj hadj
            (congrArg (Subtype.val : inN (v i₁) → V) ((ψ i₁).injective (Subtype.ext hcol_eq)))
        · rw [dite_eq_left ha_in, dite_eq_right hb_in] at hcol_eq
          exact (ψ i₁ ⟨a.1, ha_in⟩).2 hcol_eq
        · rw [dite_eq_right ha_in, dite_eq_left hb_in] at hcol_eq
          exact (ψ i₁ ⟨b.1, hb_in⟩).2 hcol_eq.symm
        · have ha_v : a.1 = v i₁ := (Finset.mem_insert.mp ha1).resolve_right ha_in
          have hb_v : b.1 = v i₁ := (Finset.mem_insert.mp hb2).resolve_right hb_in
          exact hD.ne_of_adj hadj (ha_v.trans hb_v.symm)
      · have h4 := hdist _ (hv_mem_B i₁) _ (hv_mem_B i₂) (v.injective.ne hi)
        exact not_adj_of_four_le_weakEdist h4 (hstarIn_sub i₁ ha1) (hstarIn_sub i₂ hb2) hadj
  obtain ⟨c, hacyc, hagree⟩ := exists_acyclicColoring_extend_of_le_minMaxDegree hD S₀ c₀ hacyc₀
  have hb : IsBColoring D c := by
    intro i
    refine ⟨⟨u i, ?_, fun j hj ↦ ?_⟩, ⟨v i, ?_, fun j hj ↦ ?_⟩⟩
    · have hu_mem : u i ∈ S₀ := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
      rw [hagree (u i) hu_mem, hc₀_starOut (Finset.mem_insert_self _ _)]
      dsimp only [colOut]
      rw [dite_eq_right (by simp [outN, hD.not_adj_self])]
    · have hu_col : c (u i) = i := by
        have hu_mem : u i ∈ S₀ := Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
        rw [hagree (u i) hu_mem, hc₀_starOut (Finset.mem_insert_self _ _)]
        dsimp only [colOut]
        rw [dite_eq_right (by simp [outN, hD.not_adj_self])]
      have hj' : j ≠ i := hu_col ▸ hj
      let z := (ϕ i).symm ⟨j, hj'⟩
      refine ⟨z.1, ?_, (Finset.mem_filter.mp z.2).2⟩
      have hz_mem : z.1 ∈ S₀ := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem z.2⟩)
      rw [hagree z.1 hz_mem, hc₀_starOut (Finset.mem_insert_of_mem z.2)]
      dsimp only [colOut]
      rw [dite_eq_left z.2]
      exact congrArg Subtype.val ((ϕ i).apply_symm_apply ⟨j, hj'⟩)
    · have hv_mem : v i ∈ S₀ := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
      rw [hagree (v i) hv_mem, hc₀_starIn (Finset.mem_insert_self _ _)]
      dsimp only [colIn]
      rw [dite_eq_right (by simp [inN, hD.not_adj_self])]
    · have hv_col : c (v i) = i := by
        have hv_mem : v i ∈ S₀ := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
        rw [hagree (v i) hv_mem, hc₀_starIn (Finset.mem_insert_self _ _)]
        dsimp only [colIn]
        rw [dite_eq_right (by simp [inN, hD.not_adj_self])]
      have hj' : j ≠ i := hv_col ▸ hj
      let z := (ψ i).symm ⟨j, hj'⟩
      refine ⟨z.1, ?_, (Finset.mem_filter.mp z.2).2⟩
      have hz_mem : z.1 ∈ S₀ := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem z.2⟩)
      rw [hagree z.1 hz_mem, hc₀_starIn (Finset.mem_insert_of_mem z.2)]
      dsimp only [colIn]
      rw [dite_eq_left z.2]
      exact congrArg Subtype.val ((ψ i).apply_symm_apply ⟨j, hj'⟩)
  exact le_antisymm (dib_le_minMaxDegree_add_one D) (BColorable.le_dib ⟨c, hacyc, hb⟩)

/-- **Repaired Theorem 14b (oriented digraphs)**: If a finite oriented digraph
`D` (`D.IsOriented`, no symmetric digons) with `Δ = minMaxDegree D` contains `(Δ + 1)`-element
sets `B⁺ = {u_0, …, u_Δ}` (each of out-degree `Δ`) and `B⁻ = {v_0, …, v_Δ}` (each of in-degree
`Δ`) at pairwise weak distance `d(x, y) ≥ 4` for all distinct `x, y ∈ B⁺ ∪ B⁻` (even when
`B⁺` and `B⁻` overlap), then `dib(D) = Δ + 1`. -/
theorem IsOriented.dib_eq_minMaxDegree_add_one_of_bases [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (u v : Fin (minMaxDegree D + 1) ↪ V)
    (hout : ∀ i : Fin (minMaxDegree D + 1), D.outDegree (u i) = minMaxDegree D)
    (hin : ∀ i : Fin (minMaxDegree D + 1), D.inDegree (v i) = minMaxDegree D)
    (hdist : ∀ x ∈ Set.range u ∪ Set.range v,
      ∀ y ∈ Set.range u ∪ Set.range v, x ≠ y → 4 ≤ weakEdist D x y) :
    dib D = minMaxDegree D + 1 := by
  classical
  let Δ := minMaxDegree D
  have hloopless : D.IsLoopless := hD.isLoopless
  -- Re-index v as v' so that whenever v' i = u j we have j = i
  have hex_reindex : ∃ v' : Fin (Δ + 1) ↪ V,
      Set.range v' = Set.range v ∧
      (∀ i, D.inDegree (v' i) = Δ) ∧
      (∀ i j, u j = v' i → j = i) := by
    let matchIdx : Fin (Δ + 1) → Option (Fin (Δ + 1)) := fun i ↦
      if h : ∃ j, u j = v i then some (Classical.choose h) else none
    have hmatch_inj : ∀ i₁ i₂ j, matchIdx i₁ = some j → matchIdx i₂ = some j → i₁ = i₂ := by
      intro i₁ i₂ j h1 h2
      dsimp only [matchIdx] at h1 h2
      split_ifs at h1 h2 with hex1 hex2
      simp only [Option.some.injEq] at h1 h2
      have h1' : u j = v i₁ := h1 ▸ Classical.choose_spec hex1
      have h2' : u j = v i₂ := h2 ▸ Classical.choose_spec hex2
      exact v.injective (h1'.symm.trans h2')
    let matchedIn : Finset (Fin (Δ + 1)) := Finset.univ.filter (fun i ↦ (matchIdx i).isSome)
    have hmatched_prop {i : Fin (Δ + 1)} (hi : i ∈ matchedIn) : (matchIdx i).isSome = true :=
      (Finset.mem_filter.mp hi).2
    let matchedOut : Finset (Fin (Δ + 1)) :=
      matchedIn.attach.image (fun i ↦ (matchIdx i.1).get (hmatched_prop i.2))
    have hcard_eq : matchedIn.card = matchedOut.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      apply Subtype.ext
      have hab' : (matchIdx a.1).get (hmatched_prop a.2) =
          (matchIdx b.1).get (hmatched_prop b.2) := hab
      have ha_eq : matchIdx a.1 = some ((matchIdx a.1).get (hmatched_prop a.2)) :=
        (Option.some_get _).symm
      have hb_eq : matchIdx b.1 = some ((matchIdx a.1).get (hmatched_prop a.2)) := by
        rw [hab']; exact (Option.some_get _).symm
      exact hmatch_inj a.1 b.1 _ ha_eq hb_eq
    have hcompl_card : (Finset.univ \ matchedIn).card = (Finset.univ \ matchedOut).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_eq]
    let eCompl : {i // i ∈ Finset.univ \ matchedIn} ≃ {j // j ∈ Finset.univ \ matchedOut} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompl_card)
    let σFun : Fin (Δ + 1) → Fin (Δ + 1) := fun i ↦
      if hi : i ∈ matchedIn then
        (matchIdx i).get (hmatched_prop hi)
      else
        (eCompl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    have hσ_inj : Function.Injective σFun := by
      intro i₁ i₂ h
      dsimp only [σFun] at h
      split_ifs at h with h1 h2 h2
      · have ha_eq : matchIdx i₁ = some ((matchIdx i₁).get (hmatched_prop h1)) :=
          (Option.some_get _).symm
        have hb_eq : matchIdx i₂ = some ((matchIdx i₁).get (hmatched_prop h1)) := by
          rw [h]; exact (Option.some_get _).symm
        exact hmatch_inj i₁ i₂ _ ha_eq hb_eq
      · exfalso
        have hmem_out : (matchIdx i₁).get (hmatched_prop h1) ∈ matchedOut :=
          Finset.mem_image.mpr ⟨⟨i₁, h1⟩, Finset.mem_attach _ _, rfl⟩
        exact (Finset.mem_sdiff.mp
          (eCompl ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩).2).2 (h ▸ hmem_out)
      · exfalso
        have hmem_out : (matchIdx i₂).get (hmatched_prop h2) ∈ matchedOut :=
          Finset.mem_image.mpr ⟨⟨i₂, h2⟩, Finset.mem_attach _ _, rfl⟩
        exact (Finset.mem_sdiff.mp
          (eCompl ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩).2).2 (h.symm ▸ hmem_out)
      · exact congrArg Subtype.val (eCompl.injective (Subtype.ext h))
    let σ : Fin (Δ + 1) ≃ Fin (Δ + 1) :=
      Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
    let v' : Fin (Δ + 1) ↪ V := ⟨fun j ↦ v (σ.symm j), v.injective.comp σ.symm.injective⟩
    refine ⟨v', ?_, fun j ↦ hin (σ.symm j), fun i j hij ↦ ?_⟩
    · ext x
      simp only [Set.mem_range, v', Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ.symm j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨σ k, by simpa using hk⟩⟩
    · have hex : ∃ j', u j' = v (σ.symm i) := ⟨j, hij⟩
      have hmem_in : σ.symm i ∈ matchedIn := by simp [matchedIn, matchIdx, hex]
      have hσ_val : σ (σ.symm i) = Classical.choose hex := by
        change σFun (σ.symm i) = _
        dsimp only [σFun]
        rw [dite_eq_left hmem_in]
        simp [matchIdx, hex]
      rw [Equiv.apply_symm_apply] at hσ_val
      exact (u.injective (hij.trans (Classical.choose_spec hex).symm)).trans hσ_val.symm
  obtain ⟨v', hv'_img, hv'_in, hv'_align⟩ := hex_reindex
  let outN (x : V) : Finset V := Finset.univ.filter (fun z ↦ D.Adj x z)
  let inN (x : V) : Finset V := Finset.univ.filter (fun z ↦ D.Adj z x)
  have hout_card (i : Fin (Δ + 1)) : (outN (u i)).card = Δ := by
    rw [← D.outDegree_eq_card_filter]; exact hout i
  have hv'_in_card (i : Fin (Δ + 1)) : (inN (v' i)).card = Δ := by
    rw [← D.inDegree_eq_card_filter]; exact hv'_in i
  let ϕ : ∀ i : Fin (Δ + 1), outN (u i) ≃ {j : Fin (Δ + 1) // j ≠ i} :=
    fun i ↦ equivComplSingleton (hout_card i) i
  let ψ' : ∀ i : Fin (Δ + 1), inN (v' i) ≃ {j : Fin (Δ + 1) // j ≠ i} :=
    fun i ↦ equivComplSingleton (hv'_in_card i) i
  let starOut (i : Fin (Δ + 1)) : Finset V := insert (u i) (outN (u i))
  let starIn' (i : Fin (Δ + 1)) : Finset V := insert (v' i) (inN (v' i))
  have hstarOut_sub (i : Fin (Δ + 1)) : (starOut i : Set V) ⊆ closedWeakNeighborhood D (u i) := by
    intro x hx
    simp only [starOut, outN, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hadj
    · exact mem_closedWeakNeighborhood_self D _
    · exact outNeighbor_mem_closedWeakNeighborhood hadj
  have hstarIn'_sub (i : Fin (Δ + 1)) : (starIn' i : Set V) ⊆ closedWeakNeighborhood D (v' i) := by
    intro x hx
    simp only [starIn', inN, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hadj
    · exact mem_closedWeakNeighborhood_self D _
    · exact inNeighbor_mem_closedWeakNeighborhood hadj
  have hu_mem_B (i : Fin (Δ + 1)) : u i ∈ Set.range u ∪ Set.range v :=
    Or.inl ⟨i, rfl⟩
  have hv'_mem_B (i : Fin (Δ + 1)) : v' i ∈ Set.range u ∪ Set.range v := by
    rw [← hv'_img]; exact Or.inr ⟨i, rfl⟩
  have hdisj_out_out {i₁ i₂ : Fin (Δ + 1)} (hne : i₁ ≠ i₂) :
      Disjoint (starOut i₁) (starOut i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h4 := hdist _ (hu_mem_B i₁) _ (hu_mem_B i₂) (u.injective.ne hne)
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarOut_sub i₁ hx1) (hstarOut_sub i₂ hx2)
  have hdisj_in'_in' {i₁ i₂ : Fin (Δ + 1)} (hne : i₁ ≠ i₂) :
      Disjoint (starIn' i₁) (starIn' i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h4 := hdist _ (hv'_mem_B i₁) _ (hv'_mem_B i₂) (v'.injective.ne hne)
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarIn'_sub i₁ hx1) (hstarIn'_sub i₂ hx2)
  have hdisj_out_in'_of_ne {i₁ i₂ : Fin (Δ + 1)} (hne : i₁ ≠ i₂) :
      Disjoint (starOut i₁) (starIn' i₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have huv_ne : u i₁ ≠ v' i₂ := fun heq ↦ hne (hv'_align i₂ i₁ heq)
    have h4 := hdist _ (hu_mem_B i₁) _ (hv'_mem_B i₂) huv_ne
    exact Set.disjoint_left.mp (disjoint_closedWeakNeighborhood_of_four_le h4)
      (hstarOut_sub i₁ hx1) (hstarIn'_sub i₂ hx2)
  let S₀' : Finset V := (Finset.univ.biUnion starOut) ∪ (Finset.univ.biUnion starIn')
  let colOut (i : Fin (Δ + 1)) (x : V) : Fin (Δ + 1) :=
    if hx : x ∈ outN (u i) then (ϕ i ⟨x, hx⟩).1 else i
  let colIn' (i : Fin (Δ + 1)) (x : V) : Fin (Δ + 1) :=
    if hx : x ∈ inN (v' i) then (ψ' i ⟨x, hx⟩).1 else i
  let c₀' : V → Fin (Δ + 1) := fun x ↦
    if h1 : ∃ i, x ∈ starOut i then colOut (Classical.choose h1) x
    else if h2 : ∃ i, x ∈ starIn' i then colIn' (Classical.choose h2) x
    else ⟨0, Nat.zero_lt_succ Δ⟩
  have hc₀'_starOut {i : Fin (Δ + 1)} {x : V} (hx : x ∈ starOut i) : c₀' x = colOut i x := by
    have hex : ∃ j, x ∈ starOut j := ⟨i, hx⟩
    dsimp only [c₀']
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_out_out hne) (Classical.choose_spec hex) hx
    rw [hch]
  have hc₀'_starIn' {i : Fin (Δ + 1)} {x : V} (hx : x ∈ starIn' i) : c₀' x = colIn' i x := by
    by_cases hex_out : ∃ j, x ∈ starOut j
    · obtain ⟨j, hj⟩ := hex_out
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_out_in'_of_ne hne) hj hx
      subst hji
      have huv : u j = v' j := by
        by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_closedWeakNeighborhood_of_four_le (hdist _ (hu_mem_B j) _ (hv'_mem_B j) hne))
          (hstarOut_sub j hj) (hstarIn'_sub j hx)
      have hxv : x = v' j := by
        simp only [starOut, outN, huv, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        simp only [starIn', inN, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        rcases hj with rfl | h1
        · rfl
        · rcases hx with rfl | h2
          · rfl
          · exact False.elim (hD.not_adj_symm h1 h2)
      rw [hc₀'_starOut hj]
      dsimp only [colOut, colIn']
      rw [dite_eq_right (by simp [outN, hxv, huv, hloopless.not_adj_self]),
        dite_eq_right (by simp [inN, hxv, hloopless.not_adj_self])]
    · have hex : ∃ j, x ∈ starIn' j := ⟨i, hx⟩
      dsimp only [c₀']
      rw [dite_eq_right hex_out, dite_eq_left hex]
      have hch : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_in'_in' hne) (Classical.choose_spec hex) hx
      rw [hch]
  -- Every color class j inside S₀' is oriented and decomposes along star indices into
  -- components of size ≤ 2, hence is acyclic.
  have hacyc₀' : ∀ j : Fin (Δ + 1), (D.induce {x : V | x ∈ S₀' ∧ c₀' x = j}).IsAcyclic := by
    intro j
    let idxOf (x : V) (hx : x ∈ S₀') : Fin (Δ + 1) :=
      if h1 : ∃ i, x ∈ starOut i then Classical.choose h1
      else Classical.choose ((Finset.mem_biUnion.mp ((Finset.mem_union.mp hx).resolve_left
        (fun h ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h; h1 ⟨i, hi⟩))))
    have hidx_mem (x : V) (hx : x ∈ S₀') : x ∈ starOut (idxOf x hx) ∪ starIn' (idxOf x hx) := by
      dsimp only [idxOf]
      split_ifs with h1
      · exact Finset.mem_union_left _ (Classical.choose_spec h1)
      · exact Finset.mem_union_right _
          (Classical.choose_spec (Finset.mem_biUnion.mp ((Finset.mem_union.mp hx).resolve_left
            (fun h ↦ let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h; h1 ⟨i, hi⟩)))).2
    have hadj_same_idx : ∀ a b : {x : V | x ∈ S₀' ∧ c₀' x = j},
        (D.induce {x : V | x ∈ S₀' ∧ c₀' x = j}).Adj a b →
        idxOf a.1 a.2.1 = idxOf b.1 b.2.1 := by
      intro a b hadj
      rw [Digraph.induce_adj] at hadj
      rcases Finset.mem_union.mp (hidx_mem a.1 a.2.1) with ha1 | ha1 <;>
      rcases Finset.mem_union.mp (hidx_mem b.1 b.2.1) with hb2 | hb2
      · by_contra hne
        exact not_adj_of_four_le_weakEdist
          (hdist _ (hu_mem_B _) _ (hu_mem_B _) (u.injective.ne hne))
          (hstarOut_sub _ ha1) (hstarOut_sub _ hb2) hadj
      · by_contra hne
        have huv_ne : u (idxOf a.1 a.2.1) ≠ v' (idxOf b.1 b.2.1) := fun heq ↦
          hne (hv'_align _ _ heq)
        exact not_adj_of_four_le_weakEdist
          (hdist _ (hu_mem_B _) _ (hv'_mem_B _) huv_ne)
          (hstarOut_sub _ ha1) (hstarIn'_sub _ hb2) hadj
      · by_contra hne
        have huv_ne : u (idxOf b.1 b.2.1) ≠ v' (idxOf a.1 a.2.1) := fun heq ↦
          hne (hv'_align _ _ heq).symm
        exact not_adj_of_four_le_weakEdist
          (weakEdist_comm D _ _ ▸ hdist _ (hu_mem_B _) _ (hv'_mem_B _) huv_ne)
          (hstarIn'_sub _ ha1) (hstarOut_sub _ hb2) hadj
      · by_contra hne
        exact not_adj_of_four_le_weakEdist
          (hdist _ (hv'_mem_B _) _ (hv'_mem_B _) (v'.injective.ne hne))
          (hstarIn'_sub _ ha1) (hstarIn'_sub _ hb2) hadj
    -- Every vertex x in color j with idxOf x = i equals one of two canonical candidates
    have hfiber_two : ∀ i : Fin (Δ + 1), ∃ p q : V,
        ∀ x : {x : V | x ∈ S₀' ∧ c₀' x = j}, idxOf x.1 x.2.1 = i → x.1 = p ∨ x.1 = q := by
      intro i
      by_cases hij : i = j
      · refine ⟨u i, v' i, fun x hx_i ↦ ?_⟩
        have hmem := hx_i ▸ hidx_mem x.1 x.2.1
        rcases Finset.mem_union.mp hmem with hxo | hxi
        · have hc_eq := (hc₀'_starOut hxo).symm.trans x.2.2
          dsimp only [colOut] at hc_eq
          by_cases ho : x.1 ∈ outN (u i)
          · rw [dite_eq_left ho] at hc_eq
            exact False.elim ((ϕ i ⟨x.1, ho⟩).2 (hc_eq.trans hij.symm))
          · left; exact (Finset.mem_insert.mp hxo).resolve_right ho
        · have hc_eq := (hc₀'_starIn' hxi).symm.trans x.2.2
          dsimp only [colIn'] at hc_eq
          by_cases hi : x.1 ∈ inN (v' i)
          · rw [dite_eq_left hi] at hc_eq
            exact False.elim ((ψ' i ⟨x.1, hi⟩).2 (hc_eq.trans hij.symm))
          · right; exact (Finset.mem_insert.mp hxi).resolve_right hi
      · let hj_ne : j ≠ i := Ne.symm hij
        refine ⟨((ϕ i).symm ⟨j, hj_ne⟩).1, ((ψ' i).symm ⟨j, hj_ne⟩).1, fun x hx_i ↦ ?_⟩
        have hmem := hx_i ▸ hidx_mem x.1 x.2.1
        rcases Finset.mem_union.mp hmem with hxo | hxi
        · have hc_eq := (hc₀'_starOut hxo).symm.trans x.2.2
          dsimp only [colOut] at hc_eq
          by_cases ho : x.1 ∈ outN (u i)
          · rw [dite_eq_left ho] at hc_eq
            left
            have hsub : (⟨x.1, ho⟩ : outN (u i)) = (ϕ i).symm ⟨j, hj_ne⟩ :=
              (ϕ i).injective (Subtype.ext (hc_eq.trans
                (congrArg Subtype.val ((ϕ i).apply_symm_apply ⟨j, hj_ne⟩)).symm))
            exact congrArg Subtype.val hsub
          · rw [dite_eq_right ho] at hc_eq
            exact False.elim (hij hc_eq)
        · have hc_eq := (hc₀'_starIn' hxi).symm.trans x.2.2
          dsimp only [colIn'] at hc_eq
          by_cases hi : x.1 ∈ inN (v' i)
          · rw [dite_eq_left hi] at hc_eq
            right
            have hsub : (⟨x.1, hi⟩ : inN (v' i)) = (ψ' i).symm ⟨j, hj_ne⟩ :=
              (ψ' i).injective (Subtype.ext (hc_eq.trans
                (congrArg Subtype.val ((ψ' i).apply_symm_apply ⟨j, hj_ne⟩)).symm))
            exact congrArg Subtype.val hsub
          · rw [dite_eq_right hi] at hc_eq
            exact False.elim (hij hc_eq)
    intro x hx
    obtain ⟨p, q, hpq⟩ := hfiber_two (idxOf x.1 x.2.1)
    have hstay : ∀ {a b : {x : V | x ∈ S₀' ∧ c₀' x = j}},
        TransGen (D.induce {x : V | x ∈ S₀' ∧ c₀' x = j}).Adj a b →
        idxOf a.1 a.2.1 = idxOf b.1 b.2.1 := by
      intro a b hab
      induction hab with
      | single h => exact hadj_same_idx _ _ h
      | tail _ h ih => exact ih.trans (hadj_same_idx _ _ h)
    obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
    have hy_idx : idxOf y.1 y.2.1 = idxOf x.1 x.2.1 := (hadj_same_idx x y hxy).symm
    rcases reflTransGen_iff_eq_or_transGen.mp hyx with rfl | hyx'
    · rw [Digraph.induce_adj] at hxy
      exact hloopless.not_adj_self x.1 hxy
    · obtain ⟨z, hyz, hzx⟩ := TransGen.head'_iff.mp hyx'
      have hz_idx : idxOf z.1 z.2.1 = idxOf x.1 x.2.1 :=
        (hadj_same_idx y z hyz).symm.trans hy_idx
      rw [Digraph.induce_adj] at hxy hyz
      rcases hpq x rfl with hxp | hxq <;>
      rcases hpq y hy_idx with hyp | hyq <;>
      rcases hpq z hz_idx with hzp | hzq
      · rw [hxp, hyp] at hxy; exact hloopless.not_adj_self p hxy
      · rw [hxp, hyp] at hxy; exact hloopless.not_adj_self p hxy
      · rcases reflTransGen_iff_eq_or_transGen.mp hzx with rfl | hzx'
        · rw [hxp, hyq] at hxy; rw [hyq, hxp] at hyz
          exact hD.not_adj_symm hxy hyz
        · obtain ⟨w, hzw, _⟩ := TransGen.head'_iff.mp hzx'
          have hw_idx : idxOf w.1 w.2.1 = idxOf x.1 x.2.1 :=
            (hadj_same_idx z w hzw).symm.trans hz_idx
          rw [Digraph.induce_adj] at hzw
          rcases hpq w hw_idx with hwp | hwq
          · rw [hzp, hwp] at hzw; exact hloopless.not_adj_self p hzw
          · rw [hxp, hyq] at hxy; rw [hyq, hzp] at hyz
            exact hD.not_adj_symm hxy hyz
      · rw [hyq, hzq] at hyz; exact hloopless.not_adj_self q hyz
      · rw [hyp, hzp] at hyz; exact hloopless.not_adj_self p hyz
      · rcases reflTransGen_iff_eq_or_transGen.mp hzx with rfl | hzx'
        · rw [hxq, hyp] at hxy; rw [hyp, hxq] at hyz
          exact hD.not_adj_symm hxy hyz
        · obtain ⟨w, hzw, _⟩ := TransGen.head'_iff.mp hzx'
          have hw_idx : idxOf w.1 w.2.1 = idxOf x.1 x.2.1 :=
            (hadj_same_idx z w hzw).symm.trans hz_idx
          rw [Digraph.induce_adj] at hzw
          rcases hpq w hw_idx with hwp | hwq
          · rw [hxq, hyp] at hxy; rw [hyp, hzq] at hyz
            exact hD.not_adj_symm hxy hyz
          · rw [hzq, hwq] at hzw; exact hloopless.not_adj_self q hzw
      · rw [hxq, hyq] at hxy; exact hloopless.not_adj_self q hxy
      · rw [hxq, hyq] at hxy; exact hloopless.not_adj_self q hxy
  obtain ⟨c, hacyc, hagree⟩ :=
    exists_acyclicColoring_extend_of_le_minMaxDegree hloopless S₀' c₀' hacyc₀'
  have hb : IsBColoring D c := by
    intro i
    refine ⟨⟨u i, ?_, fun j hj ↦ ?_⟩, ⟨v' i, ?_, fun j hj ↦ ?_⟩⟩
    · have hu_mem : u i ∈ S₀' := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
      rw [hagree (u i) hu_mem, hc₀'_starOut (Finset.mem_insert_self _ _)]
      dsimp only [colOut]
      rw [dite_eq_right (by simp [outN, hloopless.not_adj_self])]
    · have hu_col : c (u i) = i := by
        have hu_mem : u i ∈ S₀' := Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
        rw [hagree (u i) hu_mem, hc₀'_starOut (Finset.mem_insert_self _ _)]
        dsimp only [colOut]
        rw [dite_eq_right (by simp [outN, hloopless.not_adj_self])]
      have hj' : j ≠ i := hu_col ▸ hj
      let z := (ϕ i).symm ⟨j, hj'⟩
      refine ⟨z.1, ?_, (Finset.mem_filter.mp z.2).2⟩
      have hz_mem : z.1 ∈ S₀' := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem z.2⟩)
      rw [hagree z.1 hz_mem, hc₀'_starOut (Finset.mem_insert_of_mem z.2)]
      dsimp only [colOut]
      rw [dite_eq_left z.2]
      exact congrArg Subtype.val ((ϕ i).apply_symm_apply ⟨j, hj'⟩)
    · have hv_mem : v' i ∈ S₀' := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
      rw [hagree (v' i) hv_mem, hc₀'_starIn' (Finset.mem_insert_self _ _)]
      dsimp only [colIn']
      rw [dite_eq_right (by simp [inN, hloopless.not_adj_self])]
    · have hv_col : c (v' i) = i := by
        have hv_mem : v' i ∈ S₀' := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)
        rw [hagree (v' i) hv_mem, hc₀'_starIn' (Finset.mem_insert_self _ _)]
        dsimp only [colIn']
        rw [dite_eq_right (by simp [inN, hloopless.not_adj_self])]
      have hj' : j ≠ i := hv_col ▸ hj
      let z := (ψ' i).symm ⟨j, hj'⟩
      refine ⟨z.1, ?_, (Finset.mem_filter.mp z.2).2⟩
      have hz_mem : z.1 ∈ S₀' := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem z.2⟩)
      rw [hagree z.1 hz_mem, hc₀'_starIn' (Finset.mem_insert_of_mem z.2)]
      dsimp only [colIn']
      rw [dite_eq_left z.2]
      exact congrArg Subtype.val ((ψ' i).apply_symm_apply ⟨j, hj'⟩)
  exact le_antisymm (dib_le_minMaxDegree_add_one D) (BColorable.le_dib ⟨c, hacyc, hb⟩)

end Theorem14Repaired

/-! ### Theorem 15: Regular Digraphs of Large Order -/

section Theorem15

variable {V : Type*}

/-- The closed weak `k`-ball `{y : V | weakEdist D x y ≤ k}` around `x` in a finite digraph `D`. -/
noncomputable def closedWeakBall [Fintype V] (D : Digraph V) (x : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun y ↦ weakEdist D x y ≤ k)

/-- The set of weak neighbors `N⁺(y) ∪ N⁻(y)` of a vertex `y`. -/
noncomputable def weakNeighbors [Fintype V] (D : Digraph V) (y : V) : Finset V := by
  classical
  exact (Finset.univ.filter (fun z ↦ D.Adj y z)) ∪ (Finset.univ.filter (fun z ↦ D.Adj z y))

/-- In an `r`-regular digraph, every vertex has at most `2 * r` weak neighbors. -/
theorem card_weakNeighbors_le [Fintype V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) (y : V) :
    (weakNeighbors D y).card ≤ 2 * r := by
  classical
  dsimp only [weakNeighbors]
  calc
    ((Finset.univ.filter (fun z ↦ D.Adj y z)) ∪ (Finset.univ.filter (fun z ↦ D.Adj z y))).card
        ≤ (Finset.univ.filter (fun z ↦ D.Adj y z)).card +
            (Finset.univ.filter (fun z ↦ D.Adj z y)).card := Finset.card_union_le _ _
    _ = D.outDegree y + D.inDegree y := by
        rw [D.outDegree_eq_card_filter, D.inDegree_eq_card_filter]
    _ = r + r := by rw [hreg.outDegree_eq y, hreg.inDegree_eq y]
    _ = 2 * r := by ring

/-- Every vertex at weak distance `k + 1` from `x` is a weak neighbor of some vertex at weak
distance `k` from `x`. -/
theorem exists_weakNeighbor_of_weakEdist_eq_succ {D : Digraph V} {x z : V} {k : ℕ}
    (h : weakEdist D x z = (k + 1 : ℕ)) :
    ∃ y : V, weakEdist D x y = (k : ℕ) ∧ (D.Adj y z ∨ D.Adj z y) := by
  rw [weakEdist_def] at h
  have hreach : D.toSimpleGraphInclusive.Reachable x z :=
    SimpleGraph.reachable_of_edist_ne_top (h ▸ ENat.natCast_ne_top (k + 1))
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hdist_eq : D.toSimpleGraphInclusive.dist x z = k + 1 := by
    have hcoe : (D.toSimpleGraphInclusive.dist x z : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) :=
      (SimpleGraph.Reachable.coe_dist_eq_edist hreach).trans h
    exact Nat.cast_injective hcoe
  rw [hdist_eq] at hp
  cases hrev : p.reverse with
  | nil =>
    have hlen : p.reverse.length = 0 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse, hp] at hlen
    exact absurd hlen (Nat.succ_ne_zero k)
  | @cons _ y _ hadj q =>
    have hlen : p.reverse.length = q.length + 1 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse, hp] at hlen
    have hq_len : q.length = k := Nat.succ.inj hlen.symm
    have hxy_le : weakEdist D x y ≤ (k : ℕ) := by
      rw [weakEdist_def, ← hq_len]
      simpa [SimpleGraph.Walk.length_reverse] using SimpleGraph.edist_le q.reverse
    have hyz_adj : D.Adj y z ∨ D.Adj z y := hadj.2.symm
    have hyz_le : weakEdist D y z ≤ 1 := by
      rcases hyz_adj with h1 | h2
      · exact weakEdist_le_one_of_adj h1
      · rw [weakEdist_comm]; exact weakEdist_le_one_of_adj h2
    have hxy_ge : ((k : ℕ) : ℕ∞) ≤ weakEdist D x y := by
      have htri := weakEdist_triangle D x y z
      rw [weakEdist_def, h] at htri
      have hle' : ((k + 1 : ℕ) : ℕ∞) ≤ weakEdist D x y + 1 :=
        le_trans htri (add_le_add_right hyz_le _)
      cases hval : weakEdist D x y with
      | top => exact le_top
      | coe d =>
        rw [hval] at hle'
        norm_cast at hle' ⊢
        omega
    refine ⟨y, le_antisymm hxy_le hxy_ge, hyz_adj⟩

/-- Upper bound `1 + 2r + 2r(2r - 1) + 2r(2r - 1)²` on the closed weak `3`-ball in an `r`-regular
digraph. -/
theorem card_closedWeakBall_three_le [Fintype V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) (x : V) :
    (closedWeakBall D x 3).card ≤
      1 + 2 * r + 2 * r * (2 * r - 1) + 2 * r * (2 * r - 1) ^ 2 := by
  classical
  let B (k : ℕ) : Finset V := closedWeakBall D x k
  let S (k : ℕ) : Finset V := Finset.univ.filter (fun y ↦ weakEdist D x y = (k : ℕ))
  have hB0 : B 0 = {x} := by
    ext y
    simp only [B, closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero, weakEdist_def]
    rw [SimpleGraph.edist_eq_zero_iff, eq_comm]
  have hB_split (k : ℕ) : B (k + 1) = B k ∪ S (k + 1) := by
    ext y
    simp only [B, S, closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    cases hval : weakEdist D x y with
    | top => simp only [ENat.top_ne_natCast, top_le_iff, ENat.natCast_ne_top, or_self]
    | coe d =>
      norm_cast
      omega
  have hdisj_BS (k : ℕ) : Disjoint (B k) (S (k + 1)) := by
    rw [Finset.disjoint_left]
    intro y hyB hyS
    simp only [B, S, closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and] at hyB hyS
    rw [hyS] at hyB
    norm_cast at hyB
    omega
  have hS1_sub : S 1 ⊆ weakNeighbors D x := by
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨y, hy0, hadj⟩ := exists_weakNeighbor_of_weakEdist_eq_succ (k := 0) (by simpa using hz)
    have hyx : y = x := by
      rw [weakEdist_def, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hy0
      exact hy0.symm
    subst hyx
    dsimp only [weakNeighbors]
    rcases hadj with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hS1_card : (S 1).card ≤ 2 * r :=
    le_trans (Finset.card_le_card hS1_sub) (card_weakNeighbors_le hreg x)
  have hS_step (k : ℕ) (hk : 1 ≤ k) : (S (k + 1)).card ≤ (S k).card * (2 * r - 1) := by
    have hsub : S (k + 1) ⊆ (S k).biUnion (fun y ↦ weakNeighbors D y \ B k) := by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨y, hyk, hadj⟩ := exists_weakNeighbor_of_weakEdist_eq_succ hz
      rw [Finset.mem_biUnion]
      refine ⟨y, ?_, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · simp [S, hyk]
      · dsimp only [weakNeighbors]
        rcases hadj with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      · simp only [B, closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and, hz]
        norm_cast; omega
    have hfiber : ∀ y ∈ S k, (weakNeighbors D y \ B k).card ≤ 2 * r - 1 := by
      intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      obtain ⟨w, hwk', hadj⟩ := exists_weakNeighbor_of_weakEdist_eq_succ hy
      have hw_mem_N : w ∈ weakNeighbors D y := by
        dsimp only [weakNeighbors]
        rcases hadj with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hw_mem_B : w ∈ B (k' + 1) := by
        simp only [B, closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and, hwk']
        norm_cast; omega
      have hsub_erase : weakNeighbors D y \ B (k' + 1) ⊆ (weakNeighbors D y).erase w := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        rw [Finset.mem_erase]
        exact ⟨fun heq ↦ hz.2 (heq ▸ hw_mem_B), hz.1⟩
      have hcard_er : ((weakNeighbors D y).erase w).card = (weakNeighbors D y).card - 1 :=
        Finset.card_erase_of_mem hw_mem_N
      have hle_2r := card_weakNeighbors_le hreg y
      calc
        (weakNeighbors D y \ B (k' + 1)).card ≤ ((weakNeighbors D y).erase w).card :=
          Finset.card_le_card hsub_erase
        _ = (weakNeighbors D y).card - 1 := hcard_er
        _ ≤ 2 * r - 1 := Nat.sub_le_sub_right hle_2r 1
    calc
      (S (k + 1)).card ≤ ((S k).biUnion (fun y ↦ weakNeighbors D y \ B k)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ y ∈ S k, (weakNeighbors D y \ B k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S k, (2 * r - 1) := Finset.sum_le_sum hfiber
      _ = (S k).card * (2 * r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hS2_card : (S 2).card ≤ 2 * r * (2 * r - 1) :=
    le_trans (hS_step 1 le_rfl) (Nat.mul_le_mul_right _ hS1_card)
  have hS3_card : (S 3).card ≤ 2 * r * (2 * r - 1) ^ 2 := by
    calc
      (S 3).card ≤ (S 2).card * (2 * r - 1) := hS_step 2 (by decide)
      _ ≤ (2 * r * (2 * r - 1)) * (2 * r - 1) := Nat.mul_le_mul_right _ hS2_card
      _ = 2 * r * (2 * r - 1) ^ 2 := by ring
  have hB1 : (B 1).card ≤ 1 + 2 * r := by
    rw [hB_split 0, Finset.card_union_of_disjoint (hdisj_BS 0), hB0, Finset.card_singleton]
    exact Nat.add_le_add_left hS1_card 1
  have hB2 : (B 2).card ≤ 1 + 2 * r + 2 * r * (2 * r - 1) := by
    rw [hB_split 1, Finset.card_union_of_disjoint (hdisj_BS 1)]
    exact Nat.add_le_add hB1 hS2_card
  rw [show (closedWeakBall D x 3).card = (B 3).card from rfl,
    hB_split 2, Finset.card_union_of_disjoint (hdisj_BS 2)]
  exact Nat.add_le_add hB2 hS3_card

/-- Greedy packing of `m` vertices at pairwise weak distance `≥ 4` whenever `|V| > (m - 1) * B`
and every closed weak `3`-ball has cardinality at most `B`. -/
theorem exists_inj_four_le_weakEdist [Fintype V] (D : Digraph V) (B : ℕ)
    (hB : ∀ x : V, (closedWeakBall D x 3).card ≤ B) :
    ∀ (m : ℕ), 1 ≤ m → (m - 1) * B < Fintype.card V →
      ∃ f : Fin m ↪ V, ∀ i j : Fin m, i ≠ j → 4 ≤ weakEdist D (f i) (f j)
  | 0, hm, _ => absurd hm (by decide)
  | 1, _, hcard => by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v₀ : V := Classical.arbitrary V
    refine ⟨⟨fun _ ↦ v₀, fun i j _ ↦ Subsingleton.elim i j⟩, ?_⟩
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  | m + 2, _, hcard => by
    classical
    have hcard_prev : (m + 1 - 1) * B < Fintype.card V := by
      rw [Nat.add_sub_cancel]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right B (Nat.le_succ m)) hcard
    obtain ⟨f, hf⟩ := exists_inj_four_le_weakEdist D B hB (m + 1) (by omega) hcard_prev
    let covered : Finset V :=
      Finset.univ.biUnion (fun i : Fin (m + 1) ↦ closedWeakBall D (f i) 3)
    have hcov_lt : covered.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      calc
        covered.card ≤ ∑ i : Fin (m + 1), (closedWeakBall D (f i) 3).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin (m + 1), B := Finset.sum_le_sum fun i _ ↦ hB (f i)
        _ = (m + 1) * B := by simp
        _ < Fintype.card V := hcard
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_lt
    have hw_dist : ∀ i : Fin (m + 1), 4 ≤ weakEdist D (f i) w := by
      intro i
      have hnot_ball : w ∉ closedWeakBall D (f i) 3 := fun hmem ↦
        hw_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
      simp only [closedWeakBall, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_ball
      cases hval : weakEdist D (f i) w with
      | top => exact le_top
      | coe d =>
        rw [hval] at hnot_ball
        norm_cast at hnot_ball ⊢
        omega
    let gFun : Fin (m + 2) → V := Fin.snoc f w
    have hg_inj : Function.Injective gFun := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          exfalso
          simp only [gFun, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact ne_of_four_le_weakEdist (hw_dist j') hij.symm
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          exfalso
          simp only [gFun, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact ne_of_four_le_weakEdist (hw_dist i') hij
        | cast j' =>
          simp only [gFun, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (f.injective hij)
    refine ⟨⟨gFun, hg_inj⟩, fun i j hij ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' =>
        simp only [Function.Embedding.coeFn_mk, gFun, Fin.snoc_last, Fin.snoc_castSucc]
        rw [weakEdist_comm]
        exact hw_dist j'
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Function.Embedding.coeFn_mk, gFun, Fin.snoc_last, Fin.snoc_castSucc]
        exact hw_dist i'
      | cast j' =>
        simp only [Function.Embedding.coeFn_mk, gFun, Fin.snoc_castSucc]
        exact hf i' j' (fun h ↦ hij (congrArg Fin.castSucc h))

/-- In a nonempty `r`-regular digraph `D`, `minMaxDegree D = r`. -/
theorem IsRegularOfDegree.minMaxDegree_eq [Fintype V] [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) : minMaxDegree D = r := by
  have hmax_out : maxOutDegree D = r := by
    rw [maxOutDegree_def]
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro v _; exact (hreg.outDegree_eq v).le
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      exact (hreg.outDegree_eq v₀).symm.trans_le (Finset.le_sup (Finset.mem_univ v₀))
  have hmax_in : maxInDegree D = r := by
    rw [maxInDegree_def]
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro v _; exact (hreg.inDegree_eq v).le
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      exact (hreg.inDegree_eq v₀).symm.trans_le (Finset.le_sup (Finset.mem_univ v₀))
  rw [minMaxDegree_def, hmax_out, hmax_in, min_self]

/-- **Theorem 15a (general regular digraphs)**: Every `r`-regular loopless
digraph `D` with `r ≥ 2` and `|V(D)| ≥ 8 r³ (2r + 1)` satisfies `dib(D) = r + 1`. -/
theorem IsRegularOfDegree.dib_eq_add_one [Fintype V] {D : Digraph V} {r : ℕ}
    (hD : D.IsLoopless) (hreg : D.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hcard : 8 * r ^ 3 * (2 * r + 1) ≤ Fintype.card V) :
    dib D = r + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by
    have : 0 < 8 * r ^ 3 * (2 * r + 1) := by positivity
    omega)
  have hΔ : minMaxDegree D = r := IsRegularOfDegree.minMaxDegree_eq hreg
  let B : ℕ := 1 + 2 * r + 2 * r * (2 * r - 1) + 2 * r * (2 * r - 1) ^ 2
  have hB_lt_cube : B < 8 * r ^ 3 := by
    let t := 2 * r - 1
    have ht : 3 ≤ t := by omega
    have h2r : 2 * r = t + 1 := by omega
    have hB_eq : B = 1 + (t + 1) + (t + 1) * t + (t + 1) * t ^ 2 := by
      dsimp only [B, t]; rw [h2r]; simp
    have h8r_eq : 8 * r ^ 3 = (t + 1) ^ 3 := by
      calc
        8 * r ^ 3 = (2 * r) ^ 3 := by ring
        _ = (t + 1) ^ 3 := by rw [h2r]
    rw [hB_eq, h8r_eq]
    nlinarith [sq_nonneg t]
  have hB_lt : (2 * (r + 1) - 1) * B < 8 * r ^ 3 * (2 * r + 1) := by
    have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [hsub, mul_comm (8 * r ^ 3)]
    exact Nat.mul_lt_mul_of_pos_left hB_lt_cube (by omega)
  obtain ⟨f, hf⟩ := exists_inj_four_le_weakEdist D B
    (card_closedWeakBall_three_le hreg) (2 * (r + 1)) (by omega)
    (lt_of_lt_of_le hB_lt hcard)
  let u : Fin (minMaxDegree D + 1) ↪ V :=
    ⟨fun i ↦ f ⟨i.1, by omega⟩, fun i j h ↦ by
      have := f.injective h
      exact Fin.ext (by simpa [Fin.ext_iff] using this)⟩
  let v : Fin (minMaxDegree D + 1) ↪ V :=
    ⟨fun i ↦ f ⟨(r + 1) + i.1, by omega⟩, fun i j h ↦ by
      have := f.injective h
      have hval : (r + 1) + i.1 = (r + 1) + j.1 := by simpa [Fin.ext_iff] using this
      exact Fin.ext (by omega)⟩
  have hdisj : Disjoint (Set.range u) (Set.range v) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, heq⟩
    have hij := f.injective heq
    have hval : (r + 1) + j.1 = i.1 := by simpa [Fin.ext_iff] using hij
    omega
  rw [← hΔ]
  refine dib_eq_minMaxDegree_add_one_of_disjoint_bases hD u v hdisj
    (fun i ↦ (hreg.outDegree_eq _).trans hΔ.symm)
    (fun i ↦ (hreg.inDegree_eq _).trans hΔ.symm) ?_
  intro x hx y hy hne
  have hex_idx : ∀ z ∈ Set.range u ∪ Set.range v, ∃ idx : Fin (2 * (r + 1)), f idx = z := by
    intro z hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨⟨i.1, by omega⟩, rfl⟩
    · exact ⟨⟨(r + 1) + i.1, by omega⟩, rfl⟩
  obtain ⟨ix, rfl⟩ := hex_idx x hx
  obtain ⟨iy, rfl⟩ := hex_idx y hy
  exact hf ix iy (fun h ↦ hne (congrArg f h))

/-- **Theorem 15b (oriented regular digraphs)**: Every oriented `r`-regular
digraph `D` with `r ≥ 2` and `|V(D)| ≥ 8 r⁴` satisfies `dib(D) = r + 1`. -/
theorem IsRegularOfDegree.dib_eq_add_one_of_isOriented [Fintype V] {D : Digraph V} {r : ℕ}
    (hD : D.IsOriented) (hreg : D.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hcard : 8 * r ^ 4 ≤ Fintype.card V) :
    dib D = r + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by
    have : 0 < 8 * r ^ 4 := by positivity
    omega)
  have hΔ : minMaxDegree D = r := IsRegularOfDegree.minMaxDegree_eq hreg
  let B : ℕ := 1 + 2 * r + 2 * r * (2 * r - 1) + 2 * r * (2 * r - 1) ^ 2
  have hB_lt_cube : B < 8 * r ^ 3 := by
    let t := 2 * r - 1
    have ht : 3 ≤ t := by omega
    have h2r : 2 * r = t + 1 := by omega
    have hB_eq : B = 1 + (t + 1) + (t + 1) * t + (t + 1) * t ^ 2 := by
      dsimp only [B, t]; rw [h2r]; simp
    have h8r_eq : 8 * r ^ 3 = (t + 1) ^ 3 := by
      calc
        8 * r ^ 3 = (2 * r) ^ 3 := by ring
        _ = (t + 1) ^ 3 := by rw [h2r]
    rw [hB_eq, h8r_eq]
    nlinarith [sq_nonneg t]
  have hB_lt : ((r + 1) - 1) * B < 8 * r ^ 4 := by
    have hsub : (r + 1) - 1 = r := by omega
    rw [hsub]
    calc
      r * B < r * (8 * r ^ 3) := Nat.mul_lt_mul_of_pos_left hB_lt_cube (by omega)
      _ = 8 * r ^ 4 := by ring
  obtain ⟨f, hf⟩ := exists_inj_four_le_weakEdist D B
    (card_closedWeakBall_three_le hreg) (r + 1) (by omega)
    (lt_of_lt_of_le hB_lt hcard)
  let u : Fin (minMaxDegree D + 1) ↪ V :=
    ⟨fun i ↦ f ⟨i.1, by omega⟩, fun i j h ↦ by
      have := f.injective h
      exact Fin.ext (by simpa [Fin.ext_iff] using this)⟩
  rw [← hΔ]
  refine IsOriented.dib_eq_minMaxDegree_add_one_of_bases hD u u
    (fun i ↦ (hreg.outDegree_eq _).trans hΔ.symm)
    (fun i ↦ (hreg.inDegree_eq _).trans hΔ.symm) ?_
  intro x hx y hy hne
  rw [Set.union_self] at hx hy
  obtain ⟨ix, rfl⟩ := hx
  obtain ⟨iy, rfl⟩ := hy
  have hne' : (⟨ix.1, by omega⟩ : Fin (r + 1)) ≠ ⟨iy.1, by omega⟩ := fun h ↦
    hne (congrArg u (Fin.ext (by simpa [Fin.ext_iff] using h)))
  exact hf ⟨ix.1, by omega⟩ ⟨iy.1, by omega⟩ hne'

end Theorem15

end Papers.arxiv_2411_14248
