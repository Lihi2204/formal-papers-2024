module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Papers.arxiv_2412_07805.DiscreteMorseTheory
public import Papers.arxiv_2412_07805.ReducedVietorisRips

/-!
# Section 3 (Part I): Apparent-Pair Matchings and the Reduced Vietoris-Rips Matching

This module formalizes the first half of Section 3 (`arxiv_copy.tex` lines 757–795):
- Lemma 3.1 (`apparentPairMatching`, `apparentPairMatching_isAcyclic`,
  `apparentPairsVR_isAcyclic`),
- Lemma 3.2 (`isLatestProperFace_insert_of_mem_lune`, `HasDistinctEdgeDiameters`,
  `NoEqualDiamCofaceTie`, `lune_apparent_pair`,
  `lune_apparent_pair_of_hasDistinctEdgeDiameters`),
- Definition 3.3 (`reducedMatching`, `reducedMatching_isAcyclic`),
- Lemma 3.4 (`reducedMatching_respectsFiltration`).
-/

public section

namespace Papers.arxiv_2412_07805

open Finset

/-- Combinatorial apparent-pair relation on indices `(i, j)` in a simplex-wise filtration `F`. -/
@[expose] def IsCombinatorialApparentPair {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (i j : Fin m) : Prop :=
  IsLatestProperFace F i j ∧ IsEarliestProperCoface F i j

theorem combinatorialApparentPair_unique_right {X : Type*} [DecidableEq X] {m : ℕ}
    {F : SimplexWiseFiltration X m} {i j₁ j₂ : Fin m}
    (h₁ : IsCombinatorialApparentPair F i j₁) (h₂ : IsCombinatorialApparentPair F i j₂) :
    j₁ = j₂ :=
  le_antisymm (h₁.2.2 j₂ h₂.2.1) (h₂.2.2 j₁ h₁.2.1)

theorem combinatorialApparentPair_unique_left {X : Type*} [DecidableEq X] {m : ℕ}
    {F : SimplexWiseFiltration X m} {i₁ i₂ j : Fin m}
    (h₁ : IsCombinatorialApparentPair F i₁ j) (h₂ : IsCombinatorialApparentPair F i₂ j) :
    i₁ = i₂ :=
  le_antisymm (h₂.1.2 i₁ h₁.1.1) (h₁.1.2 i₂ h₂.1.1)

/-- No simplex in a simplex-wise filtration can simultaneously be the death coface of one apparent
pair `(i', k)` and the birth face of another apparent pair `(k, j)`. -/
theorem combinatorialApparentPair_disjoint_roles {X : Type*} [DecidableEq X] {m : ℕ}
    {F : SimplexWiseFiltration X m} {i' k j : Fin m}
    (h₁ : IsCombinatorialApparentPair F i' k) (h₂ : IsCombinatorialApparentPair F k j) :
    False := by
  have hc₁ : (F.simplex k).card = (F.simplex i').card + 1 :=
    card_eq_add_one_of_isLatestProperFace F h₁.1
  have hc₂ : (F.simplex j).card = (F.simplex k).card + 1 :=
    card_eq_add_one_of_isLatestProperFace F h₂.1
  have hs₁ : (F.simplex k \ F.simplex i').card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h₁.1.1.subset, hc₁]
    omega
  have hs₂ : (F.simplex j \ F.simplex k).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h₂.1.1.subset, hc₂]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs₁
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs₂
  have hu_mem : u ∈ F.simplex k \ F.simplex i' := hu ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ F.simplex j \ F.simplex k := hv ▸ Finset.mem_singleton_self v
  have hu_k : u ∈ F.simplex k := (Finset.mem_sdiff.mp hu_mem).1
  have hu_ni : u ∉ F.simplex i' := (Finset.mem_sdiff.mp hu_mem).2
  have hv_j : v ∈ F.simplex j := (Finset.mem_sdiff.mp hv_mem).1
  have hv_nk : v ∉ F.simplex k := (Finset.mem_sdiff.mp hv_mem).2
  have huv : u ≠ v := fun heq => hv_nk (heq ▸ hu_k)
  let τ' : Finset X := insert v (F.simplex i')
  have hτ'_ssub_j : τ' ⊂ F.simplex j := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset hv_j (Subset.trans h₁.1.1.subset h₂.1.1.subset), fun heq => ?_⟩
    have hu_in : u ∈ τ' := heq ▸ h₂.1.1.subset hu_k
    rcases Finset.mem_insert.mp hu_in with rfl | hui
    · exact huv rfl
    · exact hu_ni hui
  have hτ'_mem : τ' ∈ F.complex j.castSucc :=
    F.proper_face_mem_castSucc j hτ'_ssub_j (Finset.insert_nonempty v _)
  obtain ⟨r, _, hr_eq⟩ := (F.mem_complex_iff j.castSucc τ').mp hτ'_mem
  have hr_le_k : r ≤ k := h₂.1.2 r (hr_eq ▸ hτ'_ssub_j)
  have hr_ne_k : r ≠ k := by
    intro heq
    subst heq
    have hv_in : v ∈ F.simplex r := hr_eq ▸ Finset.mem_insert_self v _
    exact hv_nk hv_in
  have hr_lt_k : r < k := lt_of_le_of_ne hr_le_k hr_ne_k
  have hi'_ssub_r : F.simplex i' ⊂ F.simplex r := by
    rw [hr_eq, Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_insert v _, fun heq => ?_⟩
    have hv_in_i : v ∈ F.simplex i' := heq ▸ Finset.mem_insert_self v _
    exact hv_nk (h₁.1.1.subset hv_in_i)
  exact Nat.not_le_of_gt hr_lt_k (h₁.2.2 r hi'_ssub_r)

/-- Pairing involution sending each simplex in an apparent pair of `F` to its partner. -/
noncomputable def apparentPairFn {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (s : Finset X) : Finset X := by
  classical
  exact
    if h₁ : ∃ i j : Fin m, F.simplex i = s ∧ IsCombinatorialApparentPair F i j then
      F.simplex (Classical.choose (Classical.choose_spec h₁))
    else if h₂ : ∃ i j : Fin m, F.simplex j = s ∧ IsCombinatorialApparentPair F i j then
      F.simplex (Classical.choose h₂)
    else s

theorem apparentPairFn_of_birth {X : Type*} [DecidableEq X] {m : ℕ}
    {F : SimplexWiseFiltration X m} {i j : Fin m}
    (hap : IsCombinatorialApparentPair F i j) :
    apparentPairFn F (F.simplex i) = F.simplex j := by
  classical
  have h₁ : ∃ i' j' : Fin m, F.simplex i' = F.simplex i ∧ IsCombinatorialApparentPair F i' j' :=
    ⟨i, j, rfl, hap⟩
  unfold apparentPairFn
  simp only [h₁, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec h₁)
  obtain ⟨j', hj'_eq⟩ : ∃ j', Classical.choose (Classical.choose_spec h₁) = j' := ⟨_, rfl⟩
  rw [hj'_eq] at hspec ⊢
  have hi_eq : Classical.choose h₁ = i := F.simplex_injective hspec.1
  have hap' := hspec.2
  rw [hi_eq] at hap'
  rw [combinatorialApparentPair_unique_right hap' hap]

theorem apparentPairFn_of_death {X : Type*} [DecidableEq X] {m : ℕ}
    {F : SimplexWiseFiltration X m} {i j : Fin m}
    (hap : IsCombinatorialApparentPair F i j) :
    apparentPairFn F (F.simplex j) = F.simplex i := by
  classical
  have hno₁ :
      ¬ ∃ i' j' : Fin m, F.simplex i' = F.simplex j ∧ IsCombinatorialApparentPair F i' j' := by
    rintro ⟨i', j', hi'j, hap'⟩
    have hij_eq : i' = j := F.simplex_injective hi'j
    subst hij_eq
    exact combinatorialApparentPair_disjoint_roles hap hap'
  have h₂ : ∃ i' j' : Fin m, F.simplex j' = F.simplex j ∧ IsCombinatorialApparentPair F i' j' :=
    ⟨i, j, rfl, hap⟩
  unfold apparentPairFn
  simp only [hno₁, h₂, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec h₂)
  have hj_eq : Classical.choose (Classical.choose_spec h₂) = j := F.simplex_injective hspec.1
  have hap' := hspec.2
  rw [hj_eq] at hap'
  rw [combinatorialApparentPair_unique_left hap' hap]

/-- Matched simplex set of `apparentPairMatching F`. -/
noncomputable def apparentMatchedSet {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) : Finset (Finset X) := by
  classical
  exact (allSimplices (F.complex (Fin.last m))).filter fun s =>
    (∃ i j : Fin m, F.simplex i = s ∧ IsCombinatorialApparentPair F i j) ∨
      (∃ i j : Fin m, F.simplex j = s ∧ IsCombinatorialApparentPair F i j)

@[simp]
theorem mem_apparentMatchedSet_iff {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) {s : Finset X} :
    s ∈ apparentMatchedSet F ↔
      s ∈ F.complex (Fin.last m) ∧
        ((∃ i j : Fin m, F.simplex i = s ∧ IsCombinatorialApparentPair F i j) ∨
          (∃ i j : Fin m, F.simplex j = s ∧ IsCombinatorialApparentPair F i j)) := by
  unfold apparentMatchedSet
  simp

/-- Partial matching on `F.complex (Fin.last m)` formed by all apparent pairs of `F`. -/
noncomputable def apparentPairMatching {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) :
    PartialMatching (F.complex (Fin.last m)) where
  matched := apparentMatchedSet F
  pair := apparentPairFn F
  matched_mem _ hσ := ((mem_apparentMatchedSet_iff F).mp hσ).1
  pair_mem σ hσ := by
    rw [mem_apparentMatchedSet_iff] at hσ ⊢
    rcases hσ.2 with ⟨i, j, rfl, hap⟩ | ⟨i, j, rfl, hap⟩
    · rw [apparentPairFn_of_birth hap]
      exact ⟨(F.mem_complex_iff (Fin.last m) _).mpr ⟨j, Fin.le_last _, rfl⟩,
        Or.inr ⟨i, j, rfl, hap⟩⟩
    · rw [apparentPairFn_of_death hap]
      exact ⟨(F.mem_complex_iff (Fin.last m) _).mpr ⟨i, Fin.le_last _, rfl⟩,
        Or.inl ⟨i, j, rfl, hap⟩⟩
  pair_involutive σ hσ := by
    rcases ((mem_apparentMatchedSet_iff F).mp hσ).2 with ⟨i, j, rfl, hap⟩ | ⟨i, j, rfl, hap⟩
    · rw [apparentPairFn_of_birth hap, apparentPairFn_of_death hap]
    · rw [apparentPairFn_of_death hap, apparentPairFn_of_birth hap]
  pair_covers σ hσ := by
    rcases ((mem_apparentMatchedSet_iff F).mp hσ).2 with ⟨i, j, rfl, hap⟩ | ⟨i, j, rfl, hap⟩
    · left
      rw [apparentPairFn_of_birth hap]
      exact ⟨hap.1.1, card_eq_add_one_of_isLatestProperFace F hap.1⟩
    · right
      rw [apparentPairFn_of_death hap]
      exact ⟨hap.1.1, card_eq_add_one_of_isLatestProperFace F hap.1⟩

/-- The apparent pairs of any simplex-wise filtration `F` form an acyclic partial matching. -/
theorem apparentPairMatching_isAcyclic {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) :
    IsAcyclicMatching (apparentPairMatching F) := by
  rintro ⟨cyc, hlen, hnodup, hmem, hstep⟩
  let μ := apparentPairMatching F
  have hpair_spec :
      ∀ σ ∈ cyc, ∃ i j : Fin m,
        F.simplex j = σ ∧ F.simplex i = μ.pair σ ∧ IsCombinatorialApparentPair F i j := by
    intro σ hσ
    obtain ⟨hm, hcov⟩ := hmem σ hσ
    rcases ((mem_apparentMatchedSet_iff F).mp hm).2 with ⟨i, j, rfl, hap⟩ | ⟨i, j, rfl, hap⟩
    · exfalso
      change SimplicialCovers (apparentPairFn F (F.simplex i)) (F.simplex i) at hcov
      rw [apparentPairFn_of_birth hap] at hcov
      have hc₁ := card_eq_add_one_of_isLatestProperFace F hap.1
      have hc₂ := hcov.2
      omega
    · refine ⟨i, j, rfl, ?_, hap⟩
      exact (apparentPairFn_of_death hap).symm
  let idxOf : Fin cyc.length → Fin m := fun r =>
    Classical.choose (hpair_spec (cyc.get r) (List.get_mem cyc r))
  have hlt_step :
      ∀ r : Fin cyc.length,
        idxOf r < idxOf ⟨(r.1 + 1) % cyc.length, Nat.mod_lt _ r.pos⟩ := by
    intro r
    let r' : Fin cyc.length := ⟨(r.1 + 1) % cyc.length, Nat.mod_lt _ r.pos⟩
    obtain ⟨j_r, hj_r, hi_r, hap_r⟩ :=
      Classical.choose_spec (hpair_spec (cyc.get r) (List.get_mem cyc r))
    obtain ⟨j_r', hj_r', hi_r', hap_r'⟩ :=
      Classical.choose_spec (hpair_spec (cyc.get r') (List.get_mem cyc r'))
    have hcov_step := hstep r
    rw [← hi_r, ← hj_r'] at hcov_step
    have hle : idxOf r ≤ idxOf r' := hap_r'.1.2 (idxOf r) hcov_step.1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hpair_eq : μ.pair (cyc.get r) = μ.pair (cyc.get r') := by
      rw [← hi_r, ← hi_r']
      exact congrArg F.simplex heq
    have hm_r := (hmem _ (List.get_mem cyc r)).1
    have hm_r' := (hmem _ (List.get_mem cyc r')).1
    have hget_eq : cyc.get r = cyc.get r' := by
      rw [← μ.pair_involutive hm_r, ← μ.pair_involutive hm_r', hpair_eq]
    have hr_eq : r = r' := (List.nodup_iff_injective_get.mp hnodup) hget_eq
    have hval_eq : r.1 = (r.1 + 1) % cyc.length := congrArg Fin.val hr_eq
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt r.2) with hlt_len | heq_len
    · rw [Nat.mod_eq_of_lt (by omega)] at hval_eq
      omega
    · have hsum : r.1 + 1 = cyc.length := by omega
      rw [hsum, Nat.mod_self] at hval_eq
      omega
  have hall_lt : ∀ k : ℕ, (hk : k < cyc.length) → idxOf ⟨0, by omega⟩ ≤ idxOf ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact le_rfl
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hst := hlt_step ⟨n, by omega⟩
      have hmod : (n + 1) % cyc.length = n + 1 := Nat.mod_eq_of_lt hn
      have hfin :
          (⟨(n + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ : Fin cyc.length) = ⟨n + 1, hn⟩ :=
        Fin.ext hmod
      rw [hfin] at hst
      exact le_trans hprev (le_of_lt hst)
  have hlast_lt := hlt_step ⟨cyc.length - 1, by omega⟩
  have hmod_last : (cyc.length - 1 + 1) % cyc.length = 0 := by
    have hsum : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hsum, Nat.mod_self]
  have hfin0 :
      (⟨(cyc.length - 1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ : Fin cyc.length) =
        ⟨0, by omega⟩ :=
    Fin.ext hmod_last
  rw [hfin0] at hlast_lt
  exact lt_irrefl _ (lt_of_le_of_lt (hall_lt (cyc.length - 1) (by omega)) hlast_lt)

/-- **Lemma 3.1** (`\label{apparent-pair-lemma}`, `arxiv_copy.tex` lines 763–765):
The apparent pairs of the simplex-wise refinement of the Vietoris-Rips filtration form an acyclic
partial matching. -/
theorem apparentPairsVR_isAcyclic {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    IsAcyclicMatching (apparentPairMatching (simplexWiseVietorisRipsFiltration X ψ)) :=
  apparentPairMatching_isAcyclic (simplexWiseVietorisRipsFiltration X ψ)

/-- Index of any nonempty simplex `σ` in `simplexWiseVietorisRipsFiltration X ψ`. -/
noncomputable def vrIndexOf {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) (hσ : σ.Nonempty) :
    Fin (vrSimplexCount X) :=
  (vrSortedSimplex ψ).symm ⟨σ, hσ⟩

@[simp]
theorem simplex_vrIndexOf {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) (hσ : σ.Nonempty) :
    (simplexWiseVietorisRipsFiltration X ψ).simplex (vrIndexOf ψ σ hσ) = σ := by
  rw [simplexWiseVietorisRipsFiltration_simplex]
  unfold vrIndexOf
  rw [(vrSortedSimplex ψ).apply_symm_apply]

/-- Unconditional latest-face half of **Lemma 3.2**: for any nonempty simplex `τ` and any
`x ∈ lune(τ)`, `τ` is the proper face of `insert x τ` that appears latest in the simplex-wise
Vietoris-Rips filtration. -/
theorem isLatestProperFace_insert_of_mem_lune {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {τ : Finset X} (hτ : τ.Nonempty)
    {x : X} (hx : x ∈ lune ψ τ) :
    IsLatestProperFace (simplexWiseVietorisRipsFiltration X ψ)
      (vrIndexOf ψ τ hτ) (vrIndexOf ψ (insert x τ) (Finset.insert_nonempty x τ)) := by
  have hx_not_τ : x ∉ τ := notMem_of_mem_lune ψ hx
  refine ⟨?_, ?_⟩
  · rw [simplex_vrIndexOf, simplex_vrIndexOf, Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_insert x τ, fun heq => hx_not_τ (heq ▸ Finset.mem_insert_self x τ)⟩
  · intro k hk
    rw [simplex_vrIndexOf] at hk
    let η := (simplexWiseVietorisRipsFiltration X ψ).simplex k
    have hη_ne : η.Nonempty := (simplexWiseVietorisRipsFiltration X ψ).simplex_nonempty k
    by_cases hητ : η = τ
    · have hk_eq : k = vrIndexOf ψ τ hτ := by
        apply (simplexWiseVietorisRipsFiltration X ψ).simplex_injective
        rw [simplex_vrIndexOf]
        exact hητ
      exact le_of_eq hk_eq
    · refine le_of_lt ((vrSortedSimplex_lt_iff ψ k (vrIndexOf ψ τ hτ)).mpr ?_)
      have hval_k : (vrSortedSimplex ψ k).val = η := rfl
      have hval_τ : (vrSortedSimplex ψ (vrIndexOf ψ τ hτ)).val = τ :=
        simplex_vrIndexOf ψ τ hτ
      rw [hval_k, hval_τ]
      by_cases hsub_τ : η ⊆ τ
      · exact simplexLT_of_ssubset ψ hη_ne (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_τ, hητ⟩)
      · have hx_in_η : x ∈ η := by
          by_contra hnx
          apply hsub_τ
          intro u hu
          rcases Finset.mem_insert.mp (hk.subset hu) with rfl | huτ
          · exact False.elim (hnx hu)
          · exact huτ
        have hex_y : ∃ y ∈ τ, y ∉ η := by
          by_contra hall
          have hτ_sub_η : τ ⊆ η := by
            intro y hy
            by_contra hny
            exact hall ⟨y, hy, hny⟩
          have hins_sub : insert x τ ⊆ η := Finset.insert_subset hx_in_η hτ_sub_η
          exact hk.ne (Finset.Subset.antisymm hk.subset hins_sub)
        obtain ⟨y, hyτ, hy_nη⟩ := hex_y
        have hη_sub_er : η ⊆ insert x (τ.erase y) := by
          intro u hu
          rcases Finset.mem_insert.mp (hk.subset hu) with rfl | huτ
          · exact Finset.mem_insert_self u _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun heq => hy_nη (heq ▸ hu), huτ⟩)
        have hlune_y := (mem_lune_iff ψ).mp hx y hyτ
        rcases eq_or_ne η (insert x (τ.erase y)) with heq_er | hne_er
        · rwa [heq_er]
        · exact simplexLT_trans ψ hη_ne (Finset.insert_nonempty x _) hτ
            (simplexLT_of_ssubset ψ hη_ne
              (Finset.ssubset_iff_subset_ne.mpr ⟨hη_sub_er, hne_er⟩))
            hlune_y

/-- Earliest point (minimizing `ψ`) in any nonempty `Finset X`. -/
noncomputable def earliestPoint {X : Type*} [Fintype X]
    (ψ : X ≃ Fin (Fintype.card X)) (S : Finset X) (hS : S.Nonempty) : X :=
  ψ.symm ((S.image ψ).min' (hS.image ψ))

theorem earliestPoint_mem {X : Type*} [Fintype X]
    (ψ : X ≃ Fin (Fintype.card X)) (S : Finset X) (hS : S.Nonempty) :
    earliestPoint ψ S hS ∈ S := by
  unfold earliestPoint
  obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image ψ) (hS.image ψ))
  have hval : ψ.symm ((S.image ψ).min' (hS.image ψ)) = u := by
    rw [← hu_eq, ψ.symm_apply_apply]
  rwa [hval]

theorem earliestPoint_le {X : Type*} [Fintype X]
    (ψ : X ≃ Fin (Fintype.card X)) (S : Finset X) (hS : S.Nonempty) {z : X} (hz : z ∈ S) :
    ψ (earliestPoint ψ S hS) ≤ ψ z := by
  unfold earliestPoint
  rw [ψ.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem ψ hz)

/-- Distinctness of positive edge diameters (standard genericity condition for Vietoris-Rips point
clouds, needed for the earliest-coface direction of Lemma 3.2; see `Counterexamples.lean`). -/
@[expose] def HasDistinctEdgeDiameters (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ⦃e₁ e₂ : Finset X⦄, e₁.card = 2 → e₂.card = 2 → simplexDiam e₁ = simplexDiam e₂ → e₁ = e₂

/-- Concrete producer: a `1`-point metric space vacuously has distinct edge diameters. -/
theorem hasDistinctEdgeDiameters_unit : HasDistinctEdgeDiameters Unit := by
  intro e₁ _ h₁ _ _
  have hle : e₁.card ≤ Fintype.card Unit := Finset.card_le_univ e₁
  simp at hle
  omega

/-- Local equal-diameter coface tie-avoidance at a simplex `τ`: for every vertex `z ∉ τ` whose
coface `insert z τ` has the same diameter as `τ`, every new edge `{z, w}` (`w ∈ τ`) has strictly
smaller distance than `simplexDiam τ`. Strictly weaker than global `HasDistinctEdgeDiameters X`
(allowing symmetric metric spaces such as `Square4`). -/
@[expose] def NoEqualDiamCofaceTie {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    (τ : Finset X) : Prop :=
  ∀ z ∉ τ, simplexDiam (insert z τ) = simplexDiam τ → ∀ w ∈ τ, dist z w < simplexDiam τ

/-- Global distinctness of edge diameters implies the local `NoEqualDiamCofaceTie` condition for
every simplex `τ` with at least two vertices. -/
theorem hasDistinctEdgeDiameters_imp_noEqualDiamCofaceTie {X : Type*} [DecidableEq X]
    [PseudoMetricSpace X] {τ : Finset X} (hdist : HasDistinctEdgeDiameters X)
    (hcard : 2 ≤ τ.card) :
    NoEqualDiamCofaceTie τ := by
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hdist_uv⟩ := exists_mem_dist_eq_simplexDiam hcard
  have he₀_card : ({u₀, v₀} : Finset X).card = 2 := Finset.card_pair huv₀
  have he₀_diam : simplexDiam ({u₀, v₀} : Finset X) = simplexDiam τ := by
    rw [simplexDiam_pair, hdist_uv]
  intro z hz hdiam_z w hw
  have hle : dist z w ≤ simplexDiam τ := by
    rw [← hdiam_z]
    exact dist_le_simplexDiam_of_mem (Finset.mem_insert_self z τ) (Finset.mem_insert_of_mem hw)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hzw : z ≠ w := fun h => hz (h.symm ▸ hw)
  have hzw_card : ({z, w} : Finset X).card = 2 := Finset.card_pair hzw
  have hzw_diam : simplexDiam ({z, w} : Finset X) = simplexDiam ({u₀, v₀} : Finset X) := by
    rw [simplexDiam_pair, heq, he₀_diam]
  have heq_edge : ({z, w} : Finset X) = {u₀, v₀} := hdist hzw_card he₀_card hzw_diam
  have hz_in : z ∈ ({u₀, v₀} : Finset X) := heq_edge ▸ Finset.mem_insert_self z {w}
  rcases Finset.mem_insert.mp hz_in with rfl | hzv
  · exact hz hu₀
  · rw [Finset.mem_singleton.mp hzv] at hz
    exact hz hv₀

/-- **Lemma 3.2** (`\label{lune-apparent-pair}`, `arxiv_copy.tex` lines 769–776):
In a finite pseudo-metric space `X`, for any `q`-simplex `τ` (`q ≥ 1`) satisfying the local
equal-diameter coface tie-avoidance condition `NoEqualDiamCofaceTie τ.1` with `lune(τ) ≠ ∅` and
`x ∈ lune(τ)` minimizing `0`-simplex filtration order, `(τ, ⟨x τ⟩)` is a degree-`q` apparent pair
of `simplexWiseVietorisRipsFiltration X ψ`. -/
theorem lune_apparent_pair {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (τ : Simplex X q) (htie : NoEqualDiamCofaceTie τ.1) (hlune : (lune ψ τ.1).Nonempty) :
    IsApparentPair (simplexWiseVietorisRipsFiltration X ψ) q
      (vrIndexOf ψ τ.1 τ.nonempty)
      (vrIndexOf ψ (insert (earliestPoint ψ (lune ψ τ.1) hlune) τ.1)
        (Finset.insert_nonempty (earliestPoint ψ (lune ψ τ.1) hlune) τ.1)) := by
  let x := earliestPoint ψ (lune ψ τ.1) hlune
  have hx_lune : x ∈ lune ψ τ.1 := earliestPoint_mem ψ (lune ψ τ.1) hlune
  have hx_not_τ : x ∉ τ.1 := notMem_of_mem_lune ψ hx_lune
  have hcard2 : 2 ≤ τ.1.card := by
    rw [τ.2]
    omega
  let F := simplexWiseVietorisRipsFiltration X ψ
  let i_τ := vrIndexOf ψ τ.1 τ.nonempty
  let j_x := vrIndexOf ψ (insert x τ.1) (Finset.insert_nonempty x τ.1)
  have hcard_i : (F.simplex i_τ).card = q + 1 := by
    rw [simplex_vrIndexOf]
    exact τ.2
  rw [isApparentPair_iff_latestFace_earliestCoface F hcard_i]
  have hlat := isLatestProperFace_insert_of_mem_lune ψ τ.nonempty hx_lune
  refine ⟨hlat, ?_⟩
  refine ⟨hlat.1, ?_⟩
  intro k hk
  rw [simplex_vrIndexOf] at hk
  let ν := F.simplex k
  have hex_z : ∃ z ∈ ν, z ∉ τ.1 := by
    by_contra hall
    have hν_sub : ν ⊆ τ.1 := by
      intro z hz
      by_contra hnz
      exact hall ⟨z, hz, hnz⟩
    exact hk.ne (Finset.Subset.antisymm hk.subset hν_sub)
  obtain ⟨z, hz_ν, hz_not_τ⟩ := hex_z
  have hins_z_sub : insert z τ.1 ⊆ ν := Finset.insert_subset hz_ν hk.subset
  let j_z := vrIndexOf ψ (insert z τ.1) (Finset.insert_nonempty z τ.1)
  have hjz_le_k : j_z ≤ k := by
    rcases eq_or_ne (insert z τ.1) ν with heq | hne
    · refine le_of_eq (F.simplex_injective ?_)
      rw [simplex_vrIndexOf]
      exact heq
    · refine le_of_lt (F.lt_of_ssubset ?_)
      rw [simplex_vrIndexOf]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hins_z_sub, hne⟩
  refine le_trans ?_ hjz_le_k
  by_contra hlt_zx
  have hzx : j_z < j_x := lt_of_not_ge hlt_zx
  have hlt_ins : simplexLT ψ (insert z τ.1) (insert x τ.1) := by
    have hiff := (vrSortedSimplex_lt_iff ψ j_z j_x).mp hzx
    have hvz : (vrSortedSimplex ψ j_z).val = insert z τ.1 := simplex_vrIndexOf _ _ _
    have hvx : (vrSortedSimplex ψ j_x).val = insert x τ.1 := simplex_vrIndexOf _ _ _
    rwa [hvz, hvx] at hiff
  have hdiam_x : simplexDiam (insert x τ.1) = simplexDiam τ.1 :=
    simplexDiam_insert_eq_of_mem_lune ψ hcard2 hx_lune
  have hdiam_z : simplexDiam (insert z τ.1) = simplexDiam τ.1 :=
    le_antisymm
      (le_trans (simplexDiam_le_of_simplexLT ψ hlt_ins) (le_of_eq hdiam_x))
      (simplexDiam_mono (Finset.subset_insert z τ.1))
  have hdim_eq : simplexDim (insert z τ.1) = simplexDim (insert x τ.1) := by
    rw [simplexDim_def, simplexDim_def, Finset.card_insert_of_notMem hz_not_τ,
      Finset.card_insert_of_notMem hx_not_τ]
  have hlex_zx :
      List.Lex (· < ·) (sortSimplex ψ (insert z τ.1)) (sortSimplex ψ (insert x τ.1)) := by
    rcases hlt_ins with hdlt | ⟨_, hdim_lt | ⟨_, hlex⟩⟩
    · rw [hdiam_z, hdiam_x] at hdlt
      exact False.elim (lt_irrefl _ hdlt)
    · rw [hdim_eq] at hdim_lt
      exact False.elim (lt_irrefl _ hdim_lt)
    · exact hlex
  have hψ_zx : ψ z < ψ x := (sortSimplex_insert_lex_iff ψ hz_not_τ hx_not_τ).mp hlex_zx
  have hz_lune : z ∈ lune ψ τ.1 := by
    rw [mem_lune_iff]
    intro y hy
    by_cases hdiam_er : simplexDiam (τ.1.erase y) = simplexDiam τ.1
    · have hdiam_ez : simplexDiam (insert z (τ.1.erase y)) = simplexDiam τ.1 :=
        le_antisymm
          (le_trans
            (simplexDiam_mono (Finset.insert_subset_insert z (Finset.erase_subset y τ.1)))
            (le_of_eq hdiam_z))
          (le_trans (le_of_eq hdiam_er.symm) (simplexDiam_mono (Finset.subset_insert z _)))
      have hdiam_ex : simplexDiam (insert x (τ.1.erase y)) = simplexDiam τ.1 :=
        le_antisymm
          (le_trans
            (simplexDiam_mono (Finset.insert_subset_insert x (Finset.erase_subset y τ.1)))
            (le_of_eq hdiam_x))
          (le_trans (le_of_eq hdiam_er.symm) (simplexDiam_mono (Finset.subset_insert x _)))
      have hx_lt_y_s : simplexLT ψ (insert x (τ.1.erase y)) τ.1 :=
        (mem_lune_iff ψ).mp hx_lune y hy
      have hdim_ex : simplexDim (insert x (τ.1.erase y)) = simplexDim τ.1 := by
        rw [simplexDim_def, simplexDim_def, Finset.card_insert_of_notMem (by simp [hx_not_τ]),
          Finset.card_erase_of_mem hy]
        have hc := τ.2
        omega
      have hlex_xy :
          List.Lex (· < ·) (sortSimplex ψ (insert x (τ.1.erase y))) (sortSimplex ψ τ.1) := by
        rcases hx_lt_y_s with hdlt | ⟨_, hdim_lt | ⟨_, hlex⟩⟩
        · rw [hdiam_ex] at hdlt
          exact False.elim (lt_irrefl _ hdlt)
        · rw [hdim_ex] at hdim_lt
          exact False.elim (lt_irrefl _ hdim_lt)
        · exact hlex
      have hx_not_er : x ∉ τ.1.erase y := fun h => hx_not_τ (Finset.mem_of_mem_erase h)
      have hz_not_er : z ∉ τ.1.erase y := fun h => hz_not_τ (Finset.mem_of_mem_erase h)
      have hy_not_er : y ∉ τ.1.erase y := Finset.notMem_erase y τ.1
      have hψ_xy : ψ x < ψ y := by
        conv_rhs at hlex_xy => rw [(Finset.insert_erase hy).symm]
        exact (sortSimplex_insert_lex_iff ψ hx_not_er hy_not_er).mp hlex_xy
      have hψ_zy : ψ z < ψ y := lt_trans hψ_zx hψ_xy
      right
      refine ⟨hdiam_ez, Or.inr ⟨?_, ?_⟩⟩
      · rw [simplexDim_def, simplexDim_def, Finset.card_insert_of_notMem hz_not_er,
          Finset.card_erase_of_mem hy]
        have hc := τ.2
        omega
      · conv_rhs => rw [(Finset.insert_erase hy).symm]
        exact (sortSimplex_insert_lex_iff ψ hz_not_er hy_not_er).mpr hψ_zy
    · left
      have hlt_er : simplexDiam (τ.1.erase y) < simplexDiam τ.1 :=
        lt_of_le_of_ne (simplexDiam_mono (Finset.erase_subset y τ.1)) hdiam_er
      have hcard_er_z : 2 ≤ (insert z (τ.1.erase y)).card := by
        rw [Finset.card_insert_of_notMem (by simp [hz_not_τ]), Finset.card_erase_of_mem hy]
        omega
      obtain ⟨a, ha, b, hb, hab, hab_diam⟩ := exists_mem_dist_eq_simplexDiam hcard_er_z
      rw [← hab_diam]
      rcases Finset.mem_insert.mp ha with rfl | ha_er
      · rcases Finset.mem_insert.mp hb with rfl | hb_er
        · exact False.elim (hab rfl)
        · exact htie a hz_not_τ hdiam_z b (Finset.mem_of_mem_erase hb_er)
      · rcases Finset.mem_insert.mp hb with rfl | hb_er
        · rw [dist_comm]
          exact htie b hz_not_τ hdiam_z a (Finset.mem_of_mem_erase ha_er)
        · exact lt_of_le_of_lt (dist_le_simplexDiam_of_mem ha_er hb_er) hlt_er
  exact lt_irrefl _ (lt_of_lt_of_le hψ_zx (earliestPoint_le ψ (lune ψ τ.1) hlune hz_lune))

/-- Special case of **Lemma 3.2** under the global distinct-edge-diameter hypothesis
`HasDistinctEdgeDiameters X`. -/
theorem lune_apparent_pair_of_hasDistinctEdgeDiameters {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (hdist : HasDistinctEdgeDiameters X)
    {q : ℕ} (hq : 1 ≤ q) (τ : Simplex X q) (hlune : (lune ψ τ.1).Nonempty) :
    IsApparentPair (simplexWiseVietorisRipsFiltration X ψ) q
      (vrIndexOf ψ τ.1 τ.nonempty)
      (vrIndexOf ψ (insert (earliestPoint ψ (lune ψ τ.1) hlune) τ.1)
        (Finset.insert_nonempty (earliestPoint ψ (lune ψ τ.1) hlune) τ.1)) :=
  lune_apparent_pair ψ hq τ
    (hasDistinctEdgeDiameters_imp_noEqualDiamCofaceTie hdist (by rw [τ.2]; omega)) hlune

/-- Global (top-scale) Reduced Vietoris-Rips complex `ℛ_∞^{L^q}(X)`. -/
@[expose] noncomputable def reducedVRTop {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (q : ℕ) (L : Simplex X q → Finset X) :
    PreAbstractSimplicialComplex X :=
  reducedVietorisRipsComplex q L (simplexDiam (Finset.univ : Finset X))

theorem reducedVR_le_reducedVRTop {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (q : ℕ) (L : Simplex X q → Finset X) (r : ℝ) :
    reducedVietorisRipsComplex q L r ≤ reducedVRTop q L := by
  rintro τ ⟨hne, _, hle | ⟨σ, _, x, hxL, rfl⟩⟩
  · exact ⟨hne, simplexDiam_mono (Finset.subset_univ τ), Or.inl hle⟩
  · exact ⟨hne, simplexDiam_mono (Finset.subset_univ _),
      Or.inr ⟨σ, simplexDiam_mono (Finset.subset_univ σ.1), x, hxL, rfl⟩⟩

/-- For any `σ : Simplex X q` and `x ∈ lune(σ)`, `σ` is the unique `<`-maximum `q`-facet of
`insert x σ`. -/
theorem maxQFacet_insert_eq_of_mem_lune {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (σ : Simplex X q)
    {x : X} (hx : x ∈ lune ψ σ.1) :
    maxQFacet ψ ⟨insert x σ.1,
      by rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx), σ.2]⟩ = σ := by
  have hx_not_σ : x ∉ σ.1 := notMem_of_mem_lune ψ hx
  let τ : Simplex X (q + 1) :=
    ⟨insert x σ.1, by rw [Finset.card_insert_of_notMem hx_not_σ, σ.2]⟩
  obtain ⟨z, hz, hz_eq, hz_max⟩ := maxQFacet_spec ψ τ
  have hx_τ : x ∈ τ.1 := Finset.mem_insert_self x σ.1
  have her_x : eraseVertex τ x hx_τ = σ := by
    apply Subtype.ext
    change (insert x σ.1).erase x = σ.1
    exact Finset.erase_insert hx_not_σ
  have hle_σ := hz_max ⟨x, hx_τ⟩
  rw [her_x, ← hz_eq] at hle_σ
  rcases Finset.mem_insert.mp hz with rfl | hzσ
  · rw [← hz_eq]
    exact her_x
  · exfalso
    have hzx : z ≠ x := fun h => hx_not_σ (h ▸ hzσ)
    have her_z : (eraseVertex τ z hz).1 = insert x (σ.1.erase z) := by
      change (insert x σ.1).erase z = insert x (σ.1.erase z)
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨haz, rfl | haσ⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨haz, haσ⟩
      · rintro (rfl | ⟨haz, haσ⟩)
        · exact ⟨hzx.symm, Or.inl rfl⟩
        · exact ⟨haz, Or.inr haσ⟩
    have hlt := (mem_lune_iff ψ).mp hx z hzσ
    rw [← her_z] at hlt
    have hlt_key :=
      (simplexOrderKey_lt_iff ψ ⟨(eraseVertex τ z hz).1, (eraseVertex τ z hz).nonempty⟩
        ⟨σ.1, σ.nonempty⟩).mpr hlt
    exact not_lt_of_ge hle_σ hlt_key

/-- Pairing function for `reducedMatching`. -/
noncomputable def reducedPairFn {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X) (τ : Finset X) :
    Finset X :=
  if hq_card : τ.card = q + 1 then
    if hne : (L ⟨τ, hq_card⟩).Nonempty then
      insert (earliestPoint ψ (L ⟨τ, hq_card⟩) hne) τ
    else τ
  else if hq1_card : τ.card = q + 2 then
    (maxQFacet ψ ⟨τ, hq1_card⟩).1
  else τ

theorem reducedPairFn_q {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (σ : Simplex X q) (hne : (L σ).Nonempty) :
    reducedPairFn ψ q L σ.1 = insert (earliestPoint ψ (L σ) hne) σ.1 := by
  unfold reducedPairFn
  simp [σ.2, hne]

theorem reducedPairFn_insert {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) (σ : Simplex X q) (hne : (L σ).Nonempty) :
    reducedPairFn ψ q L (insert (earliestPoint ψ (L σ) hne) σ.1) = σ.1 := by
  have hx_lune : earliestPoint ψ (L σ) hne ∈ lune ψ σ.1 :=
    hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne)
  have hx_not : earliestPoint ψ (L σ) hne ∉ σ.1 := notMem_of_mem_lune ψ hx_lune
  have hcard : (insert (earliestPoint ψ (L σ) hne) σ.1).card = q + 2 := by
    rw [Finset.card_insert_of_notMem hx_not, σ.2]
  have hne_q : q + 2 ≠ q + 1 := by omega
  unfold reducedPairFn
  simp only [hcard, hne_q, ↓reduceDIte]
  rw [maxQFacet_insert_eq_of_mem_lune ψ σ hx_lune]

/-- Matched `q`-simplices (`M_q^↓`) of `reducedMatching`. -/
@[expose] noncomputable def reducedDownSet {X : Type*} [Fintype X] [DecidableEq X]
    (q : ℕ) (L : Simplex X q → Finset X) : Finset (Finset X) :=
  (Finset.univ.filter fun σ : Simplex X q => (L σ).Nonempty).image Subtype.val

/-- Matched `(q + 1)`-simplices (`M_{q+1}^↑`) of `reducedMatching`. -/
noncomputable def reducedUpSet {X : Type*} [Fintype X] [DecidableEq X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X) : Finset (Finset X) :=
  let nonemp : Finset (Simplex X q) := Finset.univ.filter fun σ => (L σ).Nonempty
  have hne : ∀ s : ↥nonemp, (L s.1).Nonempty := fun s => (Finset.mem_filter.mp s.2).2
  nonemp.attach.image fun s => insert (earliestPoint ψ (L s.1) (hne s)) s.1.1

/-- **Definition 3.3** (`Partial matching μ_q on ℛ_•^q(X)`, `arxiv_copy.tex` lines 781–784):
Pairs each `q`-simplex `σ` having `L^q(σ) ≠ ∅` with `⟨x_σ σ⟩`, where `x_σ` is the earliest
vertex in `L^q(σ)`. -/
@[expose] noncomputable def reducedMatching {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) :
    PartialMatching (reducedVRTop q L) where
  matched := reducedDownSet q L ∪ reducedUpSet ψ q L
  pair := reducedPairFn ψ q L
  matched_mem τ hτ := by
    rcases Finset.mem_union.mp hτ with hd | hu
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨Simplex.nonempty σ, simplexDiam_mono (Finset.subset_univ σ.1), Or.inl (le_of_eq σ.2)⟩
    · obtain ⟨⟨σ, hσf⟩, _, rfl⟩ := Finset.mem_image.mp hu
      have hne : (L σ).Nonempty := (Finset.mem_filter.mp hσf).2
      exact ⟨Finset.insert_nonempty _ _, simplexDiam_mono (Finset.subset_univ _),
        Or.inr ⟨σ, simplexDiam_mono (Finset.subset_univ σ.1),
          earliestPoint ψ (L σ) hne, earliestPoint_mem ψ (L σ) hne, rfl⟩⟩
  pair_mem τ hτ := by
    rcases Finset.mem_union.mp hτ with hd | hu
    · obtain ⟨σ, hσf, rfl⟩ := Finset.mem_image.mp hd
      rw [reducedPairFn_q ψ q L σ (Finset.mem_filter.mp hσf).2]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨σ, hσf⟩, Finset.mem_attach _ _, rfl⟩)
    · obtain ⟨⟨σ, hσf⟩, _, rfl⟩ := Finset.mem_image.mp hu
      rw [reducedPairFn_insert ψ q L hL σ (Finset.mem_filter.mp hσf).2]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ, hσf, rfl⟩)
  pair_involutive τ hτ := by
    rcases Finset.mem_union.mp hτ with hd | hu
    · obtain ⟨σ, hσf, rfl⟩ := Finset.mem_image.mp hd
      have hne := (Finset.mem_filter.mp hσf).2
      rw [reducedPairFn_q ψ q L σ hne, reducedPairFn_insert ψ q L hL σ hne]
    · obtain ⟨⟨σ, hσf⟩, _, rfl⟩ := Finset.mem_image.mp hu
      have hne := (Finset.mem_filter.mp hσf).2
      rw [reducedPairFn_insert ψ q L hL σ hne, reducedPairFn_q ψ q L σ hne]
  pair_covers τ hτ := by
    rcases Finset.mem_union.mp hτ with hd | hu
    · obtain ⟨σ, hσf, rfl⟩ := Finset.mem_image.mp hd
      have hne := (Finset.mem_filter.mp hσf).2
      have hx_not := notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
      left
      rw [reducedPairFn_q ψ q L σ hne]
      exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _,
        fun heq => hx_not (heq ▸ Finset.mem_insert_self _ _)⟩,
        by rw [Finset.card_insert_of_notMem hx_not]⟩
    · obtain ⟨⟨σ, hσf⟩, _, rfl⟩ := Finset.mem_image.mp hu
      have hne := (Finset.mem_filter.mp hσf).2
      have hx_not := notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
      right
      rw [reducedPairFn_insert ψ q L hL σ hne]
      exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _,
        fun heq => hx_not (heq ▸ Finset.mem_insert_self _ _)⟩,
        by rw [Finset.card_insert_of_notMem hx_not]⟩

@[simp]
theorem reducedMatching_pair {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) :
    (reducedMatching ψ q L hL).pair = reducedPairFn ψ q L :=
  rfl

/-- Characterization of matched simplices of `reducedMatching`: every `τ ∈ μ_q.matched` has
`card = q + 1` (in `M_q^↓`) or `card = q + 2` (in `M_{q+1}^↑`). -/
theorem reducedMatching_mem_mUp_iff {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) {τ : Finset X} :
    τ ∈ mUp (reducedMatching ψ q L hL) ↔
      ∃ (σ : Simplex X q) (hne : (L σ).Nonempty),
        τ = insert (earliestPoint ψ (L σ) hne) σ.1 := by
  rw [mem_mUp_iff]
  constructor
  · rintro ⟨hm, hcov⟩
    rw [reducedMatching_pair] at hcov
    change τ ∈ reducedDownSet q L ∪ reducedUpSet ψ q L at hm
    rcases Finset.mem_union.mp hm with hd | hu
    · exfalso
      obtain ⟨σ, hσf, rfl⟩ := Finset.mem_image.mp hd
      have hne : (L σ).Nonempty := (Finset.mem_filter.mp hσf).2
      rw [reducedPairFn_q ψ q L σ hne] at hcov
      have hx_not := notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
      have hc := hcov.2
      rw [Finset.card_insert_of_notMem hx_not] at hc
      omega
    · obtain ⟨⟨σ, hσf⟩, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨σ, (Finset.mem_filter.mp hσf).2, rfl⟩
  · rintro ⟨σ, hne, rfl⟩
    let μ := reducedMatching ψ q L hL
    have hm_σ : σ.1 ∈ μ.matched := by
      change σ.1 ∈ reducedDownSet q L ∪ reducedUpSet ψ q L
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne⟩
    have hp_σ : μ.pair σ.1 = insert (earliestPoint ψ (L σ) hne) σ.1 :=
      reducedPairFn_q ψ q L σ hne
    rw [← hp_σ]
    refine ⟨μ.pair_mem hm_σ, ?_⟩
    rw [μ.pair_involutive hm_σ, hp_σ]
    have hx_not := notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _,
      fun heq => hx_not (heq ▸ Finset.mem_insert_self _ _)⟩,
      by rw [Finset.card_insert_of_notMem hx_not]⟩

theorem reducedMatching_mUpQ_eq_empty_of_ne {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) {d : ℕ} (hd : d ≠ q + 1) :
    mUpQ (reducedVRTop q L) (reducedMatching ψ q L hL) d = ∅ := by
  ext τ
  simp only [mUpQ_def, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hup
  obtain ⟨σ, hne, hτ_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup
  have hx_not : earliestPoint ψ (L σ) hne ∉ σ.1 :=
    notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
  have hc := τ.2
  rw [hτ_eq, Finset.card_insert_of_notMem hx_not, σ.2] at hc
  omega

/-- **Unconditional acyclicity of `reducedMatching` (`arxiv_copy.tex` line 786)**:
`μ_q` is an acyclic partial matching on `ℛ_∞^q(X)` for EVERY finite pseudo-metric space `X` (no
distinct-distance assumption required). -/
theorem reducedMatching_isAcyclic {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) :
    IsAcyclicMatching (reducedMatching ψ q L hL) := by
  let μ := reducedMatching ψ q L hL
  rintro ⟨cyc, hlen, hnodup, hmem, hstep⟩
  have hup_cyc : ∀ ω ∈ cyc, ω ∈ mUp μ := fun ω hω => mem_mUp_iff.mpr (hmem ω hω)
  let σOf : Fin cyc.length → Simplex X q := fun r =>
    Classical.choose ((reducedMatching_mem_mUp_iff ψ q L hL).mp (hup_cyc _ (List.get_mem cyc r)))
  have hpair_eq : ∀ r : Fin cyc.length, μ.pair (cyc.get r) = (σOf r).1 := by
    intro r
    obtain ⟨hne, hget_eq⟩ :=
      Classical.choose_spec
        ((reducedMatching_mem_mUp_iff ψ q L hL).mp (hup_cyc _ (List.get_mem cyc r)))
    change reducedPairFn ψ q L (cyc.get r) = (σOf r).1
    rw [hget_eq]
    exact reducedPairFn_insert ψ q L hL (σOf r) hne
  have hkey_lt :
      ∀ r : Fin cyc.length,
        simplexOrderKey ψ ⟨(σOf r).1, (σOf r).nonempty⟩ <
          simplexOrderKey ψ
            ⟨(σOf ⟨(r.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩).1,
              (σOf ⟨(r.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩).nonempty⟩ := by
    intro r
    let r' : Fin cyc.length := ⟨(r.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
    have hcov_r := hstep r
    rw [hpair_eq r] at hcov_r
    obtain ⟨hne', hget_r'⟩ :=
      Classical.choose_spec
        ((reducedMatching_mem_mUp_iff ψ q L hL).mp (hup_cyc _ (List.get_mem cyc r')))
    let x' := earliestPoint ψ (L (σOf r')) hne'
    have hx'_lune : x' ∈ lune ψ (σOf r').1 :=
      hL.subset_lune (σOf r') (earliestPoint_mem ψ (L (σOf r')) hne')
    have hx'_not : x' ∉ (σOf r').1 := notMem_of_mem_lune ψ hx'_lune
    have hσ_ne : (σOf r).1 ≠ (σOf r').1 := by
      intro heq
      rw [← hpair_eq r, ← hpair_eq r'] at heq
      have hm_r := (hmem _ (List.get_mem cyc r)).1
      have hm_r' := (hmem _ (List.get_mem cyc r')).1
      have hget_eq : cyc.get r = cyc.get r' := by
        rw [← μ.pair_involutive hm_r, ← μ.pair_involutive hm_r', heq]
      have hr_eq : r = r' := (List.nodup_iff_injective_get.mp hnodup) hget_eq
      have hval_eq : r.1 = (r.1 + 1) % cyc.length := congrArg Fin.val hr_eq
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt r.2) with hlt_len | _
      · rw [Nat.mod_eq_of_lt (by omega)] at hval_eq
        omega
      · have hsum : r.1 + 1 = cyc.length := by omega
        rw [hsum, Nat.mod_self] at hval_eq
        omega
    have hdiff_card : ((cyc.get r') \ (σOf r).1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcov_r.1.subset, hcov_r.2]
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiff_card
    have hy_mem : y ∈ cyc.get r' \ (σOf r).1 := hy ▸ Finset.mem_singleton_self y
    have hy_in_r' : y ∈ cyc.get r' := (Finset.mem_sdiff.mp hy_mem).1
    have hy_not_r : y ∉ (σOf r).1 := (Finset.mem_sdiff.mp hy_mem).2
    have hy_ne_x' : y ≠ x' := by
      intro hyx
      have hsub_eq : (σOf r).1 = (σOf r').1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          have hu_in : u ∈ insert x' (σOf r').1 := hget_r' ▸ hcov_r.1.subset hu
          rcases Finset.mem_insert.mp hu_in with rfl | hu'
          · exact False.elim (hy_not_r (hyx ▸ hu))
          · exact hu'
        · rw [(σOf r).2, (σOf r').2]
      exact hσ_ne hsub_eq
    have hy_in_σ' : y ∈ (σOf r').1 := by
      rcases Finset.mem_insert.mp (hget_r' ▸ hy_in_r') with hyx | hyσ'
      · exact False.elim (hy_ne_x' hyx)
      · exact hyσ'
    have hx'_not_er : x' ∉ (σOf r').1.erase y := fun h => hx'_not (Finset.mem_of_mem_erase h)
    have hσr_eq : (σOf r).1 = insert x' ((σOf r').1.erase y) := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        have hu_ne_y : u ≠ y := fun h => hy_not_r (h ▸ hu)
        rcases Finset.mem_insert.mp (hget_r' ▸ hcov_r.1.subset hu) with rfl | huσ'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne_y, huσ'⟩)
      · rw [Finset.card_insert_of_notMem hx'_not_er,
          Finset.card_erase_of_mem hy_in_σ', (σOf r').2, (σOf r).2]
        omega
    rw [simplexOrderKey_lt_iff, hσr_eq]
    exact (mem_lune_iff ψ).mp hx'_lune y hy_in_σ'
  have hall_le :
      ∀ k : ℕ, (hk : k < cyc.length) →
        simplexOrderKey ψ ⟨(σOf ⟨0, by omega⟩).1, (σOf ⟨0, by omega⟩).nonempty⟩ ≤
          simplexOrderKey ψ ⟨(σOf ⟨k, hk⟩).1, (σOf ⟨k, hk⟩).nonempty⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact le_rfl
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hst := hkey_lt ⟨n, by omega⟩
      have hmod : (n + 1) % cyc.length = n + 1 := Nat.mod_eq_of_lt hn
      have hfin :
          (⟨(n + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ : Fin cyc.length) = ⟨n + 1, hn⟩ :=
        Fin.ext hmod
      rw [hfin] at hst
      exact le_trans hprev (le_of_lt hst)
  have hlast := hkey_lt ⟨cyc.length - 1, by omega⟩
  have hmod_last : (cyc.length - 1 + 1) % cyc.length = 0 := by
    have hsum : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hsum, Nat.mod_self]
  have hfin0 :
      (⟨(cyc.length - 1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ : Fin cyc.length) =
        ⟨0, by omega⟩ :=
    Fin.ext hmod_last
  rw [hfin0] at hlast
  exact lt_irrefl _ (lt_of_le_of_lt (hall_le (cyc.length - 1) (by omega)) hlast)

/-- For `q ≥ 1`, `reducedMatching` preserves simplex diameters: `diam(μ_q(σ)) = diam(σ)`. -/
theorem reducedMatching_diam_eq {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) {τ : Finset X}
    (hτ : τ ∈ (reducedMatching ψ q L hL).matched) :
    simplexDiam ((reducedMatching ψ q L hL).pair τ) = simplexDiam τ := by
  let μ := reducedMatching ψ q L hL
  rcases μ.pair_covers hτ with hdown | hup
  · have hup_pair : μ.pair τ ∈ mUp μ := by
      rw [mem_mUp_iff]
      refine ⟨μ.pair_mem hτ, ?_⟩
      rw [μ.pair_involutive hτ]
      exact hdown
    obtain ⟨σ, hne, hp_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_pair
    have hτ_eq : τ = σ.1 := by
      have hp2 := congrArg μ.pair hp_eq
      rw [μ.pair_involutive hτ] at hp2
      exact hp2.trans (reducedPairFn_insert ψ q L hL σ hne)
    have hc2 : 2 ≤ σ.1.card := by
      rw [σ.2]
      omega
    rw [hp_eq, hτ_eq]
    exact simplexDiam_insert_eq_of_mem_lune ψ hc2 (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
  · have hup_τ : τ ∈ mUp μ := mem_mUp_iff.mpr ⟨hτ, hup⟩
    obtain ⟨σ, hne, hτ_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_τ
    have hp_τ : μ.pair τ = σ.1 := by
      rw [hτ_eq]
      exact reducedPairFn_insert ψ q L hL σ hne
    have hc2 : 2 ≤ σ.1.card := by
      rw [σ.2]
      omega
    rw [hp_τ, hτ_eq]
    exact (simplexDiam_insert_eq_of_mem_lune ψ hc2
      (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))).symm

/-- **Lemma 3.4** (`arxiv_copy.tex` lines 788–794):
For `q ≥ 1`, `reducedMatching` respects the Reduced Vietoris-Rips filtration (and has equal
Vietoris-Rips entrance scales `diam(σ) = diam(μ_q(σ))`). -/
theorem reducedMatching_respectsFiltration {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    RespectsFiltration (reducedVietorisRipsFiltration q L) (reducedMatching ψ q L hL) := by
  let μ := reducedMatching ψ q L hL
  refine ⟨fun r => reducedVR_le_reducedVRTop q L r, fun r τ hm => ?_⟩
  have hdiam_eq := reducedMatching_diam_eq ψ hq L hL hm
  have hmem_top_p : μ.pair τ ∈ reducedVRTop q L := μ.matched_mem (μ.pair_mem hm)
  have hmem_top_τ : τ ∈ reducedVRTop q L := μ.matched_mem hm
  constructor
  · intro hτ_r
    have hdiam_p : simplexDiam (μ.pair τ) ≤ r := hdiam_eq ▸ hτ_r.2.1
    rcases hmem_top_p.2.2 with hle | ⟨σ, _, x, hxL, hp_eq⟩
    · exact ⟨hmem_top_p.1, hdiam_p, Or.inl hle⟩
    · have hσ_le : simplexDiam σ.1 ≤ r :=
        le_trans (simplexDiam_mono (hp_eq ▸ Finset.subset_insert x σ.1)) hdiam_p
      exact ⟨hmem_top_p.1, hdiam_p, Or.inr ⟨σ, hσ_le, x, hxL, hp_eq⟩⟩
  · intro hp_r
    have hdiam_τ : simplexDiam τ ≤ r := hdiam_eq.symm ▸ hp_r.2.1
    rcases hmem_top_τ.2.2 with hle | ⟨σ, _, x, hxL, hτ_eq⟩
    · exact ⟨hmem_top_τ.1, hdiam_τ, Or.inl hle⟩
    · have hσ_le : simplexDiam σ.1 ≤ r :=
        le_trans (simplexDiam_mono (hτ_eq ▸ Finset.subset_insert x σ.1)) hdiam_τ
      exact ⟨hmem_top_τ.1, hdiam_τ, Or.inr ⟨σ, hσ_le, x, hxL, hτ_eq⟩⟩

end Papers.arxiv_2412_07805
