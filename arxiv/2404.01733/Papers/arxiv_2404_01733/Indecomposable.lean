module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.FarahFamilies

/-!
# $\mathcal{F}$-Decomposable Sets, $\mathrm{ID}(\mathcal{F})$, and Canonical Farah Presentations

This module formalizes Remark 4.6 (`ZOO-fin.tex:509–518`) of *The zoo of combinatorial Banach
spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Definitions (`IsDecomposable`, `indecomposableSubsets`)**: $\mathcal{F}$-decomposable and
   $\mathcal{F}$-indecomposable finite sets $\mathrm{ID}(\mathcal{F})$.
2. **Explicit computations (`ZOO-fin.tex:512–515`)**: formulas for $\mathrm{ID}(\mathcal{F})$ and
   $\max(\mathrm{ID}(\mathcal{F}))$ when $\mathcal{F}$ is $[\Omega]^{\le 1}$,
   $[\Omega]^{<\infty}$, $\mathcal{S}_1$, and $\mathrm{Fh}$.
3. **Canonical presentation (`ZOO-fin.tex:517–518`)**: pairwise disjointness of
   $\max(\mathrm{ID}(\mathcal{F}))$ (`pairwise_disjoint_maxSubsets_indecomposableSubsets`) and
   characterization of Farah families $\mathrm{Fh}(\mathcal{Q})$ via
   $\bigcup \max(\mathrm{ID}(\mathcal{F})) = \Omega$
   (`sUnion_maxSubsets_indecomposable_eq_univ_iff`).

## Main declarations

- `Papers.arxiv_2404_01733.IsDecomposable`, `Papers.arxiv_2404_01733.indecomposableSubsets`
- `Papers.arxiv_2404_01733.indecomposableSubsets_atMostOne`,
  `Papers.arxiv_2404_01733.indecomposableSubsets_finiteSubsets`,
  `Papers.arxiv_2404_01733.indecomposableSubsets_schreierOne`,
  `Papers.arxiv_2404_01733.indecomposableSubsets_farahFamily`,
  `Papers.arxiv_2404_01733.maxSubsets_indecomposableSubsets_farahFamily`
- `Papers.arxiv_2404_01733.pairwise_disjoint_maxSubsets_indecomposableSubsets`,
  `Papers.arxiv_2404_01733.sUnion_maxSubsets_indecomposable_eq_univ_iff`

## Source correspondence

- `ZOO-fin.tex`, lines 509–518 (Remark 4.6).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal

private theorem subsingleton_of_ncard_le_one_aux {X : Type*} {G : Set X} (hfin : G.Finite)
    (hcard : G.ncard ≤ 1) : G.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hpair : ({x, y} : Set X) ⊆ G := fun z hz ↦ by
    rcases mem_insert_iff.mp hz with rfl | hzy
    · exact hx
    · exact mem_singleton_iff.mp hzy ▸ hy
  have h2 := ncard_le_ncard hpair hfin
  rw [ncard_pair hxy] at h2
  omega

private theorem val_image_preimage_of_subset {X : Type*} {S H : Set X} (h : H ⊆ S) :
    Subtype.val '' (Subtype.val ⁻¹' H : Set S) = H :=
  Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ ⟨⟨x, h hx⟩, hx, rfl⟩

private theorem ncard_preimage_val_of_subset {X : Type*} {S H : Set X} (h : H ⊆ S) :
    (Subtype.val ⁻¹' H : Set S).ncard = H.ncard := by
  conv_rhs => rw [← val_image_preimage_of_subset h]
  exact (ncard_image_of_injective _ Subtype.val_injective).symm

/-! ### 3. Remark 4.6: Indecomposable sets $\mathrm{ID}(\mathcal{F})$ and canonical presentation -/

section Indecomposable

/-- A finite set $H \subseteq \Omega$ is **$\mathcal{F}$-decomposable** (`ZOO-fin.tex:510`) if
$H = H_0 \cup H_1$ for disjoint nonempty sets $H_0, H_1$ such that
$\mathcal{F} \cap \mathcal{P}(H) = \{E_0 \cup E_1 : E_i \subseteq H_i,\; E_i \in \mathcal{F}\}$. -/
def IsDecomposable {Ω : Type*} (ℱ : Set (Set Ω)) (H : Set Ω) : Prop :=
  H ∈ finiteSubsets Ω ∧
    ∃ H₀ H₁ : Set Ω, H₀.Nonempty ∧ H₁.Nonempty ∧ Disjoint H₀ H₁ ∧ H = H₀ ∪ H₁ ∧
      {E : Set Ω | E ⊆ H ∧ E ∈ ℱ} =
        {E : Set Ω | ∃ E₀ ⊆ H₀, ∃ E₁ ⊆ H₁, E₀ ∈ ℱ ∧ E₁ ∈ ℱ ∧ E = E₀ ∪ E₁}

theorem isDecomposable_def {Ω : Type*} (ℱ : Set (Set Ω)) (H : Set Ω) :
    IsDecomposable ℱ H = (H ∈ finiteSubsets Ω ∧
      ∃ H₀ H₁ : Set Ω, H₀.Nonempty ∧ H₁.Nonempty ∧ Disjoint H₀ H₁ ∧ H = H₀ ∪ H₁ ∧
        {E : Set Ω | E ⊆ H ∧ E ∈ ℱ} =
          {E : Set Ω | ∃ E₀ ⊆ H₀, ∃ E₁ ⊆ H₁, E₀ ∈ ℱ ∧ E₁ ∈ ℱ ∧ E = E₀ ∪ E₁}) := by rfl

/-- The family $\mathrm{ID}(\mathcal{F})$ of all finite $\mathcal{F}$-indecomposable subsets of
$\Omega$ (`ZOO-fin.tex:510`). -/
def indecomposableSubsets {Ω : Type*} (ℱ : Set (Set Ω)) : Set (Set Ω) :=
  {H ∈ finiteSubsets Ω | ¬ IsDecomposable ℱ H}

theorem indecomposableSubsets_def {Ω : Type*} (ℱ : Set (Set Ω)) :
    indecomposableSubsets ℱ = {H ∈ finiteSubsets Ω | ¬ IsDecomposable ℱ H} := by rfl

theorem mem_indecomposableSubsets_iff {Ω : Type*} {ℱ : Set (Set Ω)} {H : Set Ω} :
    H ∈ indecomposableSubsets ℱ ↔ H.Finite ∧ ¬ IsDecomposable ℱ H := by
  rw [indecomposableSubsets_def]
  change (H ∈ finiteSubsets Ω ∧ ¬ IsDecomposable ℱ H) ↔ _
  rw [mem_finiteSubsets_iff]

theorem atMostOne_subset_indecomposableSubsets {Ω : Type*} (ℱ : Set (Set Ω)) :
    atMostSubsets Ω 1 ⊆ indecomposableSubsets ℱ := by
  intro H hH
  rw [mem_atMostSubsets_iff] at hH
  refine mem_indecomposableSubsets_iff.mpr ⟨hH.1, ?_⟩
  rintro ⟨_, H₀, H₁, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, rfl, _⟩
  have hab : a ≠ b := fun h ↦ disjoint_left.mp hdisj ha (h ▸ hb)
  have hpair : ({a, b} : Set Ω) ⊆ H₀ ∪ H₁ := fun x hx ↦ by
    rcases mem_insert_iff.mp hx with rfl | hxb
    · exact Or.inl ha
    · exact Or.inr (mem_singleton_iff.mp hxb ▸ hb)
  have h2 := ncard_le_ncard hpair hH.1
  rw [ncard_pair hab] at h2
  omega

/-- $\mathrm{ID}([\Omega]^{\le 1}) = [\Omega]^{<\infty}$ (`ZOO-fin.tex:512`). -/
theorem indecomposableSubsets_atMostOne (Ω : Type*) :
    indecomposableSubsets (atMostSubsets Ω 1) = finiteSubsets Ω := by
  ext H
  rw [mem_indecomposableSubsets_iff, mem_finiteSubsets_iff]
  refine ⟨And.left, fun hfin ↦ ⟨hfin, ?_⟩⟩
  rintro ⟨_, H₀, H₁, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, rfl, hEq⟩
  have hab : a ≠ b := fun h ↦ disjoint_left.mp hdisj ha (h ▸ hb)
  have hmem : ({a, b} : Set Ω) ∈ {E : Set Ω | E ⊆ H₀ ∪ H₁ ∧ E ∈ atMostSubsets Ω 1} := by
    rw [hEq]
    refine ⟨{a}, singleton_subset_iff.mpr ha, {b}, singleton_subset_iff.mpr hb,
      by simp [mem_atMostSubsets_iff], by simp [mem_atMostSubsets_iff], ?_⟩
    ext x; simp [or_comm]
  have hcard := (mem_atMostSubsets_iff.mp hmem.2).2
  rw [ncard_pair hab] at hcard
  omega

/-- $\max(\mathrm{ID}([\Omega]^{\le 1})) = \emptyset$ on any infinite $\Omega$
(`ZOO-fin.tex:512`). -/
theorem maxSubsets_indecomposableSubsets_atMostOne (Ω : Type*) [Infinite Ω] :
    maxSubsets (indecomposableSubsets (atMostSubsets Ω 1)) = ∅ := by
  rw [indecomposableSubsets_atMostOne]
  ext H
  simp only [mem_maxSubsets_iff, mem_finiteSubsets_iff, mem_empty_iff_false, iff_false, not_and]
  intro hfin hmax
  obtain ⟨x, hx⟩ := hfin.exists_notMem
  have heq : insert x H = H := hmax (insert x H) (hfin.insert x) (subset_insert x H)
  exact hx (heq ▸ mem_insert x H)

/-- $\mathrm{ID}([\Omega]^{<\infty}) = [\Omega]^{\le 1}$ (`ZOO-fin.tex:512`). -/
theorem indecomposableSubsets_finiteSubsets (Ω : Type*) :
    indecomposableSubsets (finiteSubsets Ω) = atMostSubsets Ω 1 := by
  refine Subset.antisymm (fun H hH ↦ ?_) (atMostOne_subset_indecomposableSubsets _)
  rw [mem_indecomposableSubsets_iff] at hH
  rw [mem_atMostSubsets_iff]
  refine ⟨hH.1, ?_⟩
  by_contra hgt
  have h2 : 2 ≤ H.ncard := by omega
  obtain ⟨a, ha⟩ : H.Nonempty := (ncard_pos hH.1).mp (by omega)
  have hne₁ : (H \ {a}).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty, subset_singleton_iff_eq] at hempty
    rcases hempty with rfl | rfl <;> simp at h2
  refine hH.2 ⟨mem_finiteSubsets_iff.mpr hH.1, {a}, H \ {a}, singleton_nonempty a, hne₁,
    disjoint_sdiff_self_right, (union_sdiff_cancel (singleton_subset_iff.mpr ha)).symm, ?_⟩
  ext E
  simp only [mem_finiteSubsets_iff]
  change (E ⊆ H ∧ E.Finite) ↔
    ∃ E₀ ⊆ ({a} : Set Ω), ∃ E₁ ⊆ H \ {a}, E₀.Finite ∧ E₁.Finite ∧ E = E₀ ∪ E₁
  refine ⟨fun ⟨hEH, hEfin⟩ ↦ ⟨E ∩ {a}, inter_subset_right, E \ {a},
    sdiff_subset_sdiff_left hEH, hEfin.subset inter_subset_left, hEfin.sdiff,
    (inter_union_sdiff E {a}).symm⟩, ?_⟩
  rintro ⟨E₀, hE₀, E₁, hE₁, hfin₀, hfin₁, rfl⟩
  exact ⟨union_subset (hE₀.trans (singleton_subset_iff.mpr ha)) (hE₁.trans sdiff_subset),
    hfin₀.union hfin₁⟩

/-- $\max(\mathrm{ID}([\Omega]^{<\infty})) = \{\{x\} : x \in \Omega\}$ on any set $\Omega$ with at
least two elements (`ZOO-fin.tex:513`). -/
theorem maxSubsets_indecomposableSubsets_finiteSubsets (Ω : Type*) [Nontrivial Ω] :
    maxSubsets (indecomposableSubsets (finiteSubsets Ω)) = range singleton := by
  rw [indecomposableSubsets_finiteSubsets]
  ext H
  simp only [mem_maxSubsets_iff, mem_atMostSubsets_iff, mem_range]
  refine ⟨fun ⟨⟨hfin, hle⟩, hmax⟩ ↦ ?_, ?_⟩
  · rcases eq_empty_or_nonempty H with rfl | ⟨x, hx⟩
    · obtain ⟨y⟩ := (inferInstance : Nonempty Ω)
      have heq : ({y} : Set Ω) = ∅ := hmax {y} ⟨finite_singleton y, by simp⟩ (empty_subset _)
      exact False.elim (singleton_ne_empty y heq)
    · refine ⟨x, Subset.antisymm (singleton_subset_iff.mpr hx) fun y hy ↦ ?_⟩
      rw [mem_singleton_iff]
      exact subsingleton_of_ncard_le_one_aux hfin hle hy hx
  · rintro ⟨x, rfl⟩
    refine ⟨⟨finite_singleton x, by simp⟩, fun B ⟨hBfin, hBle⟩ hxB ↦ ?_⟩
    refine Subset.antisymm (fun y hyB ↦ ?_) hxB
    rw [mem_singleton_iff]
    exact subsingleton_of_ncard_le_one_aux hBfin hBle hyB (hxB (mem_singleton x))

/-- $\mathrm{ID}(\mathcal{S}_1) = [\mathbb{N}]^{\le 1} \cup ([\mathbb{N}]^{<\infty} \setminus
\mathcal{S}_1)$ (`ZOO-fin.tex:514`). -/
theorem indecomposableSubsets_schreierOne :
    indecomposableSubsets schreierOne =
      atMostSubsets ℕ 1 ∪ (finiteSubsets ℕ \ schreierOne) := by
  ext H
  rw [mem_indecomposableSubsets_iff]
  change (H.Finite ∧ ¬ IsDecomposable schreierOne H) ↔
    H ∈ atMostSubsets ℕ 1 ∨ (H ∈ finiteSubsets ℕ ∧ H ∉ schreierOne)
  rw [mem_atMostSubsets_iff, mem_finiteSubsets_iff]
  refine ⟨fun ⟨hfin, hndec⟩ ↦ ?_, ?_⟩
  · by_cases hle1 : H.ncard ≤ 1
    · exact Or.inl ⟨hfin, hle1⟩
    · refine Or.inr ⟨hfin, fun hHS ↦ hndec ?_⟩
      obtain ⟨a, ha⟩ : H.Nonempty := (ncard_pos hfin).mp (by omega)
      have hne₁ : (H \ {a}).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty, subset_singleton_iff_eq] at he
        rcases he with rfl | rfl <;> simp at hle1
      refine ⟨mem_finiteSubsets_iff.mpr hfin, {a}, H \ {a}, singleton_nonempty a, hne₁,
        disjoint_sdiff_self_right, (union_sdiff_cancel (singleton_subset_iff.mpr ha)).symm, ?_⟩
      ext E
      refine ⟨fun ⟨hEH, hES⟩ ↦ ⟨E ∩ {a}, inter_subset_right, E \ {a},
        sdiff_subset_sdiff_left hEH, IsHereditary.subset_mem inter_subset_left hES,
        IsHereditary.subset_mem sdiff_subset hES, (inter_union_sdiff E {a}).symm⟩, ?_⟩
      rintro ⟨E₀, hE₀, E₁, hE₁, _, _, rfl⟩
      have hsub : E₀ ∪ E₁ ⊆ H :=
        union_subset (hE₀.trans (singleton_subset_iff.mpr ha)) (hE₁.trans sdiff_subset)
      exact ⟨hsub, IsHereditary.subset_mem hsub hHS⟩
  · rintro (⟨hfin, hle1⟩ | ⟨hfin, hnotS⟩)
    · exact mem_indecomposableSubsets_iff.mp
        (atMostOne_subset_indecomposableSubsets schreierOne
          (mem_atMostSubsets_iff.mpr ⟨hfin, hle1⟩))
    · refine ⟨hfin, ?_⟩
      rintro ⟨_, H₀, H₁, hne₀, hne₁, hdisj, hH_eq, hEq⟩
      have hex_min : ∃ m ∈ H, ∀ k ∈ H, m ≤ k := by
        have hneH : hfin.toFinset.Nonempty := (Finite.toFinset_nonempty hfin).mpr
          (hH_eq ▸ hne₀.mono subset_union_left)
        exact ⟨hfin.toFinset.min' hneH, hfin.mem_toFinset.mp (Finset.min'_mem _ hneH),
          fun k hk ↦ Finset.min'_le _ k (hfin.mem_toFinset.mpr hk)⟩
      obtain ⟨m, hmH, hm_min⟩ := hex_min
      have hH_gt : m + 1 < H.ncard := by
        by_contra hle
        push Not at hle
        refine hnotS ?_
        rw [schreierOne_def]
        exact ⟨mem_finiteSubsets_iff.mpr hfin,
          fun k hk ↦ hle.trans (Nat.add_le_add_right (hm_min k hk) 1)⟩
      have hfin₀ : H₀.Finite := hfin.subset (hH_eq ▸ subset_union_left)
      have hfin₁ : H₁.Finite := hfin.subset (hH_eq ▸ subset_union_right)
      have hbad (A B : Set ℕ) (hAfin : A.Finite) (hBfin : B.Finite)
          (hmA : m ∈ A) (hBne : B.Nonempty) (hd : Disjoint A B) (hAB : H = A ∪ B)
          (hdecomp : {E : Set ℕ | E ⊆ H ∧ E ∈ schreierOne} =
            {E : Set ℕ | ∃ E₀ ⊆ A, ∃ E₁ ⊆ B,
              E₀ ∈ schreierOne ∧ E₁ ∈ schreierOne ∧ E = E₀ ∪ E₁}) : False := by
        by_cases hA_big : m + 1 ≤ A.ncard
        · obtain ⟨F₀, hF₀sub, hF₀card⟩ :=
            (hAfin.toFinset.erase m).exists_subset_card_eq (n := m) (by
              rw [Finset.card_erase_of_mem (hAfin.mem_toFinset.mpr hmA),
                ← Set.ncard_eq_toFinset_card A hAfin]
              omega)
          let E₀ : Set ℕ := insert m (F₀ : Set ℕ)
          have hE₀A : E₀ ⊆ A := insert_subset hmA fun x hx ↦
            hAfin.mem_toFinset.mp (Finset.mem_of_mem_erase (hF₀sub hx))
          have hm_notF₀ : m ∉ (F₀ : Set ℕ) := fun hm' ↦
            (Finset.mem_erase.mp (hF₀sub hm')).1 rfl
          have hE₀card : E₀.ncard = m + 1 := by
            rw [ncard_insert_of_notMem hm_notF₀ (Finset.finite_toSet F₀),
              Set.ncard_coe_finset, hF₀card]
          have hE₀S : E₀ ∈ schreierOne := by
            rw [schreierOne_def]
            exact ⟨mem_finiteSubsets_iff.mpr (hAfin.subset hE₀A),
              fun k hk ↦ hE₀card ▸ Nat.add_le_add_right (hm_min k (hAB ▸ Or.inl (hE₀A hk))) 1⟩
          obtain ⟨b, hbB⟩ := hBne
          have hbS : ({b} : Set ℕ) ∈ schreierOne := singleton_mem_fhc schreierOne b
          have hmem : E₀ ∪ {b} ∈ {E : Set ℕ | E ⊆ H ∧ E ∈ schreierOne} := by
            rw [hdecomp]
            exact ⟨E₀, hE₀A, {b}, singleton_subset_iff.mpr hbB, hE₀S, hbS, rfl⟩
          have hb_notE₀ : b ∉ E₀ := fun hb0 ↦ disjoint_left.mp hd (hE₀A hb0) hbB
          have hcard_u : (E₀ ∪ {b}).ncard = m + 2 := by
            rw [union_singleton, ncard_insert_of_notMem hb_notE₀ (hAfin.subset hE₀A), hE₀card]
          have hS_mem := hmem.2
          rw [schreierOne_def] at hS_mem
          have hle_m := hS_mem.2 m (Or.inl (mem_insert m _))
          omega
        · push Not at hA_big
          have hcardH : H.ncard = A.ncard + B.ncard := by
            rw [hAB, ncard_union_eq hd hAfin hBfin]
          let req : ℕ := m + 2 - A.ncard
          have hreq_leB : req ≤ B.ncard := by omega
          obtain ⟨F₁, hF₁sub, hF₁card⟩ :=
            hBfin.toFinset.exists_subset_card_eq (n := req) (by
              rw [← Set.ncard_eq_toFinset_card B hBfin]; exact hreq_leB)
          let E₁ : Set ℕ := (F₁ : Set ℕ)
          have hE₁B : E₁ ⊆ B := fun x hx ↦ hBfin.mem_toFinset.mp (hF₁sub hx)
          have hE₁card : E₁.ncard = req := by rw [Set.ncard_coe_finset, hF₁card]
          have hAS : A ∈ schreierOne := by
            rw [schreierOne_def]
            exact ⟨mem_finiteSubsets_iff.mpr hAfin, fun k hk ↦ by
              have hmk := hm_min k (hAB ▸ Or.inl hk)
              omega⟩
          have hE₁S : E₁ ∈ schreierOne := by
            rw [schreierOne_def]
            exact ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet F₁), fun k hk ↦ by
              have hmk : m < k := lt_of_le_of_ne (hm_min k (hAB ▸ Or.inr (hE₁B hk)))
                (fun hkm ↦ disjoint_left.mp hd hmA (hkm ▸ hE₁B hk))
              have hApos : 1 ≤ A.ncard := (ncard_pos hAfin).mpr ⟨m, hmA⟩
              omega⟩
          have hmem : A ∪ E₁ ∈ {E : Set ℕ | E ⊆ H ∧ E ∈ schreierOne} := by
            rw [hdecomp]
            exact ⟨A, Subset.rfl, E₁, hE₁B, hAS, hE₁S, rfl⟩
          have hcard_u : (A ∪ E₁).ncard = m + 2 := by
            rw [ncard_union_eq (hd.mono_right hE₁B) hAfin (Finset.finite_toSet F₁), hE₁card]
            have hApos : 1 ≤ A.ncard := (ncard_pos hAfin).mpr ⟨m, hmA⟩
            omega
          have hS_mem := hmem.2
          rw [schreierOne_def] at hS_mem
          have hle_m := hS_mem.2 m (Or.inl hmA)
          omega
      rcases (hH_eq ▸ hmH : m ∈ H₀ ∪ H₁) with hm₀ | hm₁
      · exact hbad H₀ H₁ hfin₀ hfin₁ hm₀ hne₁ hdisj hH_eq hEq
      · refine hbad H₁ H₀ hfin₁ hfin₀ hm₁ hne₀ hdisj.symm (hH_eq.trans (union_comm _ _)) ?_
        rw [hEq]
        ext E
        refine ⟨fun ⟨E₀, hE₀, E₁, hE₁, hS₀, hS₁, hE_eq⟩ ↦
          ⟨E₁, hE₁, E₀, hE₀, hS₁, hS₀, hE_eq.trans (union_comm _ _)⟩,
          fun ⟨E₁, hE₁, E₀, hE₀, hS₁, hS₀, hE_eq⟩ ↦
          ⟨E₀, hE₀, E₁, hE₁, hS₀, hS₁, hE_eq.trans (union_comm _ _)⟩⟩

/-- $\max(\mathrm{ID}(\mathcal{S}_1)) = \emptyset$ (`ZOO-fin.tex:514`). -/
theorem maxSubsets_indecomposableSubsets_schreierOne :
    maxSubsets (indecomposableSubsets schreierOne) = ∅ := by
  ext H
  simp only [mem_maxSubsets_iff, mem_empty_iff_false, iff_false, not_and]
  intro hHid hmax
  have hfin : H.Finite := (mem_indecomposableSubsets_iff.mp hHid).1
  let M : ℕ := hfin.toFinset.sup id + 1
  let B : Set ℕ := H ∪ insert 0 (Finset.Icc M (M + 1) : Set ℕ)
  have hBfin : B.Finite := hfin.union ((Finset.finite_toSet _).insert 0)
  have h0B : 0 ∈ B := Or.inr (mem_insert 0 _)
  have hMB : M ∈ B :=
    Or.inr (mem_insert_of_mem 0 (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
  have hM1B : M + 1 ∈ B :=
    Or.inr (mem_insert_of_mem 0 (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
  have hB_notS : B ∉ schreierOne := by
    intro hBS
    rw [schreierOne_def] at hBS
    have hsub : ({0, M, M + 1} : Set ℕ) ⊆ B := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx'
      · exact h0B
      · rcases mem_insert_iff.mp hx' with rfl | hx''
        · exact hMB
        · exact mem_singleton_iff.mp hx'' ▸ hM1B
    have h3 : ({0, M, M + 1} : Set ℕ).ncard = 3 := by
      have h0not : (0 : ℕ) ∉ ({M, M + 1} : Set ℕ) := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        omega
      rw [ncard_insert_of_notMem h0not ((finite_singleton _).insert _), ncard_pair (by omega)]
    have hle := ncard_le_ncard hsub hBfin
    have hS0 := hBS.2 0 h0B
    omega
  have hBid : B ∈ indecomposableSubsets schreierOne := by
    rw [indecomposableSubsets_schreierOne]
    exact Or.inr ⟨mem_finiteSubsets_iff.mpr hBfin, hB_notS⟩
  have hBH : B = H := hmax B hBid subset_union_left
  have hMH : M ∈ H := hBH ▸ hMB
  have hle : M ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hMH)
  omega

/-- Restriction of an $\mathcal{F}$-decomposition to any subset $K \subseteq H$. -/
private theorem decomp_restrict_subset {Ω : Type*} {ℱ : Set (Set Ω)}
    {H H₀ H₁ K : Set Ω} (hKH : K ⊆ H)
    (hEq : {E : Set Ω | E ⊆ H ∧ E ∈ ℱ} =
      {E : Set Ω | ∃ E₀ ⊆ H₀, ∃ E₁ ⊆ H₁, E₀ ∈ ℱ ∧ E₁ ∈ ℱ ∧ E = E₀ ∪ E₁}) :
    {E : Set Ω | E ⊆ K ∧ E ∈ ℱ} =
      {E : Set Ω | ∃ E₀ ⊆ K ∩ H₀, ∃ E₁ ⊆ K ∩ H₁, E₀ ∈ ℱ ∧ E₁ ∈ ℱ ∧ E = E₀ ∪ E₁} := by
  ext E
  refine ⟨fun ⟨hEK, hEℱ⟩ ↦ ?_, ?_⟩
  · have hEH : E ∈ {F : Set Ω | F ⊆ H ∧ F ∈ ℱ} := ⟨hEK.trans hKH, hEℱ⟩
    rw [hEq] at hEH
    rcases hEH with ⟨E₀, hE₀, E₁, hE₁, hE₀ℱ, hE₁ℱ, rfl⟩
    exact ⟨E₀, subset_inter (subset_union_left.trans hEK) hE₀,
      E₁, subset_inter (subset_union_right.trans hEK) hE₁, hE₀ℱ, hE₁ℱ, rfl⟩
  · rintro ⟨E₀, hE₀, E₁, hE₁, hE₀ℱ, hE₁ℱ, rfl⟩
    have hmem : E₀ ∪ E₁ ∈ {F : Set Ω | F ⊆ H ∧ F ∈ ℱ} := by
      rw [hEq]
      exact ⟨E₀, hE₀.trans inter_subset_right, E₁, hE₁.trans inter_subset_right,
        hE₀ℱ, hE₁ℱ, rfl⟩
    exact ⟨union_subset (hE₀.trans inter_subset_left) (hE₁.trans inter_subset_left), hmem.2⟩

/-- Key union stability: if $H_1, H_2 \in \mathrm{ID}(\mathcal{F})$ have nonempty intersection, then
$H_1 \cup H_2 \in \mathrm{ID}(\mathcal{F})$. -/
theorem union_mem_indecomposableSubsets_of_nonempty_inter {Ω : Type*} {ℱ : Set (Set Ω)}
    {H₁ H₂ : Set Ω}
    (h₁ : H₁ ∈ indecomposableSubsets ℱ) (h₂ : H₂ ∈ indecomposableSubsets ℱ)
    (hne : (H₁ ∩ H₂).Nonempty) :
    H₁ ∪ H₂ ∈ indecomposableSubsets ℱ := by
  have hf₁ := (mem_indecomposableSubsets_iff.mp h₁).1
  have hf₂ := (mem_indecomposableSubsets_iff.mp h₂).1
  refine mem_indecomposableSubsets_iff.mpr ⟨hf₁.union hf₂, ?_⟩
  rintro ⟨_, A₀, A₁, hA₀ne, hA₁ne, hdisj, hU_eq, hEq⟩
  have hside (K : Set Ω) (hK : K ∈ indecomposableSubsets ℱ) (hKU : K ⊆ H₁ ∪ H₂) :
      K ⊆ A₀ ∨ K ⊆ A₁ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨x₀, hx₀K, hx₀A₀⟩ : (K ∩ A₁).Nonempty := by
      obtain ⟨x, hxK, hxnot₀⟩ := not_subset.mp hboth.1
      rcases (hU_eq ▸ hKU hxK : x ∈ A₀ ∪ A₁) with h | h
      · exact (hxnot₀ h).elim
      · exact ⟨x, hxK, h⟩
    obtain ⟨x₁, hx₁K, hx₁A₁⟩ : (K ∩ A₀).Nonempty := by
      obtain ⟨x, hxK, hxnot₁⟩ := not_subset.mp hboth.2
      rcases (hU_eq ▸ hKU hxK : x ∈ A₀ ∪ A₁) with h | h
      · exact ⟨x, hxK, h⟩
      · exact (hxnot₁ h).elim
    refine (mem_indecomposableSubsets_iff.mp hK).2
      ⟨mem_finiteSubsets_iff.mpr (mem_indecomposableSubsets_iff.mp hK).1,
        K ∩ A₀, K ∩ A₁, ⟨x₁, hx₁K, hx₁A₁⟩, ⟨x₀, hx₀K, hx₀A₀⟩,
        hdisj.mono inter_subset_right inter_subset_right, ?_,
        decomp_restrict_subset hKU hEq⟩
    ext z
    simp only [mem_inter_iff, mem_union]
    refine ⟨fun hzK ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases (hU_eq ▸ hKU hzK : z ∈ A₀ ∪ A₁) with h | h
    · exact Or.inl ⟨hzK, h⟩
    · exact Or.inr ⟨hzK, h⟩
  obtain ⟨x, hx₁, hx₂⟩ := hne
  rcases hside H₁ h₁ subset_union_left with h₁₀ | h₁₁ <;>
    rcases hside H₂ h₂ subset_union_right with h₂₀ | h₂₁
  · obtain ⟨y, hy₁⟩ := hA₁ne
    exact disjoint_left.mp hdisj ((union_subset h₁₀ h₂₀) (hU_eq.symm ▸ Or.inr hy₁)) hy₁
  · exact disjoint_left.mp hdisj (h₁₀ hx₁) (h₂₁ hx₂)
  · exact disjoint_left.mp hdisj (h₂₀ hx₂) (h₁₁ hx₁)
  · obtain ⟨y, hy₀⟩ := hA₀ne
    exact disjoint_left.mp hdisj hy₀ ((union_subset h₁₁ h₂₁) (hU_eq.symm ▸ Or.inl hy₀))

/-- **Remark 4.6(1) (`ZOO-fin.tex:517`)**: maximal $\mathcal{F}$-indecomposable sets are pairwise
disjoint. -/
theorem pairwise_disjoint_maxSubsets_indecomposableSubsets {Ω : Type*} (ℱ : Set (Set Ω)) :
    (maxSubsets (indecomposableSubsets ℱ)).Pairwise Disjoint := by
  intro H₁ h₁ H₂ h₂ hne
  rw [disjoint_iff_inter_eq_empty]
  by_contra hnon
  have hnon' : (H₁ ∩ H₂).Nonempty := nonempty_iff_ne_empty.mpr hnon
  have hu := union_mem_indecomposableSubsets_of_nonempty_inter
    (mem_maxSubsets_iff.mp h₁).1 (mem_maxSubsets_iff.mp h₂).1 hnon'
  have heq₁ : H₁ ∪ H₂ = H₁ := (mem_maxSubsets_iff.mp h₁).2 (H₁ ∪ H₂) hu subset_union_left
  have heq₂ : H₁ ∪ H₂ = H₂ := (mem_maxSubsets_iff.mp h₂).2 (H₁ ∪ H₂) hu subset_union_right
  exact hne (heq₁.symm.trans heq₂)

theorem indecomposableSubsets_atMostSubsets {X : Type*} {r : ℕ} (hr : 1 ≤ r) :
    indecomposableSubsets (atMostSubsets X r) =
      atMostSubsets X 1 ∪ {H ∈ finiteSubsets X | r < H.ncard} := by
  ext H
  rw [mem_indecomposableSubsets_iff]
  change (H.Finite ∧ ¬ IsDecomposable (atMostSubsets X r) H) ↔
    H ∈ atMostSubsets X 1 ∨ (H ∈ finiteSubsets X ∧ r < H.ncard)
  rw [mem_atMostSubsets_iff, mem_finiteSubsets_iff]
  refine ⟨fun ⟨hfin, hndec⟩ ↦ ?_, ?_⟩
  · by_cases hle1 : H.ncard ≤ 1
    · exact Or.inl ⟨hfin, hle1⟩
    · refine Or.inr ⟨hfin, lt_of_not_ge fun hle_r ↦ hndec ?_⟩
      obtain ⟨a, ha⟩ : H.Nonempty := (ncard_pos hfin).mp (by omega)
      have hne₁ : (H \ {a}).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty, subset_singleton_iff_eq] at he
        rcases he with rfl | rfl <;> simp at hle1
      refine ⟨mem_finiteSubsets_iff.mpr hfin, {a}, H \ {a}, singleton_nonempty a, hne₁,
        disjoint_sdiff_self_right, (union_sdiff_cancel (singleton_subset_iff.mpr ha)).symm, ?_⟩
      ext E
      refine ⟨fun ⟨hEH, hEr⟩ ↦ ?_, ?_⟩
      · rcases mem_atMostSubsets_iff.mp hEr with ⟨hEfin, hEcard⟩
        exact ⟨E ∩ {a}, inter_subset_right, E \ {a}, sdiff_subset_sdiff_left hEH,
          mem_atMostSubsets_iff.mpr ⟨hEfin.subset inter_subset_left,
            (ncard_le_ncard inter_subset_left hEfin).trans hEcard⟩,
          mem_atMostSubsets_iff.mpr ⟨hEfin.sdiff,
            (ncard_le_ncard sdiff_subset hEfin).trans hEcard⟩,
          (inter_union_sdiff E {a}).symm⟩
      · rintro ⟨E₀, hE₀, E₁, hE₁, _, _, rfl⟩
        have hsub : E₀ ∪ E₁ ⊆ H :=
          union_subset (hE₀.trans (singleton_subset_iff.mpr ha)) (hE₁.trans sdiff_subset)
        exact ⟨hsub, mem_atMostSubsets_iff.mpr ⟨hfin.subset hsub,
          (ncard_le_ncard hsub hfin).trans hle_r⟩⟩
  · rintro (⟨hfin, hle1⟩ | ⟨hfin, hgt⟩)
    · exact mem_indecomposableSubsets_iff.mp
        (atMostOne_subset_indecomposableSubsets _ (mem_atMostSubsets_iff.mpr ⟨hfin, hle1⟩))
    · refine ⟨hfin, ?_⟩
      rintro ⟨_, H₀, H₁, hne₀, hne₁, hdisj, hH_eq, hEq⟩
      have hf₀ : H₀.Finite := hfin.subset (hH_eq ▸ subset_union_left)
      have hf₁ : H₁.Finite := hfin.subset (hH_eq ▸ subset_union_right)
      by_cases h0big : r ≤ H₀.ncard
      · obtain ⟨F₀, hF₀, hcard₀⟩ := hf₀.toFinset.exists_subset_card_eq (n := r)
          (by rw [← Set.ncard_eq_toFinset_card H₀ hf₀]; exact h0big)
        obtain ⟨b, hb⟩ := hne₁
        let E₀ : Set X := F₀
        have hE₀H₀ : E₀ ⊆ H₀ := fun x hx ↦ hf₀.mem_toFinset.mp (hF₀ hx)
        have hmem : E₀ ∪ {b} ∈ {E : Set X | E ⊆ H ∧ E ∈ atMostSubsets X r} := by
          rw [hEq]
          exact ⟨E₀, hE₀H₀, {b}, singleton_subset_iff.mpr hb,
            mem_atMostSubsets_iff.mpr ⟨Finset.finite_toSet F₀,
              by rw [Set.ncard_coe_finset, hcard₀]⟩,
            mem_atMostSubsets_iff.mpr ⟨finite_singleton b, by simp [hr]⟩, rfl⟩
        have hbnot : b ∉ E₀ := fun hb0 ↦ disjoint_left.mp hdisj (hE₀H₀ hb0) hb
        have hcu : (E₀ ∪ {b}).ncard = r + 1 := by
          rw [union_singleton, ncard_insert_of_notMem hbnot (Finset.finite_toSet F₀),
            Set.ncard_coe_finset, hcard₀]
        have hle := (mem_atMostSubsets_iff.mp hmem.2).2
        omega
      · push Not at h0big
        have hsum : H.ncard = H₀.ncard + H₁.ncard := by
          rw [hH_eq, ncard_union_eq hdisj hf₀ hf₁]
        have h0pos : 1 ≤ H₀.ncard := (ncard_pos hf₀).mpr hne₀
        obtain ⟨F₁, hF₁, hcard₁⟩ := hf₁.toFinset.exists_subset_card_eq
          (n := r + 1 - H₀.ncard) (by
            rw [← Set.ncard_eq_toFinset_card H₁ hf₁]; omega)
        let E₁ : Set X := F₁
        have hE₁H₁ : E₁ ⊆ H₁ := fun x hx ↦ hf₁.mem_toFinset.mp (hF₁ hx)
        have hmem : H₀ ∪ E₁ ∈ {E : Set X | E ⊆ H ∧ E ∈ atMostSubsets X r} := by
          rw [hEq]
          exact ⟨H₀, Subset.rfl, E₁, hE₁H₁,
            mem_atMostSubsets_iff.mpr ⟨hf₀, h0big.le⟩,
            mem_atMostSubsets_iff.mpr ⟨Finset.finite_toSet F₁,
              by rw [Set.ncard_coe_finset, hcard₁]; omega⟩, rfl⟩
        have hcu : (H₀ ∪ E₁).ncard = r + 1 := by
          rw [ncard_union_eq (hdisj.mono_right hE₁H₁) hf₀ (Finset.finite_toSet F₁),
            Set.ncard_coe_finset, hcard₁]
          omega
        have hle := (mem_atMostSubsets_iff.mp hmem.2).2
        omega

theorem indecomposableSubsets_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    indecomposableSubsets (genFarahFamily V 𝒬) =
      atMostSubsets Ω 1 ∪
        ⋃ i : ι, {H : Set Ω | H ⊆ V i ∧
          (Subtype.val ⁻¹' H : Set (V i)) ∈ indecomposableSubsets (𝒬 i)} := by
  ext H
  refine ⟨fun hH ↦ ?_, ?_⟩
  · have hHfin := (mem_indecomposableSubsets_iff.mp hH).1
    by_cases hle1 : H.ncard ≤ 1
    · exact Or.inl (mem_atMostSubsets_iff.mpr ⟨hHfin, hle1⟩)
    · obtain ⟨a, haH⟩ : H.Nonempty := (ncard_pos hHfin).mp (by omega)
      obtain ⟨i, hai⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ a)
      have hHsub : H ⊆ V i := by
        by_contra hnot
        obtain ⟨b, hbH, hbi⟩ := not_subset.mp hnot
        refine (mem_indecomposableSubsets_iff.mp hH).2
          ⟨mem_finiteSubsets_iff.mpr hHfin, H ∩ V i, H \ V i, ⟨a, haH, hai⟩, ⟨b, hbH, hbi⟩,
            disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx.2), (inter_union_sdiff H (V i)).symm, ?_⟩
        ext E
        refine ⟨fun ⟨hEH, hEℱ⟩ ↦ ⟨E ∩ V i, inter_subset_inter_left _ hEH,
          E \ V i, sdiff_subset_sdiff_left hEH,
          IsHereditary.subset_mem inter_subset_left hEℱ,
          IsHereditary.subset_mem sdiff_subset hEℱ, (inter_union_sdiff E (V i)).symm⟩, ?_⟩
        rintro ⟨E₀, hE₀, E₁, hE₁, hE₀ℱ, hE₁ℱ, rfl⟩
        refine ⟨union_subset (hE₀.trans inter_subset_left) (hE₁.trans sdiff_subset),
          mem_genFarahFamily_iff.mpr ⟨(mem_genFarahFamily_iff.mp hE₀ℱ).1.union
            (mem_genFarahFamily_iff.mp hE₁ℱ).1, fun j ↦ ?_⟩⟩
        by_cases hji : j = i
        · subst hji
          have heq : (Subtype.val ⁻¹' (E₀ ∪ E₁) : Set (V j)) = Subtype.val ⁻¹' E₀ := by
            ext z; simp only [mem_preimage, mem_union, or_iff_left_iff_imp]
            exact fun hz1 ↦ ((hE₁ hz1).2 z.2).elim
          rw [heq]; exact (mem_genFarahFamily_iff.mp hE₀ℱ).2 j
        · have heq : (Subtype.val ⁻¹' (E₀ ∪ E₁) : Set (V j)) = Subtype.val ⁻¹' E₁ := by
            ext z; simp only [mem_preimage, mem_union, or_iff_right_iff_imp]
            exact fun hz0 ↦ (disjoint_left.mp (hdisj hji) z.2 (hE₀ hz0).2).elim
          rw [heq]; exact (mem_genFarahFamily_iff.mp hE₁ℱ).2 j
      refine Or.inr (mem_iUnion.mpr ⟨i, hHsub, mem_indecomposableSubsets_iff.mpr
        ⟨hHfin.preimage Subtype.val_injective.injOn, ?_⟩⟩)
      rintro ⟨_, G₀, G₁, hG₀ne, hG₁ne, hdG, hG_eq, hGEq⟩
      refine (mem_indecomposableSubsets_iff.mp hH).2
        ⟨mem_finiteSubsets_iff.mpr hHfin, Subtype.val '' G₀, Subtype.val '' G₁,
          hG₀ne.image _, hG₁ne.image _, disjoint_image_of_injective Subtype.val_injective hdG,
          by rw [← image_union, ← hG_eq, val_image_preimage_of_subset hHsub], ?_⟩
      ext E
      have hsub_iff (K : Set Ω) (hKV : K ⊆ V i) :
          K ∈ genFarahFamily V 𝒬 ↔ (Subtype.val ⁻¹' K : Set (V i)) ∈ 𝒬 i := by
        refine ⟨fun h ↦ (mem_genFarahFamily_iff.mp h).2 i, fun h ↦ ?_⟩
        refine mem_genFarahFamily_iff.mpr ⟨?_, fun j ↦ ?_⟩
        · have hf : (Subtype.val '' (Subtype.val ⁻¹' K : Set (V i))).Finite :=
            (IsFHC.finite h).image Subtype.val
          rwa [val_image_preimage_of_subset hKV] at hf
        · by_cases hji : j = i
          · subst hji; exact h
          · have h0 : (Subtype.val ⁻¹' K : Set (V j)) = ∅ := by
              ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false]
              exact fun hzK ↦ disjoint_left.mp (hdisj hji) z.2 (hKV hzK)
            rw [h0]; exact IsFHC.empty_mem
      refine ⟨fun ⟨hEH, hEℱ⟩ ↦ ?_, ?_⟩
      · have hpre : Subtype.val ⁻¹' E ∈ {F : Set (V i) | F ⊆ Subtype.val ⁻¹' H ∧ F ∈ 𝒬 i} :=
          ⟨preimage_mono hEH, (hsub_iff E (hEH.trans hHsub)).mp hEℱ⟩
        rw [hGEq] at hpre
        rcases hpre with ⟨F₀, hF₀, F₁, hF₁, hF₀𝒬, hF₁𝒬, hF_eq⟩
        refine ⟨Subtype.val '' F₀, image_mono hF₀, Subtype.val '' F₁, image_mono hF₁,
          (hsub_iff _ (Subtype.coe_image_subset _ _)).mpr
            (by rwa [Subtype.val_injective.preimage_image]),
          (hsub_iff _ (Subtype.coe_image_subset _ _)).mpr
            (by rwa [Subtype.val_injective.preimage_image]), ?_⟩
        rw [← image_union, ← hF_eq, val_image_preimage_of_subset (hEH.trans hHsub)]
      · rintro ⟨E₀, hE₀, E₁, hE₁, hE₀ℱ, hE₁ℱ, rfl⟩
        have hEV : E₀ ∪ E₁ ⊆ V i := union_subset
          (hE₀.trans (Subtype.coe_image_subset _ _)) (hE₁.trans (Subtype.coe_image_subset _ _))
        have hEH : E₀ ∪ E₁ ⊆ H := by
          have hu := union_subset_union hE₀ hE₁
          rwa [← image_union, ← hG_eq, val_image_preimage_of_subset hHsub] at hu
        refine ⟨hEH, (hsub_iff _ hEV).mpr ?_⟩
        have hmem : Subtype.val ⁻¹' (E₀ ∪ E₁) ∈ {F : Set (V i) |
            F ⊆ Subtype.val ⁻¹' H ∧ F ∈ 𝒬 i} := by
          rw [hGEq]
          refine ⟨Subtype.val ⁻¹' E₀, ?_, Subtype.val ⁻¹' E₁, ?_,
            (mem_genFarahFamily_iff.mp hE₀ℱ).2 i, (mem_genFarahFamily_iff.mp hE₁ℱ).2 i,
            preimage_union⟩
          · intro z hz; rcases hE₀ hz with ⟨w, hw, hwz⟩; exact Subtype.ext hwz ▸ hw
          · intro z hz; rcases hE₁ hz with ⟨w, hw, hwz⟩; exact Subtype.ext hwz ▸ hw
        exact hmem.2
  · rintro (h1 | hi)
    · exact atMostOne_subset_indecomposableSubsets _ h1
    · rcases mem_iUnion.mp hi with ⟨i, hHsub, hHid⟩
      have hfin : H.Finite := by
        rw [← val_image_preimage_of_subset hHsub]
        exact (mem_indecomposableSubsets_iff.mp hHid).1.image Subtype.val
      refine mem_indecomposableSubsets_iff.mpr ⟨hfin, ?_⟩
      rintro ⟨_, H₀, H₁, hne₀, hne₁, hd, hH_eq, hEq⟩
      have hz₀ : ∃ z : V i, z.1 ∈ H₀ :=
        let ⟨x, hx⟩ := hne₀; ⟨⟨x, hHsub (hH_eq ▸ Or.inl hx)⟩, hx⟩
      have hz₁ : ∃ z : V i, z.1 ∈ H₁ :=
        let ⟨x, hx⟩ := hne₁; ⟨⟨x, hHsub (hH_eq ▸ Or.inr hx)⟩, hx⟩
      refine (mem_indecomposableSubsets_iff.mp hHid).2
        ⟨mem_finiteSubsets_iff.mpr (mem_indecomposableSubsets_iff.mp hHid).1,
          Subtype.val ⁻¹' H₀, Subtype.val ⁻¹' H₁, hz₀, hz₁,
          disjoint_left.mpr (fun _ hx hy ↦ disjoint_left.mp hd hx hy),
          by rw [← preimage_union, ← hH_eq], ?_⟩
      ext F
      refine ⟨fun ⟨hFH, hF𝒬⟩ ↦ ?_, ?_⟩
      · have hE : Subtype.val '' F ∈ {E : Set Ω | E ⊆ H ∧ E ∈ genFarahFamily V 𝒬} := by
          refine ⟨fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hFH hz,
            mem_genFarahFamily_iff.mpr ⟨(IsFHC.finite hF𝒬).image Subtype.val, fun j ↦ ?_⟩⟩
          by_cases hji : j = i
          · subst hji; rwa [Subtype.val_injective.preimage_image]
          · have h0 : (Subtype.val ⁻¹' (Subtype.val '' F) : Set (V j)) = ∅ := by
              ext z; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false,
                not_exists, not_and]
              exact fun w _ hwz ↦ disjoint_left.mp (hdisj hji) z.2 (hwz ▸ w.2)
            rw [h0]; exact IsFHC.empty_mem
        rw [hEq] at hE
        rcases hE with ⟨E₀, hE₀, E₁, hE₁, hE₀ℱ, hE₁ℱ, hE_eq⟩
        exact ⟨Subtype.val ⁻¹' E₀, preimage_mono hE₀, Subtype.val ⁻¹' E₁, preimage_mono hE₁,
          (mem_genFarahFamily_iff.mp hE₀ℱ).2 i, (mem_genFarahFamily_iff.mp hE₁ℱ).2 i,
          by rw [← preimage_union, ← hE_eq, Subtype.val_injective.preimage_image]⟩
      · rintro ⟨F₀, hF₀, F₁, hF₁, hF₀𝒬, hF₁𝒬, rfl⟩
        have hmk (G : Set (V i)) (hG𝒬 : G ∈ 𝒬 i) : Subtype.val '' G ∈ genFarahFamily V 𝒬 := by
          refine mem_genFarahFamily_iff.mpr ⟨(IsFHC.finite hG𝒬).image Subtype.val, fun j ↦ ?_⟩
          by_cases hji : j = i
          · subst hji; rwa [Subtype.val_injective.preimage_image]
          · have h0 : (Subtype.val ⁻¹' (Subtype.val '' G) : Set (V j)) = ∅ := by
              ext z; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false,
                not_exists, not_and]
              exact fun w _ hwz ↦ disjoint_left.mp (hdisj hji) z.2 (hwz ▸ w.2)
            rw [h0]; exact IsFHC.empty_mem
        have hmem : Subtype.val '' F₀ ∪ Subtype.val '' F₁ ∈
            {E : Set Ω | E ⊆ H ∧ E ∈ genFarahFamily V 𝒬} := by
          rw [hEq]
          exact ⟨Subtype.val '' F₀, fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hF₀ hz,
            Subtype.val '' F₁, fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hF₁ hz,
            hmk F₀ hF₀𝒬, hmk F₁ hF₁𝒬, rfl⟩
        refine ⟨union_subset (hF₀.trans (hH_eq ▸ preimage_mono subset_union_left))
          (hF₁.trans (hH_eq ▸ preimage_mono subset_union_right)), ?_⟩
        have h2 := (mem_genFarahFamily_iff.mp hmem.2).2 i
        rwa [← image_union, Subtype.val_injective.preimage_image] at h2

/-- $\mathrm{ID}(\mathrm{Fh}) = [\mathbb{N}_+]^{\le 1} \cup \bigcup_{n \ge 1}
\{H \subseteq I_n : |H| > 2^{n-1}/n\}$ (`ZOO-fin.tex:515`). -/
theorem indecomposableSubsets_farahFamily :
    indecomposableSubsets farahFamily =
      atMostSubsets ℕ+ 1 ∪
        ⋃ n : ℕ+, {H : Set ℕ+ | H ⊆ dyadicBlock n ∧
          ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) < (H.ncard : ℝ)} := by
  rw [farahFamily_def,
    indecomposableSubsets_genFarahFamily dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock]
  ext H
  simp only [mem_union, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro (h1 | ⟨n, hHn, hpre⟩)
    · exact Or.inl h1
    · rw [farahBlockFamily_def, indecomposableSubsets_atMostSubsets (one_le_dyadic_farah_quota n),
        mem_union, mem_atMostSubsets_iff] at hpre
      have hcard := ncard_preimage_val_of_subset hHn
      rcases hpre with ⟨hfin, hle1⟩ | ⟨_, hgt⟩
      · refine Or.inl (mem_atMostSubsets_iff.mpr ⟨?_, hcard ▸ hle1⟩)
        rw [← val_image_preimage_of_subset hHn]
        exact hfin.image Subtype.val
      · refine Or.inr ⟨n, hHn, ?_⟩
        rw [hcard] at hgt
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
        rw [div_lt_iff₀ hn_pos]
        have hmul : 2 ^ ((n : ℕ) - 1) < H.ncard * (n : ℕ) :=
          (Nat.div_lt_iff_lt_mul n.pos).mp hgt
        exact_mod_cast hmul
  · rintro (h1 | ⟨n, hHn, hgt⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨n, hHn, ?_⟩
      rw [farahBlockFamily_def, indecomposableSubsets_atMostSubsets (one_le_dyadic_farah_quota n)]
      refine Or.inr ⟨mem_finiteSubsets_iff.mpr ?_, ?_⟩
      · exact ((coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).subset hHn).preimage
          Subtype.val_injective.injOn
      · rw [ncard_preimage_val_of_subset hHn, Nat.div_lt_iff_lt_mul n.pos]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
        rw [div_lt_iff₀ hn_pos] at hgt
        exact_mod_cast hgt

/-- $\max(\mathrm{ID}(\mathrm{Fh})) = \{I_n : n \ge 1\}$ (`ZOO-fin.tex:515`). -/
theorem maxSubsets_indecomposableSubsets_farahFamily :
    maxSubsets (indecomposableSubsets farahFamily) = range dyadicBlock := by
  have hmem_In (n : ℕ+) : dyadicBlock n ∈ indecomposableSubsets farahFamily := by
    rw [indecomposableSubsets_farahFamily]
    by_cases hn1 : n = 1
    · subst hn1
      refine Or.inl (mem_atMostSubsets_iff.mpr
        ⟨coe_dyadicBlockFinset 1 ▸ (dyadicBlockFinset 1).finite_toSet, ?_⟩)
      simp [ncard_dyadicBlock]
    · refine Or.inr (mem_iUnion.mpr ⟨n, Subset.rfl, ?_⟩)
      rw [ncard_dyadicBlock, Nat.cast_pow, Nat.cast_ofNat]
      have hn_gt : (1 : ℝ) < (n : ℝ) := by
        have h2 : 2 ≤ (n : ℕ) := by
          have hp := n.pos
          have hne : (n : ℕ) ≠ 1 := fun h ↦ hn1 (PNat.eq h)
          omega
        exact_mod_cast h2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℕ) - 1) := by positivity
      exact div_lt_self hpow_pos hn_gt
  have hsub_block {B : Set ℕ+} (hB : B ∈ indecomposableSubsets farahFamily)
      {x : ℕ+} (hxB : x ∈ B) : B ⊆ dyadicBlock (dyadicBlockOf x) := by
    rw [indecomposableSubsets_farahFamily] at hB
    rcases hB with h1 | hgt
    · rw [mem_atMostSubsets_iff] at h1
      intro y hyB
      have hyx : y = x := (subsingleton_of_ncard_le_one_aux h1.1 h1.2) hyB hxB
      exact hyx ▸ mem_dyadicBlock_dyadicBlockOf x
    · rcases mem_iUnion.mp hgt with ⟨n, hBn, _⟩
      have hn : n = dyadicBlockOf x := (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp (hBn hxB)).symm
      exact hn ▸ hBn
  ext H
  simp only [mem_maxSubsets_iff, mem_range]
  refine ⟨fun ⟨hHid, hmax⟩ ↦ ?_, ?_⟩
  · rcases eq_empty_or_nonempty H with rfl | ⟨x, hxH⟩
    · have heq : dyadicBlock 1 = ∅ := hmax (dyadicBlock 1) (hmem_In 1) (empty_subset _)
      have h1 : (1 : ℕ+) ∈ dyadicBlock 1 := by simp [mem_dyadicBlock_iff]
      rw [heq] at h1
      exact False.elim h1
    · exact ⟨dyadicBlockOf x, hmax _ (hmem_In _) (hsub_block hHid hxH)⟩
  · rintro ⟨n, rfl⟩
    have hne : (dyadicBlock n).Nonempty := by
      have hc : 0 < (dyadicBlock n).ncard := by rw [ncard_dyadicBlock]; positivity
      exact (ncard_pos (coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet)).mp hc
    obtain ⟨x, hxn⟩ := hne
    have hnx : dyadicBlockOf x = n := mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hxn
    refine ⟨hmem_In n, fun B hBid hnB ↦ ?_⟩
    exact Subset.antisymm (hnx ▸ hsub_block hBid (hnB hxn)) hnB

/-- **Remark 4.6(2) (`ZOO-fin.tex:517–518`)**: on a nontrivial set $\Omega$, a family
$\mathcal{F} \in \mathrm{FHC}(\Omega)$ is of the form $\mathrm{Fh}(\mathcal{Q})$ for a partition
into nonempty finite sets iff $\max(\mathrm{ID}(\mathcal{F}))$ covers $\Omega$; in that case,
$\mathcal{F}$ is the Farah family generated by
$(\mathcal{F} \upharpoonright H : H \in \max(\mathrm{ID}(\mathcal{F})))$. -/
theorem sUnion_maxSubsets_indecomposable_eq_univ_iff.{u} {Ω : Type u} [Nontrivial Ω]
    (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    (⋃₀ maxSubsets (indecomposableSubsets ℱ) = univ ↔
      ∃ (ι : Type u) (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) (_ : ∀ i, IsFHC (𝒬 i)),
        Pairwise (Disjoint on V) ∧ (⋃ i, V i = univ) ∧
        (∀ i, (V i).Finite ∧ (V i).Nonempty) ∧ ℱ = genFarahFamily V 𝒬) ∧
    (⋃₀ maxSubsets (indecomposableSubsets ℱ) = univ →
      ℱ = genFarahFamily
        (Subtype.val : maxSubsets (indecomposableSubsets ℱ) → Set Ω)
        (fun H ↦ restrictFamily ℱ H.1)) := by
  let ℳ := maxSubsets (indecomposableSubsets ℱ)
  have hcanon (hcov : ⋃₀ ℳ = univ) :
      ℱ = genFarahFamily (Subtype.val : ℳ → Set Ω) (fun H ↦ restrictFamily ℱ H.1) := by
    ext F
    rw [mem_genFarahFamily_iff]
    refine ⟨fun hF ↦ ⟨IsFHC.finite hF, fun H ↦ mem_restrictFamily_iff.mpr ?_⟩, ?_⟩
    · exact IsHereditary.subset_mem (image_preimage_subset Subtype.val F) hF
    · rintro ⟨hFfin, hslices⟩
      suffices ∀ n : ℕ, ∀ K : Set Ω, K.Finite → K.ncard = n →
          (∀ H : ℳ, (Subtype.val ⁻¹' K : Set H.1) ∈ restrictFamily ℱ H.1) → K ∈ ℱ from
        this F.ncard F hFfin rfl hslices
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro K hKfin hKcard hKslices
        rcases eq_empty_or_nonempty K with rfl | ⟨x, hxK⟩
        · exact IsFHC.empty_mem
        · obtain ⟨H, hHℳ, hxH⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
          by_cases hKH : K ⊆ H
          · have hmem := mem_restrictFamily_iff.mp (hKslices ⟨H, hHℳ⟩)
            rwa [val_image_preimage_of_subset hKH] at hmem
          · have hK_not_id : K ∉ indecomposableSubsets ℱ := fun hKid ↦ hKH (by
              have hu := union_mem_indecomposableSubsets_of_nonempty_inter hKid
                (mem_maxSubsets_iff.mp hHℳ).1 ⟨x, hxK, hxH⟩
              have heq : K ∪ H = H :=
                (mem_maxSubsets_iff.mp hHℳ).2 (K ∪ H) hu subset_union_right
              exact subset_union_left.trans heq.subset)
            have hKdec : IsDecomposable ℱ K := by
              by_contra hnd
              exact hK_not_id (mem_indecomposableSubsets_iff.mpr ⟨hKfin, hnd⟩)
            rcases hKdec with ⟨_, K₀, K₁, hne₀, hne₁, hdK, hK_eq, hKEq⟩
            have hf₀ : K₀.Finite := hKfin.subset (hK_eq ▸ subset_union_left)
            have hf₁ : K₁.Finite := hKfin.subset (hK_eq ▸ subset_union_right)
            have hpos₀ : 1 ≤ K₀.ncard := (ncard_pos hf₀).mpr hne₀
            have hpos₁ : 1 ≤ K₁.ncard := (ncard_pos hf₁).mpr hne₁
            have hsum : n = K₀.ncard + K₁.ncard := by
              rw [← hKcard, hK_eq, ncard_union_eq hdK hf₀ hf₁]
            have hK₀ℱ : K₀ ∈ ℱ := ih K₀.ncard (by omega) K₀ hf₀ rfl fun M ↦
              IsHereditary.subset_mem (preimage_mono (hK_eq ▸ subset_union_left)) (hKslices M)
            have hK₁ℱ : K₁ ∈ ℱ := ih K₁.ncard (by omega) K₁ hf₁ rfl fun M ↦
              IsHereditary.subset_mem (preimage_mono (hK_eq ▸ subset_union_right)) (hKslices M)
            have hmem : K ∈ {E : Set Ω | E ⊆ K ∧ E ∈ ℱ} := by
              rw [hKEq]
              exact ⟨K₀, Subset.rfl, K₁, Subset.rfl, hK₀ℱ, hK₁ℱ, hK_eq⟩
            exact hmem.2
  refine ⟨⟨fun hcov ↦ ?_, ?_⟩, hcanon⟩
  · refine ⟨ℳ, Subtype.val, fun H ↦ restrictFamily ℱ H.1, inferInstance,
      fun H₁ H₂ hne ↦ pairwise_disjoint_maxSubsets_indecomposableSubsets ℱ H₁.2 H₂.2
        (Subtype.coe_ne_coe.mpr hne),
      sUnion_eq_iUnion.symm.trans hcov,
      fun H ↦ ⟨(mem_indecomposableSubsets_iff.mp (mem_maxSubsets_iff.mp H.2).1).1, ?_⟩,
      hcanon hcov⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    obtain ⟨a⟩ := (inferInstance : Nonempty Ω)
    have ha_id : ({a} : Set Ω) ∈ indecomposableSubsets ℱ :=
      atMostOne_subset_indecomposableSubsets ℱ (mem_atMostSubsets_iff.mpr
        ⟨finite_singleton a, by simp⟩)
    have heq : ({a} : Set Ω) = H.1 :=
      (mem_maxSubsets_iff.mp H.2).2 {a} ha_id (hempty ▸ empty_subset _)
    exact singleton_ne_empty a (heq.trans hempty)
  · rintro ⟨ι, V, 𝒬, h𝒬, hdisj, hcov, hV, rfl⟩
    let _ := h𝒬
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    classical
    have _ : Finite (V i) := (hV i).1.to_subtype
    let _ : Fintype (V i) := Fintype.ofFinite (V i)
    let cand : Finset (Finset (V i)) := Finset.univ.filter fun G ↦
      ⟨x, hxi⟩ ∈ G ∧ (Subtype.val '' (G : Set (V i))) ∈ indecomposableSubsets (genFarahFamily V 𝒬)
    have hcand_ne : cand.Nonempty := ⟨{⟨x, hxi⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_singleton_self _, by
        simpa using atMostOne_subset_indecomposableSubsets (genFarahFamily V 𝒬)
          (mem_atMostSubsets_iff.mpr ⟨finite_singleton x, by simp⟩)⟩⟩
    obtain ⟨Gmax, hGmax, hmax_card⟩ := cand.exists_max_image Finset.card hcand_ne
    have hG_prop := (Finset.mem_filter.mp hGmax).2
    refine mem_sUnion.mpr ⟨Subtype.val '' (Gmax : Set (V i)), mem_maxSubsets_iff.mpr
      ⟨hG_prop.2, fun B hBid hsubB ↦ ?_⟩, ⟨⟨x, hxi⟩, hG_prop.1, rfl⟩⟩
    have hxB : x ∈ B := hsubB ⟨⟨x, hxi⟩, hG_prop.1, rfl⟩
    have hBsubV : B ⊆ V i := by
      rw [indecomposableSubsets_genFarahFamily hdisj hcov 𝒬] at hBid
      rcases hBid with h1 | hblk
      · rw [mem_atMostSubsets_iff] at h1
        intro y hyB
        exact (subsingleton_of_ncard_le_one_aux h1.1 h1.2 hyB hxB) ▸ hxi
      · rcases mem_iUnion.mp hblk with ⟨j, hBj, _⟩
        have hji : j = i := by
          by_contra hne
          exact disjoint_left.mp (hdisj hne) (hBj hxB) hxi
        exact hji ▸ hBj
    let GB : Finset (V i) := ((hV i).1.subset hBsubV |>.preimage Subtype.val_injective.injOn
      ).toFinset
    have hGB_coe : Subtype.val '' (GB : Set (V i)) = B := by
      have hc : (GB : Set (V i)) = Subtype.val ⁻¹' B := by ext z; simp [GB]
      rw [hc, val_image_preimage_of_subset hBsubV]
    have hGsubGB : Gmax ⊆ GB := fun z hz ↦ by
      simp only [GB, Finite.mem_toFinset, mem_preimage]
      exact hsubB ⟨z, hz, rfl⟩
    have hcard_le : GB.card ≤ Gmax.card := hmax_card GB (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [GB, hxB], hGB_coe.symm ▸ hBid⟩)
    have hEqG : Gmax = GB := Finset.eq_of_subset_of_card_le hGsubGB hcard_le
    rw [hEqG, hGB_coe]

end Indecomposable

end Papers.arxiv_2404_01733
