module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.TriangleComplex

import Mathlib.Tactic.FinCases

/-!
# Closedness of $X_4, X_5, X_6$ and Combinatorial Perimeter and Area of Euclidean Disks $D_6(r)$

This module verifies that the $4$-, $5$-, and $6$-valent equilateral triangle complexes `X4`, `X5`,
and `X6` are closed weak $2$-pseudomanifolds (and that `X6` has infinitely many vertices and
triangles), and establishes the exact combinatorial disk structure $D_6(r)$ around any vertex
`p : ℤ × ℤ` in `X6`:

- `Papers.arxiv_2404_04389.X4_isClosedWeakPseudomanifold`,
  `Papers.arxiv_2404_04389.X5_isClosedWeakPseudomanifold`,
  `Papers.arxiv_2404_04389.X6_isClosedWeakPseudomanifold`: `X4`, `X5`, and `X6` are closed weak
  $2$-pseudomanifolds.
- `Papers.arxiv_2404_04389.X6_infinite`, `Papers.arxiv_2404_04389.X6_triangles_infinite`: `X6`
  is infinite on `ℤ × ℤ`.
- `Papers.arxiv_2404_04389.hexDist`: the hexagonal graph metric on `ℤ × ℤ` generating `X6` disks.
- `Papers.arxiv_2404_04389.mem_combDisk_X6_iff`,
  `Papers.arxiv_2404_04389.mem_combDisk_X6_singleton_iff`,
  `Papers.arxiv_2404_04389.mem_combDisk_X6_triangle_iff`: exact characterization of `combDisk X6`
  via `hexDist p q ≤ r`.
- `Papers.arxiv_2404_04389.hexBoundaryEdge`,
  `Papers.arxiv_2404_04389.combBoundaryEdgesX6Equiv`,
  `Papers.arxiv_2404_04389.combPerimeter_X6_eq`,
  `Papers.arxiv_2404_04389.combArea_X6_eq`: explicit bijection between `combBoundaryEdges X6 p r`
  and `Fin 6 × Fin r` for `1 ≤ r`, yielding `combPerimeter X6 p r = 6 * r` and
  `combArea X6 p r = 6 * r ^ 2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Section 1:

- Closedness of $X_4, X_5, X_6$ and infinity of $X_6$ (`main.tex` lines 58–64, Figure 1):
  `X4_isClosedWeakPseudomanifold`, `X5_isClosedWeakPseudomanifold`,
  `X6_isClosedWeakPseudomanifold`, `X6_infinite`, `X6_triangles_infinite`.
- Hexagonal disk $D_6(r)$ and perimeter $P_6(r) = 6r$ (`main.tex` line 78):
  `hexDist`, `mem_combDisk_X6_singleton_iff`, `mem_combDisk_X6_triangle_iff`,
  `combBoundaryEdgesX6Equiv`, `combPerimeter_X6_eq`, `combArea_X6_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Closed Weak $2$-Pseudomanifold Verification for `X4`, `X5`, and `X6` -/

private lemma isClosedWeakPseudomanifold_of_encard_eq_two {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hpure : K.toPreAbstractSimplicialComplex.IsPure 2)
    (hdeg : ∀ ⦃ρ : Finset ι⦄, K.toPreAbstractSimplicialComplex.IsRidge 2 ρ →
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2) :
    K.IsClosedWeakPseudomanifold 2 := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff,
    AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff,
    AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  refine ⟨⟨hpure, fun ρ hρ ↦ le_of_eq (hdeg hρ)⟩, fun ρ hρ ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff] at hρ
  have h2 := hdeg hρ.1
  rw [h2] at hρ
  exact absurd hρ.2 (by decide)

private lemma isClosedWeakPseudomanifold_of_ncard_eq_two {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (hpure : K.toPreAbstractSimplicialComplex.IsPure 2)
    (hdeg : ∀ ⦃ρ : Finset ι⦄, K.toPreAbstractSimplicialComplex.IsRidge 2 ρ →
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard = 2) :
    K.IsClosedWeakPseudomanifold 2 := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff,
    AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff_ncard_of_finite hfin,
    AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  refine ⟨⟨hpure, fun ρ hρ ↦ le_of_eq (hdeg hρ)⟩, fun ρ hρ ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hfin] at hρ
  have h2 := hdeg hρ.1
  omega

private lemma subset_triple_of_card_two {α : Type*} [DecidableEq α] {a b c : α} {ρ : Finset α}
    (hsub : ρ ⊆ {a, b, c}) (hcard : ρ.card = 2) :
    ρ = {a, b} ∨ ρ = {a, c} ∨ ρ = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  have hx := hsub (Finset.mem_insert_self x {y})
  have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl) | exact Or.inl (Finset.pair_comm _ _)
    | exact Or.inr (Or.inl (Finset.pair_comm _ _)) | exact Or.inr (Or.inr (Finset.pair_comm _ _))

private lemma mem_X4_iff {τ : Finset (Fin 3 × Bool)} :
    τ ∈ X4 ↔ τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, x.1 = y.1 → x = y :=
  Iff.rfl

private lemma X4_isPure : X4.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  have hσ4 := mem_X4_iff.mp hσ
  let f : Fin 3 → Fin 3 × Bool := fun i ↦ if (i, true) ∈ σ then (i, true) else (i, false)
  have hfst : ∀ i : Fin 3, (f i).1 = i := fun i ↦ by dsimp [f]; split_ifs <;> rfl
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have := congrArg Prod.fst hij; rwa [hfst i, hfst j] at this
  refine ⟨Finset.univ.image f, mem_X4_iff.mpr ⟨⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
    fun x hx y hy hxy ↦ ?_⟩, fun ⟨i, b⟩ hib ↦ ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    rw [hfst i, hfst j] at hxy; subst hxy; rfl
  · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    dsimp [f]
    cases b
    · exact ite_eq_right_iff.mpr fun ht ↦ absurd (hσ4.2 (i, true) ht (i, false) hib rfl) (by simp)
    · exact ite_eq_left_iff.mpr fun hnt ↦ absurd hib hnt
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma X4_ridge_incidentFacets_ncard ⦃ρ : Finset (Fin 3 × Bool)⦄
    (hρ : X4.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (X4.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  have hρ4 := mem_X4_iff.mp hρ.1
  have himg_card : (ρ.image Prod.fst).card = 2 := by
    rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦ hρ4.2 x hx y hy hxy, hρ.2]
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card] : (Finset.univ \ ρ.image Prod.fst).card = 1)
  have hk_not : k ∉ ρ.image Prod.fst :=
    (Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)).2
  have hmem_ins : ∀ b : Bool,
      insert (k, b) ρ ∈ X4.toPreAbstractSimplicialComplex.incidentFacets 2 ρ := fun b ↦ by
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    have hkb : (k, b) ∉ ρ := fun h ↦ hk_not (Finset.mem_image_of_mem Prod.fst h)
    refine ⟨mem_X4_iff.mpr ⟨⟨(k, b), Finset.mem_insert_self _ _⟩, fun x hx y hy hxy ↦ ?_⟩,
      Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hkb, hρ.2]⟩
    rcases Finset.mem_insert.mp hx with rfl | hxρ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyρ
    · rfl
    · dsimp at hxy; rw [hxy] at hk_not; exact absurd (Finset.mem_image_of_mem Prod.fst hyρ) hk_not
    · dsimp at hxy; rw [← hxy] at hk_not; exact absurd (Finset.mem_image_of_mem Prod.fst hxρ) hk_not
    · exact hρ4.2 x hxρ y hyρ hxy
  have hset : X4.toPreAbstractSimplicialComplex.incidentFacets 2 ρ =
      {insert (k, false) ρ, insert (k, true) ρ} := by
    ext σ
    simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hσ, hρσ, hσc⟩
      have hσ4 := mem_X4_iff.mp hσ
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hρσ, hσc, hρ.2] : (σ \ ρ).card = 1)
      obtain ⟨hzσ, hzρ⟩ := Finset.mem_sdiff.mp (hz_eq.symm ▸ Finset.mem_singleton_self z)
      have hz1 : z.1 ∉ ρ.image Prod.fst := fun himg ↦ by
        obtain ⟨w, hwρ, hw1⟩ := Finset.mem_image.mp himg
        exact hzρ (hσ4.2 z hzσ w (hρσ hwρ) hw1.symm ▸ hwρ)
      have hzk : z.1 = k := Finset.mem_singleton.mp
        (hk_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz1⟩)
      have hσ_eq : σ = insert z ρ := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hzσ, hρσ⟩)
        (by rw [Finset.card_insert_of_notMem hzρ, hρ.2, hσc])).symm
      rcases z with ⟨i, b⟩
      dsimp at hzk; subst hzk
      cases b <;> [exact Or.inl hσ_eq; exact Or.inr hσ_eq]
    · rintro (rfl | rfl)
      · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp (hmem_ins false)
      · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp (hmem_ins true)
  have hne : insert (k, false) ρ ≠ insert (k, true) ρ := fun h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self (k, false) ρ) with h1 | h2
    · cases h1
    · exact hk_not (Finset.mem_image_of_mem Prod.fst h2)
  rw [hset, Set.ncard_pair hne]

/-- The octahedron `X4` is a closed weak $2$-pseudomanifold. -/
theorem X4_isClosedWeakPseudomanifold : X4.IsClosedWeakPseudomanifold 2 :=
  isClosedWeakPseudomanifold_of_ncard_eq_two
    ((Finset.univ : Finset (Finset (Fin 3 × Bool))).finite_toSet.subset
      fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    X4_isPure X4_ridge_incidentFacets_ncard

private lemma mem_X5_iff {τ : Finset IcosaVertex} :
    τ ∈ X5 ↔ τ.Nonempty ∧ ((∃ v, τ = {v}) ∨ ∃ T ∈ icosaTriFinset, τ ⊆ T) :=
  Iff.rfl

private lemma mem_icosaTriFinset_iff {T : Finset IcosaVertex} :
    T ∈ icosaTriFinset ↔ ∃ i : Fin 5,
      T = {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inr true} ∨
      T = {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i)} ∨
      T = {Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1))} ∨
      T = {Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1)), Sum.inr false} := by
  change T ∈ Finset.univ.biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]

private lemma icosaTriFinset_card_three_aux :
    ∀ T ∈ icosaTriFinset, T.card = 3 := by
  rintro T hT
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := mem_icosaTriFinset_iff.mp hT <;> fin_cases i <;> decide

private lemma X5_isPure : X5.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, ⟨v, rfl⟩ | ⟨T, hT, hσT⟩⟩ := mem_X5_iff.mp hσ
  · have htri : ∀ T ∈ icosaTriFinset, v ∈ T →
        ∃ T' ∈ X5.toPreAbstractSimplicialComplex, {v} ⊆ T' ∧ T'.card = 3 := fun T hT hv ↦
      ⟨T, mem_X5_iff.mpr ⟨Finset.card_pos.mp (by rw [icosaTriFinset_card_three_aux T hT]; omega),
        Or.inr ⟨T, hT, Finset.Subset.rfl⟩⟩, Finset.singleton_subset_iff.mpr hv,
        icosaTriFinset_card_three_aux T hT⟩
    rcases v with (i | i) | b
    · exact htri _ (mem_icosaTriFinset_iff.mpr ⟨i, Or.inl rfl⟩) (by simp)
    · exact htri _ (mem_icosaTriFinset_iff.mpr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩) (by simp)
    · cases b
      · exact htri _ (mem_icosaTriFinset_iff.mpr ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩) (by simp)
      · exact htri _ (mem_icosaTriFinset_iff.mpr ⟨0, Or.inl rfl⟩) (by simp)
  · exact ⟨T, mem_X5_iff.mpr
      ⟨Finset.card_pos.mp (by rw [icosaTriFinset_card_three_aux T hT]; omega),
       Or.inr ⟨T, hT, Finset.Subset.rfl⟩⟩, hσT, icosaTriFinset_card_three_aux T hT⟩

private lemma X5_ridge_incidentFacets_ncard ⦃ρ : Finset IcosaVertex⦄
    (hρ : X5.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (X5.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  have hset : X5.toPreAbstractSimplicialComplex.incidentFacets 2 ρ =
      ↑(icosaTriFinset.filter fun T ↦ ρ ⊆ T) := by
    ext σ
    simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨hσ, hρσ, hσc⟩
      obtain ⟨_, ⟨v, rfl⟩ | ⟨T, hT, hσT⟩⟩ := mem_X5_iff.mp hσ
      · simp at hσc
      · have hTeq : σ = T := Finset.eq_of_subset_of_card_le hσT
          (by rw [hσc, icosaTriFinset_card_three_aux T hT])
        subst hTeq; exact ⟨hT, hρσ⟩
    · rintro ⟨hT, hρT⟩
      have hTc := icosaTriFinset_card_three_aux σ hT
      exact ⟨mem_X5_iff.mpr ⟨Finset.card_pos.mp (by omega), Or.inr ⟨σ, hT, Finset.Subset.rfl⟩⟩,
        hρT, hTc⟩
  rw [hset, Set.ncard_coe_finset]
  obtain ⟨_, ⟨v, rfl⟩ | ⟨T₀, hT₀, hρT₀⟩⟩ := mem_X5_iff.mp hρ.1
  · have := hρ.2; simp at this
  · obtain ⟨i, rfl | rfl | rfl | rfl⟩ := mem_icosaTriFinset_iff.mp hT₀ <;>
      rcases subset_triple_of_card_two hρT₀ hρ.2 with rfl | rfl | rfl <;>
      fin_cases i <;> decide

/-- The icosahedron `X5` is a closed weak $2$-pseudomanifold. -/
theorem X5_isClosedWeakPseudomanifold : X5.IsClosedWeakPseudomanifold 2 :=
  isClosedWeakPseudomanifold_of_ncard_eq_two
    ((Finset.univ : Finset (Finset IcosaVertex)).finite_toSet.subset
      fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    X5_isPure X5_ridge_incidentFacets_ncard

/-- The lower generating triangle `{(x, y), (x + 1, y), (x, y + 1)}` of `X6`. -/
def x6LowerTri (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x + 1, y), (x, y + 1)}

/-- The upper generating triangle `{(x + 1, y + 1), (x + 1, y), (x, y + 1)}` of `X6`. -/
def x6UpperTri (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x + 1, y + 1), (x + 1, y), (x, y + 1)}

private lemma mem_x6GeneratingTriangles_iff {T : Finset (ℤ × ℤ)} :
    T ∈ x6GeneratingTriangles ↔ ∃ x y : ℤ, T = x6LowerTri x y ∨ T = x6UpperTri x y :=
  Iff.rfl

private lemma mem_X6_iff {τ : Finset (ℤ × ℤ)} :
    τ ∈ X6 ↔ τ.Nonempty ∧ ((∃ v, τ = {v}) ∨ ∃ T ∈ x6GeneratingTriangles, τ ⊆ T) :=
  Iff.rfl

private lemma x6LowerTri_card (x y : ℤ) : (x6LowerTri x y).card = 3 := by
  dsimp [x6LowerTri]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

private lemma x6UpperTri_card (x y : ℤ) : (x6UpperTri x y).card = 3 := by
  dsimp [x6UpperTri]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

private lemma mem_triangles_X6_iff {T : Finset (ℤ × ℤ)} :
    T ∈ triangles X6 ↔ ∃ x y : ℤ, T = x6LowerTri x y ∨ T = x6UpperTri x y := by
  rw [mem_triangles_iff, mem_X6_iff]
  constructor
  · rintro ⟨⟨_, ⟨v, rfl⟩ | ⟨T₀, hT₀, hsub⟩⟩, hc⟩
    · simp at hc
    · obtain ⟨x, y, rfl | rfl⟩ := mem_x6GeneratingTriangles_iff.mp hT₀
      · exact ⟨x, y, Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hc, x6LowerTri_card]))⟩
      · exact ⟨x, y, Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hc, x6UpperTri_card]))⟩
  · rintro ⟨x, y, rfl | rfl⟩
    · exact ⟨⟨⟨_, Finset.mem_insert_self _ _⟩,
        Or.inr ⟨_, mem_x6GeneratingTriangles_iff.mpr ⟨x, y, Or.inl rfl⟩, Finset.Subset.rfl⟩⟩,
        x6LowerTri_card x y⟩
    · exact ⟨⟨⟨_, Finset.mem_insert_self _ _⟩,
        Or.inr ⟨_, mem_x6GeneratingTriangles_iff.mpr ⟨x, y, Or.inr rfl⟩, Finset.Subset.rfl⟩⟩,
        x6UpperTri_card x y⟩

private lemma x6LowerTri_inj {x y x' y' : ℤ} (h : x6LowerTri x y = x6LowerTri x' y') :
    x = x' ∧ y = y' := by
  have h1 : (x, y) ∈ x6LowerTri x' y' := h ▸ Finset.mem_insert_self _ _
  have h2 : (x', y') ∈ x6LowerTri x y := h.symm ▸ Finset.mem_insert_self _ _
  simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  omega

private lemma x6UpperTri_inj {x y x' y' : ℤ} (h : x6UpperTri x y = x6UpperTri x' y') :
    x = x' ∧ y = y' := by
  have h1 : (x + 1, y + 1) ∈ x6UpperTri x' y' := h ▸ Finset.mem_insert_self _ _
  have h2 : (x' + 1, y' + 1) ∈ x6UpperTri x y := h.symm ▸ Finset.mem_insert_self _ _
  simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  omega

private lemma x6LowerTri_ne_x6UpperTri (x y x' y' : ℤ) :
    x6LowerTri x y ≠ x6UpperTri x' y' := by
  intro h
  have h1 : (x, y) ∈ x6UpperTri x' y' := h ▸ Finset.mem_insert_self _ _
  have h2 : (x + 1, y) ∈ x6UpperTri x' y' :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h3 : (x, y + 1) ∈ x6UpperTri x' y' :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 h3
  omega

private lemma X6_edge_iff {ρ : Finset (ℤ × ℤ)} :
    (ρ ∈ X6 ∧ ρ.card = 2) ↔ ∃ x y : ℤ,
      ρ = {(x, y), (x + 1, y)} ∨ ρ = {(x, y), (x, y + 1)} ∨ ρ = {(x + 1, y), (x, y + 1)} := by
  constructor
  · rintro ⟨hρ, hc⟩
    obtain ⟨_, ⟨v, rfl⟩ | ⟨T, hT, hsub⟩⟩ := mem_X6_iff.mp hρ
    · simp at hc
    · obtain ⟨x, y, rfl | rfl⟩ := mem_x6GeneratingTriangles_iff.mp hT
      · rcases subset_triple_of_card_two hsub hc with rfl | rfl | rfl
        · exact ⟨x, y, Or.inl rfl⟩
        · exact ⟨x, y, Or.inr (Or.inl rfl)⟩
        · exact ⟨x, y, Or.inr (Or.inr rfl)⟩
      · rcases subset_triple_of_card_two hsub hc with rfl | rfl | rfl
        · exact ⟨x + 1, y, Or.inr (Or.inl (Finset.pair_comm _ _))⟩
        · exact ⟨x, y + 1, Or.inl (Finset.pair_comm _ _)⟩
        · exact ⟨x, y, Or.inr (Or.inr rfl)⟩
  · rintro ⟨x, y, rfl | rfl | rfl⟩ <;>
      refine ⟨mem_X6_iff.mpr ⟨by simp, Or.inr ⟨x6LowerTri x y,
        mem_x6GeneratingTriangles_iff.mpr ⟨x, y, Or.inl rfl⟩,
        by simp [x6LowerTri, Finset.insert_subset_iff]⟩⟩, Finset.card_pair (by simp)⟩

private lemma incidentFacets_X6_of_pair {e : Finset (ℤ × ℤ)} {x₁ y₁ x₂ y₂ : ℤ}
    (hsub : e ⊆ x6LowerTri x₁ y₁) (hsub2 : e ⊆ x6UpperTri x₂ y₂)
    (hL : ∀ a b : ℤ, e ⊆ x6LowerTri a b → a = x₁ ∧ b = y₁)
    (hU : ∀ a b : ℤ, e ⊆ x6UpperTri a b → a = x₂ ∧ b = y₂) :
    X6.toPreAbstractSimplicialComplex.incidentFacets 2 e =
      {x6LowerTri x₁ y₁, x6UpperTri x₂ y₂} := by
  ext T
  simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hT, heT, hTc⟩
    obtain ⟨a, b, rfl | rfl⟩ := mem_triangles_X6_iff.mp ⟨hT, hTc⟩
    · obtain ⟨rfl, rfl⟩ := hL a b heT; exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := hU a b heT; exact Or.inr rfl
  · rintro (rfl | rfl)
    · have hT := mem_triangles_X6_iff.mpr ⟨x₁, y₁, Or.inl rfl⟩; exact ⟨hT.1, hsub, hT.2⟩
    · have hT := mem_triangles_X6_iff.mpr ⟨x₂, y₂, Or.inr rfl⟩; exact ⟨hT.1, hsub2, hT.2⟩

private lemma incidentFacets_X6_horiz (x y : ℤ) :
    X6.toPreAbstractSimplicialComplex.incidentFacets 2 {(x, y), (x + 1, y)} =
      {x6LowerTri x y, x6UpperTri x (y - 1)} :=
  incidentFacets_X6_of_pair (by simp [x6LowerTri])
    (by simp only [x6UpperTri, Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind)
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x + 1, y)))
      simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x + 1, y)))
      simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)

private lemma incidentFacets_X6_vert (x y : ℤ) :
    X6.toPreAbstractSimplicialComplex.incidentFacets 2 {(x, y), (x, y + 1)} =
      {x6LowerTri x y, x6UpperTri (x - 1) y} :=
  incidentFacets_X6_of_pair (by simp [x6LowerTri])
    (by simp only [x6UpperTri, Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind)
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x, y + 1)))
      simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x, y + 1)))
      simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)

private lemma incidentFacets_X6_diag (x y : ℤ) :
    X6.toPreAbstractSimplicialComplex.incidentFacets 2 {(x + 1, y), (x, y + 1)} =
      {x6LowerTri x y, x6UpperTri x y} :=
  incidentFacets_X6_of_pair (by simp [x6LowerTri]) (by simp [x6UpperTri])
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x + 1, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x, y + 1)))
      simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)
    (fun a b h ↦ by
      have h1 := h (Finset.mem_insert_self (x + 1, y) _)
      have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (x, y + 1)))
      simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨by omega, by omega⟩)

private lemma X6_isPure : X6.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, ⟨⟨x, y⟩, rfl⟩ | ⟨T, hT, hσT⟩⟩ := mem_X6_iff.mp hσ
  · have ht := mem_triangles_X6_iff.mpr ⟨x, y, Or.inl rfl⟩
    exact ⟨x6LowerTri x y, ht.1, by simp [x6LowerTri], ht.2⟩
  · obtain ⟨x, y, rfl | rfl⟩ := mem_x6GeneratingTriangles_iff.mp hT
    · have ht := mem_triangles_X6_iff.mpr ⟨x, y, Or.inl rfl⟩
      exact ⟨x6LowerTri x y, ht.1, hσT, ht.2⟩
    · have ht := mem_triangles_X6_iff.mpr ⟨x, y, Or.inr rfl⟩
      exact ⟨x6UpperTri x y, ht.1, hσT, ht.2⟩

private lemma X6_ridge_incidentFacets_encard ⦃ρ : Finset (ℤ × ℤ)⦄
    (hρ : X6.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (X6.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨x, y, rfl | rfl | rfl⟩ := X6_edge_iff.mp ⟨hρ.1, hρ.2⟩
  · rw [incidentFacets_X6_horiz, Set.encard_pair (x6LowerTri_ne_x6UpperTri _ _ _ _)]
  · rw [incidentFacets_X6_vert, Set.encard_pair (x6LowerTri_ne_x6UpperTri _ _ _ _)]
  · rw [incidentFacets_X6_diag, Set.encard_pair (x6LowerTri_ne_x6UpperTri _ _ _ _)]

/-- The Euclidean $6$-valent complex `X6` is a closed weak $2$-pseudomanifold. -/
theorem X6_isClosedWeakPseudomanifold : X6.IsClosedWeakPseudomanifold 2 :=
  isClosedWeakPseudomanifold_of_encard_eq_two X6_isPure X6_ridge_incidentFacets_encard

/-- `X6` has infinitely many vertices (`ℤ × ℤ` is infinite). -/
theorem X6_infinite : Infinite (ℤ × ℤ) :=
  inferInstance

/-- `X6` contains infinitely many triangles. -/
theorem X6_triangles_infinite : (triangles X6).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ x6LowerTri n 0)
    (fun _ _ h ↦ (x6LowerTri_inj h).1) (fun n ↦ mem_triangles_X6_iff.mpr ⟨n, 0, Or.inl rfl⟩)

/-! ### 2. Hexagonal Metric `hexDist` and Exact Combinatorial Disks `combDisk X6 p r` -/

/-- Hexagonal graph distance on `ℤ × ℤ` in the $6$-valent triangulation `X6`. -/
def hexDist (p q : ℤ × ℤ) : ℕ :=
  max (q.1 - p.1).natAbs (max (q.2 - p.2).natAbs (q.1 - p.1 + (q.2 - p.2)).natAbs)

/-- Definitional unfolding of `hexDist`. -/
theorem hexDist_def (p q : ℤ × ℤ) :
    hexDist p q =
      max (q.1 - p.1).natAbs (max (q.2 - p.2).natAbs (q.1 - p.1 + (q.2 - p.2)).natAbs) := by
  rfl

/-- `hexDist p p = 0`. -/
@[simp]
theorem hexDist_self (p : ℤ × ℤ) : hexDist p p = 0 := by
  simp [hexDist_def]

/-- `hexDist` is symmetric. -/
theorem hexDist_comm (p q : ℤ × ℤ) : hexDist p q = hexDist q p := by
  rw [hexDist_def, hexDist_def]
  rw [show (q.1 - p.1).natAbs = (p.1 - q.1).natAbs by omega,
    show (q.2 - p.2).natAbs = (p.2 - q.2).natAbs by omega,
    show (q.1 - p.1 + (q.2 - p.2)).natAbs = (p.1 - q.1 + (p.2 - q.2)).natAbs by omega]

/-- Characterization of `hexDist p q ≤ r` via linear `ℤ` inequalities. -/
theorem hexDist_le_iff {p q : ℤ × ℤ} {r : ℕ} :
    hexDist p q ≤ r ↔
      -(r : ℤ) ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ r ∧
      -(r : ℤ) ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ r ∧
      -(r : ℤ) ≤ q.1 - p.1 + (q.2 - p.2) ∧ q.1 - p.1 + (q.2 - p.2) ≤ r := by
  rw [hexDist_def]; omega

/-- `hexDist p q = 0 ↔ p = q`. -/
@[simp]
theorem hexDist_eq_zero_iff {p q : ℤ × ℤ} : hexDist p q = 0 ↔ p = q := by
  rw [← Nat.le_zero, hexDist_le_iff]
  exact ⟨fun h ↦ Prod.ext (by omega) (by omega), fun h ↦ by subst h; omega⟩

private lemma forall_mem_x6LowerTri_le_iff {p : ℤ × ℤ} {r : ℕ} {a b : ℤ} :
    (∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ↔
      -(r : ℤ) ≤ a - p.1 ∧ a - p.1 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) ≤ b - p.2 ∧ b - p.2 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) ≤ a - p.1 + (b - p.2) ∧ a - p.1 + (b - p.2) ≤ (r : ℤ) - 1 := by
  constructor
  · intro h
    have h1 := hexDist_le_iff.mp (h (a, b) (by simp [x6LowerTri]))
    have h2 := hexDist_le_iff.mp (h (a + 1, b) (by simp [x6LowerTri]))
    have h3 := hexDist_le_iff.mp (h (a, b + 1) (by simp [x6LowerTri]))
    omega
  · intro h q hq
    simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [hexDist_le_iff]; rcases hq with rfl | rfl | rfl <;> omega

private lemma forall_mem_x6UpperTri_le_iff {p : ℤ × ℤ} {r : ℕ} {a b : ℤ} :
    (∀ q ∈ x6UpperTri a b, hexDist p q ≤ r) ↔
      -(r : ℤ) ≤ a - p.1 ∧ a - p.1 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) ≤ b - p.2 ∧ b - p.2 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) - 1 ≤ a - p.1 + (b - p.2) ∧ a - p.1 + (b - p.2) ≤ (r : ℤ) - 2 := by
  constructor
  · intro h
    have h1 := hexDist_le_iff.mp (h (a + 1, b + 1) (by simp [x6UpperTri]))
    have h2 := hexDist_le_iff.mp (h (a + 1, b) (by simp [x6UpperTri]))
    have h3 := hexDist_le_iff.mp (h (a, b + 1) (by simp [x6UpperTri]))
    omega
  · intro h q hq
    simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton] at hq
    rw [hexDist_le_iff]; rcases hq with rfl | rfl | rfl <;> omega

private lemma hexDist_step_le {p q q' : ℤ × ℤ} {T : Finset (ℤ × ℤ)}
    (hT : T ∈ triangles X6) (hq : q ∈ T) (hq' : q' ∈ T) :
    hexDist p q' ≤ hexDist p q + 1 := by
  rw [hexDist_le_iff]
  have hqle := hexDist_le_iff.mp (le_refl (hexDist p q))
  obtain ⟨x, y, rfl | rfl⟩ := mem_triangles_X6_iff.mp hT
  · simp only [x6LowerTri, Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> omega
  · simp only [x6UpperTri, Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> omega

private lemma exists_x6_tri_closer (p q : ℤ × ℤ) {r : ℕ} (hq : hexDist p q = r + 1) :
    ∃ T ∈ triangles X6, q ∈ T ∧ ∃ u ∈ T, hexDist p u ≤ r := by
  have hqle := hexDist_le_iff.mp hq.le
  have hne : q ≠ p := fun h ↦ by subst h; simp at hq
  have hof : ∀ a b u, q ∈ x6LowerTri a b → u ∈ x6LowerTri a b → hexDist p u ≤ r →
      ∃ T ∈ triangles X6, q ∈ T ∧ ∃ v ∈ T, hexDist p v ≤ r := fun a b u hqT huT hud ↦
    ⟨x6LowerTri a b, mem_triangles_X6_iff.mpr ⟨a, b, Or.inl rfl⟩, hqT, u, huT, hud⟩
  by_cases hx1 : 0 < q.1 - p.1
  · by_cases hy1 : 0 ≤ q.2 - p.2
    · exact hof (q.1 - 1) q.2 (q.1 - 1, q.2) (by simp [x6LowerTri]) (by simp [x6LowerTri])
        (hexDist_le_iff.mpr (by omega))
    · exact hof (q.1 - 1) q.2 (q.1 - 1, q.2 + 1) (by simp [x6LowerTri]) (by simp [x6LowerTri])
        (hexDist_le_iff.mpr (by omega))
  · by_cases hx2 : q.1 - p.1 = 0
    · by_cases hy2 : 0 < q.2 - p.2
      · exact hof q.1 (q.2 - 1) (q.1, q.2 - 1) (by simp [x6LowerTri]) (by simp [x6LowerTri])
          (hexDist_le_iff.mpr (by omega))
      · have : q.2 - p.2 < 0 := (by omega : q.2 - p.2 < 0 ∨ q.2 - p.2 = 0).resolve_right
          fun h ↦ hne (Prod.ext (by omega) (by omega))
        exact hof q.1 q.2 (q.1, q.2 + 1) (by simp [x6LowerTri]) (by simp [x6LowerTri])
          (hexDist_le_iff.mpr (by omega))
    · by_cases hy3 : 0 < q.2 - p.2
      · exact hof q.1 (q.2 - 1) (q.1 + 1, q.2 - 1) (by simp [x6LowerTri]) (by simp [x6LowerTri])
          (hexDist_le_iff.mpr (by omega))
      · exact hof q.1 q.2 (q.1 + 1, q.2) (by simp [x6LowerTri]) (by simp [x6LowerTri])
          (hexDist_le_iff.mpr (by omega))

private lemma exists_mem_tri_hexDist_le {p : ℤ × ℤ} {r : ℕ} {T : Finset (ℤ × ℤ)}
    (hT : T ∈ triangles X6) (hball : ∀ q ∈ T, hexDist p q ≤ r + 1) :
    ∃ u ∈ T, hexDist p u ≤ r := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, y, rfl | rfl⟩ := mem_triangles_X6_iff.mp hT
  · have hb := forall_mem_x6LowerTri_le_iff.mp hball
    have g1 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x, y) (by simp [x6LowerTri])))
    have g2 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x + 1, y) (by simp [x6LowerTri])))
    have g3 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x, y + 1) (by simp [x6LowerTri])))
    omega
  · have hb := forall_mem_x6UpperTri_le_iff.mp hball
    have g1 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x + 1, y + 1) (by simp [x6UpperTri])))
    have g2 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x + 1, y) (by simp [x6UpperTri])))
    have g3 := hexDist_le_iff.not.mp (Nat.not_le.mpr (hnot (x, y + 1) (by simp [x6UpperTri])))
    omega

private lemma exists_tri_of_edge_in_ball {p : ℤ × ℤ} {r : ℕ} (hr : 1 ≤ r)
    {e : Finset (ℤ × ℤ)} (heX6 : e ∈ X6) (hec : e.card = 2)
    (hball : ∀ q ∈ e, hexDist p q ≤ r) :
    ∃ T ∈ triangles X6, e ⊆ T ∧ ∀ q ∈ T, hexDist p q ≤ r := by
  obtain ⟨x, y, rfl | rfl | rfl⟩ := X6_edge_iff.mp ⟨heX6, hec⟩
  · have h1 := hexDist_le_iff.mp (hball (x, y) (by simp))
    have h2 := hexDist_le_iff.mp (hball (x + 1, y) (by simp))
    by_cases hy : y - p.2 < r
    · exact ⟨x6LowerTri x y, mem_triangles_X6_iff.mpr ⟨x, y, Or.inl rfl⟩, by simp [x6LowerTri],
        forall_mem_x6LowerTri_le_iff.mpr (by omega)⟩
    · exact ⟨x6UpperTri x (y - 1), mem_triangles_X6_iff.mpr ⟨x, y - 1, Or.inr rfl⟩,
        by simp only [x6UpperTri, Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind,
        forall_mem_x6UpperTri_le_iff.mpr (by omega)⟩
  · have h1 := hexDist_le_iff.mp (hball (x, y) (by simp))
    have h2 := hexDist_le_iff.mp (hball (x, y + 1) (by simp))
    by_cases hx : x - p.1 < r
    · exact ⟨x6LowerTri x y, mem_triangles_X6_iff.mpr ⟨x, y, Or.inl rfl⟩, by simp [x6LowerTri],
        forall_mem_x6LowerTri_le_iff.mpr (by omega)⟩
    · exact ⟨x6UpperTri (x - 1) y, mem_triangles_X6_iff.mpr ⟨x - 1, y, Or.inr rfl⟩,
        by simp only [x6UpperTri, Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind,
        forall_mem_x6UpperTri_le_iff.mpr (by omega)⟩
  · have h1 := hexDist_le_iff.mp (hball (x + 1, y) (by simp))
    have h2 := hexDist_le_iff.mp (hball (x, y + 1) (by simp))
    by_cases hsum : -(r : ℤ) ≤ x - p.1 + (y - p.2)
    · exact ⟨x6LowerTri x y, mem_triangles_X6_iff.mpr ⟨x, y, Or.inl rfl⟩, by simp [x6LowerTri],
        forall_mem_x6LowerTri_le_iff.mpr (by omega)⟩
    · exact ⟨x6UpperTri x y, mem_triangles_X6_iff.mpr ⟨x, y, Or.inr rfl⟩, by simp [x6UpperTri],
        forall_mem_x6UpperTri_le_iff.mpr (by omega)⟩

/-- Exact characterization of all faces of `combDisk X6 p r` via `hexDist`. -/
theorem mem_combDisk_X6_iff (p : ℤ × ℤ) (r : ℕ) (τ : Finset (ℤ × ℤ)) :
    τ ∈ combDisk X6 p r ↔ τ ∈ X6 ∧ ∀ q ∈ τ, hexDist p q ≤ r := by
  induction r generalizing τ with
  | zero =>
    rw [mem_combDisk_zero_iff]
    refine ⟨fun h ↦ h ▸ ⟨X6.singleton_mem p, fun q hq ↦ by simp [Finset.mem_singleton.mp hq]⟩,
      fun ⟨hτ, hball⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨(X6.isRelLowerSet_faces hτ).1, fun q hq ↦ by
          rw [← hexDist_eq_zero_iff, hexDist_comm, ← Nat.le_zero]; exact hball q hq⟩⟩
  | succ r ih =>
    rw [mem_combDisk_succ_iff]
    constructor
    · rintro (hτ | ⟨hne, T, hT, hτT, u, hu, huT⟩)
      · obtain ⟨hτX, hball⟩ := (ih τ).mp hτ
        exact ⟨hτX, fun q hq ↦ (hball q hq).trans (Nat.le_succ r)⟩
      · have hud : hexDist p u ≤ r := ((ih {u}).mp hu).2 u (Finset.mem_singleton_self u)
        exact ⟨(X6.isRelLowerSet_faces hT.1).2 hτT hne,
          fun q hq ↦ (hexDist_step_le hT huT (hτT hq)).trans (Nat.add_le_add_right hud 1)⟩
    · rintro ⟨hτX, hball⟩
      have hsing : ∀ v, τ = {v} → τ ∈ combDisk X6 p r ∨ (τ.Nonempty ∧
          ∃ T ∈ triangles X6, τ ⊆ T ∧ ∃ u, {u} ∈ combDisk X6 p r ∧ u ∈ T) := by
        rintro v rfl
        rcases Nat.lt_or_eq_of_le (hball v (Finset.mem_singleton_self v)) with hvlt | hveq
        · exact Or.inl ((ih {v}).mpr ⟨X6.singleton_mem v, fun q hq ↦ by
            rw [Finset.mem_singleton.mp hq]; exact Nat.lt_succ_iff.mp hvlt⟩)
        · obtain ⟨T, hT, hvT, u, huT, hud⟩ := exists_x6_tri_closer p v hveq
          exact Or.inr ⟨Finset.singleton_nonempty v, T, hT, Finset.singleton_subset_iff.mpr hvT,
            u, (ih {u}).mpr ⟨X6.singleton_mem u,
              fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hud⟩, huT⟩
      obtain ⟨hne, ⟨v, rfl⟩ | ⟨T₀, hT₀, hsub⟩⟩ := mem_X6_iff.mp hτX
      · exact hsing v rfl
      · have hcard_le : τ.card ≤ 3 := by
          obtain ⟨x, y, rfl | rfl⟩ := mem_x6GeneratingTriangles_iff.mp hT₀
          · exact (Finset.card_le_card hsub).trans (x6LowerTri_card x y).le
          · exact (Finset.card_le_card hsub).trans (x6UpperTri_card x y).le
        have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hne
        rcases (by omega : τ.card = 1 ∨ τ.card = 2 ∨ τ.card = 3) with hc1 | hc2 | hc3
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1; exact hsing v hv
        · obtain ⟨T, hT, hτT, hTball⟩ := exists_tri_of_edge_in_ball (Nat.succ_pos r) hτX hc2 hball
          obtain ⟨u, huT, hud⟩ := exists_mem_tri_hexDist_le hT hTball
          exact Or.inr ⟨hne, T, hT, hτT, u, (ih {u}).mpr ⟨X6.singleton_mem u,
            fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hud⟩, huT⟩
        · obtain ⟨u, huT, hud⟩ := exists_mem_tri_hexDist_le ⟨hτX, hc3⟩ hball
          exact Or.inr ⟨hne, τ, ⟨hτX, hc3⟩, Finset.Subset.rfl, u, (ih {u}).mpr
            ⟨X6.singleton_mem u, fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hud⟩, huT⟩

/-- A singleton `{q}` lies in `combDisk X6 p r` iff `hexDist p q ≤ r`. -/
theorem mem_combDisk_X6_singleton_iff (p : ℤ × ℤ) (r : ℕ) (q : ℤ × ℤ) :
    {q} ∈ combDisk X6 p r ↔ hexDist p q ≤ r := by
  rw [mem_combDisk_X6_iff]
  exact ⟨fun h ↦ h.2 q (Finset.mem_singleton_self q),
    fun h ↦ ⟨X6.singleton_mem q, fun q' hq' ↦ by rwa [Finset.mem_singleton.mp hq']⟩⟩

/-- A triangle `T` of `X6` lies in `combDisk X6 p r` iff all three vertices lie within
`hexDist ≤ r`. -/
theorem mem_combDisk_X6_triangle_iff (p : ℤ × ℤ) (r : ℕ) {T : Finset (ℤ × ℤ)}
    (hT : T ∈ triangles X6) :
    T ∈ combDisk X6 p r ↔ ∀ q ∈ T, hexDist p q ≤ r := by
  rw [mem_combDisk_X6_iff]
  exact and_iff_right hT.1

/-! ### 3. Boundary Edges of $D_6(r)$ and $P_6(r) = 6r$ -/

/-- The `Fin 6 × Fin r`-indexed boundary edges of the hexagonal combinatorial disk `combDisk X6 p r`
around `p` (ordered counterclockwise around the six sides of length `r`). -/
def hexBoundaryEdge (p : ℤ × ℤ) (r : ℕ) : Fin 6 × Fin r → Finset (ℤ × ℤ)
  | (⟨0, _⟩, j) => {(p.1 + r, p.2 - r + j), (p.1 + r, p.2 - r + j + 1)}
  | (⟨1, _⟩, j) => {(p.1 + r - j, p.2 + j), (p.1 + r - j - 1, p.2 + j + 1)}
  | (⟨2, _⟩, j) => {(p.1 - j, p.2 + r), (p.1 - j - 1, p.2 + r)}
  | (⟨3, _⟩, j) => {(p.1 - r, p.2 + r - j), (p.1 - r, p.2 + r - j - 1)}
  | (⟨4, _⟩, j) => {(p.1 - r + j, p.2 - j), (p.1 - r + j + 1, p.2 - j - 1)}
  | (⟨5, _⟩, j) => {(p.1 + j, p.2 - r), (p.1 + j + 1, p.2 - r)}

private lemma pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    rw [Finset.ext_iff] at h
    have ha := (h a).mp (Finset.mem_insert_self a {b})
    have hb := (h b).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hc := (h c).mpr (Finset.mem_insert_self c {d})
    have hd := (h d).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private lemma hexBoundaryEdge_inj (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (hexBoundaryEdge p r) := by
  rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
  have hj1 : (j₁ : ℕ) < r := j₁.isLt
  have hj2 : (j₂ : ℕ) < r := j₂.isLt
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [hexBoundaryEdge, pair_eq_pair_iff, Prod.mk.injEq] at heq <;>
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    first | (exfalso; omega) | (have hj : j₁ = j₂ := Fin.ext (by omega); subst hj; rfl)

private lemma mem_combBoundaryEdges_X6_iff {p : ℤ × ℤ} {r : ℕ} {e : Finset (ℤ × ℤ)} :
    e ∈ combBoundaryEdges X6 p r ↔
      e ∈ combDisk X6 p r ∧ e.card = 2 ∧
        ((combDisk X6 p r).incidentFacets 2 e).encard = 1 := by
  rw [mem_combBoundaryEdges_iff, PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨⟨-, ρ, hρ, heρ⟩, hec⟩
    rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff,
      PreAbstractSimplicialComplex.isRidge_iff] at hρ
    have heq : e = ρ := Finset.eq_of_subset_of_card_le heρ (by rw [hec, hρ.1.2])
    subst heq; exact ⟨hρ.1.1, hec, hρ.2⟩
  · rintro ⟨he, hec, he_enc⟩
    refine ⟨⟨Finset.card_pos.mp (by omega), e, ?_, Finset.Subset.rfl⟩, hec⟩
    rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff,
      PreAbstractSimplicialComplex.isRidge_iff]
    exact ⟨⟨he, hec⟩, he_enc⟩

private lemma encard_incidentFacets_combDisk_X6_eq_one {p : ℤ × ℤ} {r : ℕ}
    {e T₁ T₂ : Finset (ℤ × ℤ)} (hne : T₁ ≠ T₂)
    (hinc : X6.toPreAbstractSimplicialComplex.incidentFacets 2 e = {T₁, T₂}) :
    ((combDisk X6 p r).incidentFacets 2 e).encard = 1 ↔
      (T₁ ∈ combDisk X6 p r ∧ T₂ ∉ combDisk X6 p r) ∨
      (T₁ ∉ combDisk X6 p r ∧ T₂ ∈ combDisk X6 p r) := by
  have hsub_inc : (combDisk X6 p r).incidentFacets 2 e =
      {T | T ∈ ({T₁, T₂} : Set (Finset (ℤ × ℤ))) ∧ T ∈ combDisk X6 p r} := by
    ext T
    simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hTD, heT, hTc⟩
      have hTX : T ∈ X6.toPreAbstractSimplicialComplex.incidentFacets 2 e :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨combDisk_subset_complex X6 p r hTD, heT, hTc⟩
      rw [hinc] at hTX
      exact ⟨hTX, hTD⟩
    · rintro ⟨hT12, hTD⟩
      rw [← hinc, PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hT12
      exact ⟨hTD, hT12.2⟩
  rw [hsub_inc]
  by_cases h1 : T₁ ∈ combDisk X6 p r <;> by_cases h2 : T₂ ∈ combDisk X6 p r
  · have hp : {T | T ∈ ({T₁, T₂} : Set (Finset (ℤ × ℤ))) ∧ T ∈ combDisk X6 p r} = {T₁, T₂} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)⟩⟩
    rw [hp, Set.encard_pair hne]; simp [h1, h2]
  · have hs : {T | T ∈ ({T₁, T₂} : Set (Finset (ℤ × ℤ))) ∧ T ∈ combDisk X6 p r} = {T₁} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hT⟩ ↦ h.elim id (fun he ↦ absurd (he ▸ hT) h2), fun he ↦ ⟨Or.inl he, he ▸ h1⟩⟩
    rw [hs, Set.encard_singleton]; simp [h1, h2]
  · have hs : {T | T ∈ ({T₁, T₂} : Set (Finset (ℤ × ℤ))) ∧ T ∈ combDisk X6 p r} = {T₂} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hT⟩ ↦ h.elim (fun he ↦ absurd (he ▸ hT) h1) id, fun he ↦ ⟨Or.inr he, he ▸ h2⟩⟩
    rw [hs, Set.encard_singleton]; simp [h1, h2]
  · have hemp : {T | T ∈ ({T₁, T₂} : Set (Finset (ℤ × ℤ))) ∧ T ∈ combDisk X6 p r} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hT⟩ <;> contradiction
    rw [hemp, Set.encard_empty]; simp [h1, h2]

private lemma combBoundaryEdges_X6_of_pair {p : ℤ × ℤ} {r : ℕ} {e T₁ T₂ : Finset (ℤ × ℤ)}
    (heX : e ∈ X6) (hec : e.card = 2) (hball : ∀ q ∈ e, hexDist p q ≤ r)
    (hT₁ : T₁ ∈ triangles X6) (hT₂ : T₂ ∈ triangles X6) (hne : T₁ ≠ T₂)
    (hinc : X6.toPreAbstractSimplicialComplex.incidentFacets 2 e = {T₁, T₂})
    (h1 : (∀ q ∈ T₁, hexDist p q ≤ r) ∧ ¬ (∀ q ∈ T₂, hexDist p q ≤ r) ∨
      ¬ (∀ q ∈ T₁, hexDist p q ≤ r) ∧ (∀ q ∈ T₂, hexDist p q ≤ r)) :
    e ∈ combBoundaryEdges X6 p r := by
  rw [mem_combBoundaryEdges_X6_iff]
  refine ⟨(mem_combDisk_X6_iff p r e).mpr ⟨heX, hball⟩, hec, ?_⟩
  rw [encard_incidentFacets_combDisk_X6_eq_one hne hinc,
    mem_combDisk_X6_triangle_iff p r hT₁, mem_combDisk_X6_triangle_iff p r hT₂]
  exact h1

private lemma hexBoundaryEdge_mem (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) (x : Fin 6 × Fin r) :
    hexBoundaryEdge p r x ∈ combBoundaryEdges X6 p r := by
  rcases x with ⟨s, j⟩
  have hj : (j : ℕ) < r := j.isLt
  have hb : ∀ q ∈ hexBoundaryEdge p r (s, j), hexDist p q ≤ r := by
    fin_cases s <;> intro q hq <;>
      simp only [hexBoundaryEdge, Finset.mem_insert, Finset.mem_singleton] at hq <;>
      rw [hexDist_le_iff] <;> rcases hq with rfl | rfl <;> omega
  have hvert : ∀ {a b : ℤ} (he : hexBoundaryEdge p r (s, j) = {(a, b), (a, b + 1)}),
      ((∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        ¬ (∀ q ∈ x6UpperTri (a - 1) b, hexDist p q ≤ r) ∨
       ¬ (∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        (∀ q ∈ x6UpperTri (a - 1) b, hexDist p q ≤ r)) →
      hexBoundaryEdge p r (s, j) ∈ combBoundaryEdges X6 p r := fun he hxor ↦ by
    have heX := X6_edge_iff.mpr ⟨_, _, Or.inr (Or.inl he)⟩
    exact combBoundaryEdges_X6_of_pair heX.1 heX.2 hb (mem_triangles_X6_iff.mpr ⟨_, _, Or.inl rfl⟩)
      (mem_triangles_X6_iff.mpr ⟨_, _, Or.inr rfl⟩) (x6LowerTri_ne_x6UpperTri _ _ _ _)
      (he ▸ incidentFacets_X6_vert _ _) hxor
  have hhoriz : ∀ {a b : ℤ} (he : hexBoundaryEdge p r (s, j) = {(a, b), (a + 1, b)}),
      ((∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        ¬ (∀ q ∈ x6UpperTri a (b - 1), hexDist p q ≤ r) ∨
       ¬ (∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        (∀ q ∈ x6UpperTri a (b - 1), hexDist p q ≤ r)) →
      hexBoundaryEdge p r (s, j) ∈ combBoundaryEdges X6 p r := fun he hxor ↦ by
    have heX := X6_edge_iff.mpr ⟨_, _, Or.inl he⟩
    exact combBoundaryEdges_X6_of_pair heX.1 heX.2 hb (mem_triangles_X6_iff.mpr ⟨_, _, Or.inl rfl⟩)
      (mem_triangles_X6_iff.mpr ⟨_, _, Or.inr rfl⟩) (x6LowerTri_ne_x6UpperTri _ _ _ _)
      (he ▸ incidentFacets_X6_horiz _ _) hxor
  have hdiag : ∀ {a b : ℤ} (he : hexBoundaryEdge p r (s, j) = {(a + 1, b), (a, b + 1)}),
      ((∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        ¬ (∀ q ∈ x6UpperTri a b, hexDist p q ≤ r) ∨
       ¬ (∀ q ∈ x6LowerTri a b, hexDist p q ≤ r) ∧
        (∀ q ∈ x6UpperTri a b, hexDist p q ≤ r)) →
      hexBoundaryEdge p r (s, j) ∈ combBoundaryEdges X6 p r := fun he hxor ↦ by
    have heX := X6_edge_iff.mpr ⟨_, _, Or.inr (Or.inr he)⟩
    exact combBoundaryEdges_X6_of_pair heX.1 heX.2 hb (mem_triangles_X6_iff.mpr ⟨_, _, Or.inl rfl⟩)
      (mem_triangles_X6_iff.mpr ⟨_, _, Or.inr rfl⟩) (x6LowerTri_ne_x6UpperTri _ _ _ _)
      (he ▸ incidentFacets_X6_diag _ _) hxor
  fin_cases s
  · refine hvert (a := p.1 + r) (b := p.2 - r + j) rfl (Or.inr ⟨fun h ↦ ?_, ?_⟩)
    · have := forall_mem_x6LowerTri_le_iff.mp h; omega
    · exact forall_mem_x6UpperTri_le_iff.mpr (by omega)
  · refine hdiag (a := p.1 + r - j - 1) (b := p.2 + j) ?_ (Or.inl ⟨?_, fun h ↦ ?_⟩)
    · exact pair_eq_pair_iff.mpr (Or.inl ⟨Prod.ext (by omega) rfl, Prod.ext (by omega) rfl⟩)
    · exact forall_mem_x6LowerTri_le_iff.mpr (by omega)
    · have := forall_mem_x6UpperTri_le_iff.mp h; omega
  · refine hhoriz (a := p.1 - j - 1) (b := p.2 + r) ?_ (Or.inr ⟨fun h ↦ ?_, ?_⟩)
    · exact pair_eq_pair_iff.mpr (Or.inr ⟨Prod.ext (by omega) rfl, Prod.ext (by omega) rfl⟩)
    · have := forall_mem_x6LowerTri_le_iff.mp h; omega
    · exact forall_mem_x6UpperTri_le_iff.mpr (by omega)
  · refine hvert (a := p.1 - r) (b := p.2 + r - j - 1) ?_ (Or.inl ⟨?_, fun h ↦ ?_⟩)
    · exact pair_eq_pair_iff.mpr (Or.inr ⟨Prod.ext rfl (by omega), Prod.ext rfl (by omega)⟩)
    · exact forall_mem_x6LowerTri_le_iff.mpr (by omega)
    · have := forall_mem_x6UpperTri_le_iff.mp h; omega
  · refine hdiag (a := p.1 - r + j) (b := p.2 - j - 1) ?_ (Or.inr ⟨fun h ↦ ?_, ?_⟩)
    · exact pair_eq_pair_iff.mpr (Or.inr ⟨Prod.ext rfl (by omega), Prod.ext (by omega) (by omega)⟩)
    · have := forall_mem_x6LowerTri_le_iff.mp h; omega
    · exact forall_mem_x6UpperTri_le_iff.mpr (by omega)
  · refine hhoriz (a := p.1 + j) (b := p.2 - r) rfl (Or.inl ⟨?_, fun h ↦ ?_⟩)
    · exact forall_mem_x6LowerTri_le_iff.mpr (by omega)
    · have := forall_mem_x6UpperTri_le_iff.mp h; omega

private lemma hexBoundaryEdge_surj (p : ℤ × ℤ) {r : ℕ}
    {e : Finset (ℤ × ℤ)} (he : e ∈ combBoundaryEdges X6 p r) :
    ∃ x : Fin 6 × Fin r, hexBoundaryEdge p r x = e := by
  obtain ⟨heD, hec, he_enc⟩ := mem_combBoundaryEdges_X6_iff.mp he
  obtain ⟨heX, hball⟩ := (mem_combDisk_X6_iff p r e).mp heD
  obtain ⟨a, b, rfl | rfl | rfl⟩ := X6_edge_iff.mp ⟨heX, hec⟩
  · have ha := hexDist_le_iff.mp (hball (a, b) (by simp))
    have hb := hexDist_le_iff.mp (hball (a + 1, b) (by simp))
    have hxor := (encard_incidentFacets_combDisk_X6_eq_one
      (x6LowerTri_ne_x6UpperTri _ _ _ _) (incidentFacets_X6_horiz a b)).mp he_enc
    rw [mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a, b, Or.inl rfl⟩),
      mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a, b - 1, Or.inr rfl⟩),
      forall_mem_x6LowerTri_le_iff, forall_mem_x6UpperTri_le_iff] at hxor
    rcases hxor with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩
    · have hbr : b - p.2 = -(r : ℤ) := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = a - p.1 :=
        ⟨(a - p.1).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨5, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inl ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩
    · have hbr : b - p.2 = r := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = p.1 - 1 - a :=
        ⟨(p.1 - 1 - a).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨2, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inr ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩
  · have ha := hexDist_le_iff.mp (hball (a, b) (by simp))
    have hb := hexDist_le_iff.mp (hball (a, b + 1) (by simp))
    have hxor := (encard_incidentFacets_combDisk_X6_eq_one
      (x6LowerTri_ne_x6UpperTri _ _ _ _) (incidentFacets_X6_vert a b)).mp he_enc
    rw [mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a, b, Or.inl rfl⟩),
      mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a - 1, b, Or.inr rfl⟩),
      forall_mem_x6LowerTri_le_iff, forall_mem_x6UpperTri_le_iff] at hxor
    rcases hxor with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩
    · have har : a - p.1 = -(r : ℤ) := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = r - 1 - (b - p.2) :=
        ⟨(r - 1 - (b - p.2)).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨3, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inr ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩
    · have har : a - p.1 = r := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = b - p.2 + r :=
        ⟨(b - p.2 + r).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨0, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inl ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩
  · have ha := hexDist_le_iff.mp (hball (a + 1, b) (by simp))
    have hb := hexDist_le_iff.mp (hball (a, b + 1) (by simp))
    have hxor := (encard_incidentFacets_combDisk_X6_eq_one
      (x6LowerTri_ne_x6UpperTri _ _ _ _) (incidentFacets_X6_diag a b)).mp he_enc
    rw [mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a, b, Or.inl rfl⟩),
      mem_combDisk_X6_triangle_iff p r (mem_triangles_X6_iff.mpr ⟨a, b, Or.inr rfl⟩),
      forall_mem_x6LowerTri_le_iff, forall_mem_x6UpperTri_le_iff] at hxor
    rcases hxor with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩
    · have hsum : (a - p.1) + (b - p.2) = r - 1 := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = b - p.2 :=
        ⟨(b - p.2).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨1, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inl ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩
    · have hsum : (a - p.1) + (b - p.2) = -(r : ℤ) - 1 := by omega
      obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j < r ∧ (j : ℤ) = a - p.1 + r :=
        ⟨(a - p.1 + r).toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨(⟨4, by decide⟩, ⟨j, hj⟩), by
        simp only [hexBoundaryEdge]
        exact pair_eq_pair_iff.mpr
          (Or.inr ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩)⟩

/-- Explicit bijection between `Fin 6 × Fin r` and `combBoundaryEdges X6 p r` for `1 ≤ r`. -/
noncomputable def combBoundaryEdgesX6Equiv (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) :
    Fin 6 × Fin r ≃ combBoundaryEdges X6 p r :=
  Equiv.ofBijective (fun x ↦ ⟨hexBoundaryEdge p r x, hexBoundaryEdge_mem p hr x⟩)
    ⟨fun _ _ h ↦ hexBoundaryEdge_inj p hr (congrArg Subtype.val h),
     fun ⟨_, he⟩ ↦ let ⟨x, hx⟩ := hexBoundaryEdge_surj p he; ⟨x, Subtype.ext hx⟩⟩

@[simp]
theorem combBoundaryEdgesX6Equiv_apply (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) (x : Fin 6 × Fin r) :
    (combBoundaryEdgesX6Equiv p hr x).1 = hexBoundaryEdge p r x := by
  rfl

/-- Exact perimeter of the Euclidean hexagonal disk `D_6(r)`: `P_6(r) = 6r` (`main.tex` line 78). -/
theorem combPerimeter_X6_eq (p : ℤ × ℤ) (r : ℕ) : combPerimeter X6 p r = 6 * r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [combPerimeter_def, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (combBoundaryEdgesX6Equiv p (Nat.succ_pos r)),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### 4. Combinatorial Area of $D_6(r)$: $A_6(r) = 6r^2$ -/

private def hexTriCoordsNeg (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range r).biUnion fun (k : ℕ) ↦
    (Finset.range (r + k)).image fun (j : ℕ) ↦ (-(r : ℤ) + (k : ℤ), -(k : ℤ) + (j : ℤ))

private def hexTriCoordsNonneg (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range r).biUnion fun (k : ℕ) ↦
    (Finset.range (2 * r - k)).image fun (j : ℕ) ↦ ((k : ℤ), -(r : ℤ) + (j : ℤ))

private def hexTriCoords (r : ℕ) : Finset (ℤ × ℤ) :=
  hexTriCoordsNeg r ∪ hexTriCoordsNonneg r

private lemma hexTriCoords_biUnion_card (r : ℕ) (len : ℕ → ℕ) (fx : ℕ → ℤ)
    (fy : ℕ → ℕ → ℤ) (hfx : Function.Injective fx) (hfy : ∀ k, Function.Injective (fy k)) :
    ((Finset.range r).biUnion fun k ↦ (Finset.range (len k)).image fun j ↦ (fx k, fy k j)).card =
      ∑ k ∈ Finset.range r, len k := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ hfy k (congrArg Prod.snd h)),
        Finset.card_range]
  · intro k₁ _ k₂ _ hk
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hk ?_
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨j₂, -, h2⟩ := Finset.mem_image.mp hz₂
    exact hfx (congrArg Prod.fst h2).symm

private lemma hexTriCoords_card (r : ℕ) : (hexTriCoords r).card = 3 * r ^ 2 := by
  have hneg : (hexTriCoordsNeg r).card = ∑ k ∈ Finset.range r, (r + k) :=
    hexTriCoords_biUnion_card r (fun k ↦ r + k) (fun k ↦ -(r : ℤ) + (k : ℤ))
      (fun k j ↦ -(k : ℤ) + (j : ℤ))
      (fun k₁ k₂ h ↦ by dsimp only at h; omega) (fun k j₁ j₂ h ↦ by dsimp only at h; omega)
  have hnonneg : (hexTriCoordsNonneg r).card = ∑ k ∈ Finset.range r, (2 * r - k) :=
    hexTriCoords_biUnion_card r (fun k ↦ 2 * r - k) (fun k ↦ (k : ℤ))
      (fun _ j ↦ -(r : ℤ) + (j : ℤ))
      (fun k₁ k₂ h ↦ by dsimp only at h; omega) (fun _ j₁ j₂ h ↦ by dsimp only at h; omega)
  have hdisj : Disjoint (hexTriCoordsNeg r) (hexTriCoordsNonneg r) :=
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      simp only [hexTriCoordsNeg, hexTriCoordsNonneg, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image] at hz₁ hz₂
      obtain ⟨_, _, _, _, rfl⟩ := hz₁
      obtain ⟨_, _, _, _, h2⟩ := hz₂
      have := congrArg Prod.fst h2; omega
  rw [hexTriCoords, Finset.card_union_of_disjoint hdisj, hneg, hnonneg, ← Finset.sum_add_distrib]
  have hsum : (∑ k ∈ Finset.range r, (r + k + (2 * r - k))) = ∑ _ ∈ Finset.range r, (3 * r) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; omega
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_left_comm, ← Nat.pow_two]

private lemma mem_hexTriCoords_iff {r : ℕ} {z : ℤ × ℤ} :
    z ∈ hexTriCoords r ↔
      -(r : ℤ) ≤ z.1 ∧ z.1 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) ≤ z.2 ∧ z.2 ≤ (r : ℤ) - 1 ∧
      -(r : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ (r : ℤ) - 1 := by
  simp only [hexTriCoords, Finset.mem_union, hexTriCoordsNeg, hexTriCoordsNonneg,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro (⟨k, hk, j, hj, h1, h2⟩ | ⟨k, hk, j, hj, h1, h2⟩) <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    by_cases hneg : z.1 < 0
    · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, (k : ℤ) = z.1 + r :=
        ⟨(z.1 + r).toNat, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, (j : ℤ) = z.2 + k :=
        ⟨(z.2 + k).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact Or.inl ⟨k, by omega, j, by omega, by omega, by omega⟩
    · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, (k : ℤ) = z.1 :=
        ⟨z.1.toNat, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, (j : ℤ) = z.2 + r :=
        ⟨(z.2 + r).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact Or.inr ⟨k, by omega, j, by omega, by omega, by omega⟩

/-- Exact combinatorial area of the Euclidean hexagonal disk `D_6(r)`: `A_6(r) = 6r^2`. -/
theorem combArea_X6_eq (p : ℤ × ℤ) (r : ℕ) : combArea X6 p r = 6 * r ^ 2 := by
  let fL : ℤ × ℤ → Finset (ℤ × ℤ) := fun z ↦ x6LowerTri (p.1 + z.1) (p.2 + z.2)
  let fU : ℤ × ℤ → Finset (ℤ × ℤ) := fun z ↦ x6UpperTri (p.1 - 1 - z.1) (p.2 - 1 - z.2)
  let sL := (hexTriCoords r).image fL
  let sU := (hexTriCoords r).image fU
  have hset : {T ∈ combDisk X6 p r | T.card = 3} = ((sL ∪ sU : Finset (Finset (ℤ × ℤ))) :
      Set (Finset (ℤ × ℤ))) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_image, sL, sU, fL,
      fU]
    constructor
    · rintro ⟨hTD, hTc⟩
      have hTX : T ∈ triangles X6 := ⟨combDisk_subset_complex X6 p r hTD, hTc⟩
      have hball := (mem_combDisk_X6_triangle_iff p r hTX).mp hTD
      obtain ⟨a, b, rfl | rfl⟩ := mem_triangles_X6_iff.mp hTX
      · left
        refine ⟨(a - p.1, b - p.2),
          mem_hexTriCoords_iff.mpr (forall_mem_x6LowerTri_le_iff.mp hball), ?_⟩
        simp [show p.1 + (a - p.1) = a by omega, show p.2 + (b - p.2) = b by omega]
      · right
        have hb := forall_mem_x6UpperTri_le_iff.mp hball
        refine ⟨(p.1 - 1 - a, p.2 - 1 - b), mem_hexTriCoords_iff.mpr (by omega), ?_⟩
        simp [show p.1 - 1 - (p.1 - 1 - a) = a by omega,
          show p.2 - 1 - (p.2 - 1 - b) = b by omega]
    · rintro (⟨⟨u, v⟩, huv, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩)
      · have hcond := mem_hexTriCoords_iff.mp huv
        have hT := mem_triangles_X6_iff.mpr ⟨p.1 + u, p.2 + v, Or.inl rfl⟩
        exact ⟨(mem_combDisk_X6_triangle_iff p r hT).mpr
          (forall_mem_x6LowerTri_le_iff.mpr (by omega)), hT.2⟩
      · have hcond := mem_hexTriCoords_iff.mp huv
        have hT := mem_triangles_X6_iff.mpr ⟨p.1 - 1 - u, p.2 - 1 - v, Or.inr rfl⟩
        exact ⟨(mem_combDisk_X6_triangle_iff p r hT).mpr
          (forall_mem_x6UpperTri_le_iff.mpr (by omega)), hT.2⟩
  have hdisj : Disjoint sL sU := Finset.disjoint_left.mpr fun T hTL hTU ↦ by
    obtain ⟨z₁, -, rfl⟩ := Finset.mem_image.mp hTL
    obtain ⟨z₂, -, h2⟩ := Finset.mem_image.mp hTU
    exact x6LowerTri_ne_x6UpperTri _ _ _ _ h2.symm
  have hsL_card : sL.card = 3 * r ^ 2 := by
    rw [Finset.card_image_of_injective _ fun z₁ z₂ h ↦
      Prod.ext (by have := (x6LowerTri_inj h).1; omega) (by have := (x6LowerTri_inj h).2; omega),
      hexTriCoords_card]
  have hsU_card : sU.card = 3 * r ^ 2 := by
    rw [Finset.card_image_of_injective _ fun z₁ z₂ h ↦
      Prod.ext (by have := (x6UpperTri_inj h).1; omega) (by have := (x6UpperTri_inj h).2; omega),
      hexTriCoords_card]
  rw [combArea_def, hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hsL_card,
    hsU_card]
  omega

end Papers.arxiv_2404_04389
