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

public import Papers.arxiv_2404_04389.EuclideanDisk
public import Papers.arxiv_2404_04389.HyperbolicPseudomanifold

import Mathlib.Tactic.FinCases

/-!
# Classification of Platonic Complexes $X_3, X_4, X_5$ and Infinite Surfaces $X_6, X_7$

Formalizes Section 1 (`main.tex` lines 58–75, Figure 1) under the standard Lean axioms:
- `X3_vertex_card`, `X3_triangles_finite`, `X3_triangles_ncard`: `4` vertices and `4` triangles
  for the tetrahedron `X3`.
- `X4_vertex_card`, `X4_triangles_finite`, `X4_triangles_ncard`: `6` vertices and `8` triangles
  for the octahedron `X4`.
- `X5_vertex_card`, `X5_triangles_finite`, `X5_triangles_ncard`: `12` vertices and `20` triangles
  for the icosahedron `X5`.
- `X3_isPseudomanifold`, `X4_isPseudomanifold`, `X5_isPseudomanifold`, `X6_isPseudomanifold`:
  strong `2`-pseudomanifold connectedness (complementing `X7_isPseudomanifold`).
- `platonic_and_infinite_complexes_summary`: finite Platonic (`3, 4, 5`) vs infinite (`6, 7`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Section 1
(lines 58–75, Figure 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Finiteness and Exact Counts for Platonic Complexes $X_3, X_4, X_5$ -/

private lemma mem_X3_iff {τ : Finset (Fin 4)} : τ ∈ X3 ↔ τ.Nonempty ∧ τ ⊂ Finset.univ :=
  AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff

private lemma mem_X4_iff {τ : Finset (Fin 3 × Bool)} :
    τ ∈ X4 ↔ τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, x.1 = y.1 → x = y :=
  Iff.rfl

private def x5North (i : Fin 5) : Finset IcosaVertex :=
  {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inr true}

private def x5Upper (i : Fin 5) : Finset IcosaVertex :=
  {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i)}

private def x5Lower (i : Fin 5) : Finset IcosaVertex :=
  {Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1))}

private def x5South (i : Fin 5) : Finset IcosaVertex :=
  {Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1)), Sum.inr false}

private lemma mem_X5_iff {τ : Finset IcosaVertex} :
    τ ∈ X5 ↔ τ.Nonempty ∧ ((∃ v, τ = {v}) ∨ ∃ T ∈ icosaTriFinset, τ ⊆ T) :=
  Iff.rfl

private lemma mem_icosaTriFinset_iff {T : Finset IcosaVertex} :
    T ∈ icosaTriFinset ↔ ∃ i : Fin 5,
      T = x5North i ∨ T = x5Upper i ∨ T = x5Lower i ∨ T = x5South i := by
  change T ∈ Finset.univ.biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rfl

private lemma mem_icosaTriFinset_card_three : ∀ T ∈ icosaTriFinset, T.card = 3 := by
  rintro T hT
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := mem_icosaTriFinset_iff.mp hT <;> fin_cases i <;> decide

/-- The tetrahedron `X3` has `4` vertices. -/
theorem X3_vertex_card : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4

/-- The tetrahedron `X3` has finitely many triangles. -/
theorem X3_triangles_finite : (triangles X3).Finite := Set.toFinite _

/-- The tetrahedron `X3` has `4` triangles. -/
theorem X3_triangles_ncard : (triangles X3).ncard = 4 := by
  have hset : triangles X3 =
      ((Finset.univ.filter fun T : Finset (Fin 4) ↦ T.card = 3) : Set (Finset (Fin 4))) := by
    ext T
    rw [mem_triangles_iff, mem_X3_iff]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun hc ↦ ⟨⟨Finset.card_pos.mp (by omega),
      (Finset.subset_univ T).ssubset_of_ne fun h ↦ ?_⟩, hc⟩⟩
    have hc4 := congrArg Finset.card h; simp at hc4; omega
  rw [hset, Set.ncard_coe_finset]; decide

/-- The octahedron `X4` has `6` vertices. -/
theorem X4_vertex_card : Fintype.card (Fin 3 × Bool) = 6 := by decide

/-- The octahedron `X4` has finitely many triangles. -/
theorem X4_triangles_finite : (triangles X4).Finite := Set.toFinite _

/-- The octahedron `X4` has `8` triangles. -/
theorem X4_triangles_ncard : (triangles X4).ncard = 8 := by
  have hset : triangles X4 =
      ((Finset.univ.filter fun T : Finset (Fin 3 × Bool) ↦
        (∀ x ∈ T, ∀ y ∈ T, x.1 = y.1 → x = y) ∧ T.card = 3) :
        Set (Finset (Fin 3 × Bool))) := by
    ext T
    rw [mem_triangles_iff, mem_X4_iff]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hu⟩, hc⟩ ↦ ⟨hu, hc⟩,
      fun ⟨hu, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hu⟩, hc⟩⟩
  rw [hset, Set.ncard_coe_finset]; decide

/-- The icosahedron `X5` has `12` vertices. -/
theorem X5_vertex_card : Fintype.card IcosaVertex = 12 := by decide

/-- The icosahedron `X5` has finitely many triangles. -/
theorem X5_triangles_finite : (triangles X5).Finite := Set.toFinite _

/-- The icosahedron `X5` has `20` triangles. -/
theorem X5_triangles_ncard : (triangles X5).ncard = 20 := by
  have hset : triangles X5 = (icosaTriFinset : Set (Finset IcosaVertex)) := by
    ext T
    rw [mem_triangles_iff, mem_X5_iff]
    simp only [Finset.mem_coe]
    constructor
    · rintro ⟨⟨_, ⟨w, hw⟩ | ⟨T₀, hT₀, hsub⟩⟩, hc⟩
      · rw [hw, Finset.card_singleton] at hc; omega
      · have hT₀_card := mem_icosaTriFinset_card_three T₀ hT₀
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hT₀
    · intro hT
      have hT_card := mem_icosaTriFinset_card_three T hT
      exact ⟨⟨Finset.card_pos.mp (by omega), Or.inr ⟨T, hT, Finset.Subset.rfl⟩⟩, hT_card⟩
  rw [hset, Set.ncard_coe_finset]; decide

/-! ### 2. Strong $2$-Pseudomanifold Connectedness for $X_3, X_4, X_5, X_6$ -/

private abbrev Facet2 {V : Type*} (K : PreAbstractSimplicialComplex V) : Type _ :=
  {σ : Finset V // σ ∈ K ∧ σ.card = 3}

private abbrev Adj2 {V : Type*} (K : PreAbstractSimplicialComplex V) :
    Facet2 K → Facet2 K → Prop :=
  fun τ₁ τ₂ ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1

private lemma gallery_step {V : Type*} {K : PreAbstractSimplicialComplex V}
    {T₁ T₂ : Finset V} (h1 : T₁ ∈ K ∧ T₁.card = 3) (h2 : T₂ ∈ K ∧ T₂.card = 3)
    {e : Finset V} (hne : T₁ ≠ T₂) (he1 : e ⊆ T₁) (he2 : e ⊆ T₂) (hec : e.card = 2) :
    Relation.ReflTransGen (Adj2 K) ⟨T₁, h1⟩ ⟨T₂, h2⟩ := by
  classical
  refine Relation.ReflTransGen.single ?_
  rw [Adj2, PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter]
  dsimp only
  refine ⟨hne, le_antisymm ?_ (hec ▸ Finset.card_le_card (Finset.subset_inter he1 he2))⟩
  have hsub : T₁ ∩ T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne (Finset.eq_of_subset_of_card_le
      (heq ▸ Finset.inter_subset_right) (by rw [h1.2, h2.2]))⟩
  have hlt := Finset.card_lt_card hsub; rw [h1.2] at hlt; omega

private lemma gallery_symm {V : Type*} {K : PreAbstractSimplicialComplex V}
    {a b : Facet2 K} (h : Relation.ReflTransGen (Adj2 K) a b) :
    Relation.ReflTransGen (Adj2 K) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih

private lemma gallery_int_to_zero {V : Type*} {K : PreAbstractSimplicialComplex V}
    (f : ℤ → Facet2 K) (hstep : ∀ k : ℤ, Relation.ReflTransGen (Adj2 K) (f (k + 1)) (f k))
    (z : ℤ) : Relation.ReflTransGen (Adj2 K) (f z) (f 0) := by
  induction z using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact (hstep n).trans ih
  | pred n ih =>
    have h' := gallery_symm (hstep (-(n : ℤ) - 1))
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h'
    exact h'.trans ih

private lemma isPseudomanifold_of_closedWeak_of_to_base {V : Type*}
    {K : AbstractSimplicialComplex V} (hcw : K.IsClosedWeakPseudomanifold 2)
    (base : Facet2 K.toPreAbstractSimplicialComplex)
    (hto : ∀ σ : Facet2 K.toPreAbstractSimplicialComplex,
      Relation.ReflTransGen (Adj2 K.toPreAbstractSimplicialComplex) σ base) :
    K.IsPseudomanifold 2 := by
  rw [AbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isPseudomanifold_iff]
  refine ⟨AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hcw).1,
    fun σ₁ σ₂ ↦ (hto σ₁).trans (gallery_symm (hto σ₂))⟩

/-- The tetrahedron `X3` is a (strong) $2$-pseudomanifold. -/
theorem X3_isPseudomanifold : X3.IsPseudomanifold 2 :=
  AbstractSimplicialComplex.isPseudomanifold_standardSuccSimplexBoundary 2

private def x4Tri (b₀ b₁ b₂ : Bool) : Finset (Fin 3 × Bool) := {(0, b₀), (1, b₁), (2, b₂)}

private lemma x4Tri_mem (b₀ b₁ b₂ : Bool) :
    x4Tri b₀ b₁ b₂ ∈ X4.toPreAbstractSimplicialComplex ∧ (x4Tri b₀ b₁ b₂).card = 3 := by
  refine ⟨⟨⟨(0, b₀), by simp [x4Tri]⟩, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
  · simp only [x4Tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · rw [x4Tri, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma x4_facet_eq_x4Tri (σ : Facet2 X4.toPreAbstractSimplicialComplex) :
    ∃ b₀ b₁ b₂ : Bool, σ = ⟨x4Tri b₀ b₁ b₂, x4Tri_mem b₀ b₁ b₂⟩ := by
  obtain ⟨T, hTX, hTc⟩ := σ
  have himg : T.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦ hTX.2 x hx y hy hxy, hTc,
      Fintype.card_fin])
  have hfind : ∀ i : Fin 3, ∃ b : Bool, (i, b) ∈ T := fun i ↦ by
    obtain ⟨⟨j, b⟩, hj, hfst⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
    dsimp at hfst; subst hfst; exact ⟨b, hj⟩
  obtain ⟨b₀, hb₀⟩ := hfind 0; obtain ⟨b₁, hb₁⟩ := hfind 1; obtain ⟨b₂, hb₂⟩ := hfind 2
  refine ⟨b₀, b₁, b₂, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [x4Tri, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hTc, (x4Tri_mem b₀ b₁ b₂).2]

/-- The octahedron `X4` is a (strong) $2$-pseudomanifold. -/
theorem X4_isPseudomanifold : X4.IsPseudomanifold 2 :=
  isPseudomanifold_of_closedWeak_of_to_base X4_isClosedWeakPseudomanifold
    ⟨x4Tri true true true, x4Tri_mem true true true⟩ fun σ ↦ by
      obtain ⟨b₀, b₁, b₂, rfl⟩ := x4_facet_eq_x4Tri σ
      have h0 : Relation.ReflTransGen (Adj2 X4.toPreAbstractSimplicialComplex)
          ⟨x4Tri b₀ b₁ b₂, x4Tri_mem b₀ b₁ b₂⟩
          ⟨x4Tri true b₁ b₂, x4Tri_mem true b₁ b₂⟩ := by
        cases b₀ <;> [exact gallery_step _ _ (by cases b₁ <;> cases b₂ <;> decide)
          (e := {(1, b₁), (2, b₂)}) (by simp [x4Tri]) (by simp [x4Tri])
          (Finset.card_pair (by simp)); exact Relation.ReflTransGen.refl]
      have h1 : Relation.ReflTransGen (Adj2 X4.toPreAbstractSimplicialComplex)
          ⟨x4Tri true b₁ b₂, x4Tri_mem true b₁ b₂⟩
          ⟨x4Tri true true b₂, x4Tri_mem true true b₂⟩ := by
        cases b₁ <;> [exact gallery_step _ _ (by cases b₂ <;> decide)
          (e := {(0, true), (2, b₂)}) (by simp [x4Tri]) (by simp [x4Tri])
          (Finset.card_pair (by simp)); exact Relation.ReflTransGen.refl]
      have h2 : Relation.ReflTransGen (Adj2 X4.toPreAbstractSimplicialComplex)
          ⟨x4Tri true true b₂, x4Tri_mem true true b₂⟩
          ⟨x4Tri true true true, x4Tri_mem true true true⟩ := by
        cases b₂ <;> [exact gallery_step _ _ (by decide)
          (e := {(0, true), (1, true)}) (by simp [x4Tri]) (by simp [x4Tri])
          (Finset.card_pair (by simp)); exact Relation.ReflTransGen.refl]
      exact h0.trans (h1.trans h2)

private lemma x5_tri_mem {T : Finset IcosaVertex} (hT : T ∈ icosaTriFinset) :
    T ∈ X5.toPreAbstractSimplicialComplex ∧ T.card = 3 :=
  ⟨⟨Finset.card_pos.mp (by rw [mem_icosaTriFinset_card_three T hT]; omega),
    Or.inr ⟨T, hT, Finset.Subset.rfl⟩⟩, mem_icosaTriFinset_card_three T hT⟩

private lemma x5North_mem (i : Fin 5) :
    x5North i ∈ X5.toPreAbstractSimplicialComplex ∧ (x5North i).card = 3 :=
  x5_tri_mem (mem_icosaTriFinset_iff.mpr ⟨i, Or.inl rfl⟩)

private lemma x5North_to_zero (i : Fin 5) :
    Relation.ReflTransGen (Adj2 X5.toPreAbstractSimplicialComplex)
      ⟨x5North i, x5North_mem i⟩ ⟨x5North 0, x5North_mem 0⟩ := by
  have step : ∀ j : Fin 5, Relation.ReflTransGen (Adj2 X5.toPreAbstractSimplicialComplex)
      ⟨x5North (j + 1), x5North_mem (j + 1)⟩ ⟨x5North j, x5North_mem j⟩ := fun j ↦
    gallery_step _ _ (by fin_cases j <;> decide)
      (e := {Sum.inl (Sum.inl (j + 1)), Sum.inr true})
      (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact step 0
  · exact (step 1).trans (step 0)
  · exact (step 2).trans ((step 1).trans (step 0))
  · exact (step 3).trans ((step 2).trans ((step 1).trans (step 0)))

/-- The icosahedron `X5` is a (strong) $2$-pseudomanifold. -/
theorem X5_isPseudomanifold : X5.IsPseudomanifold 2 :=
  isPseudomanifold_of_closedWeak_of_to_base X5_isClosedWeakPseudomanifold
    ⟨x5North 0, x5North_mem 0⟩ fun ⟨T, hTX, hTc⟩ ↦ by
      obtain ⟨_, ⟨w, hw⟩ | ⟨T₀, hT₀, hsub⟩⟩ := hTX
      · rw [hw, Finset.card_singleton] at hTc; omega
      · have hTeq : T = T₀ :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hTc, mem_icosaTriFinset_card_three T₀ hT₀])
        subst hTeq
        have hU : ∀ i : Fin 5, x5Upper i ∈ X5.toPreAbstractSimplicialComplex ∧
            (x5Upper i).card = 3 := fun i ↦
          x5_tri_mem (mem_icosaTriFinset_iff.mpr ⟨i, Or.inr (Or.inl rfl)⟩)
        have hL : ∀ i : Fin 5, x5Lower i ∈ X5.toPreAbstractSimplicialComplex ∧
            (x5Lower i).card = 3 := fun i ↦
          x5_tri_mem (mem_icosaTriFinset_iff.mpr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
        have hUN : ∀ i : Fin 5, Relation.ReflTransGen (Adj2 X5.toPreAbstractSimplicialComplex)
            ⟨x5Upper i, hU i⟩ ⟨x5North i, x5North_mem i⟩ := fun i ↦
          gallery_step (hU i) (x5North_mem i) (by fin_cases i <;> decide)
            (e := {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1))})
            (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
        have hLU : ∀ i : Fin 5, Relation.ReflTransGen (Adj2 X5.toPreAbstractSimplicialComplex)
            ⟨x5Lower i, hL i⟩ ⟨x5Upper i, hU i⟩ := fun i ↦
          gallery_step (hL i) (hU i) (by fin_cases i <;> decide)
            (e := {Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i)})
            (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
        obtain ⟨i, rfl | rfl | rfl | rfl⟩ := mem_icosaTriFinset_iff.mp hT₀
        · exact x5North_to_zero i
        · exact (hUN i).trans (x5North_to_zero i)
        · exact ((hLU i).trans (hUN i)).trans (x5North_to_zero i)
        · have hS := x5_tri_mem (mem_icosaTriFinset_iff.mpr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)
          have hSL := gallery_step hS (hL i) (by fin_cases i <;> decide)
            (e := {Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1))})
            (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
          exact (((hSL.trans (hLU i)).trans (hUN i))).trans (x5North_to_zero i)

private def x6Lower (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x + 1, y), (x, y + 1)}

private def x6Upper (x y : ℤ) : Finset (ℤ × ℤ) := {(x + 1, y + 1), (x + 1, y), (x, y + 1)}

private lemma x6Lower_mem (x y : ℤ) :
    x6Lower x y ∈ X6.toPreAbstractSimplicialComplex ∧ (x6Lower x y).card = 3 :=
  ⟨⟨by simp [x6Lower], Or.inr ⟨x6Lower x y, ⟨x, y, Or.inl rfl⟩, Finset.Subset.rfl⟩⟩, by
    rw [x6Lower, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]⟩

private lemma x6Upper_mem (x y : ℤ) :
    x6Upper x y ∈ X6.toPreAbstractSimplicialComplex ∧ (x6Upper x y).card = 3 :=
  ⟨⟨by simp [x6Upper], Or.inr ⟨x6Upper x y, ⟨x, y, Or.inr rfl⟩, Finset.Subset.rfl⟩⟩, by
    rw [x6Upper, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]⟩

private lemma x6Upper_to_lower (x y : ℤ) :
    Relation.ReflTransGen (Adj2 X6.toPreAbstractSimplicialComplex)
      ⟨x6Upper x y, x6Upper_mem x y⟩ ⟨x6Lower x y, x6Lower_mem x y⟩ :=
  gallery_step _ _ (fun h ↦ by
      have hm : (x + 1, y + 1) ∈ x6Lower x y := h ▸ Finset.mem_insert_self _ _
      simp only [x6Lower, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; omega)
    (e := {(x + 1, y), (x, y + 1)}) (by simp [x6Upper]) (by simp [x6Lower])
    (Finset.card_pair (by simp))

private lemma x6Lower_to_origin (x y : ℤ) :
    Relation.ReflTransGen (Adj2 X6.toPreAbstractSimplicialComplex)
      ⟨x6Lower x y, x6Lower_mem x y⟩ ⟨x6Lower 0 0, x6Lower_mem 0 0⟩ := by
  have hstep_x : ∀ a b : ℤ, Relation.ReflTransGen (Adj2 X6.toPreAbstractSimplicialComplex)
      ⟨x6Lower (a + 1) b, x6Lower_mem (a + 1) b⟩ ⟨x6Lower a b, x6Lower_mem a b⟩ := fun a b ↦
    (gallery_step _ _ (fun h ↦ by
        have hm : (a + 1 + 1, b) ∈ x6Upper a b :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        simp only [x6Upper, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; omega)
      (e := {(a + 1, b), (a + 1, b + 1)}) (by simp [x6Lower])
      (by simp only [x6Upper, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton]; tauto)
      (Finset.card_pair (by simp))).trans (x6Upper_to_lower a b)
  have hstep_y : ∀ a b : ℤ, Relation.ReflTransGen (Adj2 X6.toPreAbstractSimplicialComplex)
      ⟨x6Lower a (b + 1), x6Lower_mem a (b + 1)⟩ ⟨x6Lower a b, x6Lower_mem a b⟩ := fun a b ↦
    (gallery_step _ _ (fun h ↦ by
        have hm : (a, b + 1 + 1) ∈ x6Upper a b :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [x6Upper, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; omega)
      (e := {(a, b + 1), (a + 1, b + 1)}) (by simp [x6Lower])
      (by simp only [x6Upper, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_insert, Finset.mem_singleton]; tauto)
      (Finset.card_pair (by simp))).trans (x6Upper_to_lower a b)
  exact (gallery_int_to_zero (fun a ↦ ⟨x6Lower a y, x6Lower_mem a y⟩)
    (fun a ↦ hstep_x a y) x).trans
    (gallery_int_to_zero (fun b ↦ ⟨x6Lower 0 b, x6Lower_mem 0 b⟩) (fun b ↦ hstep_y 0 b) y)

/-- The Euclidean $6$-valent complex `X6` is a (strong) $2$-pseudomanifold. -/
theorem X6_isPseudomanifold : X6.IsPseudomanifold 2 :=
  isPseudomanifold_of_closedWeak_of_to_base X6_isClosedWeakPseudomanifold
    ⟨x6Lower 0 0, x6Lower_mem 0 0⟩ fun ⟨T, hTX, hTc⟩ ↦ by
      obtain ⟨_, ⟨w, hw⟩ | ⟨T₀, ⟨x, y, rfl | rfl⟩, hsub⟩⟩ := hTX
      · rw [hw, Finset.card_singleton] at hTc; omega
      · have hTeq : T = x6Lower x y :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hTc]; exact (x6Lower_mem x y).2.le)
        subst hTeq
        exact x6Lower_to_origin x y
      · have hTeq : T = x6Upper x y :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hTc]; exact (x6Upper_mem x y).2.le)
        subst hTeq
        exact (x6Upper_to_lower x y).trans (x6Lower_to_origin x y)

/-! ### 3. Summary Comparison of Finite Platonic and Infinite Complexes -/

/-- Classification summary contrasting the three finite Platonic triangulated surfaces
(`X3`, `X4`, `X5`) against the infinite Euclidean (`X6`) and hyperbolic (`X7`) complexes
(`main.tex` lines 58–75). -/
theorem platonic_and_infinite_complexes_summary :
    (X3.IsPseudomanifold 2 ∧ X3.IsClosedWeakPseudomanifold 2 ∧
        Fintype.card (Fin 4) = 4 ∧ (triangles X3).Finite ∧ (triangles X3).ncard = 4 ∧
        ∀ v : Fin 4, {T ∈ triangles X3 | v ∈ T}.ncard = 3) ∧
      (X4.IsPseudomanifold 2 ∧ X4.IsClosedWeakPseudomanifold 2 ∧
        Fintype.card (Fin 3 × Bool) = 6 ∧ (triangles X4).Finite ∧ (triangles X4).ncard = 8 ∧
        ∀ v : Fin 3 × Bool, {T ∈ triangles X4 | v ∈ T}.ncard = 4) ∧
      (X5.IsPseudomanifold 2 ∧ X5.IsClosedWeakPseudomanifold 2 ∧
        Fintype.card IcosaVertex = 12 ∧ (triangles X5).Finite ∧ (triangles X5).ncard = 20 ∧
        ∀ v : IcosaVertex, {T ∈ triangles X5 | v ∈ T}.ncard = 5) ∧
      (X6.IsPseudomanifold 2 ∧ X6.IsClosedWeakPseudomanifold 2 ∧
        Infinite (ℤ × ℤ) ∧ (triangles X6).Infinite ∧
        ∀ p : ℤ × ℤ, {T ∈ triangles X6 | p ∈ T}.ncard = 6) ∧
      (X7.IsPseudomanifold 2 ∧ X7.IsClosedWeakPseudomanifold 2 ∧
        Infinite X7Vertex ∧ (triangles X7).Infinite) :=
  ⟨⟨X3_isPseudomanifold, X3_isClosedWeakPseudomanifold, X3_vertex_card, X3_triangles_finite,
      X3_triangles_ncard, X3_vertex_triangle_ncard⟩,
   ⟨X4_isPseudomanifold, X4_isClosedWeakPseudomanifold, X4_vertex_card, X4_triangles_finite,
      X4_triangles_ncard, X4_vertex_triangle_ncard⟩,
   ⟨X5_isPseudomanifold, X5_isClosedWeakPseudomanifold, X5_vertex_card, X5_triangles_finite,
      X5_triangles_ncard, X5_vertex_triangle_ncard⟩,
   ⟨X6_isPseudomanifold, X6_isClosedWeakPseudomanifold, X6_infinite, X6_triangles_infinite,
      X6_vertex_triangle_ncard⟩,
   ⟨X7_isPseudomanifold, X7_isClosedWeakPseudomanifold, X7Vertex_infinite, X7_triangles_infinite⟩⟩

end Papers.arxiv_2404_04389
