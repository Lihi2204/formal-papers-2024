module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.TriangularGrid

/-!
# Single-Square, Boundary, Chain, and Triangular Growth Equivalences

Single-square and boundary-square bijections (`squareEquiv`, `dualSquareEquiv`,
`boundarySquareEquiv`, `boundaryDualSquareEquiv`), strip chains (`StripChain`), upper-triangular
integer arrays (`TriArray`, `triArrayStepEquiv`), and the inductive triangular chain equivalence
`genTriChainEquiv` with adjacent cardinality-difference law `genTriChainEquiv_card_diff` for
Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*,
`arXiv:2404.04014v1` (`Littlewood_revisited.tex`, Section 3.2).
All declarations in this module rely only on standard Lean axioms.

## Main declarations

- Single-square and boundary-square bijections: `squareEquiv`, `card_squareEquiv`,
  `dualSquareEquiv`, `card_dualSquareEquiv`, `boundarySquareEquiv`, `card_boundarySquareEquiv`,
  `boundaryDualSquareEquiv`, `card_boundaryDualSquareEquiv`.
- Triangular arrays and strip chains: `StripChain`, `TriArray`, `triArrayStepEquiv`.
- Master inductive chain equivalence: `genTriChainEquiv`, `genTriChainEquiv_card_diff`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Lattice and Family Equivalence Helpers -/

private theorem card_sup_add_card_inf (lam rho : YoungDiagram) :
    (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card :=
  Finset.card_union_add_card_inter lam.cells rho.cells

private theorem card_mono_diagram {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)

private theorem prod_subtype_ext {α β : Type*} {p : α → Prop} {x y : Subtype p} {a b : β}
    (h1 : x.1 = y.1) (h2 : a = b) : (x, a) = (y, b) :=
  Prod.ext (Subtype.ext h1) h2

private theorem equiv_family_roundtrip_left (D U : ℕ → Finset YoungDiagram)
    (f : ∀ k, {μ // μ ∈ D k} ≃ {ν // ν ∈ U k}) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {μ : YoungDiagram} (hμ : μ ∈ D k₂) (hν : (f k₂ ⟨μ, hμ⟩).1 ∈ U k₁) :
    ((f k₁).symm ⟨(f k₂ ⟨μ, hμ⟩).1, hν⟩).1 = μ := by
  subst hk
  exact congrArg Subtype.val ((f k₁).symm_apply_apply ⟨μ, hμ⟩)

private theorem card_roundtrip_left_arg (D U : ℕ → Finset YoungDiagram)
    (f : ∀ k, {μ // μ ∈ D k} ≃ {ν // ν ∈ U k}) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {μ : YoungDiagram} (hμ : μ ∈ D k₂) (hν : (f k₂ ⟨μ, hμ⟩).1 ∈ U k₁)
    (g : YoungDiagram → ℕ → ℕ) :
    g ((f k₁).symm ⟨(f k₂ ⟨μ, hμ⟩).1, hν⟩).1 k₁ = g μ k₂ := by
  rw [equiv_family_roundtrip_left D U f hk hμ hν, hk]

private theorem equiv_family_roundtrip_right (D U : ℕ → Finset YoungDiagram)
    (f : ∀ k, {μ // μ ∈ D k} ≃ {ν // ν ∈ U k}) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {ν : YoungDiagram} (hν : ν ∈ U k₂) (hμ : ((f k₂).symm ⟨ν, hν⟩).1 ∈ D k₁) :
    (f k₁ ⟨((f k₂).symm ⟨ν, hν⟩).1, hμ⟩).1 = ν := by
  subst hk
  exact congrArg Subtype.val ((f k₁).apply_symm_apply ⟨ν, hν⟩)

private theorem card_sub_sup_of_mem_upSet {lam rho ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ upSet lam rho k) : ν.card - (lam ⊔ rho).card = k := by
  have := (mem_upSet.mp h).2.2; omega

private theorem card_sub_sup_of_mem_upDualSet {lam rho ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ upDualSet lam rho k) : ν.card - (lam ⊔ rho).card = k := by
  have := (mem_upDualSet.mp h).2.2; omega

private theorem card_sub_of_mem_projUpSet {X : Set YoungDiagram} {lam ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ projUpSet X lam k) : ν.card - lam.card = k := by
  have := (mem_projUpSet.mp h).2.2; omega

private theorem card_of_mem_upSet {lam rho ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ upSet lam rho k) : ν.card = (lam ⊔ rho).card + k :=
  (mem_upSet.mp h).2.2

private theorem card_of_mem_upDualSet {lam rho ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ upDualSet lam rho k) : ν.card = (lam ⊔ rho).card + k :=
  (mem_upDualSet.mp h).2.2

private theorem card_of_mem_projUpSet {X : Set YoungDiagram} {lam ν : YoungDiagram} {k : ℕ}
    (h : ν ∈ projUpSet X lam k) : ν.card = lam.card + k :=
  (mem_projUpSet.mp h).2.2

private theorem card_add_sub_of_mem_downSetUpTo {lam rho μ : YoungDiagram} {k : ℕ}
    (h : μ ∈ downSetUpTo lam rho k) :
    (lam ⊓ rho).card - μ.card + (μ.card + k - (lam ⊓ rho).card) = k := by
  have h1 := mem_downSetUpTo_iff_card.mp h
  have h2 := card_mono_diagram (le_inf h1.1.le h1.2.1.le)
  omega

private theorem card_add_sub_of_mem_downDualSetPair {lam rho μ : YoungDiagram} {k : ℕ}
    (h : μ ∈ downDualSetPair lam rho k) :
    (lam ⊓ rho).card - μ.card + (μ.card + k - (lam ⊓ rho).card) = k := by
  have h1 := mem_downDualSetPair_iff_card.mp h
  have h2 := card_mono_diagram (le_inf h1.1.le h1.2.1.le)
  rcases h1.2.2 with h0 | h1' <;> omega

private theorem card_add_sub_of_mem_projDownUnion {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (hsub : ∀ (lam : YoungDiagram) (k : ℕ), indexSet lam k ⊆ Finset.range (k + 1))
    {lam μ : YoungDiagram} {k : ℕ} (h : μ ∈ projDownUnion X indexSet lam k) :
    lam.card - μ.card + (k - (lam.card - μ.card)) = k := by
  obtain ⟨d', hd', hc⟩ := (mem_projDownUnion_iff_card.mp h).2.2
  have hlt := Finset.mem_range.mp (hsub lam k hd')
  omega

private theorem card_add_sub_of_mem_projDualDownUnion {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (hsub : ∀ (lam : YoungDiagram) (k : ℕ), indexSet lam k ⊆ Finset.range (k + 1))
    {lam μ : YoungDiagram} {k : ℕ} (h : μ ∈ projDualDownUnion X indexSet lam k) :
    lam.card - μ.card + (k - (lam.card - μ.card)) = k := by
  obtain ⟨d', hd', hc⟩ := (mem_projDualDownUnion_iff_card.mp h).2.2
  have hlt := Finset.mem_range.mp (hsub lam k hd')
  omega

/-! ### Single-Square and Boundary-Square Bijections -/

/-- Single-square bijection for `LocalGrowthRules` (`μ ≺ lam, rho`, `c : ℕ` ↔ `lam, rho ≺ ν`). -/
noncomputable def squareEquiv (F : LocalGrowthRules) (lam rho : YoungDiagram) :
    {μ : YoungDiagram // lam.InterlacedBy μ ∧ rho.InterlacedBy μ} × ℕ ≃
      {ν : YoungDiagram // ν.InterlacedBy lam ∧ ν.InterlacedBy rho} where
  toFun x :=
    let k := (lam ⊓ rho).card - x.1.1.card + x.2
    have hμ : x.1.1 ∈ downSetUpTo lam rho k := mem_downSetUpTo_iff_card.mpr
      ⟨x.1.2.1, x.1.2.2, by have := card_mono_diagram (le_inf x.1.2.1.le x.1.2.2.le); omega⟩
    let ν := F.rule lam rho k ⟨x.1.1, hμ⟩
    ⟨ν.1, (mem_upSet.mp ν.2).1, (mem_upSet.mp ν.2).2.1⟩
  invFun ν :=
    let k := ν.1.card - (lam ⊔ rho).card
    have hν : ν.1 ∈ upSet lam rho k := mem_upSet.mpr
      ⟨ν.2.1, ν.2.2, by have := card_mono_diagram (sup_le ν.2.1.le ν.2.2.le); omega⟩
    let μ := (F.rule lam rho k).symm ⟨ν.1, hν⟩
    ⟨⟨μ.1, (mem_downSetUpTo_iff_card.mp μ.2).1, (mem_downSetUpTo_iff_card.mp μ.2).2.1⟩,
      μ.1.card + k - (lam ⊓ rho).card⟩
  left_inv := fun ⟨⟨μ, h1, h2⟩, c⟩ ↦ by
    dsimp only
    refine prod_subtype_ext ?_ ?_
    · exact equiv_family_roundtrip_left (downSetUpTo lam rho) (upSet lam rho)
        (F.rule lam rho) (card_sub_sup_of_mem_upSet (F.rule lam rho _ _).2) _ _
    · rw [card_roundtrip_left_arg (downSetUpTo lam rho) (upSet lam rho)
        (F.rule lam rho) (card_sub_sup_of_mem_upSet (F.rule lam rho _ _).2) _ _
        (fun m k ↦ m.card + k - (lam ⊓ rho).card)]
      have := card_mono_diagram (le_inf h1.le h2.le); omega
  right_inv := fun ⟨ν, _, _⟩ ↦ by
    dsimp only
    exact Subtype.ext (equiv_family_roundtrip_right (downSetUpTo lam rho) (upSet lam rho)
      (F.rule lam rho) (card_add_sub_of_mem_downSetUpTo ((F.rule lam rho _).symm _).2) _ _)

/-- Size identity for `squareEquiv`. -/
theorem card_squareEquiv (F : LocalGrowthRules) (lam rho : YoungDiagram)
    (x : {μ : YoungDiagram // lam.InterlacedBy μ ∧ rho.InterlacedBy μ} × ℕ) :
    (squareEquiv F lam rho x).1.card + x.1.1.card = lam.card + rho.card + x.2 := by
  dsimp only [squareEquiv, Equiv.coe_fn_mk]
  rw [card_of_mem_upSet (F.rule lam rho _ _).2]
  have h2 := card_mono_diagram (le_inf x.1.2.1.le x.1.2.2.le)
  have h3 := card_sup_add_card_inf lam rho
  omega

/-- Single-square bijection for `LocalDualGrowthRules`. -/
noncomputable def dualSquareEquiv (Fstar : LocalDualGrowthRules) (lam rho : YoungDiagram) :
    {μ : YoungDiagram // lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ} × {c : ℕ // c ≤ 1} ≃
      {ν : YoungDiagram // ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho} where
  toFun x :=
    let k := (lam ⊓ rho).card - x.1.1.card + x.2.1
    have hμ : x.1.1 ∈ downDualSetPair lam rho k := mem_downDualSetPair_iff_card.mpr
      ⟨x.1.2.1, x.1.2.2, by
        have := card_mono_diagram (le_inf x.1.2.1.le x.1.2.2.le)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp x.2.2 with h0 | h1 <;>
          [left; right] <;> omega⟩
    let ν := Fstar.rule lam rho k ⟨x.1.1, hμ⟩
    ⟨ν.1, (mem_upDualSet.mp ν.2).1, (mem_upDualSet.mp ν.2).2.1⟩
  invFun ν :=
    let k := ν.1.card - (lam ⊔ rho).card
    have hν : ν.1 ∈ upDualSet lam rho k := mem_upDualSet.mpr
      ⟨ν.2.1, ν.2.2, by have := card_mono_diagram (sup_le ν.2.1.le ν.2.2.le); omega⟩
    let μ := (Fstar.rule lam rho k).symm ⟨ν.1, hν⟩
    ⟨⟨μ.1, (mem_downDualSetPair_iff_card.mp μ.2).1,
        (mem_downDualSetPair_iff_card.mp μ.2).2.1⟩,
      ⟨μ.1.card + k - (lam ⊓ rho).card, by
        rcases (mem_downDualSetPair_iff_card.mp μ.2).2.2 with h0 | h1 <;> omega⟩⟩
  left_inv := fun ⟨⟨μ, h1, h2⟩, ⟨c, hc⟩⟩ ↦ by
    dsimp only
    refine prod_subtype_ext ?_ (Subtype.ext ?_)
    · exact equiv_family_roundtrip_left (downDualSetPair lam rho) (upDualSet lam rho)
        (Fstar.rule lam rho) (card_sub_sup_of_mem_upDualSet (Fstar.rule lam rho _ _).2) _ _
    · dsimp only
      rw [card_roundtrip_left_arg (downDualSetPair lam rho) (upDualSet lam rho)
        (Fstar.rule lam rho) (card_sub_sup_of_mem_upDualSet (Fstar.rule lam rho _ _).2) _ _
        (fun m k ↦ m.card + k - (lam ⊓ rho).card)]
      have := card_mono_diagram (le_inf h1.le h2.le); omega
  right_inv := fun ⟨ν, _, _⟩ ↦ by
    dsimp only
    exact Subtype.ext (equiv_family_roundtrip_right (downDualSetPair lam rho)
      (upDualSet lam rho) (Fstar.rule lam rho)
      (card_add_sub_of_mem_downDualSetPair ((Fstar.rule lam rho _).symm _).2) _ _)

/-- Size identity for `dualSquareEquiv`. -/
theorem card_dualSquareEquiv (Fstar : LocalDualGrowthRules) (lam rho : YoungDiagram)
    (x : {μ : YoungDiagram // lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ} × {c : ℕ // c ≤ 1}) :
    (dualSquareEquiv Fstar lam rho x).1.card + x.1.1.card = lam.card + rho.card + x.2.1 := by
  dsimp only [dualSquareEquiv, Equiv.coe_fn_mk]
  rw [card_of_mem_upDualSet (Fstar.rule lam rho _ _).2]
  have h2 := card_mono_diagram (le_inf x.1.2.1.le x.1.2.2.le)
  have h3 := card_sup_add_card_inf lam rho
  omega

/-- Partial boundary-square bijection for `LocalTriangularGrowthRules`. -/
noncomputable def boundarySquareEquiv {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    (hU : IsUniformIndexSet indexSet) (lam : YoungDiagram) :
    {μ : YoungDiagram // μ ∈ X ∧ lam.InterlacedBy μ} ×
      {c : ℕ // ∀ lam' d, d ∈ indexSet lam' (d + c)} ≃
      {ν : YoungDiagram // ν ∈ X ∧ ν.InterlacedBy lam} where
  toFun x :=
    let k := lam.card - x.1.1.card + x.2.1
    have hμ : x.1.1 ∈ projDownUnion X indexSet lam k := mem_projDownUnion_iff_card.mpr
      ⟨x.1.2.1, x.1.2.2, lam.card - x.1.1.card, by
        have hlt := card_mono_diagram x.1.2.2.le
        have hmem := x.2.2 lam (lam.card - x.1.1.card)
        rwa [show lam.card - x.1.1.card + x.2.1 = k from rfl] at hmem,
        by have := card_mono_diagram x.1.2.2.le; omega⟩
    let ν := F.projRule lam k ⟨x.1.1, hμ⟩
    ⟨ν.1, (mem_projUpSet.mp ν.2).1, (mem_projUpSet.mp ν.2).2.1⟩
  invFun ν :=
    let k := ν.1.card - lam.card
    have hν : ν.1 ∈ projUpSet X lam k := mem_projUpSet.mpr
      ⟨ν.2.1, ν.2.2, by have := card_mono_diagram ν.2.2.le; omega⟩
    let μ := (F.projRule lam k).symm ⟨ν.1, hν⟩
    ⟨⟨μ.1, (mem_projDownUnion_iff_card.mp μ.2).1, (mem_projDownUnion_iff_card.mp μ.2).2.1⟩,
      ⟨k - (lam.card - μ.1.card), fun lam' d ↦ by
        obtain ⟨d', hd', hc⟩ := (mem_projDownUnion_iff_card.mp μ.2).2.2
        have hsub : d' < k + 1 := Finset.mem_range.mp (F.index_subset lam k hd')
        have hmem : d' ∈ indexSet lam (d' + (k - (lam.card - μ.1.card))) := by
          rwa [show d' + (k - (lam.card - μ.1.card)) = k by omega]
        exact (isUniformIndexSet_def indexSet).mp hU lam lam' d' d
          (k - (lam.card - μ.1.card)) hmem⟩⟩
  left_inv := fun ⟨⟨μ, hx, h1⟩, ⟨c, hc⟩⟩ ↦ by
    dsimp only
    refine prod_subtype_ext ?_ (Subtype.ext ?_)
    · exact equiv_family_roundtrip_left (projDownUnion X indexSet lam) (projUpSet X lam)
        (F.projRule lam) (card_sub_of_mem_projUpSet (F.projRule lam _ _).2) _ _
    · dsimp only
      rw [card_roundtrip_left_arg (projDownUnion X indexSet lam) (projUpSet X lam)
        (F.projRule lam) (card_sub_of_mem_projUpSet (F.projRule lam _ _).2) _ _
        (fun m k ↦ k - (lam.card - m.card))]
      have := card_mono_diagram h1.le; omega
  right_inv := fun ⟨ν, _, _⟩ ↦ by
    dsimp only
    exact Subtype.ext (equiv_family_roundtrip_right (projDownUnion X indexSet lam)
      (projUpSet X lam) (F.projRule lam)
      (card_add_sub_of_mem_projDownUnion F.index_subset ((F.projRule lam _).symm _).2) _ _)

/-- Size identity for `boundarySquareEquiv`. -/
theorem card_boundarySquareEquiv {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (F : LocalTriangularGrowthRules X indexSet)
    (hU : IsUniformIndexSet indexSet) (lam : YoungDiagram)
    (x : {μ : YoungDiagram // μ ∈ X ∧ lam.InterlacedBy μ} ×
      {c : ℕ // ∀ lam' d, d ∈ indexSet lam' (d + c)}) :
    (boundarySquareEquiv F hU lam x).1.card + x.1.1.card = 2 * lam.card + x.2.1 := by
  dsimp only [boundarySquareEquiv, Equiv.coe_fn_mk]
  rw [card_of_mem_projUpSet (F.projRule lam _ _).2]
  have h2 := card_mono_diagram x.1.2.2.le
  omega

/-- Partial boundary-square bijection for `LocalTriangularDualGrowthRules`. -/
noncomputable def boundaryDualSquareEquiv {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    (hU : IsUniformIndexSet indexSet) (lam : YoungDiagram) :
    {μ : YoungDiagram // μ ∈ X ∧ lam.IsVerticalStrip μ} ×
      {c : ℕ // ∀ lam' d, d ∈ indexSet lam' (d + c)} ≃
      {ν : YoungDiagram // ν ∈ X ∧ ν.InterlacedBy lam} where
  toFun x :=
    let k := lam.card - x.1.1.card + x.2.1
    have hμ : x.1.1 ∈ projDualDownUnion X indexSet lam k := mem_projDualDownUnion_iff_card.mpr
      ⟨x.1.2.1, x.1.2.2, lam.card - x.1.1.card, x.2.2 lam (lam.card - x.1.1.card),
        by have := card_mono_diagram x.1.2.2.le; omega⟩
    let ν := Fstar.projRule lam k ⟨x.1.1, hμ⟩
    ⟨ν.1, (mem_projUpSet.mp ν.2).1, (mem_projUpSet.mp ν.2).2.1⟩
  invFun ν :=
    let k := ν.1.card - lam.card
    have hν : ν.1 ∈ projUpSet X lam k := mem_projUpSet.mpr
      ⟨ν.2.1, ν.2.2, by have := card_mono_diagram ν.2.2.le; omega⟩
    let μ := (Fstar.projRule lam k).symm ⟨ν.1, hν⟩
    ⟨⟨μ.1, (mem_projDualDownUnion_iff_card.mp μ.2).1,
        (mem_projDualDownUnion_iff_card.mp μ.2).2.1⟩,
      ⟨k - (lam.card - μ.1.card), fun lam' d ↦ by
        obtain ⟨d', hd', hc⟩ := (mem_projDualDownUnion_iff_card.mp μ.2).2.2
        have hsub : d' < k + 1 := Finset.mem_range.mp (Fstar.index_subset lam k hd')
        have hmem : d' ∈ indexSet lam (d' + (k - (lam.card - μ.1.card))) := by
          rwa [show d' + (k - (lam.card - μ.1.card)) = k by omega]
        exact (isUniformIndexSet_def indexSet).mp hU lam lam' d' d
          (k - (lam.card - μ.1.card)) hmem⟩⟩
  left_inv := fun ⟨⟨μ, hx, h1⟩, ⟨c, hc⟩⟩ ↦ by
    dsimp only
    refine prod_subtype_ext ?_ (Subtype.ext ?_)
    · exact equiv_family_roundtrip_left (projDualDownUnion X indexSet lam) (projUpSet X lam)
        (Fstar.projRule lam) (card_sub_of_mem_projUpSet (Fstar.projRule lam _ _).2) _ _
    · dsimp only
      rw [card_roundtrip_left_arg (projDualDownUnion X indexSet lam) (projUpSet X lam)
        (Fstar.projRule lam) (card_sub_of_mem_projUpSet (Fstar.projRule lam _ _).2) _ _
        (fun m k ↦ k - (lam.card - m.card))]
      have := card_mono_diagram h1.le; omega
  right_inv := fun ⟨ν, _, _⟩ ↦ by
    dsimp only
    exact Subtype.ext (equiv_family_roundtrip_right (projDualDownUnion X indexSet lam)
      (projUpSet X lam) (Fstar.projRule lam)
      (card_add_sub_of_mem_projDualDownUnion Fstar.index_subset
        ((Fstar.projRule lam _).symm _).2) _ _)

/-- Size identity for `boundaryDualSquareEquiv`. -/
theorem card_boundaryDualSquareEquiv {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} (Fstar : LocalTriangularDualGrowthRules X indexSet)
    (hU : IsUniformIndexSet indexSet) (lam : YoungDiagram)
    (x : {μ : YoungDiagram // μ ∈ X ∧ lam.IsVerticalStrip μ} ×
      {c : ℕ // ∀ lam' d, d ∈ indexSet lam' (d + c)}) :
    (boundaryDualSquareEquiv Fstar hU lam x).1.card + x.1.1.card = 2 * lam.card + x.2.1 := by
  dsimp only [boundaryDualSquareEquiv, Equiv.coe_fn_mk]
  rw [card_of_mem_projUpSet (Fstar.projRule lam _ _).2]
  have h2 := card_mono_diagram x.1.2.2.le
  omega

/-! ### Strip Chains and Rectangular Fiber Equivalences -/

/-- Chains of `n + 1` Young diagrams from `inner` to `outer` with step relation `R`. -/
abbrev StripChain (R : YoungDiagram → YoungDiagram → Prop)
    (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {c : Fin (n + 1) → YoungDiagram //
    c 0 = inner ∧ c (Fin.last n) = outer ∧ ∀ i : Fin n, R (c i.succ) (c i.castSucc)}

private def snocStripChain (R : YoungDiagram → YoungDiagram → Prop) {m : ℕ}
    {a mid b : YoungDiagram} (hb : R b mid) (c : StripChain R m a mid) :
    StripChain R (m + 1) a b :=
  ⟨Fin.lastCases b c.1,
   (congrArg (Fin.lastCases b c.1) Fin.castSucc_zero.symm).trans
     ((Fin.lastCases_castSucc 0).trans c.2.1), Fin.lastCases_last,
   Fin.lastCases (by simpa only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]
     using (congrArg (R b) c.2.2.1.symm).mp hb)
     fun i ↦ by
       dsimp only; rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
       exact c.2.2.2 i⟩

@[simp] private theorem snocStripChain_apply (R : YoungDiagram → YoungDiagram → Prop) {m : ℕ}
    {a mid b : YoungDiagram} (hb : R b mid) (c : StripChain R m a mid) (i : Fin (m + 2)) :
    (snocStripChain R hb c).1 i = Fin.lastCases b c.1 i := rfl

private theorem stripChain_heq {R : YoungDiagram → YoungDiagram → Prop} {m : ℕ}
    {a u v : YoungDiagram} (huv : u = v)
    (c₁ : StripChain R m a u) (c₂ : StripChain R m a v)
    (hfn : ∀ k, c₁.1 k = c₂.1 k) :
    HEq c₁ c₂ := by
  subst huv; exact heq_of_eq (Subtype.ext (funext hfn))

private def stripChainStepEquiv (R : YoungDiagram → YoungDiagram → Prop) (m : ℕ)
    (a b : YoungDiagram) :
    StripChain R (m + 1) a b ≃
      Σ mid : {mid : YoungDiagram // R b mid}, StripChain R m a mid.1 where
  toFun c :=
    ⟨⟨c.1 (Fin.last m).castSucc,
        (congrArg (R · (c.1 (Fin.last m).castSucc)) c.2.2.1).mp (c.2.2.2 (Fin.last m))⟩,
      ⟨fun k ↦ c.1 k.castSucc, c.2.1, rfl, fun i ↦ c.2.2.2 i.castSucc⟩⟩
  invFun p := snocStripChain R p.1.2 p.2
  left_inv c := Subtype.ext (funext fun i ↦ by
    rw [snocStripChain_apply]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · exact Fin.lastCases_last.trans c.2.2.1.symm
    · exact Fin.lastCases_castSucc k)
  right_inv := by
    rintro ⟨⟨mid, hmid⟩, c_fn, hc0, hlast, hstep⟩
    dsimp only at hlast
    subst hlast
    refine Sigma.ext (Subtype.ext ?_) ?_
    · dsimp only [snocStripChain]; exact Fin.lastCases_castSucc (Fin.last m)
    · dsimp only [snocStripChain]
      exact stripChain_heq (Fin.lastCases_castSucc (Fin.last m)) _ _ fun k ↦ by
        dsimp only; exact Fin.lastCases_castSucc k

private def finFunStepEquiv {α : Type} (m : ℕ) : (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := funext (Fin.lastCases (by simp [Fin.snoc]) (fun i ↦ by simp [Fin.snoc]))
  right_inv p := Prod.ext (funext fun i ↦ by simp [Fin.snoc]) (by simp [Fin.snoc])

private noncomputable def genRectFiberEquiv (R : YoungDiagram → YoungDiagram → Prop) {α : Type}
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho}) :
    (m : ℕ) → (lam0 ρ0 : YoungDiagram) →
    (Σ mid : {mid // R lam0 mid},
      (Fin m → α) × StripChain YoungDiagram.InterlacedBy m mid.1 ρ0) ≃
    (Σ lam' : {lam' // R lam' ρ0}, StripChain YoungDiagram.InterlacedBy m lam0 lam'.1)
  | 0, lam0, ρ0 =>
    { toFun := fun ⟨mid, _, c⟩ ↦ ⟨⟨lam0, (c.2.1.symm.trans c.2.2.1) ▸ mid.2⟩,
        ⟨fun _ ↦ lam0, rfl, rfl, fun i : Fin 0 ↦ Fin.elim0 i⟩⟩
      invFun := fun ⟨lam', c⟩ ↦ ⟨⟨ρ0, (c.2.1.symm.trans c.2.2.1) ▸ lam'.2⟩,
        fun i : Fin 0 ↦ Fin.elim0 i, ⟨fun _ ↦ ρ0, rfl, rfl, fun i : Fin 0 ↦ Fin.elim0 i⟩⟩
      left_inv := by
        rintro ⟨⟨mid, hmid⟩, col, c⟩
        have heq : mid = ρ0 := c.2.1.symm.trans c.2.2.1
        subst heq
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun i ↦ Fin.elim0 i)
          (Subtype.ext (funext fun k ↦ by fin_cases k; exact c.2.1.symm))))
      right_inv := by
        rintro ⟨⟨lam', hlam'⟩, c⟩
        have heq : lam' = lam0 := (c.2.1.symm.trans c.2.2.1).symm
        subst heq
        exact Sigma.ext rfl (heq_of_eq
          (Subtype.ext (funext fun k ↦ by fin_cases k; exact c.2.1.symm))) }
  | m + 1, lam0, ρ1 =>
    let e1a : (Σ mid : {mid // R lam0 mid},
          (Fin (m + 1) → α) × StripChain YoungDiagram.InterlacedBy (m + 1) mid.1 ρ1) ≃
        (Σ mid : {mid // R lam0 mid},
          ((Fin m → α) × α) ×
            (Σ ρ0 : {ρ0 // ρ1.InterlacedBy ρ0},
              StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1)) :=
      Equiv.sigmaCongrRight fun mid ↦ Equiv.prodCongr (finFunStepEquiv m)
        (stripChainStepEquiv YoungDiagram.InterlacedBy m mid.1 ρ1)
    let e1b : (Σ mid : {mid // R lam0 mid},
          ((Fin m → α) × α) ×
            (Σ ρ0 : {ρ0 // ρ1.InterlacedBy ρ0},
              StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1)) ≃
        Σ ρ0 : {ρ0 // ρ1.InterlacedBy ρ0},
          (Σ mid : {mid // R lam0 mid},
            (Fin m → α) × StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) × α :=
      { toFun := fun ⟨mid, ⟨col0, a⟩, ⟨ρ0, c0⟩⟩ ↦ ⟨ρ0, ⟨mid, col0, c0⟩, a⟩
        invFun := fun ⟨ρ0, ⟨mid, col0, c0⟩, a⟩ ↦ ⟨mid, ⟨col0, a⟩, ⟨ρ0, c0⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e2 := Equiv.sigmaCongrRight fun ρ0 : {ρ0 // ρ1.InterlacedBy ρ0} ↦
      Equiv.prodCongr (genRectFiberEquiv R sq m lam0 ρ0.1) (Equiv.refl α)
    let e3 : (Σ ρ0 : {ρ0 // ρ1.InterlacedBy ρ0},
          (Σ lam' : {lam' // R lam' ρ0.1},
            StripChain YoungDiagram.InterlacedBy m lam0 lam'.1) × α) ≃
        Σ lam' : YoungDiagram,
          ({ρ0 // ρ1.InterlacedBy ρ0 ∧ R lam' ρ0} × α) ×
            StripChain YoungDiagram.InterlacedBy m lam0 lam' :=
      { toFun := fun ⟨ρ0, ⟨lam', c0⟩, a⟩ ↦ ⟨lam'.1, (⟨ρ0.1, ρ0.2, lam'.2⟩, a), c0⟩
        invFun := fun ⟨lam', ⟨ρ0, a⟩, c0⟩ ↦ ⟨⟨ρ0.1, ρ0.2.1⟩, ⟨⟨lam', ρ0.2.2⟩, c0⟩, a⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e4 := Equiv.sigmaCongrRight fun lam' : YoungDiagram ↦
      Equiv.prodCongr (sq ρ1 lam') (Equiv.refl _)
    let e5a : (Σ lam' : YoungDiagram,
          {ν // R ν ρ1 ∧ ν.InterlacedBy lam'} ×
            StripChain YoungDiagram.InterlacedBy m lam0 lam') ≃
        Σ ν : {ν // R ν ρ1},
          Σ lam' : {lam' // ν.1.InterlacedBy lam'},
            StripChain YoungDiagram.InterlacedBy m lam0 lam'.1 :=
      { toFun := fun ⟨lam', ν, c0⟩ ↦ ⟨⟨ν.1, ν.2.1⟩, ⟨lam', ν.2.2⟩, c0⟩
        invFun := fun ⟨ν, lam', c0⟩ ↦ ⟨lam'.1, ⟨ν.1, ν.2, lam'.2⟩, c0⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e5b := Equiv.sigmaCongrRight fun ν : {ν // R ν ρ1} ↦
      (stripChainStepEquiv YoungDiagram.InterlacedBy m lam0 ν.1).symm
    e1a.trans (e1b.trans (e2.trans (e3.trans (e4.trans (e5a.trans e5b)))))

private theorem genRectFiberEquiv_succ_snd_apply (R : YoungDiagram → YoungDiagram → Prop)
    {α : Type} (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (m : ℕ) (lam0 ρ1 : YoungDiagram) (mid : {mid // R lam0 mid}) (col : Fin (m + 1) → α)
    (c : StripChain YoungDiagram.InterlacedBy (m + 1) mid.1 ρ1) (i : Fin (m + 2)) :
    let ρ0 := c.1 (Fin.last m).castSucc
    let c0 : StripChain YoungDiagram.InterlacedBy m mid.1 ρ0 :=
      ⟨fun k ↦ c.1 k.castSucc, c.2.1, rfl, fun j ↦ c.2.2.2 j.castSucc⟩
    let rf := genRectFiberEquiv R sq m lam0 ρ0 ⟨mid, fun j ↦ col j.castSucc, c0⟩
    let ν := sq ρ1 rf.1.1 (⟨ρ0, (congrArg (·.InterlacedBy ρ0) c.2.2.1).mp
      (c.2.2.2 (Fin.last m)), rf.1.2⟩, col (Fin.last m))
    ((genRectFiberEquiv R sq (m + 1) lam0 ρ1 ⟨mid, col, c⟩).2.1 i) =
      Fin.lastCases (motive := fun _ ↦ YoungDiagram) ν.1 rf.2.1 i := by
  rfl

private theorem genRectFiberEquiv_card (R : YoungDiagram → YoungDiagram → Prop) {α : Type}
    (w : α → ℕ)
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (hcard : ∀ lam rho x, (sq lam rho x).1.1.card + x.1.1.card = lam.card + rho.card + w x.2) :
    ∀ (m : ℕ) (lam0 ρ0 : YoungDiagram)
      (x : Σ mid : {mid // R lam0 mid},
        (Fin m → α) × StripChain YoungDiagram.InterlacedBy m mid.1 ρ0)
      (i : Fin (m + 1)),
      ((genRectFiberEquiv R sq m lam0 ρ0 x).2.1 i).card + x.1.1.card =
        (x.2.2.1 i).card + lam0.card + ∑ k : Fin m, if k.1 < i.1 then w (x.2.1 k) else 0
  | 0, lam0, ρ0, ⟨mid, _, c⟩, i => by
    fin_cases i
    simp [genRectFiberEquiv, c.2.1, add_comm]
  | m + 1, lam0, ρ1, ⟨mid, col, c⟩, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [genRectFiberEquiv_succ_snd_apply, Fin.lastCases_last]
      dsimp only
      let ρ0 := c.1 (Fin.last m).castSucc
      let c0 : StripChain YoungDiagram.InterlacedBy m mid.1 ρ0 :=
        ⟨fun k ↦ c.1 k.castSucc, c.2.1, rfl, fun j ↦ c.2.2.2 j.castSucc⟩
      let lam' := (genRectFiberEquiv R sq m lam0 ρ0 ⟨mid, fun j ↦ col j.castSucc, c0⟩).1
      have hlam : ((genRectFiberEquiv R sq m lam0 ρ0
          ⟨mid, fun j ↦ col j.castSucc, c0⟩).2.1 (Fin.last m)).card = lam'.1.card :=
        congrArg YoungDiagram.card
          (genRectFiberEquiv R sq m lam0 ρ0 ⟨mid, fun j ↦ col j.castSucc, c0⟩).2.2.2.1
      have hsq : ((sq ρ1 lam'.1 (⟨ρ0, (congrArg (·.InterlacedBy ρ0) c.2.2.1).mp
          (c.2.2.2 (Fin.last m)), lam'.2⟩, col (Fin.last m))).1).card + ρ0.card =
          ρ1.card + lam'.1.card + w (col (Fin.last m)) :=
        hcard ρ1 lam'.1 (⟨ρ0, (congrArg (·.InterlacedBy ρ0) c.2.2.1).mp
          (c.2.2.2 (Fin.last m)), lam'.2⟩, col (Fin.last m))
      have hIH : lam'.1.card + mid.1.card = ρ0.card + lam0.card +
          ∑ k : Fin m, if k.1 < (Fin.last m).1 then w (col k.castSucc) else 0 := by
        have hbase := genRectFiberEquiv_card R w sq hcard m lam0 ρ0
          ⟨mid, fun j ↦ col j.castSucc, c0⟩ (Fin.last m)
        rw [hlam] at hbase
        exact hbase
      have hsum : (∑ k : Fin (m + 1), if k.1 < (Fin.last (m + 1)).1 then w (col k) else 0) =
          (∑ k : Fin m, if k.1 < (Fin.last m).1 then w (col k.castSucc) else 0) +
            w (col (Fin.last m)) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ite_true]
        refine congrArg (· + w (col (Fin.last m))) (Finset.sum_congr rfl fun k _ ↦ ?_)
        simp only [k.isLt, Nat.lt_succ_of_lt k.isLt, ite_true]
      have hρ1 : (c.1 (Fin.last (m + 1))).card = ρ1.card := congrArg YoungDiagram.card c.2.2.1
      rw [hρ1, hsum]
      exact Nat.add_right_cancel (m := ρ0.card) (by
        have : ((sq ρ1 lam'.1 (⟨ρ0, (congrArg (·.InterlacedBy ρ0) c.2.2.1).mp
            (c.2.2.2 (Fin.last m)), lam'.2⟩, col (Fin.last m))).1).card + mid.1.card +
            ρ0.card = (ρ1.card + lam0.card +
            ((∑ k : Fin m, if k.1 < (Fin.last m).1 then w (col k.castSucc) else 0) +
              w (col (Fin.last m)))) + ρ0.card := by omega
        exact this)
    · rw [genRectFiberEquiv_succ_snd_apply, Fin.lastCases_castSucc]
      dsimp only
      set ρ0 := c.1 (Fin.last m).castSucc
      set c0 : StripChain YoungDiagram.InterlacedBy m mid.1 ρ0 :=
        ⟨fun k ↦ c.1 k.castSucc, c.2.1, rfl, fun k ↦ c.2.2.2 k.castSucc⟩
      have hIH := genRectFiberEquiv_card R w sq hcard m lam0 ρ0
        ⟨mid, fun k ↦ col k.castSucc, c0⟩ j
      dsimp only at hIH
      have hsum : (∑ k : Fin (m + 1), if k.1 < j.castSucc.1 then w (col k) else 0) =
          ∑ k : Fin m, if k.1 < j.1 then w (col k.castSucc) else 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc, show ¬ m < j.1 by omega, ite_false, add_zero]
      rw [hsum]; exact hIH

private noncomputable def genChainEquiv {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) {α β : Type}
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × β ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam})
    (m : ℕ) (lam0 : YoungDiagram) :
    (Σ mid : {mid // R lam0 mid},
      (Σ ρ0 : {ρ // ρ ∈ X}, StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) ×
        (Fin m → α) × β) ≃
    (Σ ν : {ν // ν ∈ X}, StripChain YoungDiagram.InterlacedBy (m + 1) lam0 ν.1) :=
  let e1 : (Σ mid : {mid // R lam0 mid},
        (Σ ρ0 : {ρ // ρ ∈ X}, StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) ×
          (Fin m → α) × β) ≃
      (Σ ρ0 : {ρ // ρ ∈ X},
        (Σ mid : {mid // R lam0 mid},
          (Fin m → α) × StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) × β) :=
    { toFun := fun ⟨mid, ⟨ρ0, c⟩, col, b⟩ ↦ ⟨ρ0, ⟨mid, col, c⟩, b⟩
      invFun := fun ⟨ρ0, ⟨mid, col, c⟩, b⟩ ↦ ⟨mid, ⟨ρ0, c⟩, col, b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 := Equiv.sigmaCongrRight fun ρ0 : {ρ // ρ ∈ X} ↦
    Equiv.prodCongr (genRectFiberEquiv R sq m lam0 ρ0.1) (Equiv.refl β)
  let e3 : (Σ ρ0 : {ρ // ρ ∈ X},
        (Σ lam' : {lam' // R lam' ρ0.1},
          StripChain YoungDiagram.InterlacedBy m lam0 lam'.1) × β) ≃
      Σ lam' : YoungDiagram,
        ({μ // μ ∈ X ∧ R lam' μ} × β) × StripChain YoungDiagram.InterlacedBy m lam0 lam' :=
    { toFun := fun ⟨ρ0, ⟨lam', c'⟩, b⟩ ↦ ⟨lam'.1, (⟨ρ0.1, ρ0.2, lam'.2⟩, b), c'⟩
      invFun := fun ⟨lam', ⟨μ, b⟩, c'⟩ ↦ ⟨⟨μ.1, μ.2.1⟩, ⟨⟨lam', μ.2.2⟩, c'⟩, b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e4 := Equiv.sigmaCongrRight fun lam' : YoungDiagram ↦
    Equiv.prodCongr (bsq lam') (Equiv.refl _)
  let e5a : (Σ lam' : YoungDiagram,
        {ν // ν ∈ X ∧ ν.InterlacedBy lam'} ×
          StripChain YoungDiagram.InterlacedBy m lam0 lam') ≃
      Σ ν : {ν // ν ∈ X},
        Σ lam' : {lam' // ν.1.InterlacedBy lam'},
          StripChain YoungDiagram.InterlacedBy m lam0 lam'.1 :=
    { toFun := fun ⟨lam', ν, c'⟩ ↦ ⟨⟨ν.1, ν.2.1⟩, ⟨lam', ν.2.2⟩, c'⟩
      invFun := fun ⟨ν, lam', c'⟩ ↦ ⟨lam'.1, ⟨ν.1, ν.2, lam'.2⟩, c'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e5b := Equiv.sigmaCongrRight fun ν : {ν // ν ∈ X} ↦
    (stripChainStepEquiv YoungDiagram.InterlacedBy m lam0 ν.1).symm
  e1.trans (e2.trans (e3.trans (e4.trans (e5a.trans e5b))))

private theorem genChainEquiv_apply_snd {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) {α β : Type}
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × β ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam})
    (m : ℕ) (lam0 : YoungDiagram)
    (mid : {mid // R lam0 mid}) (ρ0 : {ρ // ρ ∈ X})
    (c : StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) (col : Fin m → α) (b : β)
    (i : Fin (m + 2)) :
    let rf := genRectFiberEquiv R sq m lam0 ρ0.1 ⟨mid, col, c⟩
    let ν := bsq rf.1.1 (⟨ρ0.1, ρ0.2, rf.1.2⟩, b)
    ((genChainEquiv R sq bsq m lam0 ⟨mid, ⟨ρ0, c⟩, col, b⟩).2.1 i) =
      Fin.lastCases (motive := fun _ ↦ YoungDiagram) ν.1 rf.2.1 i := by
  rfl

private theorem genChainEquiv_card_sub_castSucc {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) {α β : Type} (w : α → ℕ)
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × β ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam})
    (hcard : ∀ lam rho x, (sq lam rho x).1.1.card + x.1.1.card = lam.card + rho.card + w x.2)
    (m : ℕ) (lam0 : YoungDiagram) (x : Σ mid : {mid // R lam0 mid},
      (Σ ρ0 : {ρ // ρ ∈ X}, StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) ×
        (Fin m → α) × β) (r : Fin m) :
    ((genChainEquiv R sq bsq m lam0 x).2.1 r.castSucc.succ).card -
      ((genChainEquiv R sq bsq m lam0 x).2.1 r.castSucc.castSucc).card =
      ((x.2.1.2.1 r.succ).card - (x.2.1.2.1 r.castSucc).card) + w (x.2.2.1 r) := by
  obtain ⟨mid, ⟨ρ0, c⟩, col, b⟩ := x
  rw [genChainEquiv_apply_snd, genChainEquiv_apply_snd, ← Fin.castSucc_succ,
    Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  dsimp only
  have h1 := genRectFiberEquiv_card R w sq hcard m lam0 ρ0.1 ⟨mid, col, c⟩ r.succ
  have h2 := genRectFiberEquiv_card R w sq hcard m lam0 ρ0.1 ⟨mid, col, c⟩ r.castSucc
  dsimp only at h1 h2
  have hsum : (∑ k : Fin m, if k.1 < r.succ.1 then w (col k) else 0) =
      (∑ k : Fin m, if k.1 < r.castSucc.1 then w (col k) else 0) + w (col r) := by
    have hpt : ∀ k : Fin m, (if k.1 < r.succ.1 then w (col k) else 0) =
        (if k.1 < r.castSucc.1 then w (col k) else 0) + (if k = r then w (col k) else 0) :=
      fun k ↦ by
        by_cases hk : k.1 = r.1
        · have heq : k = r := Fin.ext hk; rw [heq]; simp
        · have hne : k ≠ r := fun h ↦ hk (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
          simp only [Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hle1 : ((genRectFiberEquiv R sq m lam0 ρ0.1 ⟨mid, col, c⟩).2.1 r.castSucc).card ≤
      ((genRectFiberEquiv R sq m lam0 ρ0.1 ⟨mid, col, c⟩).2.1 r.succ).card :=
    card_mono_diagram ((genRectFiberEquiv R sq m lam0 ρ0.1 ⟨mid, col, c⟩).2.2.2.2 r).le
  have hle2 : (c.1 r.castSucc).card ≤ (c.1 r.succ).card := card_mono_diagram (c.2.2.2 r).le
  omega

private theorem genChainEquiv_card_sub_last {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) {α β : Type} (w : α → ℕ) (wb : β → ℕ)
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × α ≃ {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × β ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam})
    (hcard : ∀ lam rho x, (sq lam rho x).1.1.card + x.1.1.card = lam.card + rho.card + w x.2)
    (hbcard : ∀ lam x, (bsq lam x).1.1.card + x.1.1.card = 2 * lam.card + wb x.2)
    (m : ℕ) (lam0 : YoungDiagram) (x : Σ mid : {mid // R lam0 mid},
      (Σ ρ0 : {ρ // ρ ∈ X}, StripChain YoungDiagram.InterlacedBy m mid.1 ρ0.1) ×
        (Fin m → α) × β) (hle_mid : x.1.1.card ≤ lam0.card) :
    ((genChainEquiv R sq bsq m lam0 x).2.1 (Fin.last m).succ).card -
      ((genChainEquiv R sq bsq m lam0 x).2.1 (Fin.last m).castSucc).card =
      (lam0.card - x.1.1.card) + wb x.2.2.2 + ∑ k : Fin m, w (x.2.2.1 k) := by
  obtain ⟨mid, ⟨ρ0, c⟩, col, b⟩ := x
  rw [Fin.succ_last, genChainEquiv_apply_snd, genChainEquiv_apply_snd,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  dsimp only
  set rf := genRectFiberEquiv R sq m lam0 ρ0.1 ⟨mid, col, c⟩
  have hbs := hbcard rf.1.1 (⟨ρ0.1, ρ0.2, rf.1.2⟩, b)
  have hrf := genRectFiberEquiv_card R w sq hcard m lam0 ρ0.1 ⟨mid, col, c⟩ (Fin.last m)
  dsimp only at hrf
  have h1 : (rf.2.1 (Fin.last m)).card = rf.1.1.card := congrArg YoungDiagram.card rf.2.2.2.1
  have h2 : (c.1 (Fin.last m)).card = ρ0.1.card := congrArg YoungDiagram.card c.2.2.1
  have hsum : (∑ k : Fin m, if k.1 < (Fin.last m).1 then w (col k) else 0) =
      ∑ k : Fin m, w (col k) :=
    Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd k.isLt hn
  rw [h1, h2, hsum] at hrf
  have hle_b : rf.1.1.card ≤ (bsq rf.1.1 (⟨ρ0.1, ρ0.2, rf.1.2⟩, b)).1.1.card :=
    card_mono_diagram (bsq rf.1.1 (⟨ρ0.1, ρ0.2, rf.1.2⟩, b)).2.2.le
  rw [h1]
  dsimp [YoungDiagram.card] at hle_mid hbs hle_b hrf ⊢
  omega

/-! ### Upper-Triangular Arrays and Master Inductive Chain Equivalence -/

/-- Upper-triangular `n × n` natural-number array with off-diagonal predicate `P_off` and
diagonal predicate `P_diag`. -/
abbrev TriArray (P_off P_diag : ℕ → Prop) (n : ℕ) : Type :=
  {C : Fin n → Fin n → ℕ //
    (∀ i j, j < i → C i j = 0) ∧ (∀ i j, i < j → P_off (C i j)) ∧ (∀ i, P_diag (C i i))}

/-- Peel the last row/column from an `(n + 1) × (n + 1)` upper-triangular array. -/
def triArrayStepEquiv (P_off P_diag : ℕ → Prop) (n : ℕ) :
    TriArray P_off P_diag (n + 1) ≃
      TriArray P_off P_diag n × (Fin n → {c : ℕ // P_off c}) × {c : ℕ // P_diag c} where
  toFun C :=
    (⟨fun i j ↦ C.1 i.castSucc j.castSucc,
        fun _ _ h ↦ C.2.1 _ _ h, fun _ _ h ↦ C.2.2.1 _ _ h, fun i ↦ C.2.2.2 _⟩,
      fun i ↦ ⟨C.1 i.castSucc (Fin.last n), C.2.2.1 _ _ (Fin.castSucc_lt_last i)⟩,
      ⟨C.1 (Fin.last n) (Fin.last n), C.2.2.2 _⟩)
  invFun p :=
    ⟨fun i j ↦ Fin.lastCases (Fin.lastCases p.2.2.1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (p.2.1 i').1 (fun j' ↦ p.1.1 i' j') j) i,
      fun i j ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro h; exact absurd h (lt_irrefl _)
        · intro _; dsimp only; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        · intro h; exact absurd h (not_lt.mpr (Fin.castSucc_lt_last i').le)
        · intro h; dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact p.1.2.1 i' j' h,
      fun i j ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro h; exact absurd h (lt_irrefl _)
        · intro h; exact absurd h (not_lt.mpr (Fin.castSucc_lt_last j').le)
        · intro _; dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
          exact (p.2.1 i').2
        · intro h; dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact p.1.2.2.1 i' j' h,
      fun i ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]; exact p.2.2.2
        · dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact p.1.2.2.2 i'⟩
  left_inv C := Subtype.ext (funext fun i ↦ funext fun j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]
    · dsimp only; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact (C.2.1 _ _ (Fin.castSucc_lt_last j')).symm
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc])
  right_inv p := Prod.ext (Subtype.ext (funext fun i ↦ funext fun j ↦ by simp))
    (Prod.ext (funext fun i ↦ Subtype.ext (by simp)) (Subtype.ext (by simp)))

private theorem sum_Ioi_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) (r : Fin n) :
    ∑ j ∈ Finset.Ioi r.castSucc, f j = (∑ j ∈ Finset.Ioi r, f j.castSucc) + f (Fin.last n) := by
  have h1 : Finset.Ioi r.castSucc =
      insert (Fin.last n) ((Finset.Ioi r).map Fin.castSuccEmb) := by
    ext x
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · simp only [Fin.castSucc_lt_last, true_iff]; exact Or.inl trivial
    · simp only [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j).ne, false_or]
      exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨a, ha, heq⟩ ↦ Fin.castSucc_injective n heq ▸ ha⟩
  rw [h1, Finset.sum_insert (by simp), Finset.sum_map]
  exact add_comm _ _

private theorem sum_Iio_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) (r : Fin n) :
    ∑ i ∈ Finset.Iio r.castSucc, f i = ∑ i ∈ Finset.Iio r, f i.castSucc := by
  have h1 : Finset.Iio r.castSucc = (Finset.Iio r).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_map, Fin.coe_castSuccEmb]
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [not_lt.mpr (Fin.castSucc_lt_last r).le, false_iff]
      rintro ⟨a, _, ha⟩; exact absurd ha (Fin.castSucc_lt_last a).ne
    · simp only [Fin.castSucc_lt_castSucc_iff]
      exact ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨a, ha, heq⟩ ↦ Fin.castSucc_injective n heq ▸ ha⟩
  rw [h1, Finset.sum_map]; rfl

private theorem sum_Iio_last {n : ℕ} (f : Fin (n + 1) → ℕ) :
    ∑ i ∈ Finset.Iio (Fin.last n), f i = ∑ i : Fin n, f i.castSucc := by
  have h1 : Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [lt_irrefl, false_iff]
      rintro ⟨a, ha⟩; exact absurd ha (Fin.castSucc_lt_last a).ne
    · simp only [Fin.castSucc_lt_last, true_iff]; exact ⟨i, rfl⟩
  rw [h1, Finset.sum_map]; rfl

/-- Master inductive bijection between `(μ0, C, S)` (upper-triangular array `C` and boundary
`R`-chain `S` from `μ0 ∈ X` to `lam0`) and `(ν, P)` (`ν ∈ X` and horizontal-strip chain `P`
from `lam0` to `ν`). -/
noncomputable def genTriChainEquiv {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) (P_off P_diag : ℕ → Prop)
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × {c : ℕ // P_off c} ≃
        {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × {c : ℕ // P_diag c} ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam}) :
    (n : ℕ) → (lam0 : YoungDiagram) →
    (Σ μ0 : {μ // μ ∈ X}, TriArray P_off P_diag n × StripChain R n μ0.1 lam0) ≃
      (Σ ν : {ν // ν ∈ X}, StripChain YoungDiagram.InterlacedBy n lam0 ν.1)
  | 0, lam0 =>
    { toFun := fun ⟨μ0, _, S⟩ ↦ ⟨⟨lam0, (S.2.1.symm.trans S.2.2.1) ▸ μ0.2⟩,
        ⟨fun _ ↦ lam0, rfl, rfl, fun i : Fin 0 ↦ Fin.elim0 i⟩⟩
      invFun := fun ⟨ν, P⟩ ↦ ⟨⟨lam0, (P.2.1.symm.trans P.2.2.1).symm ▸ ν.2⟩,
        ⟨fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i⟩, ⟨fun _ ↦ lam0, rfl, rfl, fun i : Fin 0 ↦ Fin.elim0 i⟩⟩
      left_inv := by
        rintro ⟨⟨μ0, hμ0⟩, C, S⟩
        have heq : μ0 = lam0 := S.2.1.symm.trans S.2.2.1
        subst heq
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext fun i ↦ Fin.elim0 i))
          (Subtype.ext (funext fun k ↦ by fin_cases k; exact S.2.1.symm))))
      right_inv := by
        rintro ⟨⟨ν, hν⟩, P⟩
        have heq : ν = lam0 := (P.2.1.symm.trans P.2.2.1).symm
        subst heq
        exact Sigma.ext rfl (heq_of_eq
          (Subtype.ext (funext fun k ↦ by fin_cases k; exact P.2.1.symm))) }
  | n + 1, lam0 =>
    let e1a : (Σ μ0 : {μ // μ ∈ X},
          TriArray P_off P_diag (n + 1) × StripChain R (n + 1) μ0.1 lam0) ≃
        Σ μ0 : {μ // μ ∈ X},
          (TriArray P_off P_diag n × (Fin n → {c : ℕ // P_off c}) × {c : ℕ // P_diag c}) ×
            (Σ mid : {mid // R lam0 mid}, StripChain R n μ0.1 mid.1) :=
      Equiv.sigmaCongrRight fun μ0 ↦
        Equiv.prodCongr (triArrayStepEquiv P_off P_diag n)
          (stripChainStepEquiv R n μ0.1 lam0)
    let e1b : (Σ μ0 : {μ // μ ∈ X},
          (TriArray P_off P_diag n × (Fin n → {c : ℕ // P_off c}) × {c : ℕ // P_diag c}) ×
            (Σ mid : {mid // R lam0 mid}, StripChain R n μ0.1 mid.1)) ≃
        Σ mid : {mid // R lam0 mid},
          (Σ μ0 : {μ // μ ∈ X}, TriArray P_off P_diag n × StripChain R n μ0.1 mid.1) ×
            (Fin n → {c : ℕ // P_off c}) × {c : ℕ // P_diag c} :=
      { toFun := fun ⟨μ0, ⟨C0, col, diag⟩, ⟨mid, S0⟩⟩ ↦ ⟨mid, ⟨μ0, C0, S0⟩, col, diag⟩
        invFun := fun ⟨mid, ⟨μ0, C0, S0⟩, col, diag⟩ ↦ ⟨μ0, ⟨C0, col, diag⟩, ⟨mid, S0⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e2 := Equiv.sigmaCongrRight fun mid : {mid // R lam0 mid} ↦
      Equiv.prodCongr (genTriChainEquiv R P_off P_diag sq bsq n mid.1) (Equiv.refl _)
    e1a.trans (e1b.trans (e2.trans (genChainEquiv R sq bsq n lam0)))

/-- Adjacent size-difference identity along the output strip chain of `genTriChainEquiv`. -/
theorem genTriChainEquiv_card_diff {X : Set YoungDiagram}
    (R : YoungDiagram → YoungDiagram → Prop) (hR_le : ∀ {a b}, R a b → b ≤ a)
    (P_off P_diag : ℕ → Prop)
    (sq : ∀ lam rho : YoungDiagram,
      {μ // lam.InterlacedBy μ ∧ R rho μ} × {c : ℕ // P_off c} ≃
        {ν // R ν lam ∧ ν.InterlacedBy rho})
    (bsq : ∀ lam : YoungDiagram,
      {μ // μ ∈ X ∧ R lam μ} × {c : ℕ // P_diag c} ≃ {ν // ν ∈ X ∧ ν.InterlacedBy lam})
    (hcard : ∀ lam rho x,
      (sq lam rho x).1.1.card + x.1.1.card = lam.card + rho.card + x.2.1)
    (hbcard : ∀ lam x, (bsq lam x).1.1.card + x.1.1.card = 2 * lam.card + x.2.1) :
    ∀ (n : ℕ) (lam0 : YoungDiagram)
      (x : Σ μ0 : {μ // μ ∈ X}, TriArray P_off P_diag n × StripChain R n μ0.1 lam0)
      (r : Fin n),
      ((genTriChainEquiv R P_off P_diag sq bsq n lam0 x).2.1 r.succ).card -
        ((genTriChainEquiv R P_off P_diag sq bsq n lam0 x).2.1 r.castSucc).card =
        ((x.2.2.1 r.succ).card - (x.2.2.1 r.castSucc).card) + x.2.1.1 r r +
          (∑ j ∈ Finset.Ioi r, x.2.1.1 r j) + (∑ i ∈ Finset.Iio r, x.2.1.1 i r)
  | 0, _, _, r => Fin.elim0 r
  | n + 1, lam0, ⟨μ0, C, S⟩, r => by
    let pC := triArrayStepEquiv P_off P_diag n C
    let pS := stripChainStepEquiv R n μ0.1 lam0 S
    let x' := genTriChainEquiv R P_off P_diag sq bsq n pS.1.1 ⟨μ0, pC.1, pS.2⟩
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · have hc := genChainEquiv_card_sub_last R (fun c ↦ c.1) (fun c ↦ c.1) sq bsq
        hcard hbcard n lam0 ⟨pS.1, x', pC.2.1, pC.2.2⟩ (card_mono_diagram (hR_le pS.1.2))
      have hIoi : (∑ j ∈ Finset.Ioi (Fin.last n), C.1 (Fin.last n) j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (not_lt.mpr (Fin.le_last j))
      have hIio := sum_Iio_last (fun i ↦ C.1 i (Fin.last n))
      have hS_succ : lam0 = S.1 (Fin.last n).succ := by rw [Fin.succ_last, S.2.2.1]
      change ((genChainEquiv R sq bsq n lam0 ⟨pS.1, x', pC.2.1, pC.2.2⟩).2.1
          (Fin.last n).succ).card -
        ((genChainEquiv R sq bsq n lam0 ⟨pS.1, x', pC.2.1, pC.2.2⟩).2.1
          (Fin.last n).castSucc).card = _
      rw [hc, hIoi, hIio]
      dsimp only
      rw [← hS_succ]
      simp only [add_zero]
      rfl
    · have hc := genChainEquiv_card_sub_castSucc R (fun c ↦ c.1) sq bsq hcard n lam0
        ⟨pS.1, x', pC.2.1, pC.2.2⟩ r'
      have hIH := genTriChainEquiv_card_diff R hR_le P_off P_diag sq bsq hcard hbcard n pS.1.1
        ⟨μ0, pC.1, pS.2⟩ r'
      have hIoi := sum_Ioi_castSucc (fun j ↦ C.1 r'.castSucc j) r'
      have hIio := sum_Iio_castSucc (fun i ↦ C.1 i r'.castSucc) r'
      change ((genChainEquiv R sq bsq n lam0 ⟨pS.1, x', pC.2.1, pC.2.2⟩).2.1
          r'.castSucc.succ).card -
        ((genChainEquiv R sq bsq n lam0 ⟨pS.1, x', pC.2.1, pC.2.2⟩).2.1
          r'.castSucc.castSucc).card = _
      rw [hc, hIH, hIoi, hIio]
      dsimp only [pC, triArrayStepEquiv, pS, stripChainStepEquiv, Equiv.coe_fn_mk]
      have hS_succ : (S.1 r'.castSucc.succ).card = (S.1 r'.succ.castSucc).card := by
        rw [Fin.castSucc_succ]
      rw [hS_succ]; omega

end Papers.arxiv_2404_04014
