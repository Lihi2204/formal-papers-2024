module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2412_18740.CovertElements
public import Papers.arxiv_2412_18740.LowDimAbundance

/-!
# Dominating Families and $\alpha$-Tents

This module formalizes Section 1 Theorem 3 and Section 4 of Cory H. Colbert, *Chain Conditions
and Optimal Elements in Generalized Union-Closed Families of Sets* (`arXiv:2412.18740`), working
over standard Lean axioms.

## Main declarations

- `IsAlphaTentPoset`, `IsAlphaTentPoset.existsUnique_isTop`, `IsAlphaTent`, `isAlphaTent_iff`,
  `IsAlphaTent.sUnion_mem`, `IsAlphaTent.subset_sUnion`, `IsAlphaTent.not_minimal_sUnion`,
  `IsAlphaTent.minimal_or_eq_sUnion`, `IsAlphaTent.empty_notMem_of_one_lt`: $\alpha$-tent
  definitions and structural properties (all in `Papers.arxiv_2412_18740`).
- `minimal_sdiff_empty_union_eq`, `embedding_sdiff_singleton_of_embedding`,
  `isAbundant_of_mem_minimal_of_isAlphaTent`,
  `forall_mem_sUnion_isAbundant_of_not_exists_max_isAlphaTent`,
  `exists_mem_sUnion_isAbundant_of_isAlphaTent`, `exists_isAbundant_of_isAlphaTent`:
  $\alpha$-tent abundance theorem.
- `height_eq_zero_iff_minimal`, `exists_isAbundant_insert_empty_of_wellFoundedLT_of_height_one`:
  height-one DCC union-closed corollary.
- `exists_real_isAbundant_ofReal_image`, `exists_real_isAbundant_compl_singleton_real`,
  `alphaTentExℱ`, `alphaTentEx𝒯`, `isAbundant_alphaTentEx_zero`: Section 4 examples.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 1 (lines 164–168) and Section 4
  (lines 470–491): `IsAlphaTentPoset`, `IsAlphaTent`, `isAlphaTent_iff`,
  `minimal_sdiff_empty_union_eq`, `isAbundant_of_mem_minimal_of_isAlphaTent`,
  `forall_mem_sUnion_isAbundant_of_not_exists_max_isAlphaTent`,
  `exists_mem_sUnion_isAbundant_of_isAlphaTent`, `exists_isAbundant_of_isAlphaTent`.
- Section 4 Corollary (lines 493–503): `height_eq_zero_iff_minimal`,
  `exists_isAbundant_insert_empty_of_wellFoundedLT_of_height_one`.
- Section 4 Examples (lines 505–534): `nonempty_of_mem_of_union_eq_univ`,
  `isUnionClosed_ofReal_image_insert_range`, `isAlphaTent_ofReal_image_insert_range`,
  `dominatesFamily_sdiff_empty_ofReal_image`, `exists_real_isAbundant_ofReal_image`,
  `exists_real_isAbundant_compl_singleton_real`, `alphaTentExℱ`, `alphaTentExℱ_def`,
  `mem_alphaTentExℱ`, `alphaTentEx𝒯`, `alphaTentEx𝒯_def`, `mem_alphaTentEx𝒯`,
  `sUnion_alphaTentEx𝒯`, `isUnionClosed_alphaTentEx𝒯`, `isAlphaTent_alphaTentEx𝒯`,
  `dominatesFamily_alphaTentEx`, `isAbundant_alphaTentEx_zero`,
  `ncard_avoidingSubfamily_alphaTentEx_zero`,
  `ncard_containingSubfamily_sdiff_sUnion_alphaTentEx_zero`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section AlphaTents

/-- A partial order `(P, ≤)` is an `α`-tent if `0 < α`, `Order.krullDim P = 1`, `P` has a
greatest element, and `P` has `α` minimal elements. -/
def IsAlphaTentPoset (P : Type*) [PartialOrder P] (α : Cardinal) : Prop :=
  0 < α ∧ Order.krullDim P = 1 ∧ (∃ t : P, IsTop t) ∧ Cardinal.mk {x : P | IsMin x} = α

theorem isAlphaTentPoset_def {P : Type*} [PartialOrder P] {α : Cardinal} :
    IsAlphaTentPoset P α ↔
      0 < α ∧ Order.krullDim P = 1 ∧ (∃ t : P, IsTop t) ∧ Cardinal.mk {x : P | IsMin x} = α :=
  Iff.rfl

/-- An `α`-tent poset has a unique greatest element. -/
theorem IsAlphaTentPoset.existsUnique_isTop {P : Type*} [PartialOrder P] {α : Cardinal}
    (h : IsAlphaTentPoset P α) : ∃! t : P, IsTop t := by
  obtain ⟨t, ht⟩ := h.2.2.1
  exact ⟨t, ht, fun s hs ↦ le_antisymm (ht s) (hs t)⟩

/-- A family of sets `𝒯` is an `α`-tent if `(𝒯, ⊆)` is an `α`-tent poset. -/
def IsAlphaTent {β : Type*} (𝒯 : Set (Set β)) (α : Cardinal) : Prop :=
  IsAlphaTentPoset 𝒯 α

theorem isAlphaTent_def {β : Type*} {𝒯 : Set (Set β)} {α : Cardinal} :
    IsAlphaTent 𝒯 α ↔ IsAlphaTentPoset 𝒯 α :=
  Iff.rfl

/-- Set-theoretic characterization of an `α`-tent family `𝒯` in terms of `Order.krullDim 𝒯 = 1`,
`⋃₀ 𝒯 ∈ 𝒯`, and `Minimal (· ∈ 𝒯)`. -/
theorem isAlphaTent_iff {β : Type u} {𝒯 : Set (Set β)} {α : Cardinal.{u}} :
    IsAlphaTent 𝒯 α ↔
      0 < α ∧ Order.krullDim 𝒯 = 1 ∧ ⋃₀ 𝒯 ∈ 𝒯 ∧
        Cardinal.mk {M : Set β | Minimal (· ∈ 𝒯) M} = α := by
  have htop_iff : (∃ t : 𝒯, IsTop t) ↔ ⋃₀ 𝒯 ∈ 𝒯 := by
    refine ⟨fun ⟨⟨T, hT⟩, ht⟩ ↦ ?_,
      fun hsU ↦ ⟨⟨⋃₀ 𝒯, hsU⟩, fun ⟨A, hA⟩ ↦ subset_sUnion_of_mem hA⟩⟩
    exact (Subset.antisymm (subset_sUnion_of_mem hT) (sUnion_subset fun B hB ↦ ht ⟨B, hB⟩)) ▸ hT
  let e : {x : 𝒯 | IsMin x} ≃ {M : Set β | Minimal (· ∈ 𝒯) M} :=
    ⟨fun x ↦ ⟨x.1.1, (minimal_mem_iff_isMin_subtype x.1.2).mpr x.2⟩,
      fun M ↦ ⟨⟨M.1, M.2.prop⟩, (minimal_mem_iff_isMin_subtype M.2.prop).mp M.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [isAlphaTent_def, isAlphaTentPoset_def, htop_iff, Cardinal.mk_congr e]

private lemma krullDim_ne_top_of_eq_one {P : Type*} [Preorder P]
    (h : Order.krullDim P = (1 : WithBot ℕ∞)) : Order.krullDim P ≠ ⊤ := by
  intro htop; rw [htop] at h; exact absurd h (by decide)

section AlphaTentLemmas

variable {β : Type u} {𝒯 : Set (Set β)} {α : Cardinal.{u}}

/-- The Krull dimension of an `α`-tent family `𝒯` is `1`. -/
theorem IsAlphaTent.krullDim_eq_one (htent : IsAlphaTent 𝒯 α) : Order.krullDim 𝒯 = 1 :=
  htent.2.1

/-- An `α`-tent family `𝒯` contains its universe `⋃₀ 𝒯`. -/
theorem IsAlphaTent.sUnion_mem (htent : IsAlphaTent 𝒯 α) : ⋃₀ 𝒯 ∈ 𝒯 :=
  (isAlphaTent_iff.mp htent).2.2.1

/-- Every member of an `α`-tent family `𝒯` is a subset of `⋃₀ 𝒯`. -/
theorem IsAlphaTent.subset_sUnion (htent : IsAlphaTent 𝒯 α) {A : Set β} (hA : A ∈ 𝒯) :
    A ⊆ ⋃₀ 𝒯 := by
  obtain ⟨⟨T, hT⟩, ht⟩ := htent.2.2.1
  exact (show A ⊆ T from ht ⟨A, hA⟩).trans (subset_sUnion_of_mem hT)

/-- The top element `⋃₀ 𝒯` of an `α`-tent family `𝒯` is not minimal in `𝒯`. -/
theorem IsAlphaTent.not_minimal_sUnion (htent : IsAlphaTent 𝒯 α) :
    ¬ Minimal (· ∈ 𝒯) (⋃₀ 𝒯) := by
  intro hmin
  obtain ⟨A, B, hAB⟩ := Order.one_le_krullDim_iff.mp htent.krullDim_eq_one.ge
  have hAsU : A.1 ⊂ ⋃₀ 𝒯 := ssubset_of_ssubset_of_subset hAB (subset_sUnion_of_mem B.2)
  exact hAsU.not_subset (hmin.2 A.2 hAsU.subset)

/-- Every member of an `α`-tent family `𝒯` is either minimal in `𝒯` or equal to `⋃₀ 𝒯`. -/
theorem IsAlphaTent.minimal_or_eq_sUnion (htent : IsAlphaTent 𝒯 α) {A : Set β} (hA : A ∈ 𝒯) :
    Minimal (· ∈ 𝒯) A ∨ A = ⋃₀ 𝒯 := by
  rcases Order.krullDim_le_one_iff.mp htent.krullDim_eq_one.le ⟨A, hA⟩ with hmin | hmax
  · exact Or.inl ((minimal_mem_iff_isMin_subtype hA).mpr hmin)
  · have hle : (⟨A, hA⟩ : 𝒯) ≤ ⟨⋃₀ 𝒯, htent.sUnion_mem⟩ := subset_sUnion_of_mem hA
    exact Or.inr (Subset.antisymm hle (hmax hle))

/-- If `𝒯` is an `α`-tent with `1 < α`, then `∅ ∉ 𝒯`. -/
theorem IsAlphaTent.empty_notMem_of_one_lt (htent : IsAlphaTent 𝒯 α) (hα : 1 < α) : ∅ ∉ 𝒯 := by
  intro h0
  have hsub : {M : Set β | Minimal (· ∈ 𝒯) M}.Subsingleton := fun M hM N hN ↦
    (subset_empty_iff.mp (hM.2 h0 (empty_subset M))).trans
      (subset_empty_iff.mp (hN.2 h0 (empty_subset N))).symm
  have hle : Cardinal.mk {M : Set β | Minimal (· ∈ 𝒯) M} ≤ 1 :=
    Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
  rw [(isAlphaTent_iff.mp htent).2.2.2] at hle
  exact not_lt_of_ge hle hα

/-- If `𝒯` is an `α`-tent with `1 < α`, then every member of `𝒯` is nonempty. -/
theorem IsAlphaTent.nonempty_of_mem_of_one_lt (htent : IsAlphaTent 𝒯 α) (hα : 1 < α)
    {A : Set β} (hA : A ∈ 𝒯) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ htent.empty_notMem_of_one_lt hα (h ▸ hA)

end AlphaTentLemmas

end AlphaTents

section AlphaTentTheorem

variable {β : Type u} {ℱ 𝒯 : Set (Set β)} {α : Cardinal.{u}}

/-- When `ℱ \ {∅}` dominates an `α`-tent `𝒯`, the minimal members of `(ℱ \ {∅}) ∪ 𝒯` are
precisely the minimal members of `𝒯`. -/
theorem minimal_sdiff_empty_union_eq (htent : IsAlphaTent 𝒯 α)
    (hdom : DominatesFamily (ℱ \ {∅}) 𝒯) :
    ∀ A, Minimal (· ∈ (ℱ \ {∅}) ∪ 𝒯) A ↔ Minimal (· ∈ 𝒯) A := by
  have : WellFoundedLT 𝒯 := wellFoundedLT_of_krullDim_ne_top
    (krullDim_ne_top_of_eq_one htent.krullDim_eq_one)
  intro A; constructor
  · intro hmin
    obtain ⟨X, hXmin, hXA⟩ : ∃ X, Minimal (· ∈ 𝒯) X ∧ X ⊆ A := by
      rcases hmin.prop with hAℱ | hA𝒯
      · obtain ⟨B, hB𝒯, hBA⟩ := dominatesFamily_iff.mp hdom hAℱ
        obtain ⟨X, hXmin, hXB⟩ := exists_minimal_subset_of_wellFoundedLT hB𝒯
        exact ⟨X, hXmin, hXB.trans hBA⟩
      · exact exists_minimal_subset_of_wellFoundedLT hA𝒯
    exact (Subset.antisymm (hmin.2 (Or.inr hXmin.prop) hXA) hXA) ▸ hXmin
  · intro hmin
    refine ⟨Or.inr hmin.prop, fun X hX hXA ↦ ?_⟩
    rcases hX with hXℱ | hX𝒯
    · obtain ⟨X', hX'𝒯, hX'X⟩ := dominatesFamily_iff.mp hdom hXℱ
      exact (hmin.2 hX'𝒯 (hX'X.trans hXA)).trans hX'X
    · exact hmin.2 hX𝒯 hXA

/-- Restricts an injection `A ↪ B` with `u ∈ A` and `v ∈ B` to an injection
`(A \ {u}) ↪ (B \ {v})` without splitting on finite vs. infinite cardinality. -/
noncomputable def embedding_sdiff_singleton_of_embedding {γ δ : Type*}
    {A : Set γ} {B : Set δ} (f : ↥A ↪ ↥B) {u : γ} (hu : u ∈ A) (v : δ) :
    ↥(A \ {u}) ↪ ↥(B \ {v}) := by
  classical
  have finj : ∀ {x y : ↥A}, (f x).1 = (f y).1 → x.1 = y.1 := fun h ↦
    congrArg (fun z : ↥A ↦ z.1) (f.injective (Subtype.ext h))
  refine
    { toFun := fun a ↦
        if h : (f ⟨a.1, a.2.1⟩).1 = v then
          ⟨(f ⟨u, hu⟩).1, (f ⟨u, hu⟩).2, fun heq ↦ a.2.2 (finj (h.trans heq.symm))⟩
        else ⟨(f ⟨a.1, a.2.1⟩).1, (f ⟨a.1, a.2.1⟩).2, h⟩
      inj' := fun a b hab ↦ ?_ }
  dsimp only at hab
  split_ifs at hab with ha hb
  · exact Subtype.ext (finj (ha.trans hb.symm))
  · exact False.elim (b.2.2 (finj (congrArg (fun z : ↥(B \ {v}) ↦ z.1) hab)).symm)
  · exact False.elim (a.2.2 (finj (congrArg (fun z : ↥(B \ {v}) ↦ z.1) hab)))
  · exact Subtype.ext (finj (congrArg (fun z : ↥(B \ {v}) ↦ z.1) hab))

/-- If `M` is minimal in a union-closed `α`-tent `𝒯` (`1 < α`), `ℱ \ {∅}` dominates `𝒯`,
`x ∈ M`, and `{G ∈ (ℱ \ {∅}) ∪ 𝒯 | M ⊆ G}` has cardinality at least `{G ∈ (ℱ \ {∅}) ∪ 𝒯 | N ⊆ G}`
for every minimal `N` of `𝒯` avoiding `x`, then `x` is abundant in `ℱ ∪ 𝒯`. -/
theorem isAbundant_of_mem_minimal_of_isAlphaTent (hα : 1 < α) (huc : IsUnionClosed 𝒯)
    (htent : IsAlphaTent 𝒯 α) (hdom : DominatesFamily (ℱ \ {∅}) 𝒯) {M : Set β}
    (hM : Minimal (· ∈ 𝒯) M) {x : β} (hx : x ∈ M)
    (hmax : ∀ N, Minimal (· ∈ 𝒯) N → x ∉ N →
      Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | N ⊆ G} ≤ Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | M ⊆ G}) :
    IsAbundant (ℱ ∪ 𝒯) x := by
  classical
  let 𝒢 : Set (Set β) := (ℱ \ {∅}) ∪ 𝒯
  have hWF : WellFoundedLT 𝒯 := wellFoundedLT_of_krullDim_ne_top
    (krullDim_ne_top_of_eq_one htent.krullDim_eq_one)
  have hxU_𝒯 : x ∈ ⋃₀ 𝒯 := mem_sUnion.mpr ⟨M, hM.prop, hx⟩
  have hxU : x ∈ ⋃₀ (ℱ ∪ 𝒯) := mem_sUnion.mpr ⟨M, Or.inr hM.prop, hx⟩
  by_cases hall : ∀ N, Minimal (· ∈ 𝒯) N → x ∈ N
  · have hx_all : ∀ G ∈ 𝒢, x ∈ G := fun G hG ↦ hG.elim
      (fun hGℱ ↦ let ⟨_, hB𝒯, hBG⟩ := dominatesFamily_iff.mp hdom hGℱ
        let ⟨N, hNmin, hNB⟩ := exists_minimal_subset_of_wellFoundedLT hB𝒯
        hBG (hNB (hall N hNmin)))
      (fun hG𝒯 ↦ let ⟨N, hNmin, hNG⟩ := exists_minimal_subset_of_wellFoundedLT hG𝒯
        hNG (hall N hNmin))
    have h_av_empty : ∀ S ∈ avoidingSubfamily (ℱ ∪ 𝒯) x, S = ∅ := by
      intro S hS; obtain ⟨hS_mem, hxS⟩ := mem_avoidingSubfamily.mp hS
      by_contra hne; exact hxS (hx_all S (hS_mem.elim (fun h ↦ Or.inl ⟨h, hne⟩) Or.inr))
    have hsub : Subsingleton (avoidingSubfamily (ℱ ∪ 𝒯) x) :=
      ⟨fun A B ↦ Subtype.ext ((h_av_empty A.1 A.2).trans (h_av_empty B.1 B.2).symm)⟩
    exact isAbundant_iff.mpr ⟨hxU, ⟨⟨fun _ ↦ ⟨M, mem_containingSubfamily.mpr
      ⟨Or.inr hM.prop, hx⟩⟩, Function.injective_of_subsingleton _⟩⟩⟩
  · push Not at hall
    obtain ⟨N, hN, hxN⟩ := hall
    have hsub_av𝒯 : (avoidingSubfamily 𝒯 x).Subsingleton :=
      subsingleton_avoidingSubfamily_of_krullDim_le_one huc htent.krullDim_eq_one.le hxU_𝒯
    have hN_av𝒯 : N ∈ avoidingSubfamily 𝒯 x := mem_avoidingSubfamily.mpr ⟨hN.prop, hxN⟩
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (hmax N hN hxN)
    let φ₁ := embedding_sdiff_singleton_of_embedding f
      ⟨Or.inr htent.sUnion_mem, htent.subset_sUnion hN.prop⟩ (⋃₀ 𝒯)
    have hG_av : ∀ G ∈ 𝒢, x ∉ G → G ∈ {G ∈ 𝒢 | N ⊆ G} \ {⋃₀ 𝒯} := by
      intro G hG hxG; refine ⟨⟨hG, ?_⟩, fun heq ↦ hxG (heq ▸ hxU_𝒯)⟩
      rcases hG with hGℱ | hG𝒯
      · obtain ⟨B, hB𝒯, hBG⟩ := dominatesFamily_iff.mp hdom hGℱ
        rw [hsub_av𝒯 hN_av𝒯 (mem_avoidingSubfamily.mpr ⟨hB𝒯, fun hxB ↦ hxG (hBG hxB)⟩)]
        exact hBG
      · rw [hsub_av𝒯 hN_av𝒯 (mem_avoidingSubfamily.mpr ⟨hG𝒯, hxG⟩)]
    let toSub (S : avoidingSubfamily (ℱ ∪ 𝒯) x) (h0 : S.1 ≠ ∅) :
        ↥({G ∈ 𝒢 | N ⊆ G} \ {⋃₀ 𝒯}) :=
      ⟨S.1, hG_av S.1 ((mem_avoidingSubfamily.mp S.2).1.elim (fun h ↦ Or.inl ⟨h, h0⟩) Or.inr)
        (mem_avoidingSubfamily.mp S.2).2⟩
    by_cases h0ℱ : ∅ ∈ ℱ
    · let φ₂ : avoidingSubfamily (ℱ ∪ 𝒯) x → containingSubfamily (ℱ ∪ 𝒯) x := fun S ↦
        if h0 : S.1 = ∅ then ⟨⋃₀ 𝒯, mem_containingSubfamily.mpr ⟨Or.inr htent.sUnion_mem, hxU_𝒯⟩⟩
        else let y := φ₁ (toSub S h0)
          ⟨y.1, mem_containingSubfamily.mpr ⟨y.2.1.1.elim (fun h ↦ Or.inl h.1) Or.inr, y.2.1.2 hx⟩⟩
      refine isAbundant_iff.mpr ⟨hxU, ⟨⟨φ₂, fun S T hST ↦ ?_⟩⟩⟩
      by_cases hS0 : S.1 = ∅ <;> by_cases hT0 : T.1 = ∅
      · exact Subtype.ext (hS0.trans hT0.symm)
      · simp only [φ₂, hS0, hT0, ↓reduceDIte] at hST
        exact False.elim ((φ₁ (toSub T hT0)).2.2
          (congrArg (fun z : containingSubfamily (ℱ ∪ 𝒯) x ↦ z.1) hST).symm)
      · simp only [φ₂, hS0, hT0, ↓reduceDIte] at hST
        exact False.elim ((φ₁ (toSub S hS0)).2.2
          (congrArg (fun z : containingSubfamily (ℱ ∪ 𝒯) x ↦ z.1) hST))
      · simp only [φ₂, hS0, hT0, ↓reduceDIte] at hST
        exact Subtype.ext (congrArg (fun z : ↥({G ∈ 𝒢 | N ⊆ G} \ {⋃₀ 𝒯}) ↦ z.1)
          (φ₁.injective (Subtype.ext
            (congrArg (fun z : containingSubfamily (ℱ ∪ 𝒯) x ↦ z.1) hST))))
    · have hne0 : ∀ S : avoidingSubfamily (ℱ ∪ 𝒯) x, S.1 ≠ ∅ := fun S h ↦
        (mem_avoidingSubfamily.mp S.2).1.elim (fun hF ↦ h0ℱ (h ▸ hF))
          (fun hT ↦ htent.empty_notMem_of_one_lt hα (h ▸ hT))
      refine isAbundant_iff.mpr ⟨hxU, ⟨⟨fun S ↦ let y := φ₁ (toSub S (hne0 S))
        ⟨y.1, mem_containingSubfamily.mpr ⟨y.2.1.1.elim (fun h ↦ Or.inl h.1) Or.inr, y.2.1.2 hx⟩⟩,
        fun S T hST ↦ Subtype.ext (congrArg (fun z : ↥({G ∈ 𝒢 | N ⊆ G} \ {⋃₀ 𝒯}) ↦ z.1)
          (φ₁.injective (Subtype.ext
            (congrArg (fun z : containingSubfamily (ℱ ∪ 𝒯) x ↦ z.1) hST))))⟩⟩⟩

/-- If no minimal member `M` of a union-closed `α`-tent `𝒯` (`1 < α`) maximizes
`Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | M ⊆ G}`, and `ℱ \ {∅}` dominates `𝒯`, then every element
`x ∈ ⋃₀ 𝒯` is abundant in `ℱ ∪ 𝒯`. -/
theorem forall_mem_sUnion_isAbundant_of_not_exists_max_isAlphaTent (hα : 1 < α)
    (huc : IsUnionClosed 𝒯) (htent : IsAlphaTent 𝒯 α) (hdom : DominatesFamily (ℱ \ {∅}) 𝒯)
    (hnomax : ¬ ∃ M, Minimal (· ∈ 𝒯) M ∧ ∀ N, Minimal (· ∈ 𝒯) N →
      Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | N ⊆ G} ≤ Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | M ⊆ G}) :
    ∀ x ∈ ⋃₀ 𝒯, IsAbundant (ℱ ∪ 𝒯) x := by
  intro x hx
  have hWF : WellFoundedLT 𝒯 := wellFoundedLT_of_krullDim_ne_top
    (krullDim_ne_top_of_eq_one htent.krullDim_eq_one)
  by_cases hall : ∀ N, Minimal (· ∈ 𝒯) N → x ∈ N
  · obtain ⟨M, hM⟩ := exists_minimal_mem_of_wellFoundedLT ⟨⋃₀ 𝒯, htent.sUnion_mem⟩
    exact isAbundant_of_mem_minimal_of_isAlphaTent hα huc htent hdom hM (hall M hM)
      fun N hN hxN ↦ False.elim (hxN (hall N hN))
  · push Not at hall; obtain ⟨N, hN, hxN⟩ := hall
    push Not at hnomax; obtain ⟨M, hM, hlt⟩ := hnomax N hN
    have hsub_av : (avoidingSubfamily 𝒯 x).Subsingleton :=
      subsingleton_avoidingSubfamily_of_krullDim_le_one huc htent.krullDim_eq_one.le hx
    have hMN : M ≠ N := fun h ↦ by subst h; exact hlt.false
    have hxM : x ∈ M := by_contra fun hxM ↦ hMN (hsub_av
      (mem_avoidingSubfamily.mpr ⟨hM.prop, hxM⟩) (mem_avoidingSubfamily.mpr ⟨hN.prop, hxN⟩))
    refine isAbundant_of_mem_minimal_of_isAlphaTent hα huc htent hdom hM hxM fun N' hN' hxN' ↦ ?_
    rw [hsub_av (mem_avoidingSubfamily.mpr ⟨hN'.prop, hxN'⟩)
      (mem_avoidingSubfamily.mpr ⟨hN.prop, hxN⟩)]
    exact hlt.le

/-- If `𝒯` is a union-closed `α`-tent with `1 < α` and `ℱ \ {∅}` dominates `𝒯`, then there
exists an abundant element of `ℱ ∪ 𝒯` lying in `⋃₀ 𝒯`. -/
theorem exists_mem_sUnion_isAbundant_of_isAlphaTent (hα : 1 < α) (huc : IsUnionClosed 𝒯)
    (htent : IsAlphaTent 𝒯 α) (hdom : DominatesFamily (ℱ \ {∅}) 𝒯) :
    ∃ x ∈ ⋃₀ 𝒯, IsAbundant (ℱ ∪ 𝒯) x := by
  by_cases hmax : ∃ M, Minimal (· ∈ 𝒯) M ∧ ∀ N, Minimal (· ∈ 𝒯) N →
      Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | N ⊆ G} ≤ Cardinal.mk {G ∈ (ℱ \ {∅}) ∪ 𝒯 | M ⊆ G}
  · obtain ⟨M, hM, hMmax⟩ := hmax
    obtain ⟨x, hxM⟩ := htent.nonempty_of_mem_of_one_lt hα hM.prop
    exact ⟨x, mem_sUnion.mpr ⟨M, hM.prop, hxM⟩,
      isAbundant_of_mem_minimal_of_isAlphaTent hα huc htent hdom hM hxM fun N hN _ ↦ hMmax N hN⟩
  · have hWF : WellFoundedLT 𝒯 := wellFoundedLT_of_krullDim_ne_top
      (krullDim_ne_top_of_eq_one htent.krullDim_eq_one)
    obtain ⟨M, hM⟩ := exists_minimal_mem_of_wellFoundedLT ⟨⋃₀ 𝒯, htent.sUnion_mem⟩
    obtain ⟨x, hxM⟩ := htent.nonempty_of_mem_of_one_lt hα hM.prop
    exact ⟨x, mem_sUnion.mpr ⟨M, hM.prop, hxM⟩,
      forall_mem_sUnion_isAbundant_of_not_exists_max_isAlphaTent hα huc htent hdom hmax x
        (mem_sUnion.mpr ⟨M, hM.prop, hxM⟩)⟩

/-- If `𝒯` is a union-closed `α`-tent with `1 < α` and `ℱ \ {∅}` dominates `𝒯`, then `ℱ ∪ 𝒯`
has an abundant element. -/
theorem exists_isAbundant_of_isAlphaTent (hα : 1 < α) (huc : IsUnionClosed 𝒯)
    (htent : IsAlphaTent 𝒯 α) (hdom : DominatesFamily (ℱ \ {∅}) 𝒯) :
    ∃ x, IsAbundant (ℱ ∪ 𝒯) x :=
  let ⟨x, _, hx⟩ := exists_mem_sUnion_isAbundant_of_isAlphaTent hα huc htent hdom
  ⟨x, hx⟩

end AlphaTentTheorem

section HeightOneCorollary

variable {β : Type u} {𝒢 : Set (Set β)}

/-- A member `M ∈ 𝒢` has `Order.height (⟨M, hM⟩ : 𝒢) = 0` if and only if `M` is inclusion-minimal
in `𝒢`. -/
theorem height_eq_zero_iff_minimal {M : Set β} (hM : M ∈ 𝒢) :
    Order.height (⟨M, hM⟩ : 𝒢) = 0 ↔ Minimal (· ∈ 𝒢) M :=
  Order.height_eq_zero.trans (minimal_mem_iff_isMin_subtype hM).symm

/-- If `(𝒢, ⊆)` is a union-closed family of nonempty sets satisfying `WellFoundedLT` and some
height-one member `H ∈ 𝒢` contains every height-zero member of `𝒢`, then `insert ∅ 𝒢` has an
abundant element. -/
theorem exists_isAbundant_insert_empty_of_wellFoundedLT_of_height_one [WellFoundedLT 𝒢]
    (huc : IsUnionClosed 𝒢) (hne : ∀ A ∈ 𝒢, A.Nonempty)
    (hH : ∃ H, ∃ hH : H ∈ 𝒢, Order.height (⟨H, hH⟩ : 𝒢) = 1 ∧
      ∀ M (hM : M ∈ 𝒢), Order.height (⟨M, hM⟩ : 𝒢) = 0 → M ⊆ H) :
    ∃ x, IsAbundant (insert ∅ 𝒢) x := by
  obtain ⟨H, hH_mem, hH_ht, hH_top⟩ := hH
  let ℳ : Set (Set β) := {M | Minimal (· ∈ 𝒢) M}
  let α : Cardinal.{u} := Cardinal.mk ℳ
  have hℳ_ne : ℳ.Nonempty := exists_minimal_mem_of_wellFoundedLT ⟨H, hH_mem⟩
  have hα_one_le : (1 : Cardinal.{u}) ≤ α :=
    Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hℳ_ne.to_subtype))
  rcases eq_or_lt_of_le hα_one_le with hα1 | hα1
  · have hsub : ℳ.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hα1.symm.le
    obtain ⟨M₀, hM₀⟩ := hℳ_ne; obtain ⟨x, hxM₀⟩ := hne M₀ hM₀.prop
    have hx_all : ∀ A ∈ 𝒢, x ∈ A := fun A hA ↦
      let ⟨M, hMmin, hMA⟩ := exists_minimal_subset_of_wellFoundedLT hA
      (hsub hMmin hM₀ ▸ hMA) hxM₀
    have h_av0 : ∀ S ∈ avoidingSubfamily (insert ∅ 𝒢) x, S = ∅ := fun S hS ↦
      (mem_insert_iff.mp (mem_avoidingSubfamily.mp hS).1).elim id
        fun hS𝒢 ↦ False.elim ((mem_avoidingSubfamily.mp hS).2 (hx_all S hS𝒢))
    have hav_sub : Subsingleton (avoidingSubfamily (insert ∅ 𝒢) x) :=
      ⟨fun A B ↦ Subtype.ext ((h_av0 A.1 A.2).trans (h_av0 B.1 B.2).symm)⟩
    exact ⟨x, isAbundant_iff.mpr ⟨mem_sUnion.mpr ⟨H, mem_insert_of_mem _ hH_mem, hx_all H hH_mem⟩,
      ⟨⟨fun _ ↦ ⟨H, mem_containingSubfamily.mpr ⟨mem_insert_of_mem _ hH_mem, hx_all H hH_mem⟩⟩,
        Function.injective_of_subsingleton _⟩⟩⟩⟩
  · let 𝒯 : Set (Set β) := insert H ℳ
    have hℳ_sub_H : ∀ M ∈ ℳ, M ⊆ H := fun M hM ↦
      hH_top M hM.prop ((height_eq_zero_iff_minimal hM.prop).mpr hM)
    have h𝒯_sub_𝒢 : 𝒯 ⊆ 𝒢 := fun _ hA ↦ (mem_insert_iff.mp hA).elim (· ▸ hH_mem) (·.prop)
    have h𝒯_sub_H : ∀ A ∈ 𝒯, A ⊆ H := fun A hA ↦
      (mem_insert_iff.mp hA).elim (· ▸ Subset.rfl) (hℳ_sub_H A)
    have huc𝒯 : IsUnionClosed 𝒯 := by
      rw [isUnionClosed_def]; intro A hA B hB
      rcases mem_insert_iff.mp hA with hAH | hAℳ
      · rw [hAH, union_eq_left.mpr (h𝒯_sub_H B hB)]; exact mem_insert H ℳ
      · rcases mem_insert_iff.mp hB with hBH | hBℳ
        · rw [hBH, union_eq_right.mpr (hℳ_sub_H A hAℳ)]; exact mem_insert H ℳ
        · by_cases hAB : A = B
          · subst hAB; rw [union_self]; exact mem_insert_of_mem _ hAℳ
          · have hAB_mem : A ∪ B ∈ 𝒢 := huc.union_mem hAℳ.prop hBℳ.prop
            have hA_lt : (⟨A, hAℳ.prop⟩ : 𝒢) < ⟨A ∪ B, hAB_mem⟩ :=
              Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦
                hAB (Subset.antisymm (hAℳ.2 hBℳ.prop (heq ▸ subset_union_right))
                  (heq ▸ subset_union_right))⟩)
            have hAB_eq : A ∪ B = H := by
              by_contra hne_H
              have hAB_lt : (⟨A ∪ B, hAB_mem⟩ : 𝒢) < ⟨H, hH_mem⟩ :=
                Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr
                  ⟨union_subset (hℳ_sub_H A hAℳ) (hℳ_sub_H B hBℳ), hne_H⟩)
              exact not_isMin_of_lt hA_lt
                (((height_eq_one_iff (⟨H, hH_mem⟩ : 𝒢)).mp hH_ht).2 ⟨A ∪ B, hAB_mem⟩ hAB_lt)
            rw [hAB_eq]; exact mem_insert H ℳ
    have hsU_𝒯 : ⋃₀ 𝒯 = H :=
      Subset.antisymm (sUnion_subset h𝒯_sub_H) (subset_sUnion_of_mem (mem_insert H ℳ))
    have hmin_𝒯 : ∀ M, Minimal (· ∈ 𝒯) M ↔ Minimal (· ∈ 𝒢) M := by
      intro M
      refine ⟨fun hM ↦ ?_, fun hM ↦ ⟨mem_insert_of_mem H hM, fun B hB hBM ↦ hM.2 (h𝒯_sub_𝒢 hB) hBM⟩⟩
      rcases mem_insert_iff.mp hM.prop with hMH | hMℳ
      · obtain ⟨⟨Y, hY⟩, hYH⟩ := ((height_eq_one_iff (⟨H, hH_mem⟩ : 𝒢)).mp hH_ht).1
        obtain ⟨N, hNmin, hNY⟩ := exists_minimal_subset_of_wellFoundedLT hY
        have hHN : H ⊆ N := hMH ▸ hM.2 (mem_insert_of_mem H hNmin)
          (hMH ▸ hNY.trans (Subtype.mk_lt_mk.mp hYH).le)
        exact False.elim ((hYH : (⟨Y, hY⟩ : 𝒢) < ⟨H, hH_mem⟩).not_ge (hHN.trans hNY))
      · exact hMℳ
    have hdim_𝒯 : Order.krullDim 𝒯 = 1 := by
      refine le_antisymm (Order.krullDim_le_one_iff.mpr fun ⟨A, hA⟩ ↦ ?_) ?_
      · rcases mem_insert_iff.mp hA with rfl | hAℳ
        · exact Or.inr fun ⟨B, hB⟩ _ ↦ h𝒯_sub_H B hB
        · exact Or.inl ((minimal_mem_iff_isMin_subtype hA).mp ((hmin_𝒯 A).mpr hAℳ))
      · obtain ⟨M, hMℳ⟩ := hℳ_ne
        have hM_ne_H : M ≠ H := by
          rintro rfl
          obtain ⟨Y, hYM⟩ := ((height_eq_one_iff (⟨M, hH_mem⟩ : 𝒢)).mp hH_ht).1
          exact not_isMin_of_lt hYM ((minimal_mem_iff_isMin_subtype hH_mem).mp hMℳ)
        exact Order.one_le_krullDim_iff.mpr ⟨⟨M, mem_insert_of_mem H hMℳ⟩, ⟨H, mem_insert H ℳ⟩,
          Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨hℳ_sub_H M hMℳ, hM_ne_H⟩)⟩
    have htent : IsAlphaTent 𝒯 α := isAlphaTent_iff.mpr ⟨zero_lt_one.trans hα1, hdim_𝒯,
      hsU_𝒯 ▸ mem_insert H ℳ, by rw [show {M : Set β | Minimal (· ∈ 𝒯) M} = ℳ from Set.ext hmin_𝒯]⟩
    have hdom : DominatesFamily ((insert ∅ 𝒢) \ {∅}) 𝒯 := by
      rw [dominatesFamily_def]; intro A hA
      obtain ⟨M, hMmin, hMA⟩ := exists_minimal_subset_of_wellFoundedLT
        ((mem_insert_iff.mp hA.1).elim (fun h0 ↦ False.elim (hA.2 h0)) id)
      exact ⟨M, mem_insert_of_mem H hMmin, hMA⟩
    obtain ⟨x, hx⟩ := exists_isAbundant_of_isAlphaTent hα1 huc𝒯 htent hdom
    exact ⟨x, (union_eq_left.mpr (h𝒯_sub_𝒢.trans (subset_insert ∅ 𝒢))) ▸ hx⟩

end HeightOneCorollary

section AlphaTentExamples

section ExampleOne

/-- In a family `ℳ : Set (Set ℝ)` of at least two proper subsets of `ℝ` whose pairwise unions
equal `Set.univ`, every member of `ℳ` is nonempty. -/
theorem nonempty_of_mem_of_union_eq_univ {ℳ : Set (Set ℝ)} (hcard : 1 < Cardinal.mk ℳ)
    (hprop : ∀ M ∈ ℳ, M ≠ Set.univ)
    (hun : ∀ M ∈ ℳ, ∀ N ∈ ℳ, M ≠ N → M ∪ N = Set.univ) : ∀ M ∈ ℳ, M.Nonempty := by
  have hnt : Nontrivial ℳ := Cardinal.one_lt_iff_nontrivial.mp hcard
  intro M hM
  obtain ⟨⟨N, hN⟩, hNM⟩ := exists_ne (⟨M, hM⟩ : ℳ)
  refine Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hprop N hN ?_
  have hu := hun M hM N hN (fun h ↦ hNM (Subtype.ext h.symm))
  rwa [h0, empty_union] at hu

/-- The family `insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ)`
is union-closed when any two distinct members of `ℳ` have union `Set.univ`. -/
theorem isUnionClosed_ofReal_image_insert_range {ℳ : Set (Set ℝ)}
    (hun : ∀ M ∈ ℳ, ∀ N ∈ ℳ, M ≠ N → M ∪ N = Set.univ) :
    IsUnionClosed
      (insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ)) := by
  rw [isUnionClosed_def]
  have hsub_range : ∀ A ∈ insert (Set.range (Complex.ofReal : ℝ → ℂ))
      ((fun M ↦ Complex.ofReal '' M) '' ℳ), A ⊆ Set.range (Complex.ofReal : ℝ → ℂ) :=
    fun A hA ↦ (mem_insert_iff.mp hA).elim (· ▸ Subset.rfl) fun ⟨_, _, h⟩ ↦
      h ▸ image_subset_range _ _
  intro A hA B hB
  rcases mem_insert_iff.mp hA with rfl | ⟨M, hM, rfl⟩
  · rw [union_eq_left.mpr (hsub_range B hB)]; exact mem_insert _ _
  · rcases mem_insert_iff.mp hB with rfl | ⟨N, hN, rfl⟩
    · rw [union_eq_right.mpr (image_subset_range _ _)]; exact mem_insert _ _
    · by_cases hMN : M = N
      · subst hMN; rw [union_self]; exact mem_insert_of_mem _ ⟨M, hM, rfl⟩
      · rw [← image_union, hun M hM N hN hMN, image_univ]; exact mem_insert _ _

/-- The family `insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ)`
is an `α`-tent with `α = Cardinal.mk ℳ`. -/
theorem isAlphaTent_ofReal_image_insert_range {ℳ : Set (Set ℝ)} (hcard : 1 < Cardinal.mk ℳ)
    (hprop : ∀ M ∈ ℳ, M ≠ Set.univ)
    (hun : ∀ M ∈ ℳ, ∀ N ∈ ℳ, M ≠ N → M ∪ N = Set.univ) :
    IsAlphaTent
      (insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ))
      (Cardinal.mk ℳ) := by
  let 𝒯 : Set (Set ℂ) :=
    insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ)
  have hne_ℳ : ℳ.Nonempty :=
    Set.nonempty_coe_sort.mp (Cardinal.one_lt_iff_nontrivial.mp hcard).to_nonempty
  have himg_ne : ∀ M ∈ ℳ, Complex.ofReal '' M ≠ Set.range (Complex.ofReal : ℝ → ℂ) := fun M hM h ↦
    hprop M hM (eq_univ_iff_forall.mpr fun r ↦ let ⟨_, hsM, hsr⟩ := h ▸ mem_range_self r
      Complex.ofReal_inj.mp hsr ▸ hsM)
  have hsU : ⋃₀ 𝒯 = Set.range (Complex.ofReal : ℝ → ℂ) := Subset.antisymm
    (sUnion_subset fun _ hA ↦ (mem_insert_iff.mp hA).elim (· ▸ Subset.rfl)
      fun ⟨_, _, h⟩ ↦ h ▸ image_subset_range _ _)
    (subset_sUnion_of_mem (mem_insert _ _))
  have hmin : ∀ A, Minimal (· ∈ 𝒯) A ↔ ∃ M ∈ ℳ, Complex.ofReal '' M = A := by
    intro A; constructor
    · intro hA; rcases mem_insert_iff.mp hA.prop with htop | hmem
      · obtain ⟨M, hM⟩ := hne_ℳ
        exact False.elim (himg_ne M hM ((hA.eq_of_le (mem_insert_of_mem _ ⟨M, hM, rfl⟩)
          (htop ▸ image_subset_range _ _)).trans htop))
      · exact hmem
    · rintro ⟨M, hM, rfl⟩
      refine ⟨mem_insert_of_mem _ ⟨M, hM, rfl⟩, fun B hB hBM ↦ ?_⟩
      rcases mem_insert_iff.mp hB with rfl | ⟨N, hN, rfl⟩
      · exact False.elim (himg_ne M hM (Subset.antisymm (image_subset_range _ _) hBM))
      · by_cases hNM : N = M
        · subst hNM; exact Subset.rfl
        · exfalso; apply hprop M hM; rw [← hun N hN M hM hNM]
          refine Subset.antisymm subset_union_right (union_subset (fun r hr ↦ ?_) Subset.rfl)
          obtain ⟨s, hsM, hsr⟩ := hBM ⟨r, hr, rfl⟩
          exact (Complex.ofReal_inj.mp hsr) ▸ hsM
  have hdim : Order.krullDim 𝒯 = 1 := by
    refine le_antisymm (Order.krullDim_le_one_iff.mpr fun ⟨A, hA⟩ ↦ ?_) ?_
    · rcases mem_insert_iff.mp hA with rfl | ⟨M, hM, rfl⟩
      · exact Or.inr fun ⟨B, hB⟩ _ ↦ by
          change B ⊆ Set.range (Complex.ofReal : ℝ → ℂ)
          rw [← hsU]; exact subset_sUnion_of_mem hB
      · exact Or.inl ((minimal_mem_iff_isMin_subtype hA).mp ((hmin _).mpr ⟨M, hM, rfl⟩))
    · obtain ⟨M, hM⟩ := hne_ℳ
      exact Order.one_le_krullDim_iff.mpr
        ⟨⟨Complex.ofReal '' M, mem_insert_of_mem _ ⟨M, hM, rfl⟩⟩,
          ⟨Set.range (Complex.ofReal : ℝ → ℂ), mem_insert _ _⟩,
          Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr
            ⟨image_subset_range _ _, himg_ne M hM⟩)⟩
  let e : ℳ ≃ {A : Set ℂ | Minimal (· ∈ 𝒯) A} :=
    ⟨fun M ↦ ⟨Complex.ofReal '' M.1, (hmin _).mpr ⟨M.1, M.2, rfl⟩⟩,
      fun A ↦ ⟨((hmin _).mp A.2).choose, ((hmin _).mp A.2).choose_spec.1⟩,
      fun M ↦ Subtype.ext (Complex.ofReal_injective.image_injective
        ((hmin _).mp ((hmin _).mpr ⟨M.1, M.2, rfl⟩)).choose_spec.2),
      fun A ↦ Subtype.ext ((hmin _).mp A.2).choose_spec.2⟩
  exact isAlphaTent_iff.mpr ⟨zero_lt_one.trans hcard, hdim,
    by rw [hsU]; exact mem_insert _ _, (Cardinal.mk_congr e).symm⟩

/-- In Section 4 Example 1, `ℱ \ {∅}` dominates `𝒯`. -/
theorem dominatesFamily_sdiff_empty_ofReal_image {ℳ : Set (Set ℝ)}
    {ℱ_sub : Set ℝ → Set (Set ℂ)}
    (hdom_sub : ∀ M ∈ ℳ, ∀ A ∈ ℱ_sub M, Complex.ofReal '' M ⊆ A) :
    DominatesFamily ((insert ∅ (⋃ M ∈ ℳ, ℱ_sub M)) \ {∅})
      (insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ)) := by
  rw [dominatesFamily_def]; intro A hA
  rcases mem_insert_iff.mp hA.1 with h0 | hU
  · exact False.elim (hA.2 h0)
  · simp only [mem_iUnion, exists_prop] at hU
    obtain ⟨M, hM, hAM⟩ := hU
    exact ⟨Complex.ofReal '' M, mem_insert_of_mem _ ⟨M, hM, rfl⟩, hdom_sub M hM A hAM⟩

/-- Section 4 Example 1: for `ℳ`, `ℱ_sub`, `ℱ`, and `𝒯` as above, there exists a real number
`r : ℝ` such that `(r : ℂ)` is abundant in `ℱ ∪ 𝒯`. -/
theorem exists_real_isAbundant_ofReal_image {ℳ : Set (Set ℝ)} (hcard : 1 < Cardinal.mk ℳ)
    (hprop : ∀ M ∈ ℳ, M ≠ Set.univ)
    (hun : ∀ M ∈ ℳ, ∀ N ∈ ℳ, M ≠ N → M ∪ N = Set.univ)
    {ℱ_sub : Set ℝ → Set (Set ℂ)}
    (hdom_sub : ∀ M ∈ ℳ, ∀ A ∈ ℱ_sub M, Complex.ofReal '' M ⊆ A) :
    ∃ r : ℝ,
      IsAbundant
        ((insert ∅ (⋃ M ∈ ℳ, ℱ_sub M)) ∪
          insert (Set.range (Complex.ofReal : ℝ → ℂ)) ((fun M ↦ Complex.ofReal '' M) '' ℳ))
        (r : ℂ) := by
  obtain ⟨z, hzU, hz⟩ := exists_mem_sUnion_isAbundant_of_isAlphaTent hcard
    (isUnionClosed_ofReal_image_insert_range hun)
    (isAlphaTent_ofReal_image_insert_range hcard hprop hun)
    (dominatesFamily_sdiff_empty_ofReal_image hdom_sub)
  have hz_range : z ∈ Set.range (Complex.ofReal : ℝ → ℂ) := by
    obtain ⟨A, hA, hzA⟩ := mem_sUnion.mp hzU
    exact (mem_insert_iff.mp hA).elim (· ▸ hzA) fun ⟨_, _, h⟩ ↦ image_subset_range _ _ (h ▸ hzA)
  obtain ⟨r, rfl⟩ := hz_range
  exact ⟨r, hz⟩

/-- The collection `Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))` has cardinal strictly greater
than `1`. -/
theorem one_lt_cardinal_range_compl_singleton_real :
    1 < Cardinal.mk (Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))) := by
  refine Cardinal.one_lt_iff_nontrivial.mpr
    ⟨⟨⟨({0}ᶜ : Set ℝ), 0, rfl⟩, ⟨({1}ᶜ : Set ℝ), 1, rfl⟩, fun h ↦ ?_⟩⟩
  have heq : ({0}ᶜ : Set ℝ) = ({1}ᶜ : Set ℝ) := congrArg Subtype.val h
  exact absurd (heq ▸ (by simp : (0 : ℝ) ∈ ({1}ᶜ : Set ℝ))) (by simp)

/-- Every member of `Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))` is a proper subset of `ℝ`. -/
theorem ne_univ_of_mem_range_compl_singleton_real {M : Set ℝ}
    (hM : M ∈ Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))) : M ≠ Set.univ := by
  obtain ⟨t, rfl⟩ := hM; intro h; dsimp only at h
  exact absurd (h ▸ mem_univ t : t ∈ ({t}ᶜ : Set ℝ)) (by simp)

/-- The union of any two distinct members of `Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))` is
`Set.univ`. -/
theorem union_eq_univ_of_mem_range_compl_singleton_real {M N : Set ℝ}
    (hM : M ∈ Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ)))
    (hN : N ∈ Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))) (hMN : M ≠ N) : M ∪ N = Set.univ := by
  obtain ⟨s, rfl⟩ := hM; obtain ⟨t, rfl⟩ := hN
  ext x; simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  exact (eq_or_ne x s).elim (fun hxs ↦ Or.inr (hxs ▸ fun h ↦ hMN (h ▸ rfl))) Or.inl

/-- Concrete instantiation of Section 4 Example 1 with
`ℳ = Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))`. -/
theorem exists_real_isAbundant_compl_singleton_real {ℱ_sub : Set ℝ → Set (Set ℂ)}
    (hdom_sub : ∀ M ∈ Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ)),
      ∀ A ∈ ℱ_sub M, Complex.ofReal '' M ⊆ A) :
    ∃ r : ℝ,
      IsAbundant
        ((insert ∅ (⋃ M ∈ Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ)), ℱ_sub M)) ∪
          insert (Set.range (Complex.ofReal : ℝ → ℂ))
            ((fun M ↦ Complex.ofReal '' M) '' Set.range (fun t : ℝ ↦ ({t}ᶜ : Set ℝ))))
        (r : ℂ) :=
  exists_real_isAbundant_ofReal_image one_lt_cardinal_range_compl_singleton_real
    (fun _ hM ↦ ne_univ_of_mem_range_compl_singleton_real hM)
    (fun _ hM _ hN hMN ↦ union_eq_univ_of_mem_range_compl_singleton_real hM hN hMN)
    hdom_sub

end ExampleOne

section ExampleTwo

/-- The family `ℱ = {∅, {0, 2}, {1, 3}}` on `Fin 4` from Section 4 Example 2. -/
def alphaTentExℱ : Set (Set (Fin 4)) := {∅, {0, 2}, {1, 3}}

theorem alphaTentExℱ_def : alphaTentExℱ = {∅, {0, 2}, {1, 3}} := by rfl

@[simp, grind =]
theorem mem_alphaTentExℱ {A : Set (Fin 4)} :
    A ∈ alphaTentExℱ ↔ A = ∅ ∨ A = {0, 2} ∨ A = {1, 3} := by
  simp only [alphaTentExℱ_def, mem_insert_iff, mem_singleton_iff]

/-- The `2`-tent `𝒯 = {{0}, {1}, {0, 1}}` on `Fin 4` from Section 4 Example 2. -/
def alphaTentEx𝒯 : Set (Set (Fin 4)) := {{0}, {1}, {0, 1}}

theorem alphaTentEx𝒯_def : alphaTentEx𝒯 = {{0}, {1}, {0, 1}} := by rfl

@[simp, grind =]
theorem mem_alphaTentEx𝒯 {A : Set (Fin 4)} :
    A ∈ alphaTentEx𝒯 ↔ A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  simp only [alphaTentEx𝒯_def, mem_insert_iff, mem_singleton_iff]

@[simp]
theorem sUnion_alphaTentEx𝒯 : ⋃₀ alphaTentEx𝒯 = ({0, 1} : Set (Fin 4)) := by
  refine Subset.antisymm (sUnion_subset fun A hA ↦ ?_)
    (subset_sUnion_of_mem (mem_alphaTentEx𝒯.mpr (Or.inr (Or.inr rfl))))
  rcases mem_alphaTentEx𝒯.mp hA with rfl | rfl | rfl <;> simp [singleton_subset_iff]

/-- The family `alphaTentEx𝒯` is union-closed. -/
theorem isUnionClosed_alphaTentEx𝒯 : IsUnionClosed alphaTentEx𝒯 := by
  rw [isUnionClosed_def]; intro A hA B hB
  rw [mem_alphaTentEx𝒯] at hA hB ⊢
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    simp only [Set.ext_iff, mem_union, mem_insert_iff, mem_singleton_iff] <;>
    first | (left; decide) | (right; left; decide) | (right; right; decide)

private lemma minimal_alphaTentEx𝒯_iff {A : Set (Fin 4)} :
    Minimal (· ∈ alphaTentEx𝒯) A ↔ A = {0} ∨ A = {1} := by
  constructor
  · intro hA; rcases mem_alphaTentEx𝒯.mp hA.prop with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hle := hA.2 (mem_alphaTentEx𝒯.mpr (Or.inl rfl)) (fun _ hx ↦ by simp_all)
      exact absurd (hle (by simp : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))) (by simp)
  · rintro (rfl | rfl) <;> refine ⟨by simp, fun B hB hBA ↦ ?_⟩ <;>
      rcases mem_alphaTentEx𝒯.mp hB with rfl | rfl | rfl
    all_goals
      first
      | exact Subset.rfl
      | exact absurd (hBA (by simp : (0 : Fin 4) ∈ _)) (by decide)
      | exact absurd (hBA (by simp : (1 : Fin 4) ∈ _)) (by decide)

/-- The family `alphaTentEx𝒯` is a `2`-tent. -/
theorem isAlphaTent_alphaTentEx𝒯 : IsAlphaTent alphaTentEx𝒯 2 := by
  classical
  have hdim : Order.krullDim alphaTentEx𝒯 = 1 := by
    refine le_antisymm (Order.krullDim_le_one_iff.mpr fun ⟨A, hA⟩ ↦ ?_) ?_
    · rcases mem_alphaTentEx𝒯.mp hA with rfl | rfl | rfl
      · exact Or.inl ((minimal_mem_iff_isMin_subtype hA).mp
          (minimal_alphaTentEx𝒯_iff.mpr (Or.inl rfl)))
      · exact Or.inl ((minimal_mem_iff_isMin_subtype hA).mp
          (minimal_alphaTentEx𝒯_iff.mpr (Or.inr rfl)))
      · exact Or.inr fun ⟨B, hB⟩ _ ↦ by
          change B ⊆ ({0, 1} : Set (Fin 4))
          rw [← sUnion_alphaTentEx𝒯]; exact subset_sUnion_of_mem hB
    · exact Order.one_le_krullDim_iff.mpr ⟨⟨{0}, by simp⟩, ⟨{0, 1}, by simp⟩,
        Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ by simp_all,
          fun h ↦ absurd (h ▸ by simp : (1 : Fin 4) ∈ ({0} : Set (Fin 4))) (by decide)⟩)⟩
  let e : Bool ≃ {A : Set (Fin 4) | Minimal (· ∈ alphaTentEx𝒯) A} :=
    ⟨fun b ↦ if b then ⟨{1}, minimal_alphaTentEx𝒯_iff.mpr (Or.inr rfl)⟩
        else ⟨{0}, minimal_alphaTentEx𝒯_iff.mpr (Or.inl rfl)⟩,
      fun A ↦ decide ((1 : Fin 4) ∈ A.1), fun b ↦ by cases b <;> simp,
      fun A ↦ Subtype.ext (by rcases minimal_alphaTentEx𝒯_iff.mp A.2 with h | h <;> simp [h])⟩
  refine isAlphaTent_iff.mpr ⟨by norm_num, hdim, sUnion_alphaTentEx𝒯 ▸ by simp,
    (Cardinal.mk_congr e).symm.trans Cardinal.mk_bool⟩

/-- In Section 4 Example 2, `alphaTentExℱ \ {∅}` dominates `alphaTentEx𝒯`. -/
theorem dominatesFamily_alphaTentEx :
    DominatesFamily (alphaTentExℱ \ {∅}) alphaTentEx𝒯 := by
  rw [dominatesFamily_def]; intro A hA
  rcases mem_alphaTentExℱ.mp hA.1 with rfl | rfl | rfl
  · exact False.elim (hA.2 rfl)
  · exact ⟨{0}, by simp, fun _ hx ↦ by simp_all⟩
  · exact ⟨{1}, by simp, fun _ hx ↦ by simp_all⟩

private lemma mem_avoidingSubfamily_alphaTentEx_zero {A : Set (Fin 4)}
    (hA : A ∈ avoidingSubfamily (alphaTentExℱ ∪ alphaTentEx𝒯) 0) :
    A = ∅ ∨ A = {1} ∨ A = {1, 3} := by
  obtain ⟨hAm, h0A⟩ := mem_avoidingSubfamily.mp hA
  rcases hAm with hAℱ | hA𝒯
  · rcases mem_alphaTentExℱ.mp hAℱ with h | h | h <;> simp_all
  · rcases mem_alphaTentEx𝒯.mp hA𝒯 with h | h | h <;> simp_all

/-- Element `0` is abundant in `alphaTentExℱ ∪ alphaTentEx𝒯` via the explicit injection
`{1} ↦ {0}`, `{1, 3} ↦ {0, 2}`, and `∅ ↦ {0, 1} = ⋃₀ alphaTentEx𝒯`. -/
theorem isAbundant_alphaTentEx_zero : IsAbundant (alphaTentExℱ ∪ alphaTentEx𝒯) 0 := by
  classical
  have h0U : (0 : Fin 4) ∈ ⋃₀ (alphaTentExℱ ∪ alphaTentEx𝒯) :=
    mem_sUnion.mpr ⟨{0}, Or.inr (by simp), by simp⟩
  let f : avoidingSubfamily (alphaTentExℱ ∪ alphaTentEx𝒯) 0 →
      containingSubfamily (alphaTentExℱ ∪ alphaTentEx𝒯) 0 := fun A ↦
    if (1 : Fin 4) ∉ A.1 then ⟨{0, 1}, mem_containingSubfamily.mpr ⟨Or.inr (by simp), by simp⟩⟩
    else if (3 : Fin 4) ∉ A.1 then ⟨{0}, mem_containingSubfamily.mpr ⟨Or.inr (by simp), by simp⟩⟩
    else ⟨{0, 2}, mem_containingSubfamily.mpr ⟨Or.inl (by simp), by simp⟩⟩
  refine isAbundant_iff.mpr ⟨h0U, ⟨⟨f, fun A B hAB ↦ ?_⟩⟩⟩
  have h1 : (1 : Fin 4) ∈ (f A).1 ↔ (1 : Fin 4) ∈ (f B).1 := by rw [hAB]
  have h2 : (2 : Fin 4) ∈ (f A).1 ↔ (2 : Fin 4) ∈ (f B).1 := by rw [hAB]
  rcases mem_avoidingSubfamily_alphaTentEx_zero A.2 with hA | hA | hA <;>
    rcases mem_avoidingSubfamily_alphaTentEx_zero B.2 with hB | hB | hB <;>
    first | exact Subtype.ext (hA.trans hB.symm) | simp [f, hA, hB] at h1 h2

/-- In `𝒢 := (alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯`, `avoidingSubfamily 𝒢 0` has cardinality `2`
(`{{1}, {1, 3}}`). -/
theorem ncard_avoidingSubfamily_alphaTentEx_zero :
    (avoidingSubfamily ((alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯) 0).ncard = 2 := by
  rw [show avoidingSubfamily ((alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯) 0 =
      {({1} : Set (Fin 4)), {1, 3}} from by
    ext A; rw [mem_avoidingSubfamily, mem_union, mem_sdiff, mem_singleton_iff,
      mem_alphaTentExℱ, mem_alphaTentEx𝒯]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨rfl | rfl | rfl, hne⟩ | (rfl | rfl | rfl), h0⟩ <;>
        first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl | simp at h0
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
      · exact ⟨Or.inl ⟨Or.inr (Or.inr rfl), Set.Nonempty.ne_empty ⟨1, by simp⟩⟩, by simp⟩]
  exact ncard_pair fun h ↦ absurd (h ▸ by simp : (3 : Fin 4) ∈ ({1} : Set (Fin 4))) (by decide)

/-- In `𝒢 := (alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯`, removing `⋃₀ alphaTentEx𝒯 = {0, 1}` from
`containingSubfamily 𝒢 0` leaves `2` sets (`{{0}, {0, 2}}`). -/
theorem ncard_containingSubfamily_sdiff_sUnion_alphaTentEx_zero :
    ((containingSubfamily ((alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯) 0) \
      {⋃₀ alphaTentEx𝒯}).ncard = 2 := by
  rw [show (containingSubfamily ((alphaTentExℱ \ {∅}) ∪ alphaTentEx𝒯) 0) \ {⋃₀ alphaTentEx𝒯} =
      {({0} : Set (Fin 4)), {0, 2}} from by
    rw [sUnion_alphaTentEx𝒯]; ext A
    rw [mem_sdiff, mem_containingSubfamily, mem_singleton_iff, mem_union, mem_sdiff,
      mem_singleton_iff, mem_alphaTentExℱ, mem_alphaTentEx𝒯]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨rfl | rfl | rfl, _⟩ | (rfl | rfl | rfl), h0⟩, hne01⟩ <;>
        simp at h0 <;>
        first | exact absurd rfl hne01 | exact Or.inl rfl | exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨Or.inr (Or.inl rfl), by simp⟩,
          fun h ↦ absurd (h ▸ by simp : (1 : Fin 4) ∈ ({0} : Set (Fin 4))) (by decide)⟩
      · exact ⟨⟨Or.inl ⟨Or.inr (Or.inl rfl), Set.Nonempty.ne_empty ⟨0, by simp⟩⟩, by simp⟩,
          fun h ↦ absurd (h ▸ by simp : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4))) (by decide)⟩]
  exact ncard_pair fun h ↦ absurd (h ▸ by simp : (2 : Fin 4) ∈ ({0} : Set (Fin 4))) (by decide)

end ExampleTwo

end AlphaTentExamples

end Papers.arxiv_2412_18740
