module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Configuration
public import Papers.arxiv_2411_14634.Defs

import Mathlib.Tactic.Linarith

/-!
# Base Case $s = 2$: The de Bruijn–Erdős Theorem and Extremal Classification

This module establishes the $s = 2$ base case of the main theorem and the extremal equality
characterization via Mathlib's `Configuration.HasLines` and `Configuration.ProjectivePlane`.

## Main declarations
* `Papers.arxiv_2411_14634.twoCover_card_ge`: any $2$-cover `L` on `n ≥ 3` points with all
  lines of size at most `n - 1` satisfies `n ≤ L.card` (de Bruijn–Erdős lower bound).
* `Papers.arxiv_2411_14634.twoCover_eq_imp_pairwise_inter`: when `L.card = n`, every two
  distinct lines in `L` intersect in a unique point.
* `Papers.arxiv_2411_14634.twoCover_eq_nearPencil_or_projectivePlane`: when `L.card = n ≥ 4`,
  either `L` contains a line of size `n - 1` (a near-pencil) or `(X, L)` forms a finite
  projective plane (`Configuration.ProjectivePlane`).

## Source correspondence
* de Bruijn–Erdős theorem and equality characterization
  (`scover.tex`, lines 82, 162, 539, 574, 644, 655):
  `twoCover_card_ge`, `twoCover_eq_imp_pairwise_inter`,
  `twoCover_eq_nearPencil_or_projectivePlane`.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

section BaseCase

variable {V : Type*} [DecidableEq V]

/-- Incidence membership between a point `p : X` and a line `l : L'` in a subset family. -/
def memPointLine {X : Finset V} {L' : Finset (Finset V)} (l : L') (p : X) : Prop :=
  p.1 ∈ l.1

private abbrev NonTrivLines (L : Finset (Finset V)) : Finset (Finset V) :=
  L.filter fun A ↦ 2 ≤ A.card

@[instance_reducible]
private noncomputable def hasLinesOfTwoCover {X : Finset V} {L : Finset (Finset V)}
    (hn : 3 ≤ X.card) (hL : IsSCover 2 X L) (hmax : ∀ A ∈ L, A.card ≤ X.card - 1) :
    @Configuration.HasLines X (NonTrivLines L) ⟨memPointLine⟩ := by
  let instMem : Membership X (NonTrivLines L) := ⟨memPointLine⟩
  have hex_pt : ∀ l : NonTrivLines L, ∃ p : X, @Not (instMem.mem l p) := by
    intro l
    have hlL : l.1 ∈ L := (Finset.mem_filter.mp l.2).1
    have hlt : l.1.card < X.card := by
      have := hmax l.1 hlL
      omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨x, hx.1⟩, hx.2⟩
  have hmkLine : ∀ {p₁ p₂ : X}, p₁ ≠ p₂ →
      ∃ l : NonTrivLines L, instMem.mem l p₁ ∧ instMem.mem l p₂ := by
    intro p₁ p₂ hp
    have hne : p₁.1 ≠ p₂.1 := fun h ↦ hp (Subtype.ext h)
    have hsub : ({p₁.1, p₂.1} : Finset V) ⊆ X := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact p₁.2
      · exact p₂.2
    obtain ⟨A, hAL, h2⟩ := hL.2.2 {p₁.1, p₂.1} hsub (Finset.card_pair hne)
    have hsub_pair : ({p₁.1, p₂.1} : Finset V) ⊆ A := by
      have hcard_eq : ({p₁.1, p₂.1} ∩ A).card = ({p₁.1, p₂.1} : Finset V).card :=
        le_antisymm (Finset.card_le_card Finset.inter_subset_left)
          (by rw [Finset.card_pair hne]; exact h2)
      exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hcard_eq]))
    have hp₁A : p₁.1 ∈ A := hsub_pair (by simp)
    have hp₂A : p₂.1 ∈ A := hsub_pair (by simp)
    have hA2 : 2 ≤ A.card := by
      calc 2 = ({p₁.1, p₂.1} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ A.card := Finset.card_le_card hsub_pair
    exact ⟨⟨A, Finset.mem_filter.mpr ⟨hAL, hA2⟩⟩, hp₁A, hp₂A⟩
  have hex_ln : ∀ p : X, ∃ l : NonTrivLines L, @Not (instMem.mem l p) := by
    intro p
    obtain ⟨q, hqX, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) p.1
    obtain ⟨l₀, hp₀, hq₀⟩ := hmkLine (p₁ := p) (p₂ := ⟨q, hqX⟩)
      (fun h ↦ hqp (congrArg Subtype.val h).symm)
    obtain ⟨r, hr⟩ := hex_pt l₀
    have hrq : r ≠ ⟨q, hqX⟩ := fun h ↦ hr (h ▸ hq₀)
    obtain ⟨l₁, hq₁, hr₁⟩ := hmkLine (p₁ := ⟨q, hqX⟩) (p₂ := r) hrq.symm
    refine ⟨l₁, fun hp₁ ↦ hr ?_⟩
    have hl_eq : l₀ = l₁ := Subtype.ext (eq_of_mem_of_mem_of_pairwise_inter_le_one hL.2.1
      (Finset.mem_filter.mp l₀.2).1 (Finset.mem_filter.mp l₁.2).1
      hqp.symm hp₀ hq₀ hp₁ hq₁)
    exact hl_eq ▸ hr₁
  exact
    { toNondegenerate :=
        { exists_point := hex_pt
          exists_line := hex_ln
          eq_or_eq := by
            intro p₁ p₂ l₁ l₂ hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂
            by_cases hp : p₁ = p₂
            · exact Or.inl hp
            · right
              exact Subtype.ext (eq_of_mem_of_mem_of_pairwise_inter_le_one hL.2.1
                (Finset.mem_filter.mp l₁.2).1 (Finset.mem_filter.mp l₂.2).1
                (fun h ↦ hp (Subtype.ext h)) hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂) }
      mkLine := fun {p₁ p₂} hp ↦ Classical.choose (hmkLine hp)
      mkLine_ax := fun {p₁ p₂} hp ↦ Classical.choose_spec (hmkLine hp) }

/-- **de Bruijn–Erdős lower bound** (base case `s = 2`): if `L` is a `2`-cover of `X` with
`X.card = n ≥ 3` and every line in `L` has size at most `n - 1`, then `n ≤ L.card`. -/
theorem twoCover_card_ge {n : ℕ} (hn3 : 3 ≤ n) {X : Finset V} (hn : X.card = n)
    {L : Finset (Finset V)} (hL : IsSCover 2 X L) (hmax : ∀ A ∈ L, A.card ≤ n - 1) :
    n ≤ L.card := by
  have hn' : 3 ≤ X.card := hn ▸ hn3
  have hmax' : ∀ A ∈ L, A.card ≤ X.card - 1 := by
    intro A hA
    rw [hn]
    exact hmax A hA
  let instMem : Membership X (NonTrivLines L) := ⟨memPointLine⟩
  have hHL := hasLinesOfTwoCover hn' hL hmax'
  have hle : Fintype.card X ≤ Fintype.card (NonTrivLines L) :=
    @Configuration.HasLines.card_le X (NonTrivLines L) instMem hHL _ _
  rw [Fintype.card_coe, Fintype.card_coe, hn] at hle
  exact hle.trans (Finset.card_filter_le _ _)

/-- **de Bruijn–Erdős equality property**: if `L` is a `2`-cover of `X` (`X.card = n ≥ 3`) with
every line of size at most `n - 1` and `L.card = n`, then every two distinct lines in `L`
intersect in a unique point. -/
theorem twoCover_eq_imp_pairwise_inter {n : ℕ} (hn3 : 3 ≤ n) {X : Finset V} (hn : X.card = n)
    {L : Finset (Finset V)} (hL : IsSCover 2 X L) (hmax : ∀ A ∈ L, A.card ≤ n - 1)
    (heq : L.card = n) :
    ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card = 1 := by
  have hn' : 3 ≤ X.card := hn ▸ hn3
  have hmax' : ∀ A ∈ L, A.card ≤ X.card - 1 := fun A hA ↦ hn ▸ hmax A hA
  let instMem : Membership X (NonTrivLines L) := ⟨memPointLine⟩
  have hHL := hasLinesOfTwoCover hn' hL hmax'
  have hle : Fintype.card X ≤ Fintype.card (NonTrivLines L) :=
    @Configuration.HasLines.card_le X (NonTrivLines L) instMem hHL _ _
  rw [Fintype.card_coe, Fintype.card_coe, hn] at hle
  have hfilter_eq : NonTrivLines L = L :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hcard_eq : Fintype.card X = Fintype.card (NonTrivLines L) := by
    rw [Fintype.card_coe, Fintype.card_coe, hn, hfilter_eq, heq]
  have hHP := @Configuration.HasLines.hasPoints X (NonTrivLines L) instMem hHL _ _ hcard_eq
  intro A hA B hB hAB
  have hA' : A ∈ NonTrivLines L := hfilter_eq.symm ▸ hA
  have hB' : B ∈ NonTrivLines L := hfilter_eq.symm ▸ hB
  have hne' : (⟨A, hA'⟩ : NonTrivLines L) ≠ ⟨B, hB'⟩ := fun h ↦ hAB (congrArg Subtype.val h)
  obtain ⟨hmemA, hmemB⟩ := hHP.mkPoint_ax hne'
  have hpos : 1 ≤ (A ∩ B).card :=
    Finset.card_pos.mpr ⟨(hHP.mkPoint hne').1, Finset.mem_inter.mpr ⟨hmemA, hmemB⟩⟩
  exact le_antisymm (hL.2.1 A hA B hB hAB) hpos

omit [DecidableEq V] in
private lemma three_le_card_of_twoCover_eq {n : ℕ} (hn5 : 5 ≤ n) {X : Finset V}
    (hn : X.card = n) {L : Finset (Finset V)}
    (hHL : @Configuration.HasLines X L ⟨memPointLine⟩)
    (hHP : @Configuration.HasPoints X L ⟨memPointLine⟩)
    (hmax2 : ∀ A ∈ L, A.card ≤ n - 2)
    (heq : L.card = n) {A₂ : Finset V} (hA₂ : A₂ ∈ L) (hA₂X : A₂ ⊆ X) (hA₂_2 : 2 ≤ A₂.card) :
    3 ≤ A₂.card := by
  classical
  let instMem : Membership X L := ⟨memPointLine⟩
  by_contra hlt3
  obtain ⟨x₂, x₃, hx₂A₂, hx₃A₂, hx₂₃⟩ := Finset.one_lt_card_iff.mp hA₂_2
  have hA₂_eq : A₂ = {x₂, x₃} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx₂A₂ (Finset.singleton_subset_iff.mpr hx₃A₂))
      (by rw [Finset.card_pair hx₂₃]; omega)).symm
  let l₂ : L := ⟨A₂, hA₂⟩
  let p₂ : X := ⟨x₂, hA₂X hx₂A₂⟩
  let p₃ : X := ⟨x₃, hA₂X hx₃A₂⟩
  have hp₂₃ : p₂ ≠ p₃ := fun h ↦ hx₂₃ (congrArg Subtype.val h)
  let L₂ : Finset L := (Finset.univ.filter fun l : L ↦ instMem.mem l p₂).erase l₂
  let L₃ : Finset L := (Finset.univ.filter fun l : L ↦ instMem.mem l p₃).erase l₂
  -- Every line `l ≠ l₂` meets `l₂ = {x₂, x₃}` at either `x₂` or `x₃`, and not both.
  have hunion_L : insert l₂ (L₂ ∪ L₃) = Finset.univ := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_union, L₂, L₃, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hll₂ : l = l₂
    · exact Or.inl hll₂
    · right
      obtain ⟨hzl, hzl₂⟩ := hHP.mkPoint_ax hll₂
      have hz_mem : (hHP.mkPoint hll₂).1 ∈ A₂ := hzl₂
      rw [hA₂_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with hz2 | hz3
      · left; exact ⟨hll₂, (Subtype.ext hz2 : hHP.mkPoint hll₂ = p₂) ▸ hzl⟩
      · right; exact ⟨hll₂, (Subtype.ext hz3 : hHP.mkPoint hll₂ = p₃) ▸ hzl⟩
  have hdisj_L : Disjoint L₂ L₃ := by
    rw [Finset.disjoint_left]
    intro l hl₂ hl₃
    simp only [L₂, L₃, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hl₂ hl₃
    have hl_eq : l₂ = l :=
      (hHL.eq_or_eq (p₁ := p₂) (p₂ := p₃) (l₁ := l₂) (l₂ := l)
        hx₂A₂ hx₃A₂ hl₂.2 hl₃.2).resolve_left hp₂₃
    exact hl₂.1 hl_eq.symm
  have hl₂_not : l₂ ∉ L₂ ∪ L₃ := by simp [L₂, L₃]
  have hsum_L : L₂.card + L₃.card = n - 1 := by
    have hcard := congrArg Finset.card hunion_L
    rw [Finset.card_insert_of_notMem hl₂_not, Finset.card_union_of_disjoint hdisj_L,
      Finset.card_univ, Fintype.card_coe, heq] at hcard
    omega
  -- Since every line has size ≤ n - 2, at least 2 lines in `L₂` (and `L₃`) cover `X \ A₂`.
  have hL₂_ge2 : 2 ≤ L₂.card := by
    have hcov : X \ A₂ ⊆ L₂.biUnion fun l : L ↦ l.1.erase x₂ := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      let px : X := ⟨x, hx.1⟩
      have hpx2 : px ≠ p₂ := by
        intro h
        have hval : x = x₂ := congrArg Subtype.val h
        exact hx.2 (hA₂_eq ▸ by simp [hval])
      let l : L := hHL.mkLine hpx2
      have hll₂ : l ≠ l₂ := by
        intro h
        have hval : l.1 = A₂ := congrArg Subtype.val h
        exact hx.2 (hval ▸ (hHL.mkLine_ax hpx2).1)
      rw [Finset.mem_biUnion]
      refine ⟨l, Finset.mem_erase.mpr ⟨hll₂, Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, (hHL.mkLine_ax hpx2).2⟩⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx.2 (hA₂_eq ▸ by simp [h]), (hHL.mkLine_ax hpx2).1⟩
    have hcard_sdiff : (X \ A₂).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset hA₂X, hn, hA₂_eq, Finset.card_pair hx₂₃]
    have hbound : n - 2 ≤ L₂.card * (n - 3) := by
      calc n - 2 = (X \ A₂).card := hcard_sdiff.symm
        _ ≤ (L₂.biUnion fun l : L ↦ l.1.erase x₂).card := Finset.card_le_card hcov
        _ ≤ ∑ l ∈ L₂, (l.1.erase x₂).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ L₂, (n - 3) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hp₂l : x₂ ∈ l.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
            rw [Finset.card_erase_of_mem hp₂l]
            have := hmax2 l.1 l.2
            omega
        _ = L₂.card * (n - 3) := by rw [Finset.sum_const, smul_eq_mul]
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega] at hbound ⊢
    nlinarith
  have hL₃_ge2 : 2 ≤ L₃.card := by
    have hcov : X \ A₂ ⊆ L₃.biUnion fun l : L ↦ l.1.erase x₃ := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      let px : X := ⟨x, hx.1⟩
      have hpx3 : px ≠ p₃ := by
        intro h
        have hval : x = x₃ := congrArg Subtype.val h
        exact hx.2 (hA₂_eq ▸ by simp [hval])
      let l : L := hHL.mkLine hpx3
      have hll₂ : l ≠ l₂ := by
        intro h
        have hval : l.1 = A₂ := congrArg Subtype.val h
        exact hx.2 (hval ▸ (hHL.mkLine_ax hpx3).1)
      rw [Finset.mem_biUnion]
      refine ⟨l, Finset.mem_erase.mpr ⟨hll₂, Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, (hHL.mkLine_ax hpx3).2⟩⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx.2 (hA₂_eq ▸ by simp [h]), (hHL.mkLine_ax hpx3).1⟩
    have hcard_sdiff : (X \ A₂).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset hA₂X, hn, hA₂_eq, Finset.card_pair hx₂₃]
    have hbound : n - 2 ≤ L₃.card * (n - 3) := by
      calc n - 2 = (X \ A₂).card := hcard_sdiff.symm
        _ ≤ (L₃.biUnion fun l : L ↦ l.1.erase x₃).card := Finset.card_le_card hcov
        _ ≤ ∑ l ∈ L₃, (l.1.erase x₃).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ L₃, (n - 3) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hp₃l : x₃ ∈ l.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
            rw [Finset.card_erase_of_mem hp₃l]
            have := hmax2 l.1 l.2
            omega
        _ = L₃.card * (n - 3) := by rw [Finset.sum_const, smul_eq_mul]
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega] at hbound ⊢
    nlinarith
  -- Every pair `(l, m) ∈ L₂ × L₃` meets at a distinct point of `X \ A₂`.
  have hprod : L₂.card * L₃.card ≤ n - 2 := by
    let meet : L × L → X := fun lm ↦
      if hne : lm.1 ≠ lm.2 then hHP.mkPoint hne else p₂
    have hmem_sdiff : ∀ lm ∈ L₂ ×ˢ L₃, meet lm ∈ Finset.univ.filter fun z : X ↦ z.1 ∉ A₂ := by
      intro lm hlm
      rcases Finset.mem_product.mp hlm with ⟨hl₂, hl₃⟩
      have hne : lm.1 ≠ lm.2 := fun h ↦ Finset.disjoint_left.mp hdisj_L hl₂ (h ▸ hl₃)
      simp only [meet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hmem
      have hmem' : (hHP.mkPoint hne).1 ∈ A₂ := by
        simpa [meet, hne] using hmem
      rw [hA₂_eq, Finset.mem_insert, Finset.mem_singleton] at hmem'
      obtain ⟨hm₁, hm₂⟩ := hHP.mkPoint_ax hne
      rcases hmem' with hz2 | hz3
      · have hp₂m : instMem.mem lm.2 p₂ := (Subtype.ext hz2 : hHP.mkPoint hne = p₂) ▸ hm₂
        have hp₃m : instMem.mem lm.2 p₃ :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl₃)).2
        have h_eq : l₂ = lm.2 :=
          (hHL.eq_or_eq (p₁ := p₂) (p₂ := p₃) (l₁ := l₂) (l₂ := lm.2)
            hx₂A₂ hx₃A₂ hp₂m hp₃m).resolve_left hp₂₃
        exact (Finset.mem_erase.mp hl₃).1 h_eq.symm
      · have hp₃l : instMem.mem lm.1 p₃ := (Subtype.ext hz3 : hHP.mkPoint hne = p₃) ▸ hm₁
        have hp₂l : instMem.mem lm.1 p₂ :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl₂)).2
        have h_eq : l₂ = lm.1 :=
          (hHL.eq_or_eq (p₁ := p₂) (p₂ := p₃) (l₁ := l₂) (l₂ := lm.1)
            hx₂A₂ hx₃A₂ hp₂l hp₃l).resolve_left hp₂₃
        exact (Finset.mem_erase.mp hl₂).1 h_eq.symm
    have hinj_meet : ((L₂ ×ˢ L₃ : Finset (L × L)) : Set (L × L)).InjOn meet := by
      intro lm₁ hlm₁ lm₂ hlm₂ heq_m
      rw [Finset.mem_coe, Finset.mem_product] at hlm₁ hlm₂
      have hne₁ : lm₁.1 ≠ lm₁.2 := fun h ↦ Finset.disjoint_left.mp hdisj_L hlm₁.1 (h ▸ hlm₁.2)
      have hne₂ : lm₂.1 ≠ lm₂.2 := fun h ↦ Finset.disjoint_left.mp hdisj_L hlm₂.1 (h ▸ hlm₂.2)
      have hpt_eq : hHP.mkPoint hne₁ = hHP.mkPoint hne₂ := by
        simpa [meet, hne₁, hne₂] using heq_m
      have hz_not_p₂ : hHP.mkPoint hne₁ ≠ p₂ := by
        intro h
        have hmem := Finset.mem_filter.mp (hmem_sdiff lm₁ (Finset.mem_product.mpr hlm₁))
        have hmem' : (hHP.mkPoint hne₁).1 ∉ A₂ := by simpa [meet, hne₁] using hmem.2
        exact hmem' (h ▸ hx₂A₂)
      have hz_not_p₃ : hHP.mkPoint hne₁ ≠ p₃ := by
        intro h
        have hmem := Finset.mem_filter.mp (hmem_sdiff lm₁ (Finset.mem_product.mpr hlm₁))
        have hmem' : (hHP.mkPoint hne₁).1 ∉ A₂ := by simpa [meet, hne₁] using hmem.2
        exact hmem' (h ▸ hx₃A₂)
      have h1 : lm₁.1 = lm₂.1 :=
        (hHL.eq_or_eq (p₁ := p₂) (p₂ := hHP.mkPoint hne₁) (l₁ := lm₁.1) (l₂ := lm₂.1)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hlm₁.1)).2 (hHP.mkPoint_ax hne₁).1
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hlm₂.1)).2
          (hpt_eq ▸ (hHP.mkPoint_ax hne₂).1)).resolve_left hz_not_p₂.symm
      have h2 : lm₁.2 = lm₂.2 :=
        (hHL.eq_or_eq (p₁ := p₃) (p₂ := hHP.mkPoint hne₁) (l₁ := lm₁.2) (l₂ := lm₂.2)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hlm₁.2)).2 (hHP.mkPoint_ax hne₁).2
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hlm₂.2)).2
          (hpt_eq ▸ (hHP.mkPoint_ax hne₂).2)).resolve_left hz_not_p₃.symm
      exact Prod.ext h1 h2
    have hfilt_card : (Finset.univ.filter fun z : X ↦ z.1 ∉ A₂).card = n - 2 := by
      have himg : (Finset.univ.filter fun z : X ↦ z.1 ∉ A₂).image Subtype.val = X \ A₂ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨z.2, hz⟩, fun ⟨hxX, hxA⟩ ↦ ⟨⟨x, hxX⟩, hxA, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_sdiff_of_subset hA₂X, hn, hA₂_eq, Finset.card_pair hx₂₃]
    calc L₂.card * L₃.card = (L₂ ×ˢ L₃).card := (Finset.card_product _ _).symm
      _ = ((L₂ ×ˢ L₃).image meet).card := (Finset.card_image_of_injOn hinj_meet).symm
      _ ≤ (Finset.univ.filter fun z : X ↦ z.1 ∉ A₂).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmem_sdiff)
      _ = n - 2 := hfilt_card
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at hsum_L hprod
  nlinarith

/-- **de Bruijn–Erdős extremal classification**: if `L` is a `2`-cover of `X` (`X.card = n ≥ 4`)
with every line of size at most `n - 1` and `L.card = n`, then either `L` has a line of size
`n - 1` (a near-pencil) or `(X, L)` is a projective plane (`Configuration.ProjectivePlane`). -/
theorem twoCover_eq_nearPencil_or_projectivePlane {n : ℕ} (hn4 : 4 ≤ n) {X : Finset V}
    (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover 2 X L)
    (hmax : ∀ A ∈ L, A.card ≤ n - 1) (heq : L.card = n) :
    (∃ A₀ ∈ L, A₀.card = n - 1) ∨
      Nonempty (@Configuration.ProjectivePlane X L ⟨memPointLine⟩) := by
  by_cases hnp : ∃ A₀ ∈ L, A₀.card = n - 1
  · exact Or.inl hnp
  right
  have hmax2 : ∀ A ∈ L, A.card ≤ n - 2 := by
    intro A hA
    have h1 := hmax A hA
    have h2 : A.card ≠ n - 1 := fun h ↦ hnp ⟨A, hA, h⟩
    omega
  have hfilter_eq : NonTrivLines L = L := by
    have hmax' : ∀ A ∈ L, A.card ≤ X.card - 1 := fun A hA ↦ hn ▸ hmax A hA
    let instMem : Membership X (NonTrivLines L) := ⟨memPointLine⟩
    have hHL := hasLinesOfTwoCover (by omega) hL hmax'
    have hle : Fintype.card X ≤ Fintype.card (NonTrivLines L) :=
      @Configuration.HasLines.card_le X (NonTrivLines L) instMem hHL _ _
    rw [Fintype.card_coe, Fintype.card_coe, hn] at hle
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  let instMem : Membership X L := ⟨memPointLine⟩
  have hHL' := hasLinesOfTwoCover (by omega) hL (fun A hA ↦ hn ▸ hmax A hA)
  let eL : L ≃ NonTrivLines L := Equiv.subtypeEquivRight fun _ ↦ by rw [hfilter_eq]
  have hHL : @Configuration.HasLines X L instMem :=
    { toNondegenerate :=
        { exists_point := fun l ↦ hHL'.exists_point (eL l)
          exists_line := fun p ↦
            let ⟨l, hl⟩ := hHL'.exists_line p
            ⟨eL.symm l, hl⟩
          eq_or_eq := fun h1 h2 h3 h4 ↦ by
            rcases hHL'.eq_or_eq (l₁ := eL _) (l₂ := eL _) h1 h2 h3 h4 with hp | hl
            · exact Or.inl hp
            · exact Or.inr (eL.injective hl) }
      mkLine := fun {p₁ p₂} hp ↦ eL.symm (hHL'.mkLine hp)
      mkLine_ax := fun {p₁ p₂} hp ↦ hHL'.mkLine_ax hp }
  have hcard_eq : Fintype.card X = Fintype.card L := by
    rw [Fintype.card_coe, Fintype.card_coe, hn, heq]
  have hHP := @Configuration.HasLines.hasPoints X L instMem hHL _ _ hcard_eq
  obtain ⟨A₂, hA₂⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have hA₂_mem : A₂ ∈ NonTrivLines L := hfilter_eq.symm ▸ hA₂
  have hA₂_2 : 2 ≤ A₂.card := (Finset.mem_filter.mp hA₂_mem).2
  obtain ⟨x₂, x₃, hx₂A₂, hx₃A₂, hx₂₃⟩ := Finset.one_lt_card_iff.mp hA₂_2
  let l₂ : L := ⟨A₂, hA₂⟩
  let p₂ : X := ⟨x₂, hL.1 A₂ hA₂ hx₂A₂⟩
  let p₃ : X := ⟨x₃, hL.1 A₂ hA₂ hx₃A₂⟩
  have hp₂₃ : p₂ ≠ p₃ := fun h ↦ hx₂₃ (congrArg Subtype.val h)
  have hcomp_card : 2 ≤ (X \ A₂).card := by
    rw [Finset.card_sdiff_of_subset (hL.1 A₂ hA₂), hn]
    have := hmax2 A₂ hA₂
    omega
  obtain ⟨x₁, y₁, hx₁s, hy₁s, hxy₁⟩ := Finset.one_lt_card_iff.mp hcomp_card
  rw [Finset.mem_sdiff] at hx₁s hy₁s
  let p₁ : X := ⟨x₁, hx₁s.1⟩
  let q : X := ⟨y₁, hy₁s.1⟩
  have hp₁q : p₁ ≠ q := fun h ↦ hxy₁ (congrArg Subtype.val h)
  have hp₁_not_l₂ : ¬ instMem.mem l₂ p₁ := hx₁s.2
  have hq_not_l₂ : ¬ instMem.mem l₂ q := hy₁s.2
  have hp₂q : p₂ ≠ q := fun h ↦ hq_not_l₂ (h ▸ hx₂A₂)
  let l₃ : L := hHL.mkLine hp₂q
  have hp₂_l₃ : instMem.mem l₃ p₂ := (hHL.mkLine_ax hp₂q).1
  have hq_l₃ : instMem.mem l₃ q := (hHL.mkLine_ax hp₂q).2
  have hp₃_not_l₃ : ¬ instMem.mem l₃ p₃ := by
    intro hp₃_l₃
    have hl₂₃ : l₂ = l₃ :=
      (hHL.eq_or_eq (p₁ := p₂) (p₂ := p₃) (l₁ := l₂) (l₂ := l₃)
        hx₂A₂ hx₃A₂ hp₂_l₃ hp₃_l₃).resolve_left hp₂₃
    exact hq_not_l₂ (hl₂₃ ▸ hq_l₃)
  have build_from_third : 3 ≤ A₂.card →
      Nonempty (@Configuration.ProjectivePlane X L instMem) := by
    intro hA₂_3
    obtain ⟨xr, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_pair hx₂₃]; omega : ({x₂, x₃} : Finset V).card < A₂.card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxr
    let pr : X := ⟨xr, hL.1 A₂ hA₂ hxr.1⟩
    have hp₁r : p₁ ≠ pr := fun h ↦ hp₁_not_l₂ (h ▸ hxr.1)
    let l₁ : L := hHL.mkLine hp₁r
    have hp₁_l₁ : instMem.mem l₁ p₁ := (hHL.mkLine_ax hp₁r).1
    have hpr_l₁ : instMem.mem l₁ pr := (hHL.mkLine_ax hp₁r).2
    have hp₂_not_l₁ : ¬ instMem.mem l₁ p₂ := by
      intro hp₂_l₁
      have hl₁₂ : l₁ = l₂ :=
        (hHL.eq_or_eq (p₁ := p₂) (p₂ := pr) (l₁ := l₁) (l₂ := l₂)
          hp₂_l₁ hpr_l₁ hx₂A₂ hxr.1).resolve_left
          (fun h ↦ hxr.2.1 (congrArg Subtype.val h).symm)
      exact hp₁_not_l₂ (hl₁₂ ▸ hp₁_l₁)
    have hp₃_not_l₁ : ¬ instMem.mem l₁ p₃ := by
      intro hp₃_l₁
      have hl₁₂ : l₁ = l₂ :=
        (hHL.eq_or_eq (p₁ := p₃) (p₂ := pr) (l₁ := l₁) (l₂ := l₂)
          hp₃_l₁ hpr_l₁ hx₃A₂ hxr.1).resolve_left
          (fun h ↦ hxr.2.2 (congrArg Subtype.val h).symm)
      exact hp₁_not_l₂ (hl₁₂ ▸ hp₁_l₁)
    by_cases hp₁_l₃ : instMem.mem l₃ p₁
    · have hp₃q : p₃ ≠ q := fun h ↦ hq_not_l₂ (h ▸ hx₃A₂)
      let l₃' : L := hHL.mkLine hp₃q
      have hp₃_l₃' : instMem.mem l₃' p₃ := (hHL.mkLine_ax hp₃q).1
      have hq_l₃' : instMem.mem l₃' q := (hHL.mkLine_ax hp₃q).2
      have hp₂_not_l₃' : ¬ instMem.mem l₃' p₂ := by
        intro hp₂_l₃'
        have hl₂₃ : l₂ = l₃' :=
          (hHL.eq_or_eq (p₁ := p₂) (p₂ := p₃) (l₁ := l₂) (l₂ := l₃')
            hx₂A₂ hx₃A₂ hp₂_l₃' hp₃_l₃').resolve_left hp₂₃
        exact hq_not_l₂ (hl₂₃ ▸ hq_l₃')
      have hp₁_not_l₃' : ¬ instMem.mem l₃' p₁ := by
        intro hp₁_l₃'
        have hl₃_eq : l₃' = l₃ :=
          (hHL.eq_or_eq (p₁ := p₁) (p₂ := q) (l₁ := l₃') (l₂ := l₃)
            hp₁_l₃' hq_l₃' hp₁_l₃ hq_l₃).resolve_left hp₁q
        exact hp₂_not_l₃' (hl₃_eq ▸ hp₂_l₃)
      exact ⟨@Configuration.ProjectivePlane.mk X L instMem hHP hHL.mkLine hHL.mkLine_ax
        ⟨p₁, p₃, p₂, l₁, l₂, l₃', hp₁_not_l₂, hp₁_not_l₃', hp₃_not_l₁, hx₃A₂,
          hp₃_l₃', hp₂_not_l₁, hx₂A₂, hp₂_not_l₃'⟩⟩
    · exact ⟨@Configuration.ProjectivePlane.mk X L instMem hHP hHL.mkLine hHL.mkLine_ax
        ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁_not_l₂, hp₁_l₃, hp₂_not_l₁, hx₂A₂,
          hp₂_l₃, hp₃_not_l₁, hx₃A₂, hp₃_not_l₃⟩⟩
  rcases Classical.em (instMem.mem l₃ p₁) with hp₁_l₃ | hp₁_not_l₃
  · have hl₃_card : 3 ≤ l₃.1.card := by
      have hsub : ({x₁, x₂, y₁} : Finset V) ⊆ l₃.1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hp₁_l₃
        · exact hp₂_l₃
        · exact hq_l₃
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₁s.2 (h ▸ hx₂A₂)
      have hx₂y₁ : x₂ ≠ y₁ := fun h ↦ hy₁s.2 (h ▸ hx₂A₂)
      calc 3 = ({x₁, x₂, y₁} : Finset V).card := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hx₂y₁]
            simp [hx₁₂, hxy₁]
        _ ≤ l₃.1.card := Finset.card_le_card hsub
    have hn5 : 5 ≤ n := by
      have := hmax2 l₃.1 l₃.2
      omega
    exact build_from_third
      (three_le_card_of_twoCover_eq hn5 hn hHL hHP hmax2 heq hA₂ (hL.1 A₂ hA₂) hA₂_2)
  · let m : L := hHL.mkLine hp₁q
    have hp₁_m : instMem.mem m p₁ := (hHL.mkLine_ax hp₁q).1
    have hq_m : instMem.mem m q := (hHL.mkLine_ax hp₁q).2
    rcases Classical.em (instMem.mem m p₃) with hp₃_m | hp₃_not_m
    · have hm_card : 3 ≤ m.1.card := by
        have hsub : ({x₁, x₃, y₁} : Finset V) ⊆ m.1 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hp₁_m
          · exact hp₃_m
          · exact hq_m
        have hx₁₃ : x₁ ≠ x₃ := fun h ↦ hx₁s.2 (h ▸ hx₃A₂)
        have hx₃y₁ : x₃ ≠ y₁ := fun h ↦ hy₁s.2 (h ▸ hx₃A₂)
        calc 3 = ({x₁, x₃, y₁} : Finset V).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hx₃y₁]
              simp [hx₁₃, hxy₁]
          _ ≤ m.1.card := Finset.card_le_card hsub
      have hn5 : 5 ≤ n := by
        have := hmax2 m.1 m.2
        omega
      exact build_from_third
        (three_le_card_of_twoCover_eq hn5 hn hHL hHP hmax2 heq hA₂ (hL.1 A₂ hA₂) hA₂_2)
    · have hp₂_not_m : ¬ instMem.mem m p₂ := by
        intro hp₂_m
        have hm₃ : m = l₃ :=
          (hHL.eq_or_eq (p₁ := p₂) (p₂ := q) (l₁ := m) (l₂ := l₃)
            hp₂_m hq_m hp₂_l₃ hq_l₃).resolve_left hp₂q
        exact hp₁_not_l₃ (hm₃ ▸ hp₁_m)
      exact ⟨@Configuration.ProjectivePlane.mk X L instMem hHP hHL.mkLine hHL.mkLine_ax
        ⟨p₁, p₂, p₃, m, l₂, l₃, hp₁_not_l₂, hp₁_not_l₃, hp₂_not_m, hx₂A₂,
          hp₂_l₃, hp₃_not_m, hx₃A₂, hp₃_not_l₃⟩⟩

end BaseCase

end Papers.arxiv_2411_14634
