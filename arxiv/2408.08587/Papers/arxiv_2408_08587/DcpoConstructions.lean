module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hualin Miao, Xiaoyong Xi, Xiaodong Jia,
   Qingguo Li, Dongsheng Zhao, "Products of two sober dcpo's need not be sober",
   arXiv:2408.08587, https://arxiv.org/abs/2408.08587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_08587/README.md.
-/

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.Order.Zorn
public import Papers.arxiv_2408_08587.BasePosets

/-!
# Products of Sober DCPOs: Construction and Directed-Completeness of `P₁` and `P₂`

This module constructs the two directed-complete partial orders `DcpoP1` ($P_1$) and `DcpoP2`
($P_2$) from Section 4 of `arXiv:2408.08587` ("Products of two sober dcpo's need not be sober",
Hualin Miao, Xiaoyong Xi, Xiaodong Jia, Qingguo Li, and Dongsheng Zhao, `CC0 1.0`), establishes
general Zorn and maximal-element decomposition helpers for Scott-closed sets in dcpos, and proves
the directed-subset classifications and directed-completeness of `DcpoP1` and `DcpoP2`
(`Proposition \ref{dcpo}`).

## Main declarations

- `isClosed_withScott_bUnion_Iic_of_finite`, `isClosed_withScott_iff_no_max`,
  `eq_bUnion_Iic_maximal_of_isClosed_withScott`, `maximal_infinite_and_sup_below_of_irreducible`,
  `directed_no_max_cofinal_split`
- `DcpoP1`, `DcpoP1.instPartialOrder`, `DcpoP1.instOrderTop`,
  `DcpoP1.directed_no_max_classification`, `DcpoP1.instIsDirectedComplete`
- `orderedNatPairEquiv`, `eSet`, `SpaceX`, `DcpoP2`, `DcpoP2.instPartialOrder`,
  `DcpoP2.instOrderTop`, `DcpoP2.directed_no_max_classification`, `DcpoP2.instIsDirectedComplete`

## Source correspondence

- `products_of_sober_dcpos.tex` (`arXiv:2408.08587`, Section 4):
  - Unlabelled `Example` & `Figure \ref{FigureP1}` (L279–L294, `figure8.tex`):
    `DcpoP1`, `DcpoP1.instPartialOrder`, `DcpoP1.instOrderTop`
  - Unlabelled `Example` & `Figure \ref{FigureP2}` (L299–L315, `figure9.tex`):
    `orderedNatPairEquiv`, `eSet`, `SpaceX`, `DcpoP2`, `DcpoP2.instPartialOrder`,
    `DcpoP2.instOrderTop`
  - `Proposition \ref{dcpo}` (L326–L332): `DcpoP1.directed_no_max_classification`,
    `DcpoP2.directed_no_max_classification`, `DcpoP1.instIsDirectedComplete`,
    `DcpoP2.instIsDirectedComplete`
  - Unlabelled remark on Scott-closed sets and `max A` (L335):
    `isClosed_withScott_iff_no_max`, `eq_bUnion_Iic_maximal_of_isClosed_withScott`,
    `maximal_infinite_and_sup_below_of_irreducible`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08587

open Set TopologicalSpace Topology

/-! ### 1. General Scott-Topology Helpers on DCPOs -/

section DcpoScottHelpers

/-- In any partial order, a finite subset has a Scott-closed principal lower closure `↓ M`. -/
theorem isClosed_withScott_bUnion_Iic_of_finite {P : Type*} [PartialOrder P] {M : Set P}
    (hM : M.Finite) :
    IsClosed ((WithScott.toScott '' (⋃ m ∈ M, Iic m)) : Set (WithScott P)) := by
  have himg : (WithScott.toScott '' (⋃ m ∈ M, Iic m) : Set (WithScott P)) =
      ⋃ m ∈ M, Iic (WithScott.toScott m) := by
    ext x
    simp only [mem_image, mem_iUnion, mem_Iic, exists_prop]
    exact ⟨fun ⟨_, ⟨m, hm, hym⟩, rfl⟩ ↦ ⟨m, hm, hym⟩,
      fun ⟨m, hm, hxm⟩ ↦ ⟨WithScott.ofScott x, ⟨m, hm, hxm⟩, rfl⟩⟩
  rw [himg]
  exact hM.isClosed_biUnion fun _ _ ↦ isClosed_Iic

/-- In any partial order, a subset `A` is closed in `WithScott P` iff it is a lower set closed
under existing directed suprema of directed subsets without greatest elements. -/
theorem isClosed_withScott_iff_no_max {P : Type*} [PartialOrder P] {A : Set P} :
    IsClosed (WithScott.toScott '' A : Set (WithScott P)) ↔
      IsLowerSet A ∧ ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ u ∈ D, ∃ v ∈ D, u < v) → D ⊆ A → ∀ ⦃x : P⦄, IsLUB D x → x ∈ A := by
  have _ : IsScott (WithScott P) univ := ⟨rfl⟩
  have himg_eq : (WithScott.toScott '' A : Set (WithScott P)) = WithScott.ofScott ⁻¹' A := by
    ext x
    simp
  rw [himg_eq, IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun ⟨hlow, hsup⟩ ↦ ⟨fun a b hab ha ↦ hlow hab ha, ?_⟩, fun ⟨hlow, hsup⟩ ↦ ⟨?_, ?_⟩⟩
  · intro D hne hdir _ hDA x hx
    have hsub' : WithScott.toScott '' D ⊆ WithScott.ofScott ⁻¹' A := by
      rintro _ ⟨d, hd, rfl⟩
      exact hDA hd
    have hne' : (WithScott.toScott '' D).Nonempty := hne.image _
    have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' D) := directedOn_image.mpr hdir
    have hlub' : IsLUB (WithScott.toScott '' D) (WithScott.toScott x) :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact hx.1 hd, fun b hb ↦ hx.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩
    exact hsup hsub' hne' hdir' hlub'
  · intro a b hab ha
    exact hlow hab ha
  · intro D hDA hne hdir x hx
    let D₀ : Set P := WithScott.ofScott '' D
    have hne₀ : D₀.Nonempty := hne.image _
    have hdir₀ : DirectedOn (· ≤ ·) D₀ := directedOn_image.mpr hdir
    have hD₀A : D₀ ⊆ A := by rintro _ ⟨d, hd, rfl⟩; exact hDA hd
    have hlub₀ : IsLUB D₀ (WithScott.ofScott x) :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact hx.1 hd, fun b hb ↦ hx.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩
    by_cases hmax : ∃ u ∈ D₀, ∀ v ∈ D₀, v ≤ u
    · obtain ⟨u, huD, humax⟩ := hmax
      have hux : WithScott.ofScott x = u := hlub₀.unique ⟨humax, fun _ hb ↦ hb huD⟩
      change WithScott.ofScott x ∈ A
      exact hux ▸ hD₀A huD
    · push Not at hmax
      have hnomax : ∀ u ∈ D₀, ∃ v ∈ D₀, u < v := by
        intro u huD
        obtain ⟨v, hvD, hnot⟩ := hmax u huD
        obtain ⟨w, hwD, huw, hvw⟩ := hdir₀ u huD v hvD
        refine ⟨w, hwD, lt_of_le_of_ne huw ?_⟩
        rintro rfl
        exact hnot hvw
      exact hsup hne₀ hdir₀ hnomax hD₀A hlub₀

/-- Zorn's lemma on Scott-closed subsets of a dcpo: every element `x ∈ A` lies below a maximal
element of `A`. -/
theorem exists_le_maximal_of_isClosed_withScott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {A : Set P}
    (hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott P))) {x : P} (hx : x ∈ A) :
    ∃ m : P, x ≤ m ∧ Maximal (· ∈ A) m := by
  have _ : IsScott (WithScott P) univ := ⟨rfl⟩
  have hpre : (WithScott.toScott '' A : Set (WithScott P)) = WithScott.ofScott ⁻¹' A := by
    ext y; simp
  rw [hpre, IsScott.isClosed_iff_isLowerSet_and_dirSupClosed] at hAcl
  refine zorn_le_nonempty₀ A (fun c hcA hchain y hyc ↦ ?_) x hx
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB ⟨y, hyc⟩ hchain.directedOn
  have huA : u ∈ A := by
    have hsub' : WithScott.toScott '' c ⊆ WithScott.ofScott ⁻¹' A := by
      rintro _ ⟨z, hz, rfl⟩
      exact hcA hz
    have hne' : (WithScott.toScott '' c).Nonempty := ⟨WithScott.toScott y, y, hyc, rfl⟩
    have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' c) :=
      directedOn_image.mpr hchain.directedOn
    have hlub' : IsLUB (WithScott.toScott '' c) (WithScott.toScott u) :=
      ⟨by rintro _ ⟨z, hz, rfl⟩; exact hu.1 hz, fun b hb ↦ hu.2 fun z hz ↦ hb ⟨z, hz, rfl⟩⟩
    exact hAcl.2 hsub' hne' hdir' hlub'
  exact ⟨u, huA, fun z hzc ↦ hu.1 hzc⟩

/-- Every Scott-closed subset `A` of a dcpo equals the principal lower set of its maximal elements
`{m | Maximal (· ∈ A) m}`. -/
theorem eq_bUnion_Iic_maximal_of_isClosed_withScott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {A : Set P}
    (hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott P))) :
    A = ⋃ m ∈ {m : P | Maximal (· ∈ A) m}, Iic m := by
  have hlow := (isClosed_withScott_iff_no_max.mp hAcl).1
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, mem_Iic, exists_prop]
  exact ⟨fun hx ↦ let ⟨m, hxm, hm⟩ := exists_le_maximal_of_isClosed_withScott hAcl hx
    ⟨m, hm, hxm⟩, fun ⟨_, hm, hxm⟩ ↦ hlow hxm hm.prop⟩

private lemma exists_subset_of_irreducible_finset_iic {P : Type*} [PartialOrder P] {A : Set P}
    (hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott P))) (s : Finset P)
    (hne_s : s.Nonempty)
    (hsub : (WithScott.toScott '' A : Set (WithScott P)) ⊆
      ⋃ m ∈ s, (WithScott.toScott '' Iic m)) :
    ∃ m ∈ s, (WithScott.toScott '' A : Set (WithScott P)) ⊆ WithScott.toScott '' Iic m := by
  classical
  induction hne_s using Finset.Nonempty.cons_induction with
  | singleton c =>
    exact ⟨c, Finset.mem_singleton_self c, by simpa using hsub⟩
  | cons c t _ _ ih =>
    have hcl_c : IsClosed (WithScott.toScott '' Iic c : Set (WithScott P)) := by
      simpa using isClosed_withScott_bUnion_Iic_of_finite (Set.finite_singleton c)
    have hcl_t : IsClosed (⋃ m ∈ t, (WithScott.toScott '' Iic m : Set (WithScott P))) := by
      have heq : (⋃ m ∈ t, (WithScott.toScott '' Iic m : Set (WithScott P))) =
          WithScott.toScott '' (⋃ m ∈ (↑t : Set P), Iic m) := by ext z; simp
      rw [heq]
      exact isClosed_withScott_bUnion_Iic_of_finite t.finite_toSet
    have hcov : (WithScott.toScott '' A : Set (WithScott P)) ⊆
        (WithScott.toScott '' Iic c) ∪ (⋃ m ∈ t, WithScott.toScott '' Iic m) := by
      intro z hz
      have hz' := hsub hz
      simp only [Finset.mem_cons, iUnion_iUnion_eq_or_left] at hz'
      exact hz'
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.2 _ _ hcl_c hcl_t hcov with h1 | h2
    · exact ⟨c, Finset.mem_cons_self c t, h1⟩
    · obtain ⟨m, hmt, hm⟩ := ih h2
      exact ⟨m, Finset.mem_cons_of_mem hmt, hm⟩

/-- If an irreducible Scott-closed subset `A` of a dcpo is not a principal lower set `Iic p` and
every directed subset without greatest elements inside `A` has a supremum that is maximal in `A`,
then `{m | Maximal (· ∈ A) m}` is infinite and every `x ∈ max A` is the supremum of a directed
subset without greatest elements inside `↓ (max A \ {x})`. -/
theorem maximal_infinite_and_sup_below_of_irreducible {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {A : Set P}
    (hAirr : IsIrreducible (WithScott.toScott '' A : Set (WithScott P)))
    (hAcl : IsClosed (WithScott.toScott '' A : Set (WithScott P)))
    (hnot_pt : ∀ p : P, A ≠ Iic p)
    (hsup_max : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ u ∈ D, ∃ v ∈ D, u < v) → D ⊆ A → ∀ ⦃z : P⦄, IsLUB D z → Maximal (· ∈ A) z) :
    {m : P | Maximal (· ∈ A) m}.Infinite ∧
      ∀ x : P, Maximal (· ∈ A) x →
        ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ (∀ u ∈ D, ∃ v ∈ D, u < v) ∧
          D ⊆ (⋃ m ∈ {m : P | Maximal (· ∈ A) m} \ {x}, Iic m) ∧ IsLUB D x := by
  let M : Set P := {m : P | Maximal (· ∈ A) m}
  have hAeq : A = ⋃ m ∈ M, Iic m := eq_bUnion_Iic_maximal_of_isClosed_withScott hAcl
  have hMinf : M.Infinite := by
    intro hMfin
    obtain ⟨_, ⟨a₀, ha₀, rfl⟩⟩ := hAirr.1
    obtain ⟨m₀, _, hm₀⟩ := exists_le_maximal_of_isClosed_withScott hAcl ha₀
    let s : Finset P := hMfin.toFinset
    have hne_s : s.Nonempty := ⟨m₀, hMfin.mem_toFinset.mpr hm₀⟩
    have hsub : (WithScott.toScott '' A : Set (WithScott P)) ⊆
        ⋃ m ∈ s, (WithScott.toScott '' Iic m) := by
      rintro _ ⟨a, ha, rfl⟩
      rw [hAeq] at ha
      simp only [mem_iUnion, mem_Iic, exists_prop] at ha
      obtain ⟨m, hm, ham⟩ := ha
      simp only [mem_iUnion, mem_image]
      exact ⟨m, hMfin.mem_toFinset.mpr hm, a, ham, rfl⟩
    obtain ⟨m, hms, hmA⟩ := exists_subset_of_irreducible_finset_iic hAirr s hne_s hsub
    have hmM : m ∈ M := hMfin.mem_toFinset.mp hms
    refine hnot_pt m (Subset.antisymm (fun a ha ↦ ?_) ?_)
    · obtain ⟨b, hb, hab⟩ := hmA ⟨a, ha, rfl⟩
      have hab' : b = a := WithScott.toScott.injective hab
      exact hab' ▸ hb
    · rw [hAeq]
      exact fun a ha ↦ mem_biUnion hmM ha
  refine ⟨hMinf, fun x hxM ↦ ?_⟩
  let B₀ : Set P := ⋃ m ∈ M \ {x}, Iic m
  have hB₀low : IsLowerSet B₀ := by
    intro a b hab ha
    simp only [B₀, mem_iUnion, mem_Iic, exists_prop] at ha ⊢
    obtain ⟨m, hm, hbm⟩ := ha
    exact ⟨m, hm, hab.trans hbm⟩
  have hB₀subA : B₀ ⊆ A := by
    intro a ha
    rw [hAeq]
    simp only [B₀, mem_iUnion, mem_sdiff, mem_Iic, exists_prop] at ha ⊢
    obtain ⟨m, ⟨hm, _⟩, ham⟩ := ha
    exact ⟨m, hm, ham⟩
  have hx_not_B₀ : x ∉ B₀ := by
    intro hxB
    simp only [B₀, mem_iUnion, mem_sdiff, mem_singleton_iff, mem_Iic, exists_prop] at hxB
    obtain ⟨m, ⟨hmM, hmx⟩, hxm⟩ := hxB
    exact hmx (le_antisymm hxm (hxM.le_of_ge hmM.prop hxm)).symm
  have hnot_cl : ¬ IsClosed (WithScott.toScott '' B₀ : Set (WithScott P)) := by
    intro hB₀cl
    have hcl_x : IsClosed (WithScott.toScott '' Iic x : Set (WithScott P)) := by
      simpa using isClosed_withScott_bUnion_Iic_of_finite (Set.finite_singleton x)
    have hcov : (WithScott.toScott '' A : Set (WithScott P)) ⊆
        (WithScott.toScott '' Iic x) ∪ (WithScott.toScott '' B₀) := by
      rintro _ ⟨a, ha, rfl⟩
      rw [hAeq] at ha
      simp only [mem_iUnion, mem_Iic, exists_prop] at ha
      obtain ⟨m, hmM, ham⟩ := ha
      by_cases hmx : m = x
      · subst hmx; exact Or.inl ⟨a, ham, rfl⟩
      · exact Or.inr ⟨a, mem_biUnion ⟨hmM, hmx⟩ ham, rfl⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hAirr.2 _ _ hcl_x hB₀cl hcov with h1 | h2
    · refine hnot_pt x (Subset.antisymm (fun a ha ↦ ?_) ?_)
      · obtain ⟨b, hb, hab⟩ := h1 ⟨a, ha, rfl⟩
        have hab' : b = a := WithScott.toScott.injective hab
        exact hab' ▸ hb
      · rw [hAeq]; exact fun a ha ↦ mem_biUnion hxM ha
    · obtain ⟨b, hb, hbx⟩ := h2 ⟨x, hxM.prop, rfl⟩
      have hbx' : b = x := WithScott.toScott.injective hbx
      exact hx_not_B₀ (hbx' ▸ hb)
  have hfail : ¬ (∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ u ∈ D, ∃ v ∈ D, u < v) → D ⊆ B₀ → ∀ ⦃z : P⦄, IsLUB D z → z ∈ B₀) :=
    fun h ↦ hnot_cl (isClosed_withScott_iff_no_max.mpr ⟨hB₀low, h⟩)
  push Not at hfail
  obtain ⟨D, hne, hdir, hnomax, hDB₀, z, hzLUB, hznotB₀⟩ := hfail
  have hzmax : Maximal (· ∈ A) z := hsup_max hne hdir hnomax (hDB₀.trans hB₀subA) hzLUB
  have hzx : z = x := by
    by_contra hzx_ne
    exact hznotB₀ (mem_biUnion ⟨hzmax, hzx_ne⟩ le_rfl)
  subst hzx
  exact ⟨D, hne, hdir, hnomax, hDB₀, hzLUB⟩

/-- Cofinal-split helper for directed subsets: if `D ⊆ U ∪ V` is directed without greatest
elements, then either `D ∩ U` or `D ∩ V` is nonempty, directed, without greatest elements, and
cofinal in `D` (hence shares any least upper bound of `D`). -/
theorem directed_no_max_cofinal_split {P : Type*} [PartialOrder P] {D U V : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hnomax : ∀ u ∈ D, ∃ v ∈ D, u < v)
    (hsub : D ⊆ U ∪ V) :
    (∃ D' ⊆ D ∩ U, D'.Nonempty ∧ DirectedOn (· ≤ ·) D' ∧ (∀ u ∈ D', ∃ v ∈ D', u < v) ∧
      ∀ ⦃z : P⦄, IsLUB D z → IsLUB D' z) ∨
    (∃ D' ⊆ D ∩ V, D'.Nonempty ∧ DirectedOn (· ≤ ·) D' ∧ (∀ u ∈ D', ∃ v ∈ D', u < v) ∧
      ∀ ⦃z : P⦄, IsLUB D z → IsLUB D' z) := by
  by_cases hUcof : ∀ d ∈ D, ∃ u ∈ D ∩ U, d ≤ u
  · left
    refine ⟨D ∩ U, Subset.rfl, ?_, ?_, ?_, ?_⟩
    · obtain ⟨d₀, hd₀⟩ := hne
      obtain ⟨u, hu, _⟩ := hUcof d₀ hd₀
      exact ⟨u, hu⟩
    · intro x hx y hy
      obtain ⟨w, hwD, hxw, hyw⟩ := hdir x hx.1 y hy.1
      obtain ⟨u, hu, hwu⟩ := hUcof w hwD
      exact ⟨u, hu, hxw.trans hwu, hyw.trans hwu⟩
    · intro x hx
      obtain ⟨v, hvD, hxv⟩ := hnomax x hx.1
      obtain ⟨u, hu, hvu⟩ := hUcof v hvD
      exact ⟨u, hu, lt_of_lt_of_le hxv hvu⟩
    · intro z hz
      refine ⟨fun u hu ↦ hz.1 hu.1, fun b hb ↦ hz.2 fun d hd ↦ ?_⟩
      obtain ⟨u, hu, hdu⟩ := hUcof d hd
      exact hdu.trans (hb hu)
  · right
    push Not at hUcof
    obtain ⟨d₀, hd₀D, hd₀notU⟩ := hUcof
    have hVcof : ∀ d ∈ D, ∃ v ∈ D ∩ V, d ≤ v := by
      intro d hdD
      obtain ⟨w, hwD, hd₀w, hdw⟩ := hdir d₀ hd₀D d hdD
      have hwV : w ∈ V := by
        rcases hsub hwD with hwU | hwV
        · exact False.elim (hd₀notU w ⟨hwD, hwU⟩ hd₀w)
        · exact hwV
      exact ⟨w, ⟨hwD, hwV⟩, hdw⟩
    refine ⟨D ∩ V, Subset.rfl, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv, _⟩ := hVcof d₀ hd₀D
      exact ⟨v, hv⟩
    · intro x hx y hy
      obtain ⟨w, hwD, hxw, hyw⟩ := hdir x hx.1 y hy.1
      obtain ⟨v, hv, hwv⟩ := hVcof w hwD
      exact ⟨v, hv, hxw.trans hwv, hyw.trans hwv⟩
    · intro x hx
      obtain ⟨u, huD, hxu⟩ := hnomax x hx.1
      obtain ⟨v, hv, huv⟩ := hVcof u huD
      exact ⟨v, hv, lt_of_lt_of_le hxu huv⟩
    · intro z hz
      refine ⟨fun v hv ↦ hz.1 hv.1, fun b hb ↦ hz.2 fun d hd ↦ ?_⟩
      obtain ⟨v, hv, hdv⟩ := hVcof d hd
      exact hdv.trans (hb hv)

end DcpoScottHelpers

/-! ### 2. The DCPO `DcpoP1` -/

/-- Elements of $P_1 = (\mathbb{N}^{\mathbb{N}} \times \mathbb{N}) \sqcup B \sqcup \{\top_1\}$. -/
inductive DcpoP1 : Type
  | seq : (ℕ → ℕ) → ℕ → DcpoP1
  | base : PosetB → DcpoP1
  | top : DcpoP1

namespace DcpoP1

/-- Strict order relation `<` on `DcpoP1`: `<₁ ∪ <₂ ∪ <₃ ∪ <₄ ∪ (<₁;<₃)`. -/
def StrictRel (x y : DcpoP1) : Prop :=
  match x, y with
  | top, _ => False
  | _, top => True
  | seq f n, seq g m => f = g ∧ n < m
  | seq f n, base b => ∃ m : ℕ, n ≤ m ∧ b = ⟨f m, m, PosetL.top⟩
  | base _, seq _ _ => False
  | base b₁, base b₂ => b₁ < b₂

private lemma strictRel_irrefl : ∀ x : DcpoP1, ¬ StrictRel x x
  | seq _ _, ⟨_, hlt⟩ => lt_irrefl _ hlt
  | base _, hlt => lt_irrefl _ hlt
  | top, h => h

private lemma strictRel_trans {x y z : DcpoP1} (h₁ : StrictRel x y) (h₂ : StrictRel y z) :
    StrictRel x z := by
  cases x with
  | top => exact False.elim h₁
  | seq f n =>
    cases z with
    | top => trivial
    | seq g m =>
      cases y with
      | top => exact False.elim h₂
      | base _ => exact False.elim h₂
      | seq h k => exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
    | base b =>
      cases y with
      | top => exact False.elim h₂
      | seq h k =>
        obtain ⟨rfl, hnk⟩ := h₁
        obtain ⟨m, hkm, hb⟩ := h₂
        exact ⟨m, hnk.le.trans hkm, hb⟩
      | base b' =>
        obtain ⟨_, _, rfl⟩ := h₁
        exact False.elim (PosetB.not_strictRel_of_top_left rfl h₂)
  | base b₁ =>
    cases z with
    | top => trivial
    | seq _ _ =>
      cases y with
      | top => exact False.elim h₂
      | seq _ _ => exact False.elim h₁
      | base _ => exact False.elim h₂
    | base b₂ =>
      cases y with
      | top => exact False.elim h₂
      | seq _ _ => exact False.elim h₁
      | base b' => exact h₁.trans h₂

instance instPartialOrder : PartialOrder DcpoP1 where
  le x y := x = y ∨ StrictRel x y
  lt := StrictRel
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (strictRel_trans h₁ h₂)
  lt_iff_le_not_ge x _ := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
    · rintro (rfl | hyx)
      · exact strictRel_irrefl _ h
      · exact strictRel_irrefl x (strictRel_trans h hyx)
    · rcases hle with rfl | h
      · exact False.elim (hnot (Or.inl rfl))
      · exact h
  le_antisymm _ _ h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    · rcases h₂ with rfl | h₂
      · rfl
      · exact False.elim (strictRel_irrefl _ (strictRel_trans h₁ h₂))

theorem le_top (x : DcpoP1) : x ≤ top := by
  cases x with
  | top => exact Or.inl rfl
  | seq _ _ => exact Or.inr trivial
  | base _ => exact Or.inr trivial

instance instOrderTop : OrderTop DcpoP1 where
  top := top
  le_top := le_top

@[simp]
theorem base_le_base {b₁ b₂ : PosetB} : base b₁ ≤ base b₂ ↔ b₁ ≤ b₂ := by
  simp only [LE.le, base.injEq]
  rfl

@[simp]
theorem base_lt_base {b₁ b₂ : PosetB} : base b₁ < base b₂ ↔ b₁ < b₂ :=
  Iff.rfl

@[simp]
theorem seq_le_seq {f g : ℕ → ℕ} {n m : ℕ} : seq f n ≤ seq g m ↔ f = g ∧ n ≤ m := by
  constructor
  · rintro (h | ⟨rfl, hlt⟩)
    · cases h; exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, hlt.le⟩
  · rintro ⟨rfl, hnm⟩
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hlt⟩

@[simp]
theorem seq_lt_seq {f g : ℕ → ℕ} {n m : ℕ} : seq f n < seq g m ↔ f = g ∧ n < m :=
  Iff.rfl

@[simp]
theorem seq_le_base {f : ℕ → ℕ} {n : ℕ} {b : PosetB} :
    seq f n ≤ base b ↔ ∃ m : ℕ, n ≤ m ∧ b = ⟨f m, m, PosetL.top⟩ := by
  constructor
  · rintro (h | h)
    · cases h
    · exact h
  · exact Or.inr

@[simp]
theorem not_base_le_seq {b : PosetB} {f : ℕ → ℕ} {n : ℕ} : ¬ (base b ≤ seq f n) := by
  rintro (h | h) <;> cases h

@[simp]
theorem not_top_lt (x : DcpoP1) : ¬ (top < x) :=
  False.elim

/-- Every non-trivial directed subset of `DcpoP1` is either a chain `{(f₀, n) | n ∈ N}` with
infinite `N ⊆ ℕ` and supremum `top`, or is entirely contained in `base '' univ` with supremum
`base ⟨m₀, n₀, ⊤⟩`. -/
theorem directed_no_max_classification {D : Set DcpoP1} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (hnomax : ∀ u ∈ D, ∃ v ∈ D, u < v) :
    (∃ (f₀ : ℕ → ℕ) (N : Set ℕ), N.Infinite ∧ D = (fun n ↦ seq f₀ n) '' N ∧ IsLUB D top) ∨
    (∃ DB : Set PosetB, DB.Nonempty ∧ DirectedOn (· ≤ ·) DB ∧ (∀ u ∈ DB, ∃ v ∈ DB, u < v) ∧
      D = base '' DB ∧ ∃ m₀ n₀ : ℕ, IsLUB D (base ⟨m₀, n₀, PosetL.top⟩)) := by
  have hnot_top : top ∉ D := by
    intro ht
    obtain ⟨v, _, hv⟩ := hnomax top ht
    exact not_top_lt v hv
  have hnot_maxB : ∀ m n : ℕ, base ⟨m, n, PosetL.top⟩ ∉ D := by
    intro m n hmem
    obtain ⟨v, hvD, hlt⟩ := hnomax _ hmem
    cases v with
    | top => exact hnot_top hvD
    | seq _ _ => exact not_base_le_seq hlt.le
    | base b => exact PosetB.not_strictRel_of_top_left rfl hlt
  by_cases hseq : ∃ f₀ n₀, seq f₀ n₀ ∈ D
  · left
    obtain ⟨f₀, n₀, hf₀D⟩ := hseq
    have hall : ∀ u ∈ D, ∃ n : ℕ, u = seq f₀ n := by
      intro u huD
      obtain ⟨w, hwD, h₁, h₂⟩ := hdir (seq f₀ n₀) hf₀D u huD
      cases w with
      | top => exact False.elim (hnot_top hwD)
      | base b =>
        obtain ⟨m, _, rfl⟩ := seq_le_base.mp h₁
        exact False.elim (hnot_maxB _ _ hwD)
      | seq g m =>
        obtain ⟨rfl, _⟩ := seq_le_seq.mp h₁
        cases u with
        | top => exact False.elim (hnot_top huD)
        | base _ => exact False.elim (not_base_le_seq h₂)
        | seq f n =>
          obtain ⟨rfl, _⟩ := seq_le_seq.mp h₂
          exact ⟨n, rfl⟩
    let N : Set ℕ := {n : ℕ | seq f₀ n ∈ D}
    have hDeq : D = (fun n ↦ seq f₀ n) '' N := by
      ext u
      simp only [mem_image, N, mem_ofPred_eq]
      constructor
      · intro hu
        obtain ⟨n, rfl⟩ := hall u hu
        exact ⟨n, hu, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact hn
    have hNub : ∀ k : ℕ, ∃ n ∈ N, k ≤ n := by
      intro k
      induction k with
      | zero => exact ⟨n₀, hf₀D, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨n, hnN, hkn⟩ := ih
        obtain ⟨v, hvD, hlt⟩ := hnomax (seq f₀ n) hnN
        obtain ⟨m, rfl⟩ := hall v hvD
        obtain ⟨_, hnm⟩ := seq_lt_seq.mp hlt
        exact ⟨m, hvD, by omega⟩
    have hNinf : N.Infinite := by
      apply Set.infinite_of_not_bddAbove
      intro ⟨B, hB⟩
      obtain ⟨n, hnN, hBn⟩ := hNub (B + 1)
      have := hB hnN
      omega
    have hlub : IsLUB D top := by
      refine ⟨fun u _ ↦ le_top u, fun b hb ↦ ?_⟩
      cases b with
      | top => exact le_rfl
      | seq g M =>
        obtain ⟨n, hnN, hMn⟩ := hNub (M + 1)
        obtain ⟨_, hle⟩ := seq_le_seq.mp (hb hnN)
        omega
      | base b₀ =>
        obtain ⟨n, hnN, hbn⟩ := hNub (b₀.snd + 1)
        obtain ⟨m, hnm, rfl⟩ := seq_le_base.mp (hb hnN)
        dsimp at hbn
        omega
    exact ⟨f₀, N, hNinf, hDeq, hlub⟩
  · right
    push Not at hseq
    have hall : ∀ u ∈ D, ∃ b : PosetB, u = base b := by
      intro u huD
      cases u with
      | top => exact False.elim (hnot_top huD)
      | seq f n => exact False.elim (hseq f n huD)
      | base b => exact ⟨b, rfl⟩
    let DB : Set PosetB := {b : PosetB | base b ∈ D}
    have hDBne : DB.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      obtain ⟨b, rfl⟩ := hall u hu
      exact ⟨b, hu⟩
    have hDBdir : DirectedOn (· ≤ ·) DB := by
      intro b₁ hb₁ b₂ hb₂
      obtain ⟨w, hwD, h₁, h₂⟩ := hdir (base b₁) hb₁ (base b₂) hb₂
      obtain ⟨b₃, rfl⟩ := hall w hwD
      exact ⟨b₃, hwD, base_le_base.mp h₁, base_le_base.mp h₂⟩
    have hDBnomax : ∀ b ∈ DB, ∃ b' ∈ DB, b < b' := by
      intro b hb
      obtain ⟨w, hwD, hlt⟩ := hnomax (base b) hb
      obtain ⟨b', rfl⟩ := hall w hwD
      exact ⟨b', hwD, base_lt_base.mp hlt⟩
    have hDeq : D = base '' DB := by
      ext u
      simp only [mem_image, DB, mem_ofPred_eq]
      constructor
      · intro hu
        obtain ⟨b, rfl⟩ := hall u hu
        exact ⟨b, hu, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb
    obtain ⟨m₀, n₀, _, _, _, _, hlubB⟩ :=
      PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
    have hlub : IsLUB D (base ⟨m₀, n₀, PosetL.top⟩) := by
      refine ⟨fun u hu ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨b, rfl⟩ := hall u hu
        exact base_le_base.mpr (hlubB.1 hu)
      · cases y with
        | top => exact le_top _
        | seq f n =>
          obtain ⟨b₀, hb₀⟩ := hDBne
          exact False.elim (not_base_le_seq (hy hb₀))
        | base b =>
          exact base_le_base.mpr (hlubB.2 fun d hd ↦ base_le_base.mp (hy hd))
    exact ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlub⟩

/-- `DcpoP1` is a directed-complete partial order. -/
instance instIsDirectedComplete : Order.IsDirectedComplete DcpoP1 :=
  isDirectedComplete_of_no_max fun _ hne hdir hnomax ↦ by
    rcases directed_no_max_classification hne hdir hnomax with
      ⟨_, _, _, _, hlub⟩ | ⟨_, _, _, _, _, m₀, n₀, hlub⟩
    · exact ⟨top, hlub⟩
    · exact ⟨base ⟨m₀, n₀, PosetL.top⟩, hlub⟩

end DcpoP1

/-! ### 3. The DCPO `DcpoP2` -/

/-- Explicit bijection $\phi : \mathbb{N} \simeq \{(a, b) \in \mathbb{N}^2 \mid a < b\}$, mapping
`n : ℕ` via `Nat.unpair n = (a, d)` to `(a, a + d + 1)`. -/
def orderedNatPairEquiv : ℕ ≃ OrderedNatPair where
  toFun n := ⟨(Nat.unpair n).1, (Nat.unpair n).1 + (Nat.unpair n).2 + 1, by omega⟩
  invFun p := Nat.pair p.fst (p.snd - p.fst - 1)
  left_inv n := by
    dsimp
    have : (Nat.unpair n).1 + (Nat.unpair n).2 + 1 - (Nat.unpair n).1 - 1 = (Nat.unpair n).2 := by
      omega
    rw [this, Nat.pair_unpair]
  right_inv p := by
    rcases p with ⟨a, b, hlt⟩
    ext <;> simp [Nat.unpair_pair]; omega

/-- For each `n : ℕ`, `eSet n = iPair (orderedNatPairEquiv n)` (`E_n = i(φ(n))`). -/
def eSet (n : ℕ) : Set ℕ :=
  iPair (orderedNatPairEquiv n)

theorem eSet_def (n : ℕ) : eSet n = iPair (orderedNatPairEquiv n) :=
  rfl

/-- Every `eSet n` is nonempty. -/
theorem eSet_nonempty (n : ℕ) : (eSet n).Nonempty :=
  ⟨fWord (orderedNatPairEquiv n) (PosetWord.single 0), fWord_mem_iPair _ _⟩

/-- Distinct indices `m ≠ n` give disjoint subsets `eSet m` and `eSet n`. -/
theorem eSet_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (eSet m) (eSet n) :=
  iPair_disjoint fun heq ↦ h (orderedNatPairEquiv.injective heq)

/-- Choice space $X = \{f : \mathbb{N} \to \mathbb{N} \mid \forall n,\; f(n) \in E_n\}$. -/
@[ext]
structure SpaceX where
  /-- Underlying function `ℕ → ℕ`. -/
  toFun : ℕ → ℕ
  /-- Membership invariant `∀ n, toFun n ∈ eSet n`. -/
  mem_eSet : ∀ n : ℕ, toFun n ∈ eSet n

/-- Elements of $P_2 = ((X \times \mathbb{N}) \times \mathbb{N}) \sqcup B \sqcup \{\top_2\}$. -/
inductive DcpoP2 : Type
  | seq : SpaceX → ℕ → ℕ → DcpoP2
  | base : PosetB → DcpoP2
  | top : DcpoP2

namespace DcpoP2

/-- Strict order relation `<` on `DcpoP2`: `<₁ ∪ <₂ ∪ <₃ ∪ <₄ ∪ (<₁;<₃)`. -/
def StrictRel (x y : DcpoP2) : Prop :=
  match x, y with
  | top, _ => False
  | _, top => True
  | seq f n k, seq g m p => f = g ∧ k = p ∧ n < m
  | seq f n k, base b => ∃ m : ℕ, n ≤ m ∧ b = ⟨f.toFun m, k, PosetL.top⟩
  | base _, seq _ _ _ => False
  | base b₁, base b₂ => b₁ < b₂

private lemma strictRel_irrefl : ∀ x : DcpoP2, ¬ StrictRel x x
  | seq _ _ _, ⟨_, _, hlt⟩ => lt_irrefl _ hlt
  | base _, hlt => lt_irrefl _ hlt
  | top, h => h

private lemma strictRel_trans {x y z : DcpoP2} (h₁ : StrictRel x y) (h₂ : StrictRel y z) :
    StrictRel x z := by
  cases x with
  | top => exact False.elim h₁
  | seq f n k =>
    cases z with
    | top => trivial
    | seq g m p =>
      cases y with
      | top => exact False.elim h₂
      | base _ => exact False.elim h₂
      | seq h r q => exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
    | base b =>
      cases y with
      | top => exact False.elim h₂
      | seq h r q =>
        obtain ⟨rfl, rfl, hnr⟩ := h₁
        obtain ⟨m, hrm, hb⟩ := h₂
        exact ⟨m, hnr.le.trans hrm, hb⟩
      | base b' =>
        obtain ⟨_, _, rfl⟩ := h₁
        exact False.elim (PosetB.not_strictRel_of_top_left rfl h₂)
  | base b₁ =>
    cases z with
    | top => trivial
    | seq _ _ _ =>
      cases y with
      | top => exact False.elim h₂
      | seq _ _ _ => exact False.elim h₁
      | base _ => exact False.elim h₂
    | base b₂ =>
      cases y with
      | top => exact False.elim h₂
      | seq _ _ _ => exact False.elim h₁
      | base b' => exact h₁.trans h₂

instance instPartialOrder : PartialOrder DcpoP2 where
  le x y := x = y ∨ StrictRel x y
  lt := StrictRel
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (strictRel_trans h₁ h₂)
  lt_iff_le_not_ge x _ := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
    · rintro (rfl | hyx)
      · exact strictRel_irrefl _ h
      · exact strictRel_irrefl x (strictRel_trans h hyx)
    · rcases hle with rfl | h
      · exact False.elim (hnot (Or.inl rfl))
      · exact h
  le_antisymm _ _ h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    · rcases h₂ with rfl | h₂
      · rfl
      · exact False.elim (strictRel_irrefl _ (strictRel_trans h₁ h₂))

theorem le_top (x : DcpoP2) : x ≤ top := by
  cases x with
  | top => exact Or.inl rfl
  | seq _ _ _ => exact Or.inr trivial
  | base _ => exact Or.inr trivial

instance instOrderTop : OrderTop DcpoP2 where
  top := top
  le_top := le_top

@[simp]
theorem base_le_base {b₁ b₂ : PosetB} : base b₁ ≤ base b₂ ↔ b₁ ≤ b₂ := by
  simp only [LE.le, base.injEq]
  rfl

@[simp]
theorem base_lt_base {b₁ b₂ : PosetB} : base b₁ < base b₂ ↔ b₁ < b₂ :=
  Iff.rfl

@[simp]
theorem seq_le_seq {f g : SpaceX} {n m k p : ℕ} :
    seq f n k ≤ seq g m p ↔ f = g ∧ k = p ∧ n ≤ m := by
  constructor
  · rintro (h | ⟨rfl, rfl, hlt⟩)
    · cases h; exact ⟨rfl, rfl, le_rfl⟩
    · exact ⟨rfl, rfl, hlt.le⟩
  · rintro ⟨rfl, rfl, hnm⟩
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl, hlt⟩

@[simp]
theorem seq_lt_seq {f g : SpaceX} {n m k p : ℕ} :
    seq f n k < seq g m p ↔ f = g ∧ k = p ∧ n < m :=
  Iff.rfl

@[simp]
theorem seq_le_base {f : SpaceX} {n k : ℕ} {b : PosetB} :
    seq f n k ≤ base b ↔ ∃ m : ℕ, n ≤ m ∧ b = ⟨f.toFun m, k, PosetL.top⟩ := by
  constructor
  · rintro (h | h)
    · cases h
    · exact h
  · exact Or.inr

@[simp]
theorem not_base_le_seq {b : PosetB} {f : SpaceX} {n k : ℕ} : ¬ (base b ≤ seq f n k) := by
  rintro (h | h) <;> cases h

@[simp]
theorem not_top_lt (x : DcpoP2) : ¬ (top < x) :=
  False.elim

/-- Every non-trivial directed subset of `DcpoP2` is either a chain `{(f₀, n, k₀) | n ∈ N}` with
infinite `N ⊆ ℕ` and supremum `top`, or is entirely contained in `base '' univ` with supremum
`base ⟨m₀, n₀, ⊤⟩`. -/
theorem directed_no_max_classification {D : Set DcpoP2} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (hnomax : ∀ u ∈ D, ∃ v ∈ D, u < v) :
    (∃ (f₀ : SpaceX) (k₀ : ℕ) (N : Set ℕ), N.Infinite ∧
      D = (fun n ↦ seq f₀ n k₀) '' N ∧ IsLUB D top) ∨
    (∃ DB : Set PosetB, DB.Nonempty ∧ DirectedOn (· ≤ ·) DB ∧ (∀ u ∈ DB, ∃ v ∈ DB, u < v) ∧
      D = base '' DB ∧ ∃ m₀ n₀ : ℕ, IsLUB D (base ⟨m₀, n₀, PosetL.top⟩)) := by
  have hnot_top : top ∉ D := by
    intro ht
    obtain ⟨v, _, hv⟩ := hnomax top ht
    exact not_top_lt v hv
  have hnot_maxB : ∀ m n : ℕ, base ⟨m, n, PosetL.top⟩ ∉ D := by
    intro m n hmem
    obtain ⟨v, hvD, hlt⟩ := hnomax _ hmem
    cases v with
    | top => exact hnot_top hvD
    | seq _ _ _ => exact not_base_le_seq hlt.le
    | base b => exact PosetB.not_strictRel_of_top_left rfl hlt
  by_cases hseq : ∃ f₀ n₀ k₀, seq f₀ n₀ k₀ ∈ D
  · left
    obtain ⟨f₀, n₀, k₀, hf₀D⟩ := hseq
    have hall : ∀ u ∈ D, ∃ n : ℕ, u = seq f₀ n k₀ := by
      intro u huD
      obtain ⟨w, hwD, h₁, h₂⟩ := hdir (seq f₀ n₀ k₀) hf₀D u huD
      cases w with
      | top => exact False.elim (hnot_top hwD)
      | base b =>
        obtain ⟨m, _, rfl⟩ := seq_le_base.mp h₁
        exact False.elim (hnot_maxB _ _ hwD)
      | seq g m p =>
        obtain ⟨rfl, rfl, _⟩ := seq_le_seq.mp h₁
        cases u with
        | top => exact False.elim (hnot_top huD)
        | base _ => exact False.elim (not_base_le_seq h₂)
        | seq f n k =>
          obtain ⟨rfl, rfl, _⟩ := seq_le_seq.mp h₂
          exact ⟨n, rfl⟩
    let N : Set ℕ := {n : ℕ | seq f₀ n k₀ ∈ D}
    have hDeq : D = (fun n ↦ seq f₀ n k₀) '' N := by
      ext u
      simp only [mem_image, N, mem_ofPred_eq]
      constructor
      · intro hu
        obtain ⟨n, rfl⟩ := hall u hu
        exact ⟨n, hu, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact hn
    have hNub : ∀ r : ℕ, ∃ n ∈ N, r ≤ n := by
      intro r
      induction r with
      | zero => exact ⟨n₀, hf₀D, Nat.zero_le _⟩
      | succ r ih =>
        obtain ⟨n, hnN, hrn⟩ := ih
        obtain ⟨v, hvD, hlt⟩ := hnomax (seq f₀ n k₀) hnN
        obtain ⟨m, rfl⟩ := hall v hvD
        obtain ⟨_, _, hnm⟩ := seq_lt_seq.mp hlt
        exact ⟨m, hvD, by omega⟩
    have hNinf : N.Infinite := by
      apply Set.infinite_of_not_bddAbove
      intro ⟨B, hB⟩
      obtain ⟨n, hnN, hBn⟩ := hNub (B + 1)
      have := hB hnN
      omega
    have hlub : IsLUB D top := by
      refine ⟨fun u _ ↦ le_top u, fun b hb ↦ ?_⟩
      cases b with
      | top => exact le_rfl
      | seq g M p =>
        obtain ⟨n, hnN, hMn⟩ := hNub (M + 1)
        obtain ⟨_, _, hle⟩ := seq_le_seq.mp (hb hnN)
        omega
      | base b₀ =>
        have hinj : Function.Injective f₀.toFun := by
          intro m₁ m₂ heq
          by_contra hne_m
          exact (Set.disjoint_left.mp (eSet_disjoint hne_m)) (f₀.mem_eSet m₁)
            (heq ▸ f₀.mem_eSet m₂)
        obtain ⟨n₁, hn₁N, _⟩ := hNub 0
        obtain ⟨m₁, hn₁m₁, hb₁⟩ := seq_le_base.mp (hb hn₁N)
        obtain ⟨n₂, hn₂N, hlt_m₁⟩ := hNub (m₁ + 1)
        obtain ⟨m₂, hn₂m₂, hb₂⟩ := seq_le_base.mp (hb hn₂N)
        have hfeq : f₀.toFun m₁ = f₀.toFun m₂ := congrArg PosetB.fst (hb₁.symm.trans hb₂)
        have hm_eq : m₁ = m₂ := hinj hfeq
        omega
    exact ⟨f₀, k₀, N, hNinf, hDeq, hlub⟩
  · right
    push Not at hseq
    have hall : ∀ u ∈ D, ∃ b : PosetB, u = base b := by
      intro u huD
      cases u with
      | top => exact False.elim (hnot_top huD)
      | seq f n k => exact False.elim (hseq f n k huD)
      | base b => exact ⟨b, rfl⟩
    let DB : Set PosetB := {b : PosetB | base b ∈ D}
    have hDBne : DB.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      obtain ⟨b, rfl⟩ := hall u hu
      exact ⟨b, hu⟩
    have hDBdir : DirectedOn (· ≤ ·) DB := by
      intro b₁ hb₁ b₂ hb₂
      obtain ⟨w, hwD, h₁, h₂⟩ := hdir (base b₁) hb₁ (base b₂) hb₂
      obtain ⟨b₃, rfl⟩ := hall w hwD
      exact ⟨b₃, hwD, base_le_base.mp h₁, base_le_base.mp h₂⟩
    have hDBnomax : ∀ b ∈ DB, ∃ b' ∈ DB, b < b' := by
      intro b hb
      obtain ⟨w, hwD, hlt⟩ := hnomax (base b) hb
      obtain ⟨b', rfl⟩ := hall w hwD
      exact ⟨b', hwD, base_lt_base.mp hlt⟩
    have hDeq : D = base '' DB := by
      ext u
      simp only [mem_image, DB, mem_ofPred_eq]
      constructor
      · intro hu
        obtain ⟨b, rfl⟩ := hall u hu
        exact ⟨b, hu, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb
    obtain ⟨m₀, n₀, _, _, _, _, hlubB⟩ :=
      PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
    have hlub : IsLUB D (base ⟨m₀, n₀, PosetL.top⟩) := by
      refine ⟨fun u hu ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨b, rfl⟩ := hall u hu
        exact base_le_base.mpr (hlubB.1 hu)
      · cases y with
        | top => exact le_top _
        | seq f n k =>
          obtain ⟨b₀, hb₀⟩ := hDBne
          exact False.elim (not_base_le_seq (hy hb₀))
        | base b =>
          exact base_le_base.mpr (hlubB.2 fun d hd ↦ base_le_base.mp (hy hd))
    exact ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlub⟩

/-- `DcpoP2` is a directed-complete partial order. -/
instance instIsDirectedComplete : Order.IsDirectedComplete DcpoP2 :=
  isDirectedComplete_of_no_max fun _ hne hdir hnomax ↦ by
    rcases directed_no_max_classification hne hdir hnomax with
      ⟨_, _, _, _, _, hlub⟩ | ⟨_, _, _, _, _, m₀, n₀, hlub⟩
    · exact ⟨top, hlub⟩
    · exact ⟨base ⟨m₀, n₀, PosetL.top⟩, hlub⟩

end DcpoP2

end Papers.arxiv_2408_08587
