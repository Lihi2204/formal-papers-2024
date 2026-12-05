module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.StoneExtensions
public import Papers.arxiv_2404_13480.UltrafilterFrame
public import Papers.arxiv_2404_13480.Subvarieties

import Mathlib.Order.Zorn

/-!
# Stone-Space Characterizations and Relational Correspondences for Subvarieties

This module formalizes the Stone-space characterization of pseudo-subordination algebras and the
relational correspondence theorems on expanded Stone spaces:

1. **Dual spaces of pseudo-subordination algebras**: characterizes $0 \rightarrowtriangle a = 1$
   via nonemptiness of middle sets in $T_A$, proves the Zorn filter-extension theorem in the right
   argument of $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F})$, characterizes
   $\mathsf{PSB}$ via singleton witnesses in $T_A$, and recovers $T_A$ from the induced ternary
   subordination relation $S(x, y, z) \iff T_A(x, \{y\}, z)$.
2. **Correspondences on expanded Stone spaces**: proves the Zorn filter-extension theorem in the
   left argument of $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F})$ and establishes the five
   first- and second-order correspondence equivalences `(A4)`–`(A8)` on $\mathsf{Es}(\mathfrak{A})$.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalAlgebra.exists_ultrafilterRel_basicSet_of_condi_notMem`,
  `ConditionalAlgebra.bot_condi_eq_top_iff_not_ultrafilterRel_empty`,
  `ConditionalAlgebra.bot_condi_eq_top_iff_ultrafilterRel_nonempty`,
  `ConditionalAlgebra.exists_mem_closedOfPFilter_conseqFilter_le`,
  `ConditionalAlgebra.inf_condi_le_sup_condi_of_ultrafilterRel_singleton`,
  `ConditionalAlgebra.inf_condi_le_sup_condi_iff_ultrafilterRel_singleton`,
  `isPseudoSubordinationAlgebra_iff_ultrafilterRel_singleton`,
  `ConditionalAlgebra.subordinationRel`,
  `ConditionalAlgebra.ultrafilterRel_iff_exists_subordinationRel`
- `ConditionalAlgebra.exists_mem_closedOfPFilter_left_conseqFilter_le`,
  `ConditionalAlgebra.condi_le_condi_self_iff_ultrafilterRel`,
  `ConditionalAlgebra.inf_condi_le_iff_ultrafilterRel`,
  `ConditionalAlgebra.condi_le_compl_condi_compl_iff_ultrafilterRel`,
  `ConditionalAlgebra.compl_condi_le_condi_compl_condi_iff_ultrafilterRel`,
  `ConditionalAlgebra.top_condi_compl_sup_inf_condi_le_iff_ultrafilterRel`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Subsections 9.1 and 9.2 (lines 1484–1676):

- Section 9.1, Lemma 9.1 (`\label{lem:T-middle-non-empty}`, lines 1491–1500):
  `ConditionalAlgebra.bot_condi_eq_top_iff_not_ultrafilterRel_empty`,
  `ConditionalAlgebra.bot_condi_eq_top_iff_ultrafilterRel_nonempty`.
- Lemma 9.2 (`\label{lem:fundamental}`, lines 1503–1532):
  `ConditionalAlgebra.exists_mem_closedOfPFilter_conseqFilter_le`.
- Lemma 9.3 (`\label{cond C3*}`, lines 1533–1540):
  `ConditionalAlgebra.inf_condi_le_sup_condi_of_ultrafilterRel_singleton`,
  `ConditionalAlgebra.inf_condi_le_sup_condi_iff_ultrafilterRel_singleton`.
- Theorem 9.4 and subordination relation $S$ (lines 1544–1564):
  `isPseudoSubordinationAlgebra_iff_ultrafilterRel_singleton`,
  `ConditionalAlgebra.subordinationRel`,
  `ConditionalAlgebra.ultrafilterRel_iff_exists_subordinationRel`.
- Section 9.2, Lemma 9.5 (`\label{lem:fundamental2}`, lines 1568–1595):
  `ConditionalAlgebra.exists_mem_closedOfPFilter_left_conseqFilter_le`.
- Theorem 9.6 (`\label{th:correspondences-for-CAs}`, lines 1609–1675):
  `ConditionalAlgebra.condi_le_condi_self_iff_ultrafilterRel` (`(A4)`),
  `ConditionalAlgebra.inf_condi_le_iff_ultrafilterRel` (`(A5)`),
  `ConditionalAlgebra.condi_le_compl_condi_compl_iff_ultrafilterRel`
  (`(A6)`),
  `ConditionalAlgebra.compl_condi_le_condi_compl_condi_iff_ultrafilterRel`
  (`(A7)`),
  `ConditionalAlgebra.top_condi_compl_sup_inf_condi_le_iff_ultrafilterRel`
  (`(A8)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Dual spaces of pseudo-subordination algebras -/

namespace ConditionalAlgebra

section PseudoSubordinationDuality

variable {A : Type*} [ConditionalAlgebra A]

/-- Principal-filter separation for `ultrafilterRel`: `a ▷ b ∉ u` holds if and only if there exists
`v : StoneSpectrum A` with `ultrafilterRel A u (StoneSpectrum.basicSet a) v` and `b ∉ v`. -/
theorem exists_ultrafilterRel_basicSet_of_condi_notMem {u : StoneSpectrum A} {a b : A} :
    a ▷ b ∉ u ↔
      ∃ v : StoneSpectrum A, ultrafilterRel A u (StoneSpectrum.basicSet a) v ∧ b ∉ v := by
  rw [condi_notMem_ultrafilter_iff]
  refine ⟨fun ⟨F, v, haF, hrel, hbv⟩ ↦
      ⟨v, ultrafilterRel_mono_closed (StoneSpectrum.isClosed_basicSet a)
        (closedOfPFilter_subset_basicSet_iff.mpr haF) hrel, hbv⟩,
    fun ⟨v, hrel, hbv⟩ ↦ ?_⟩
  rw [← closedOfPFilter_principal a] at hrel
  exact ⟨Order.PFilter.principal a, v, Order.PFilter.mem_principal.mpr le_rfl, hrel, hbv⟩

/-- On any conditional algebra `A`, `∀ a, ⊥ ▷ a = ⊤` holds if and only if `ultrafilterRel A`
never relates any pair of ultrafilters across the empty middle set. -/
theorem bot_condi_eq_top_iff_not_ultrafilterRel_empty :
    (∀ a : A, (⊥ : A) ▷ a = ⊤) ↔ ∀ u v : StoneSpectrum A, ¬ ultrafilterRel A u ∅ v := by
  refine ⟨fun hc1 u v hrel ↦ ?_, fun hne a ↦ ?_⟩
  · rw [← closedOfPFilter_top, ultrafilterRel_closedOfPFilter_iff] at hrel
    have hbot : (⊥ : A) ∈ conseqFilter u.toPFilter ⊤ :=
      ⟨⊥, Order.PFilter.mem_top ⊥, show (⊥ : A) ▷ ⊥ ∈ u by rw [hc1 ⊥]; exact u.top_mem⟩
    exact v.bot_notMem (hrel hbot)
  · apply StoneSpectrum.basicSet_injective
    rw [StoneSpectrum.basicSet_top]
    ext u
    simp only [StoneSpectrum.mem_basicSet, Set.mem_univ, iff_true]
    by_contra hnot
    obtain ⟨v, hrel, -⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    rw [StoneSpectrum.basicSet_bot] at hrel
    exact hne u v hrel

/-- On any conditional algebra `A`, `∀ a, ⊥ ▷ a = ⊤` holds if and only if every middle set
occurring in `ultrafilterRel A` is nonempty. -/
theorem bot_condi_eq_top_iff_ultrafilterRel_nonempty :
    (∀ a : A, (⊥ : A) ▷ a = ⊤) ↔
      ∀ (u v : StoneSpectrum A) (Y : Set (StoneSpectrum A)),
        ultrafilterRel A u Y v → Y.Nonempty := by
  rw [bot_condi_eq_top_iff_not_ultrafilterRel_empty]
  refine ⟨fun h u v Y hrel ↦ Set.nonempty_iff_ne_empty.mpr fun hY ↦ h u v (hY ▸ hrel),
    fun h u v hrel ↦ Set.not_nonempty_empty (h u v ∅ hrel)⟩

/-- Right filter-to-ultrafilter extension: when `A` satisfies
`∀ a b c, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c`, for any proper filter `F ≠ ⊤`, filter `H`, and
ultrafilter `u` with `conseqFilter H F ≤ u.toPFilter`, there exists `v ∈ closedOfPFilter F`
such that `conseqFilter H v.toPFilter ≤ u.toPFilter`. -/
theorem exists_mem_closedOfPFilter_conseqFilter_le
    (hc3 : ∀ a b c : A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c) {F H : Order.PFilter A} (hF : F ≠ ⊤)
    {u : StoneSpectrum A} (hle : conseqFilter H F ≤ u.toPFilter) :
    ∃ v ∈ closedOfPFilter F, conseqFilter H v.toPFilter ≤ u.toPFilter := by
  have hzorn : ∃ G : Order.PFilter A, F ≤ G ∧
      Maximal (fun K : Order.PFilter A ↦ conseqFilter H K ≤ u.toPFilter) G := by
    refine zorn_le_nonempty₀ {K : Order.PFilter A | conseqFilter H K ≤ u.toPFilter} ?_ F hle
    intro c hc hchain G₀ hG₀
    refine ⟨Order.PFilter.chainUnion hchain ⟨G₀, hG₀⟩, fun b ⟨a, ha, hab⟩ ↦ ?_,
      fun G hG a ha ↦ (Order.PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mpr ⟨G, hG, ha⟩⟩
    obtain ⟨G, hG, haG⟩ := (Order.PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mp ha
    exact hc hG ⟨a, haG, hab⟩
  obtain ⟨G, hFG, hmax⟩ := hzorn
  by_cases hGtop : G = ⊤
  · obtain ⟨v, hv⟩ := closedOfPFilter_nonempty_of_ne_top hF
    exact ⟨v, hv, (conseqFilter_mono_right (hGtop ▸ le_top)).trans hmax.prop⟩
  · have hult : G.IsUltrafilter := by
      refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr fun hbot ↦
          hGtop (eq_top_iff.mpr fun x _ ↦ G.mem_of_le bot_le hbot), fun a ↦ ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hac⟩ := hcon
      have hna : ¬ conseqFilter H (G ⊔ Order.PFilter.principal a) ≤ u.toPFilter := fun hle' ↦
        ha (hmax.le_of_ge hle' le_sup_left
          ((le_sup_right : Order.PFilter.principal a ≤ _) (Order.PFilter.mem_principal.mpr le_rfl)))
      have hnac : ¬ conseqFilter H (G ⊔ Order.PFilter.principal aᶜ) ≤ u.toPFilter := fun hle' ↦
        hac (hmax.le_of_ge hle' le_sup_left
          ((le_sup_right : Order.PFilter.principal aᶜ ≤ _)
            (Order.PFilter.mem_principal.mpr le_rfl)))
      have hex₁ : ∃ x₁ ∈ conseqFilter H (G ⊔ Order.PFilter.principal a), x₁ ∉ u := by
        by_contra hno; push Not at hno; exact hna fun x hx ↦ hno x hx
      have hex₂ : ∃ x₂ ∈ conseqFilter H (G ⊔ Order.PFilter.principal aᶜ), x₂ ∉ u := by
        by_contra hno; push Not at hno; exact hnac fun x hx ↦ hno x hx
      obtain ⟨x₁, ⟨z₁, hz₁, hzx₁⟩, hx₁u⟩ := hex₁
      obtain ⟨x₂, ⟨z₂, hz₂, hzx₂⟩, hx₂u⟩ := hex₂
      obtain ⟨y₁, hy₁G, hy₁z⟩ := pfilter_mem_sup_principal_bool.mp hz₁
      obtain ⟨y₂, hy₂G, hy₂z⟩ := pfilter_mem_sup_principal_bool.mp hz₂
      let y : A := y₁ ⊓ y₂
      let x : A := x₁ ⊔ x₂
      have hyG : y ∈ G := G.inf_mem hy₁G hy₂G
      have hxu : x ∉ u := fun hmem ↦ (u.sup_mem_iff.mp hmem).elim hx₁u hx₂u
      have h₁ : (y ⊓ a) ▷ x ∈ H := H.mem_of_le
        (condi_le_condi ((inf_le_inf_right a inf_le_left).trans hy₁z) le_sup_left) hzx₁
      have h₂ : (y ⊓ aᶜ) ▷ x ∈ H := H.mem_of_le
        (condi_le_condi ((inf_le_inf_right aᶜ inf_le_right).trans hy₂z) le_sup_right) hzx₂
      have hyx : y ▷ x ∈ H := by
        have hsup : (y ⊓ a) ⊔ (y ⊓ aᶜ) = y := by
          rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        exact H.mem_of_le ((hc3 (y ⊓ a) (y ⊓ aᶜ) x).trans_eq (by rw [hsup])) (H.inf_mem h₁ h₂)
      exact hxu (hmax.prop ⟨y, hyG, hyx⟩)
    exact ⟨⟨G, hult.isPrime⟩, hFG, hmax.prop⟩

/-- If every nonempty middle set in `ultrafilterRel A u Y v` admits a singleton witness `w ∈ Y`
with `ultrafilterRel A u {w} v`, then `A` satisfies `(a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c`. -/
theorem inf_condi_le_sup_condi_of_ultrafilterRel_singleton
    (h : ∀ (u v : StoneSpectrum A) (Y : Set (StoneSpectrum A)),
      Y.Nonempty → ultrafilterRel A u Y v → ∃ w ∈ Y, ultrafilterRel A u {w} v)
    (a b c : A) : (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c := by
  by_cases hab : a ⊔ b = ⊥
  · obtain ⟨rfl, rfl⟩ := sup_eq_bot_iff.mp hab
    simp
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hu
    rw [StoneSpectrum.basicSet_inf] at hu
    obtain ⟨hac, hbc⟩ := hu
    rw [StoneSpectrum.mem_basicSet] at hac hbc ⊢
    by_contra hnot
    obtain ⟨v, hrel, hcv⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    have hne : (StoneSpectrum.basicSet (a ⊔ b)).Nonempty := by
      rw [← closedOfPFilter_principal]
      refine closedOfPFilter_nonempty_of_ne_top fun htop ↦ hab (le_bot_iff.mp ?_)
      exact Order.PFilter.mem_principal.mp (htop.symm ▸ Order.PFilter.mem_top (⊥ : A))
    obtain ⟨w, hwab, hwrel⟩ := h u v (StoneSpectrum.basicSet (a ⊔ b)) hne hrel
    rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff] at hwrel
    rcases w.sup_mem_iff.mp hwab with haw | hbw
    · exact hcv (hwrel ⟨a, haw, hac⟩)
    · exact hcv (hwrel ⟨b, hbw, hbc⟩)

/-- Equivalence between `(a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c` on `A` and singleton witnessing for
nonempty middle sets in `ultrafilterRel A`. -/
theorem inf_condi_le_sup_condi_iff_ultrafilterRel_singleton :
    (∀ a b c : A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c) ↔
      ∀ (u v : StoneSpectrum A) (Y : Set (StoneSpectrum A)),
        Y.Nonempty → ultrafilterRel A u Y v → ∃ w ∈ Y, ultrafilterRel A u {w} v := by
  refine ⟨?_, inf_condi_le_sup_condi_of_ultrafilterRel_singleton⟩
  rintro hc3 u v Y hYne ⟨F, rfl, hle⟩
  obtain ⟨w, hwF, hwle⟩ := exists_mem_closedOfPFilter_conseqFilter_le hc3
    (closedOfPFilter_nonempty_iff.mp hYne) hle
  refine ⟨w, hwF, ?_⟩
  rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff]
  exact hwle

end PseudoSubordinationDuality

end ConditionalAlgebra

/-- Relational characterization of pseudo-subordination algebras: `A` is a pseudo-subordination
algebra if and only if whenever `ultrafilterRel A u Y v` holds on `StoneSpectrum A`, there exists
`w ∈ Y` such that `ultrafilterRel A u {w} v`. -/
theorem isPseudoSubordinationAlgebra_iff_ultrafilterRel_singleton {A : Type*}
    [ConditionalAlgebra A] :
    IsPseudoSubordinationAlgebra A ↔
      ∀ (u v : StoneSpectrum A) (Y : Set (StoneSpectrum A)),
        ConditionalAlgebra.ultrafilterRel A u Y v →
          ∃ w ∈ Y, ConditionalAlgebra.ultrafilterRel A u {w} v := by
  refine ⟨fun h u v Y hrel ↦ ?_, fun h ↦ ?_⟩
  · have hYne : Y.Nonempty :=
      ConditionalAlgebra.bot_condi_eq_top_iff_ultrafilterRel_nonempty.mp h.bot_condi u v Y hrel
    exact ConditionalAlgebra.inf_condi_le_sup_condi_iff_ultrafilterRel_singleton.mp
      h.inf_condi_le_sup_condi u v Y hYne hrel
  · exact
      { bot_condi := ConditionalAlgebra.bot_condi_eq_top_iff_ultrafilterRel_nonempty.mpr
          fun u v Y hrel ↦ let ⟨w, hwY, _⟩ := h u v Y hrel; ⟨w, hwY⟩
        inf_condi_le_sup_condi :=
          ConditionalAlgebra.inf_condi_le_sup_condi_of_ultrafilterRel_singleton
            fun u v Y _ hrel ↦ h u v Y hrel }

namespace ConditionalAlgebra

/-- The ternary subordination relation $S(x, y, z) \iff T_A(x, \{y\}, z)$ on `StoneSpectrum A`. -/
def subordinationRel (A : Type*) [ConditionalAlgebra A] (x y z : StoneSpectrum A) : Prop :=
  ultrafilterRel A x {y} z

/-- Definitional unfolding of `ConditionalAlgebra.subordinationRel`. -/
lemma subordinationRel_def (A : Type*) [ConditionalAlgebra A] (x y z : StoneSpectrum A) :
    subordinationRel A x y z = ultrafilterRel A x {y} z := rfl

/-- Characterization of `ConditionalAlgebra.subordinationRel` via singleton middle sets. -/
@[simp, grind =]
lemma subordinationRel_iff {A : Type*} [ConditionalAlgebra A] {x y z : StoneSpectrum A} :
    subordinationRel A x y z ↔ ultrafilterRel A x {y} z := Iff.rfl

/-- For any pseudo-subordination algebra `A`, the hybrid relation `ultrafilterRel A x K z` is
recovered from `subordinationRel A` by `IsClosed K ∧ ∃ y ∈ K, subordinationRel A x y z`. -/
theorem ultrafilterRel_iff_exists_subordinationRel {A : Type*} [ConditionalAlgebra A]
    [IsPseudoSubordinationAlgebra A] {x z : StoneSpectrum A} {K : Set (StoneSpectrum A)} :
    ultrafilterRel A x K z ↔ IsClosed K ∧ ∃ y ∈ K, subordinationRel A x y z :=
  ⟨fun h ↦ ⟨isClosed_of_ultrafilterRel h,
      isPseudoSubordinationAlgebra_iff_ultrafilterRel_singleton.mp inferInstance x z K h⟩,
    fun ⟨hK, _, hyK, hrel⟩ ↦
      ultrafilterRel_mono_closed hK (Set.singleton_subset_iff.mpr hyK) hrel⟩

/-! ### Left filter-to-ultrafilter extension and Stone-space correspondences -/

section Correspondences

variable {A : Type*} [ConditionalAlgebra A]

/-- Left filter-to-ultrafilter extension: in any conditional algebra `A`, for order filters `F, H`
and `v : StoneSpectrum A`, `conseqFilter H F ≤ v.toPFilter` implies the existence of
`u ∈ closedOfPFilter H` with `conseqFilter u.toPFilter F ≤ v.toPFilter`. -/
theorem exists_mem_closedOfPFilter_left_conseqFilter_le {F H : Order.PFilter A}
    {v : StoneSpectrum A} (hle : conseqFilter H F ≤ v.toPFilter) :
    ∃ u ∈ closedOfPFilter H, conseqFilter u.toPFilter F ≤ v.toPFilter := by
  have hzorn : ∃ G : Order.PFilter A, H ≤ G ∧
      Maximal (fun K : Order.PFilter A ↦ conseqFilter K F ≤ v.toPFilter) G := by
    refine zorn_le_nonempty₀ {K : Order.PFilter A | conseqFilter K F ≤ v.toPFilter} ?_ H hle
    intro c hc hchain G₀ hG₀
    refine ⟨Order.PFilter.chainUnion hchain ⟨G₀, hG₀⟩, fun b ⟨a, haF, hab⟩ ↦ ?_,
      fun G hG a ha ↦ (Order.PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mpr ⟨G, hG, ha⟩⟩
    obtain ⟨G, hG, habG⟩ := (Order.PFilter.mem_chainUnion hchain ⟨G₀, hG₀⟩).mp hab
    exact hc hG ⟨a, haF, habG⟩
  obtain ⟨G, hHG, hmax⟩ := hzorn
  have hult : G.IsUltrafilter := by
    refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr fun hbot ↦
        v.bot_notMem (hmax.prop ⟨⊤, F.top_mem, G.mem_of_le bot_le hbot⟩), fun a ↦ ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hac⟩ := hcon
    have hna : ¬ conseqFilter (G ⊔ Order.PFilter.principal a) F ≤ v.toPFilter := fun hle' ↦
      ha (hmax.le_of_ge hle' le_sup_left
        ((le_sup_right : Order.PFilter.principal a ≤ _) (Order.PFilter.mem_principal.mpr le_rfl)))
    have hnac : ¬ conseqFilter (G ⊔ Order.PFilter.principal aᶜ) F ≤ v.toPFilter := fun hle' ↦
      hac (hmax.le_of_ge hle' le_sup_left
        ((le_sup_right : Order.PFilter.principal aᶜ ≤ _)
          (Order.PFilter.mem_principal.mpr le_rfl)))
    have hex₁ : ∃ y₁ ∈ conseqFilter (G ⊔ Order.PFilter.principal a) F, y₁ ∉ v := by
      by_contra hno; push Not at hno; exact hna fun y hy ↦ hno y hy
    have hex₂ : ∃ y₂ ∈ conseqFilter (G ⊔ Order.PFilter.principal aᶜ) F, y₂ ∉ v := by
      by_contra hno; push Not at hno; exact hnac fun y hy ↦ hno y hy
    obtain ⟨y₁, ⟨x₁, hx₁F, hxy₁⟩, hy₁v⟩ := hex₁
    obtain ⟨y₂, ⟨x₂, hx₂F, hxy₂⟩, hy₂v⟩ := hex₂
    let x : A := x₁ ⊓ x₂
    let y : A := y₁ ⊔ y₂
    have hxF : x ∈ F := F.inf_mem hx₁F hx₂F
    have hyv : y ∉ v := fun hmem ↦ (v.sup_mem_iff.mp hmem).elim hy₁v hy₂v
    have hxy_a : x ▷ y ∈ G ⊔ Order.PFilter.principal a :=
      (G ⊔ Order.PFilter.principal a).mem_of_le (condi_le_condi inf_le_left le_sup_left) hxy₁
    have hxy_ac : x ▷ y ∈ G ⊔ Order.PFilter.principal aᶜ :=
      (G ⊔ Order.PFilter.principal aᶜ).mem_of_le (condi_le_condi inf_le_right le_sup_right) hxy₂
    obtain ⟨c₁, hc₁G, hc₁le⟩ := pfilter_mem_sup_principal_bool.mp hxy_a
    obtain ⟨c₂, hc₂G, hc₂le⟩ := pfilter_mem_sup_principal_bool.mp hxy_ac
    have hcG : c₁ ⊓ c₂ ∈ G := G.inf_mem hc₁G hc₂G
    have hcle : c₁ ⊓ c₂ ≤ x ▷ y := by
      calc c₁ ⊓ c₂ = (c₁ ⊓ c₂) ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = ((c₁ ⊓ c₂) ⊓ a) ⊔ ((c₁ ⊓ c₂) ⊓ aᶜ) := inf_sup_left _ _ _
        _ ≤ (c₁ ⊓ a) ⊔ (c₂ ⊓ aᶜ) := sup_le_sup (inf_le_inf_right a inf_le_left)
            (inf_le_inf_right aᶜ inf_le_right)
        _ ≤ x ▷ y := sup_le hc₁le hc₂le
    exact hyv (hmax.prop ⟨x, hxF, G.mem_of_le hcle hcG⟩)
  exact ⟨⟨G, hult.isPrime⟩, hHG, hmax.prop⟩

/-- Correspondence for positive conditional introspection: `∀ a b c, a ▷ b ≤ c ▷ (a ▷ b)` holds in
`A` if and only if `ultrafilterRel A u Y v` and `ultrafilterRel A v Z w` imply
`ultrafilterRel A u Z w` for all `u, v, w` and closed `Y, Z`. -/
theorem condi_le_condi_self_iff_ultrafilterRel :
    (∀ a b c : A, a ▷ b ≤ c ▷ (a ▷ b)) ↔
      ∀ (u v w : StoneSpectrum A) (Y Z : Set (StoneSpectrum A)),
        IsClosed Y → IsClosed Z →
          ultrafilterRel A u Y v → ultrafilterRel A v Z w → ultrafilterRel A u Z w := by
  refine ⟨?_, fun hrel a b c ↦ ?_⟩
  · rintro hc4 u v w _ _ _ _ ⟨F, rfl, huv⟩ ⟨H, rfl, hvw⟩
    refine ultrafilterRel_closedOfPFilter_iff.mpr fun b ⟨a, haH, hab⟩ ↦ ?_
    have hab_v : a ▷ b ∈ v := huv ⟨⊤, F.top_mem, u.mem_of_le (hc4 a b ⊤) hab⟩
    exact hvw ⟨a, haH, hab_v⟩
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hab
    rw [StoneSpectrum.mem_basicSet] at hab ⊢
    by_contra hnot
    obtain ⟨v, huv, hab_v⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    obtain ⟨w, hvw, hbw⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hab_v
    have huw := hrel u v w (StoneSpectrum.basicSet c) (StoneSpectrum.basicSet a)
      (StoneSpectrum.isClosed_basicSet c) (StoneSpectrum.isClosed_basicSet a) huv hvw
    exact hbw (ultrafilterRel_basicSet_iff.mp huw
      ⟨a, Order.PFilter.mem_principal.mpr le_rfl, hab⟩)

/-- Correspondence for conditional detachment: `∀ a b, a ⊓ (a ▷ b) ≤ b` holds in `A` if and only if
`ultrafilterRel A u {u} u` holds for every `u : StoneSpectrum A`. -/
theorem inf_condi_le_iff_ultrafilterRel :
    (∀ a b : A, a ⊓ (a ▷ b) ≤ b) ↔ ∀ u : StoneSpectrum A, ultrafilterRel A u {u} u := by
  refine ⟨fun hc5 u ↦ ?_, fun hrel a b ↦ ?_⟩
  · rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff]
    exact fun b ⟨a, hau, habu⟩ ↦ u.mem_of_le (hc5 a b) (u.inf_mem_iff.mpr ⟨hau, habu⟩)
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hu
    rw [StoneSpectrum.basicSet_inf] at hu
    have huu := hrel u
    rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff] at huu
    exact huu ⟨a, hu.1, hu.2⟩

/-- Correspondence for contraposition: `∀ a b, a ▷ b ≤ bᶜ ▷ aᶜ` holds in `A` if and only if
`ultrafilterRel A u Y v` at closed `Y` implies `∃ w ∈ Y, ultrafilterRel A u {v} w`. -/
theorem condi_le_compl_condi_compl_iff_ultrafilterRel :
    (∀ a b : A, a ▷ b ≤ bᶜ ▷ aᶜ) ↔
      ∀ (u v : StoneSpectrum A) (Y : Set (StoneSpectrum A)),
        IsClosed Y → ultrafilterRel A u Y v → ∃ w ∈ Y, ultrafilterRel A u {v} w := by
  refine ⟨?_, fun hrel a b ↦ ?_⟩
  · rintro hc6 u v _ _ ⟨F, rfl, huv⟩
    have hne : (F ⊔ conseqFilter u.toPFilter v.toPFilter) ≠ ⊤ := by
      intro htop
      obtain ⟨x, hxF, y, ⟨a, hav, hay⟩, hxy⟩ := pfilter_mem_sup_iff_exists.mp
        (htop.symm ▸ Order.PFilter.mem_top (⊥ : A))
      have hyxc : y ≤ xᶜ :=
        le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp hxy)).symm
      have haxc : a ▷ xᶜ ∈ u := u.mem_of_le (condi_mono_right hyxc) hay
      have hxac : x ▷ aᶜ ∈ u := by
        have hle := hc6 a xᶜ
        rw [compl_compl] at hle
        exact u.mem_of_le hle haxc
      exact (v.compl_mem_iff.mp (huv ⟨x, hxF, hxac⟩)) hav
    obtain ⟨w, hw⟩ := closedOfPFilter_nonempty_of_ne_top hne
    rw [closedOfPFilter_sup] at hw
    refine ⟨w, hw.1, ?_⟩
    rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff]
    exact hw.2
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hab
    rw [StoneSpectrum.mem_basicSet] at hab ⊢
    by_contra hnot
    obtain ⟨v, huv, hac_v⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    have hav : a ∈ v := by
      by_contra hna
      exact hac_v (v.compl_mem_iff.mpr hna)
    obtain ⟨w, hwb, hvw⟩ := hrel u v (StoneSpectrum.basicSet bᶜ)
      (StoneSpectrum.isClosed_basicSet bᶜ) huv
    rw [← closedOfPFilter_singleton, ultrafilterRel_closedOfPFilter_iff] at hvw
    exact (w.compl_mem_iff.mp hwb) (hvw ⟨a, hav, hab⟩)

/-- Correspondence for negative conditional introspection: `∀ a b c, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ`
holds in `A` if and only if `ultrafilterRel A u Y v` and `ultrafilterRel A u Z w` imply
`ultrafilterRel A v Z w` for all `u, v, w` and closed `Y, Z`. -/
theorem compl_condi_le_condi_compl_condi_iff_ultrafilterRel :
    (∀ a b c : A, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ) ↔
      ∀ (u v w : StoneSpectrum A) (Y Z : Set (StoneSpectrum A)),
        IsClosed Y → IsClosed Z →
          ultrafilterRel A u Y v → ultrafilterRel A u Z w → ultrafilterRel A v Z w := by
  refine ⟨?_, fun hrel a b c ↦ ?_⟩
  · rintro hc7 u v w _ _ _ _ ⟨F, rfl, huv⟩ ⟨H, rfl, huw⟩
    refine ultrafilterRel_closedOfPFilter_iff.mpr fun b ⟨a, haH, hab_v⟩ ↦ ?_
    have hab_u : a ▷ b ∈ u := by
      by_contra hnot
      have hcu : (a ▷ b)ᶜ ∈ u := u.compl_mem_iff.mpr hnot
      have hcv : (a ▷ b)ᶜ ∈ v := huv ⟨⊤, F.top_mem, u.mem_of_le (hc7 a b ⊤) hcu⟩
      exact (v.compl_mem_iff.mp hcv) hab_v
    exact huw ⟨a, haH, hab_u⟩
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hcu
    rw [StoneSpectrum.mem_basicSet] at hcu ⊢
    by_contra hnot
    obtain ⟨v, huv, hnc_v⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    have hab_v : a ▷ b ∈ v := by
      by_contra hnv
      exact hnc_v (v.compl_mem_iff.mpr hnv)
    obtain ⟨w, huw, hbw⟩ :=
      exists_ultrafilterRel_basicSet_of_condi_notMem.mp (u.compl_mem_iff.mp hcu)
    have hvw := hrel u v w (StoneSpectrum.basicSet c) (StoneSpectrum.basicSet a)
      (StoneSpectrum.isClosed_basicSet c) (StoneSpectrum.isClosed_basicSet a) huv huw
    exact hbw (ultrafilterRel_basicSet_iff.mp hvw
      ⟨a, Order.PFilter.mem_principal.mpr le_rfl, hab_v⟩)

/-- Correspondence for strict-implication transitivity:
`∀ a b c, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c` holds in `A` if and only if for all `u, v` and
closed `Y, Z`, `ultrafilterRel A u Y v` and `{w | ultrafilterRel A u Set.univ w} ∩ Y ⊆ Z` imply
`ultrafilterRel A u Z v`. -/
theorem top_condi_compl_sup_inf_condi_le_iff_ultrafilterRel :
    (∀ a b c : A, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c) ↔
      ∀ (u v : StoneSpectrum A) (Y Z : Set (StoneSpectrum A)),
        IsClosed Y → IsClosed Z →
          ultrafilterRel A u Y v →
          {w : StoneSpectrum A | ultrafilterRel A u Set.univ w} ∩ Y ⊆ Z →
          ultrafilterRel A u Z v := by
  refine ⟨?_, fun hrel a b c ↦ ?_⟩
  · rintro hc8 u v _ Z _ hZ ⟨F₁, rfl, huv⟩ hsub
    obtain ⟨F₂, rfl⟩ := exists_pfilter_closedOfPFilter_eq hZ
    have hsub' : closedOfPFilter (conseqFilter u.toPFilter ⊥ ⊔ F₁) ⊆ closedOfPFilter F₂ := by
      rw [closedOfPFilter_sup]
      rintro w ⟨hw₁, hw₂⟩
      refine hsub ⟨?_, hw₂⟩
      change ultrafilterRel A u Set.univ w
      rw [← closedOfPFilter_bot, ultrafilterRel_closedOfPFilter_iff]
      exact hw₁
    have hF₂le : F₂ ≤ conseqFilter u.toPFilter ⊥ ⊔ F₁ :=
      closedOfPFilter_subset_closedOfPFilter_iff.mp hsub'
    refine ultrafilterRel_closedOfPFilter_iff.mpr fun c ⟨b, hbF₂, hbc⟩ ↦ ?_
    obtain ⟨d, ⟨t, ht, htd⟩, a, haF₁, hda⟩ := pfilter_mem_sup_iff_exists.mp (hF₂le hbF₂)
    rw [Order.PFilter.mem_bot.mp ht] at htd
    have hdle : d ≤ aᶜ ⊔ b := (le_himp_iff.mpr hda).trans_eq (by rw [himp_eq, sup_comm])
    have htop_u : ⊤ ▷ (aᶜ ⊔ b) ∈ u := u.mem_of_le (condi_mono_right hdle) htd
    have hac : a ▷ c ∈ u := u.mem_of_le (hc8 a b c) (u.inf_mem_iff.mpr ⟨htop_u, hbc⟩)
    exact huv ⟨a, haF₁, hac⟩
  · rw [← StoneSpectrum.basicSet_subset_iff]
    intro u hu
    rw [StoneSpectrum.basicSet_inf] at hu
    obtain ⟨htop_u, hbc_u⟩ := hu
    rw [StoneSpectrum.mem_basicSet] at htop_u hbc_u ⊢
    by_contra hnot
    obtain ⟨v, huv, hcv⟩ := exists_ultrafilterRel_basicSet_of_condi_notMem.mp hnot
    have hsub : {w : StoneSpectrum A | ultrafilterRel A u Set.univ w} ∩
        StoneSpectrum.basicSet a ⊆ StoneSpectrum.basicSet b := by
      rintro w ⟨hw_univ, haw⟩
      change ultrafilterRel A u Set.univ w at hw_univ
      rw [← closedOfPFilter_bot, ultrafilterRel_closedOfPFilter_iff] at hw_univ
      have hab_w : aᶜ ⊔ b ∈ w := hw_univ ⟨⊤, Order.PFilter.mem_bot.mpr rfl, htop_u⟩
      exact (w.sup_mem_iff.mp hab_w).resolve_left fun hacw ↦ (w.compl_mem_iff.mp hacw) haw
    have hub := hrel u v (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b)
      (StoneSpectrum.isClosed_basicSet a) (StoneSpectrum.isClosed_basicSet b) huv hsub
    exact hcv (ultrafilterRel_basicSet_iff.mp hub
      ⟨b, Order.PFilter.mem_principal.mpr le_rfl, hbc_u⟩)

end Correspondences

end ConditionalAlgebra

end Papers.arxiv_2404_13480
