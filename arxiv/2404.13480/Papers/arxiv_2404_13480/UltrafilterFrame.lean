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
public import Papers.arxiv_2404_13480.Morphisms
public import Papers.arxiv_2404_13480.StoneExtensions

/-!
# Ultrafilter Frames, Dual Multirelations, and Stone Representation

This module formalizes the ultrafilter frame $\mathsf{Uf}(\mathfrak{A})$ of a conditional algebra
$\mathfrak{A}$, its equivalence with the dual multirelation $R_\rightarrowtriangle$, the canonical
complex conditional algebra $\mathsf{Em}(\mathfrak{A}) = \mathsf{Cm}(\mathsf{Uf}(\mathfrak{A}))$,
and Stone's representation theorem $\mathfrak{A} \hookrightarrow \mathsf{Em}(\mathfrak{A})$.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalAlgebra.ultrafilterRel`,
  `ConditionalAlgebra.ultrafilterRel_closedOfPFilter_iff`,
  `ConditionalAlgebra.ultrafilterRel_mono_closed`, `ConditionalAlgebra.ultrafilterFrame`,
  `ConditionalAlgebra.sectionAt_ultrafilterFrame_closedOfPFilter`,
  `ConditionalAlgebra.isClosed_sectionAt_ultrafilterFrame`: the ultrafilter relation $T_A$,
  the ultrafilter `TFrame`, and closedness of relational sections.
- `ConditionalAlgebra.multiRel`, `ConditionalAlgebra.multiRel_condi_iff_disjoint_conseqSet`,
  `ConditionalAlgebra.multiRel_condi_iff_exists_ultrafilterRel`,
  `ConditionalAlgebra.multiRel_condi_iff_exists_singleton`: dual multirelation $R_f$ and reduction
  of $R_\rightarrowtriangle$ to $T_A$.
- `ConditionalAlgebra.Em`, `ConditionalAlgebra.condi_mem_iff_forall_mem_conseqFilter`,
  `ConditionalAlgebra.condi_notMem_iff_exists_ultrafilter`,
  `ConditionalAlgebra.condi_notMem_ultrafilter_iff`, `ConditionalAlgebra.stoneCondHom`,
  `ConditionalAlgebra.stoneCondHom_injective`: the canonical complex extension
  $\mathsf{Em}(\mathfrak{A})$ and Stone's representation embedding for conditional algebras.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27):

- Section 2, Definition 2.3 (`\label{df:ultrafilter-hybrid-frame}`, lines 440–448),
  `\eqref{eq:remark-T}`, and Proposition 2.4 (lines 450–464):
  `ConditionalAlgebra.ultrafilterRel`, `ConditionalAlgebra.ultrafilterFrame`,
  `ConditionalAlgebra.sectionAt_ultrafilterFrame_closedOfPFilter`,
  `ConditionalAlgebra.isClosed_sectionAt_ultrafilterFrame`.
- Section 2, multirelation $R_f$ and $R_\rightarrowtriangle$ equivalence (lines 466–486):
  `ConditionalAlgebra.multiRel`, `ConditionalAlgebra.multiRel_condi_iff_disjoint_conseqSet`,
  `ConditionalAlgebra.multiRel_condi_iff_exists_ultrafilterRel`,
  `ConditionalAlgebra.multiRel_condi_iff_exists_singleton`.
- Section 2.1, Definition 2.8, Lemma 2.9, and
  Theorem 2.10 (`\label{th:RT-for-CCA}`, lines 518–553):
  `ConditionalAlgebra.Em`, `ConditionalAlgebra.condi_mem_iff_forall_mem_conseqFilter`,
  `ConditionalAlgebra.condi_notMem_iff_exists_ultrafilter`, `ConditionalAlgebra.stoneCondHom`,
  `ConditionalAlgebra.stoneCondHom_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Principal union formula and ultrafilter frames -/

namespace ConditionalAlgebra

section ConseqFilterUnion

variable {A : Type*} [ConditionalAlgebra A]

/-- Elementwise union characterization of `conseqFilter`: `b ∈ conseqFilter H F` iff
`b ∈ conseqFilter H (Order.PFilter.principal a)` for some `a ∈ F`. -/
theorem mem_conseqFilter_iff_exists_principal (H F : Order.PFilter A) (b : A) :
    b ∈ conseqFilter H F ↔ ∃ a ∈ F, b ∈ conseqFilter H (Order.PFilter.principal a) := by
  refine ⟨fun ⟨a, haF, hab⟩ ↦ ⟨a, haF, a, Order.PFilter.mem_principal.mpr le_rfl, hab⟩, ?_⟩
  rintro ⟨a, haF, c, hc, hcb⟩
  exact ⟨a, haF, H.mem_of_le (condi_anti_left (Order.PFilter.mem_principal.mp hc)) hcb⟩

/-- Filter union formula $D_{\mathscr{H}}^{\rightarrowtriangle}(\mathscr{F}) =
\bigcup_{a \in \mathscr{F}} D_{\mathscr{H}}^{\rightarrowtriangle}(\uparrow a)$. -/
theorem conseqFilter_eq_biUnion_principal (H F : Order.PFilter A) :
    (conseqFilter H F : Set A) =
      ⋃ a ∈ F, (conseqFilter H (Order.PFilter.principal a) : Set A) := by
  ext b; simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]
  exact mem_conseqFilter_iff_exists_principal H F b

end ConseqFilterUnion

section UltrafilterRelDef

/-- The ultrafilter accessibility relation $T_A(u, Z, v)$ on `StoneSpectrum A`, defined by
`∃ F : Order.PFilter A, Z = closedOfPFilter F ∧ conseqFilter u.toPFilter F ≤ v.toPFilter`. -/
def ultrafilterRel (A : Type*) [ConditionalAlgebra A]
    (u : StoneSpectrum A) (Z : Set (StoneSpectrum A)) (v : StoneSpectrum A) : Prop :=
  ∃ F : Order.PFilter A, Z = closedOfPFilter F ∧
    conseqFilter u.toPFilter F ≤ v.toPFilter

/-- Definitional unfolding of `ConditionalAlgebra.ultrafilterRel`. -/
lemma ultrafilterRel_def (A : Type*) [ConditionalAlgebra A]
    (u : StoneSpectrum A) (Z : Set (StoneSpectrum A)) (v : StoneSpectrum A) :
    ultrafilterRel A u Z v =
      ∃ F : Order.PFilter A, Z = closedOfPFilter F ∧
        conseqFilter u.toPFilter F ≤ v.toPFilter := rfl

end UltrafilterRelDef

section UltrafilterFrameSection

variable {A : Type*} [ConditionalAlgebra A]

/-- Characterization of `ConditionalAlgebra.ultrafilterRel` via closed sets of filters. -/
lemma ultrafilterRel_iff {u : StoneSpectrum A} {Z : Set (StoneSpectrum A)} {v : StoneSpectrum A} :
    ultrafilterRel A u Z v ↔
      ∃ F : Order.PFilter A, Z = closedOfPFilter F ∧
        conseqFilter u.toPFilter F ≤ v.toPFilter := Iff.rfl

@[simp, grind =]
lemma ultrafilterRel_closedOfPFilter_iff {u v : StoneSpectrum A} {F : Order.PFilter A} :
    ultrafilterRel A u (closedOfPFilter F) v ↔
      conseqFilter u.toPFilter F ≤ v.toPFilter :=
  ⟨fun ⟨_, hF, hle⟩ ↦ (closedOfPFilter_injective hF) ▸ hle,
    fun hle ↦ ⟨F, rfl, hle⟩⟩

/-- Any middle set `Z` occurring in `ultrafilterRel A u Z v` is closed in `StoneSpectrum A`. -/
theorem isClosed_of_ultrafilterRel {u v : StoneSpectrum A} {Z : Set (StoneSpectrum A)}
    (h : ultrafilterRel A u Z v) : IsClosed Z :=
  let ⟨F, hZ, _⟩ := h; hZ ▸ isClosed_closedOfPFilter F

/-- If `Z` is not closed in `StoneSpectrum A`, then `ultrafilterRel A u Z v` fails. -/
theorem not_ultrafilterRel_of_not_isClosed {u v : StoneSpectrum A} {Z : Set (StoneSpectrum A)}
    (hZ : ¬ IsClosed Z) : ¬ ultrafilterRel A u Z v :=
  fun h ↦ hZ (isClosed_of_ultrafilterRel h)

/-- If `Z` is not closed in `StoneSpectrum A`, then `ultrafilterRel A u Z v = False`. -/
theorem ultrafilterRel_eq_false_of_not_isClosed {u v : StoneSpectrum A} {Z : Set (StoneSpectrum A)}
    (hZ : ¬ IsClosed Z) : ultrafilterRel A u Z v = False :=
  eq_false (not_ultrafilterRel_of_not_isClosed hZ)

/-- Monotonicity of `ultrafilterRel` in its middle closed-set argument: if `Z₁ ⊆ Z₂` and `Z₂` is
closed, then `ultrafilterRel A u Z₁ v → ultrafilterRel A u Z₂ v`. -/
theorem ultrafilterRel_mono_closed {u v : StoneSpectrum A} {Z₁ Z₂ : Set (StoneSpectrum A)}
    (hZ₂ : IsClosed Z₂) (hsub : Z₁ ⊆ Z₂) (h : ultrafilterRel A u Z₁ v) :
    ultrafilterRel A u Z₂ v := by
  obtain ⟨F₁, rfl, hle₁⟩ := h
  obtain ⟨F₂, rfl⟩ := exists_pfilter_closedOfPFilter_eq hZ₂
  have hF : F₂ ≤ F₁ := closedOfPFilter_subset_closedOfPFilter_iff.mp hsub
  exact ⟨F₂, rfl, (conseqFilter_mono_right hF).trans hle₁⟩

/-- Monotonicity of `ultrafilterRel` on filter-closed sets with respect to reverse filter order. -/
theorem ultrafilterRel_mono_of_le {u v : StoneSpectrum A} {F₁ F₂ : Order.PFilter A}
    (hF : F₂ ≤ F₁) (h : ultrafilterRel A u (closedOfPFilter F₁) v) :
    ultrafilterRel A u (closedOfPFilter F₂) v :=
  ultrafilterRel_closedOfPFilter_iff.mpr
    ((conseqFilter_mono_right hF).trans (ultrafilterRel_closedOfPFilter_iff.mp h))

/-- Characterization of `ultrafilterRel` at a basic Stone set `StoneSpectrum.basicSet a`. -/
lemma ultrafilterRel_basicSet_iff {u v : StoneSpectrum A} {a : A} :
    ultrafilterRel A u (StoneSpectrum.basicSet a) v ↔
      conseqFilter u.toPFilter (Order.PFilter.principal a) ≤ v.toPFilter := by
  rw [← closedOfPFilter_principal a, ultrafilterRel_closedOfPFilter_iff]

variable (A) in
/-- The ultrafilter ternary hybrid frame $\mathsf{Uf}(\mathfrak{A}) = \langle \mathrm{Ul}(A),
T_A \rangle$ of a conditional algebra `A`, with admissible family `{Z | IsClosed Z}`. -/
def ultrafilterFrame : TFrame (StoneSpectrum A) where
  carrierSet := {Z | IsClosed Z}
  rel := ultrafilterRel A
  mid_mem h := isClosed_of_ultrafilterRel h

@[simp] lemma carrierSet_ultrafilterFrame :
    (ultrafilterFrame A).carrierSet = {Z : Set (StoneSpectrum A) | IsClosed Z} := rfl

@[simp] lemma rel_ultrafilterFrame : (ultrafilterFrame A).rel = ultrafilterRel A := rfl

/-- Section formula $T_A(u, \varphi(\mathscr{F})) = \varphi(D_u^{\rightarrowtriangle}(\mathscr{F}))$
at a filter-closed set `closedOfPFilter F`. -/
@[simp, grind =]
theorem sectionAt_ultrafilterFrame_closedOfPFilter (u : StoneSpectrum A) (F : Order.PFilter A) :
    (ultrafilterFrame A).sectionAt u (closedOfPFilter F) =
      closedOfPFilter (conseqFilter u.toPFilter F) := by
  ext v
  rw [TFrame.mem_sectionAt, rel_ultrafilterFrame, ultrafilterRel_closedOfPFilter_iff,
    mem_closedOfPFilter]

/-- When `Z` is not closed, the section `(ultrafilterFrame A).sectionAt u Z` is empty. -/
theorem sectionAt_ultrafilterFrame_eq_empty_of_not_isClosed (u : StoneSpectrum A)
    {Z : Set (StoneSpectrum A)} (hZ : ¬ IsClosed Z) :
    (ultrafilterFrame A).sectionAt u Z = ∅ := by
  ext v; rw [TFrame.mem_sectionAt, rel_ultrafilterFrame]
  exact ⟨fun h ↦ not_ultrafilterRel_of_not_isClosed hZ h, False.elim⟩

/-- Every section `(ultrafilterFrame A).sectionAt u (closedOfPFilter F)` is closed
in `StoneSpectrum A`. -/
theorem isClosed_sectionAt_ultrafilterFrame_closedOfPFilter
    (u : StoneSpectrum A) (F : Order.PFilter A) :
    IsClosed ((ultrafilterFrame A).sectionAt u (closedOfPFilter F)) := by
  rw [sectionAt_ultrafilterFrame_closedOfPFilter]; exact isClosed_closedOfPFilter _

/-- Every section `(ultrafilterFrame A).sectionAt u Z` of `ultrafilterFrame A` is closed. -/
theorem isClosed_sectionAt_ultrafilterFrame (u : StoneSpectrum A) (Z : Set (StoneSpectrum A)) :
    IsClosed ((ultrafilterFrame A).sectionAt u Z) := by
  classical
  by_cases hZ : IsClosed Z
  · obtain ⟨F, rfl⟩ := exists_pfilter_closedOfPFilter_eq hZ
    exact isClosed_sectionAt_ultrafilterFrame_closedOfPFilter u F
  · rw [sectionAt_ultrafilterFrame_eq_empty_of_not_isClosed u hZ]; exact isClosed_empty

end UltrafilterFrameSection

/-! ### Multirelation $R_f$ and equivalence with $T_A$ -/

section Multirelation

/-- The dual ternary multirelation $R_f(u, Z, Y)$ associated with `f : A → A → A`, relating an
ultrafilter `u` and subsets `Z, Y` of `StoneSpectrum A` when `Z = closedOfPFilter F`,
`Y = closedOfPFilter (complPFilter I)`, and `f⁻¹[u]` is disjoint from `F × I`. -/
def multiRel {A : Type*} [BooleanAlgebra A] (f : A → A → A) (u : StoneSpectrum A)
    (Z Y : Set (StoneSpectrum A)) : Prop :=
  ∃ (F : Order.PFilter A) (I : Order.Ideal A), Z = closedOfPFilter F ∧
    Y = closedOfPFilter (complPFilter I) ∧ ∀ a ∈ F, ∀ b ∈ I, f a b ∉ u

/-- Definitional unfolding of `ConditionalAlgebra.multiRel`. -/
lemma multiRel_def {A : Type*} [BooleanAlgebra A] (f : A → A → A) (u : StoneSpectrum A)
    (Z Y : Set (StoneSpectrum A)) :
    multiRel f u Z Y = ∃ (F : Order.PFilter A) (I : Order.Ideal A),
      Z = closedOfPFilter F ∧ Y = closedOfPFilter (complPFilter I) ∧
      ∀ a ∈ F, ∀ b ∈ I, f a b ∉ u := rfl

/-- Characterization of `ConditionalAlgebra.multiRel`. -/
lemma multiRel_iff {A : Type*} [BooleanAlgebra A] {f : A → A → A} {u : StoneSpectrum A}
    {Z Y : Set (StoneSpectrum A)} :
    multiRel f u Z Y ↔ ∃ (F : Order.PFilter A) (I : Order.Ideal A),
      Z = closedOfPFilter F ∧ Y = closedOfPFilter (complPFilter I) ∧
      ∀ a ∈ F, ∀ b ∈ I, f a b ∉ u := Iff.rfl

/-- Evaluation of `multiRel` at `closedOfPFilter F` and `closedOfPFilter (complPFilter I)`. -/
@[simp, grind =]
theorem multiRel_closedOfPFilter_complPFilter_iff {A : Type*} [BooleanAlgebra A]
    (f : A → A → A) (u : StoneSpectrum A) (F : Order.PFilter A) (I : Order.Ideal A) :
    multiRel f u (closedOfPFilter F) (closedOfPFilter (complPFilter I)) ↔
      ∀ a ∈ F, ∀ b ∈ I, f a b ∉ u := by
  refine ⟨fun ⟨F', I', hF, hI, hdisj⟩ ↦ ?_, fun h ↦ ⟨F, I, rfl, rfl, h⟩⟩
  have hFeq : F = F' := closedOfPFilter_injective hF
  have hIeq : I = I' := complPFilter_injective (closedOfPFilter_injective hI)
  subst hFeq hIeq; exact hdisj

/-- Disjointness of `condi⁻¹[u]` from `F × I` is equivalent to disjointness of `conseqSet u F`
from `I`. -/
theorem multiRel_condi_iff_disjoint_conseqSet {A : Type*} [ConditionalAlgebra A]
    (u : StoneSpectrum A) (F : Order.PFilter A) (I : Order.Ideal A) :
    (∀ a ∈ F, ∀ b ∈ I, a ▷ b ∉ u) ↔
      Disjoint (conseqSet (u : Set A) (F : Set A)) (I : Set A) := by
  rw [Set.disjoint_left]
  refine ⟨fun h b hb hbI ↦ ?_, fun h a ha b hb hmem ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := mem_conseqSet_iff.mp hb
    exact h a ha b hbI hab
  · exact h (mem_conseqSet_iff.mpr ⟨a, ha, hmem⟩) hb

/-- Equivalence of $R_\rightarrowtriangle(u, \varphi(\mathscr{F}), \varphi(\neg \mathscr{I}))$
with the existence of an ultrafilter $v \in \varphi(\neg \mathscr{I})$ such that
$T_A(u, \varphi(\mathscr{F}), v)$. -/
theorem multiRel_condi_iff_exists_ultrafilterRel {A : Type*} [ConditionalAlgebra A]
    (u : StoneSpectrum A) (F : Order.PFilter A) (I : Order.Ideal A) :
    multiRel ConditionalAlgebra.condi u (closedOfPFilter F)
        (closedOfPFilter (complPFilter I)) ↔
      ∃ v ∈ closedOfPFilter (complPFilter I), ultrafilterRel A u (closedOfPFilter F) v := by
  rw [multiRel_closedOfPFilter_complPFilter_iff, multiRel_condi_iff_disjoint_conseqSet]
  change Disjoint (conseqFilter u.toPFilter F : Set A) (I : Set A) ↔ _
  rw [← not_not (a := Disjoint (conseqFilter u.toPFilter F : Set A) (I : Set A)),
    ← disjoint_closedOfPFilter_complPFilter_iff, Set.not_disjoint_iff]
  simp only [mem_closedOfPFilter, ultrafilterRel_closedOfPFilter_iff]
  exact ⟨fun ⟨v, hvF, hvI⟩ ↦ ⟨v, hvI, hvF⟩, fun ⟨v, hvI, hvF⟩ ↦ ⟨v, hvF, hvI⟩⟩

/-- Reduction of $R_\rightarrowtriangle(u, \varphi(\mathscr{F}), \varphi(\neg \mathscr{I}))$ to
singleton targets $\{v\}$ with $v \in \varphi(\neg \mathscr{I})$. -/
theorem multiRel_condi_iff_exists_singleton {A : Type*} [ConditionalAlgebra A]
    (u : StoneSpectrum A) (F : Order.PFilter A) (I : Order.Ideal A) :
    multiRel ConditionalAlgebra.condi u (closedOfPFilter F)
        (closedOfPFilter (complPFilter I)) ↔
      ∃ v ∈ closedOfPFilter (complPFilter I),
        multiRel ConditionalAlgebra.condi u (closedOfPFilter F) {v} := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hvI, F', J, hF, hJ, hdisj⟩ ↦ ?_⟩
  · obtain ⟨v, hvI, hvrel⟩ := (multiRel_condi_iff_exists_ultrafilterRel u F I).mp h
    let Iv : Order.Ideal A :=
      { carrier := {a : A | a ∉ v}
        lower' := fun {_ _} hxy hx hy ↦ hx (v.mem_of_le hxy hy)
        nonempty' := ⟨⊥, v.bot_notMem⟩
        directed' := fun x hx y hy ↦ ⟨x ⊔ y, fun hxy ↦ (v.sup_mem_iff.mp hxy).elim hx hy,
          le_sup_left, le_sup_right⟩ }
    have hIv : complPFilter Iv = v.toPFilter := SetLike.ext fun b ↦ by
      rw [mem_complPFilter, StoneSpectrum.mem_toPFilter]
      change bᶜ ∉ v ↔ b ∈ v
      rw [v.compl_mem_iff, not_not]
    refine ⟨v, hvI, F, Iv, rfl, ?_, fun a ha b hb hab ↦ ?_⟩
    · rw [hIv, closedOfPFilter_singleton]
    · exact hb (ultrafilterRel_closedOfPFilter_iff.mp hvrel ⟨a, ha, hab⟩)
  · obtain rfl := closedOfPFilter_injective hF
    have hdisj_set : Disjoint (conseqFilter u.toPFilter F : Set A) (J : Set A) := by
      rw [coe_conseqFilter]; exact (multiRel_condi_iff_disjoint_conseqSet u F J).mp hdisj
    have hnot_disj : ¬ Disjoint (closedOfPFilter (conseqFilter u.toPFilter F))
        (closedOfPFilter (complPFilter J)) := by
      rw [disjoint_closedOfPFilter_complPFilter_iff, not_not]; exact hdisj_set
    obtain ⟨w, hw_conseq, hwJ⟩ := Set.not_disjoint_iff.mp hnot_disj
    rw [← hJ, Set.mem_singleton_iff] at hwJ; subst hwJ
    exact (multiRel_condi_iff_exists_ultrafilterRel u F I).mpr
      ⟨w, hvI, ultrafilterRel_closedOfPFilter_iff.mpr hw_conseq⟩

end Multirelation

/-! ### Canonical complex extension $\mathsf{Em}(\mathfrak{A})$ and Stone representation -/

section EmDef

/-- The canonical complex conditional algebra $\mathsf{Em}(\mathfrak{A}) =
\mathsf{Cm}(\mathsf{Uf}(\mathfrak{A}))$ of a conditional algebra `A`. -/
abbrev Em (A : Type*) [ConditionalAlgebra A] : Type _ :=
  TFrame.ComplexAlgebra (ultrafilterRel A)

end EmDef

section CanonicalExtensionAndRepresentation

variable {A : Type*} [ConditionalAlgebra A]

/-- Filter characterization of `a ▷ b ∈ H` for any order filter `H`: `a ▷ b ∈ H` iff `b`
lies in `conseqFilter H F` for every filter `F` containing `a`. -/
theorem condi_mem_iff_forall_mem_conseqFilter (H : Order.PFilter A) (a b : A) :
    a ▷ b ∈ H ↔ ∀ F : Order.PFilter A, a ∈ F → b ∈ conseqFilter H F := by
  refine ⟨fun hab F haF ↦ ⟨a, haF, hab⟩, fun h ↦ ?_⟩
  obtain ⟨x, hx, hxb⟩ := h (Order.PFilter.principal a) (Order.PFilter.mem_principal.mpr le_rfl)
  exact H.mem_of_le (condi_anti_left (Order.PFilter.mem_principal.mp hx)) hxb

/-- Ultrafilter separation characterization of `a ▷ b ∉ H` for an order filter `H`. -/
theorem condi_notMem_iff_exists_ultrafilter (H : Order.PFilter A) (a b : A) :
    a ▷ b ∉ H ↔
      ∃ (F : Order.PFilter A) (u : StoneSpectrum A),
        a ∈ F ∧ conseqFilter H F ≤ u.toPFilter ∧ b ∉ u := by
  refine ⟨fun hnot ↦ ?_, fun ⟨F, u, haF, hle, hbu⟩ hab ↦ hbu (hle ⟨a, haF, hab⟩)⟩
  have hnot_all : ¬ ∀ F : Order.PFilter A, a ∈ F → b ∈ conseqFilter H F := fun hall ↦
    hnot ((condi_mem_iff_forall_mem_conseqFilter H a b).mpr hall)
  push Not at hnot_all
  obtain ⟨F, haF, hbnot⟩ := hnot_all
  have hdisj : Disjoint (conseqFilter H F : Set A) (Order.Ideal.principal b : Set A) := by
    rw [Set.disjoint_left]
    exact fun x hx hxI ↦ hbnot ((conseqFilter H F).mem_of_le (Order.Ideal.mem_principal.mp hxI) hx)
  obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨F, ⟨P, hP⟩, haF, hFP, Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self⟩

/-- Ultrafilter-frame characterization of `a ▷ b ∈ u` for `u : StoneSpectrum A`. -/
theorem condi_mem_ultrafilter_iff (u : StoneSpectrum A) (a b : A) :
    a ▷ b ∈ u ↔ ∀ (F : Order.PFilter A) (v : StoneSpectrum A),
      a ∈ F → ultrafilterRel A u (closedOfPFilter F) v → b ∈ v := by
  refine ⟨fun hab F v haF hrel ↦ ultrafilterRel_closedOfPFilter_iff.mp hrel ⟨a, haF, hab⟩,
    fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨F, v, haF, hle, hbv⟩ := (condi_notMem_iff_exists_ultrafilter u.toPFilter a b).mp hnot
  exact hbv (h F v haF (ultrafilterRel_closedOfPFilter_iff.mpr hle))

/-- Ultrafilter-frame separation characterization of `a ▷ b ∉ u` for `u : StoneSpectrum A`. -/
theorem condi_notMem_ultrafilter_iff (u : StoneSpectrum A) (a b : A) :
    a ▷ b ∉ u ↔ ∃ (F : Order.PFilter A) (v : StoneSpectrum A),
      a ∈ F ∧ ultrafilterRel A u (closedOfPFilter F) v ∧ b ∉ v := by
  rw [← StoneSpectrum.mem_toPFilter, condi_notMem_iff_exists_ultrafilter]
  simp only [ultrafilterRel_closedOfPFilter_iff]

variable (A) in
/-- **Stone representation theorem for conditional algebras**: the Stone map
`a ↦ TFrame.ComplexAlgebra.ofSet (StoneSpectrum.basicSet a)` is a conditional homomorphism
`ConditionalHom A (Em A)`. -/
def stoneCondHom : ConditionalHom A (Em A) where
  toFun a := TFrame.ComplexAlgebra.ofSet (StoneSpectrum.basicSet a)
  map_sup' a b := by rw [StoneSpectrum.basicSet_sup, TFrame.ComplexAlgebra.ofSet_union]
  map_inf' a b := by rw [StoneSpectrum.basicSet_inf, TFrame.ComplexAlgebra.ofSet_inter]
  map_top' := by rw [StoneSpectrum.basicSet_top, TFrame.ComplexAlgebra.ofSet_top]
  map_bot' := by rw [StoneSpectrum.basicSet_bot, TFrame.ComplexAlgebra.ofSet_bot]
  map_condi' a b := by
    apply TFrame.ComplexAlgebra.ext
    intro u
    rw [TFrame.ComplexAlgebra.mem_ofSet_iff, StoneSpectrum.mem_basicSet,
      TFrame.ComplexAlgebra.condi_ofSet, TFrame.ComplexAlgebra.mem_ofSet_iff,
      TFrame.mem_fullTCondi_iff]
    refine ⟨fun hab Z hZa v hrel ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨F, rfl, hle⟩ := hrel
      exact StoneSpectrum.mem_basicSet.mpr
        (hle ⟨a, closedOfPFilter_subset_basicSet_iff.mp hZa, hab⟩)
    · by_contra hnot
      obtain ⟨F, v, haF, hrel, hbv⟩ := (condi_notMem_ultrafilter_iff u a b).mp hnot
      exact hbv (StoneSpectrum.mem_basicSet.mp
        (h _ (closedOfPFilter_subset_basicSet_iff.mpr haF) v hrel))

@[simp, grind =] lemma stoneCondHom_apply (a : A) :
    stoneCondHom A a = TFrame.ComplexAlgebra.ofSet (StoneSpectrum.basicSet a) := rfl

/-- Membership characterization for `ConditionalAlgebra.stoneCondHom`. -/
lemma mem_stoneCondHom_iff {a : A} {u : StoneSpectrum A} : u ∈ stoneCondHom A a ↔ a ∈ u := by
  rw [stoneCondHom_apply, TFrame.ComplexAlgebra.mem_ofSet_iff, StoneSpectrum.mem_basicSet]

/-- The Stone representation homomorphism `ConditionalAlgebra.stoneCondHom A` is injective. -/
theorem stoneCondHom_injective : Function.Injective (stoneCondHom A) := fun _ _ h ↦
  StoneSpectrum.basicSet_injective (TFrame.ComplexAlgebra.ofSet.injective h)

/-- `ConditionalAlgebra.stoneCondHom A` reflects and preserves order. -/
theorem stoneCondHom_le_iff {a b : A} : stoneCondHom A a ≤ stoneCondHom A b ↔ a ≤ b := by
  rw [stoneCondHom_apply, stoneCondHom_apply, TFrame.ComplexAlgebra.ofSet_le_ofSet,
    StoneSpectrum.basicSet_subset_iff]

end CanonicalExtensionAndRepresentation

end ConditionalAlgebra

end Papers.arxiv_2404_13480
