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
public import Papers.arxiv_2404_13480.UltrafilterFrame

/-!
# Canonical Extensions of Conditional Algebras ($\pi$- and $\sigma$-Extensions)

This module formalizes Section 2.2 (canonical extensions) of *Conditional algebras* (Sergio Celani,
Rafał Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **$\pi$-extension**: characterizes `TFrame.fullTCondi (ultrafilterRel A)` on closed-open pairs
   and arbitrary subsets of `StoneSpectrum A`, defines `ConditionalAlgebra.condiPi`
   ($\rightarrowtriangle^\pi$), proves $\rightarrowtriangle_{T_A} = \rightarrowtriangle^\pi$, and
   packages `ConditionalAlgebra.piExtensionAlgebra A` alongside `Em A`.
2. **$\sigma$-extension and $G_\rightarrowtriangle$**: defines `condiSigmaOpenClosed`,
   `condiSigma`, and `condiSigmaRel` ($G_\rightarrowtriangle$), proves the relational
   characterization $u \in U \rightarrowtriangle^\sigma V \iff \exists \langle Z, Y \rangle \in
   G_\rightarrowtriangle(u),\, (Z \cap U) \cup (Y \cap V^c) = \emptyset$, verifies `(C1)`–`(C3)`
   for `condiSigma`, builds `ConditionalAlgebra.SigmaExtension A` and `stoneSigmaCondHom`, proves
   `condiSigma U V ⊆ condiPi U V`, and defines `ConditionalAlgebra.IsSmooth`.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalAlgebra.mem_fullTCondi_ultrafilterRel_closed_open_iff`,
  `ConditionalAlgebra.mem_fullTCondi_ultrafilterRel_iff`,
  `ConditionalAlgebra.mem_fullTCondi_ultrafilterRel_iff_forall_closed_open`,
  `ConditionalAlgebra.condiPi`, `ConditionalAlgebra.fullTCondi_ultrafilterRel_eq_condiPi`,
  `ConditionalAlgebra.ofSet_symm_condi_ofSet_eq_condiPi`, `ConditionalAlgebra.piExtensionAlgebra`
- `ConditionalAlgebra.condiSigmaRel`, `ConditionalAlgebra.condiSigmaOpenClosed`,
  `ConditionalAlgebra.condiSigma`, `ConditionalAlgebra.mem_condiSigma_iff_exists_condiSigmaRel`,
  `ConditionalAlgebra.condiSigma_univ_right`, `ConditionalAlgebra.condiSigma_inter`,
  `ConditionalAlgebra.sup_condiSigma_subset`, `ConditionalAlgebra.SigmaExtension`,
  `ConditionalAlgebra.stoneSigmaCondHom`, `ConditionalAlgebra.condiSigma_subset_condiPi`,
  `ConditionalAlgebra.IsSmooth`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 2.2 (lines 555–664):

- Lemma 2.11, Prop. 2.12, Lemma 2.13 (lines 570–597):
  `mem_fullTCondi_ultrafilterRel_closed_open_iff`, `mem_fullTCondi_ultrafilterRel_iff`,
  `mem_fullTCondi_ultrafilterRel_iff_forall_closed_open`.
- `\eqref{eq:pi-extension-of-condi}` & Theorem 2.14 (`\label{th:pi-extension}`, lines 601–614):
  `condiPi`, `fullTCondi_ultrafilterRel_eq_condiPi`, `ofSet_symm_condi_ofSet_eq_condiPi`,
  `piExtensionAlgebra`.
- $\sigma$-extension, $G_\rightarrowtriangle$, Theorem 2.15, and $\sigma \le \pi$ (lines 627–664):
  `condiSigmaOpenClosed`, `condiSigma`, `condiSigmaRel`,
  `mem_condiSigma_iff_exists_condiSigmaRel`, `condiSigma_univ_right`, `condiSigma_inter`,
  `sup_condiSigma_subset`, `SigmaExtension`, `stoneSigmaCondHom`, `condiSigma_subset_condiPi`,
  `IsSmooth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

namespace ConditionalAlgebra

/-! ### Characterization of $\rightarrowtriangle_{T_A}$ and the $\pi$-extension -/

section PiExtension

variable {A : Type*} [ConditionalAlgebra A]

/-- On basic clopen sets, `TFrame.fullTCondi (ultrafilterRel A)` coincides with
`StoneSpectrum.basicSet (a ▷ b)`. -/
theorem fullTCondi_ultrafilterRel_basicSet (a b : A) :
    TFrame.fullTCondi (ultrafilterRel A) (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b) =
      StoneSpectrum.basicSet (a ▷ b) :=
  TFrame.ComplexAlgebra.ofSet.injective <| by
    rw [← TFrame.ComplexAlgebra.condi_ofSet, ← stoneCondHom_apply, ← stoneCondHom_apply,
      ← ConditionalHomClass.map_condi, stoneCondHom_apply]

/-- Membership characterization of `TFrame.fullTCondi (ultrafilterRel A)` on basic clopen sets. -/
theorem mem_fullTCondi_ultrafilterRel_basicSet_iff {u : StoneSpectrum A} {a b : A} :
    u ∈ TFrame.fullTCondi (ultrafilterRel A) (StoneSpectrum.basicSet a)
        (StoneSpectrum.basicSet b) ↔ a ▷ b ∈ u := by
  rw [fullTCondi_ultrafilterRel_basicSet, StoneSpectrum.mem_basicSet]

/-- For `Y` closed and `O` open in `StoneSpectrum A`, `u ∈ Y ▷_{T_A} O` holds if and only if
there exist `a, b : A` with `Y ⊆ basicSet a`, `basicSet b ⊆ O`, and
`u ∈ basicSet a ▷_{T_A} basicSet b`. -/
theorem mem_fullTCondi_ultrafilterRel_closed_open_iff
    {Y O : Set (StoneSpectrum A)} (hY : IsClosed Y) (hO : IsOpen O) (u : StoneSpectrum A) :
    u ∈ TFrame.fullTCondi (ultrafilterRel A) Y O ↔
      ∃ a b : A, Y ⊆ StoneSpectrum.basicSet a ∧ StoneSpectrum.basicSet b ⊆ O ∧
        u ∈ TFrame.fullTCondi (ultrafilterRel A) (StoneSpectrum.basicSet a)
          (StoneSpectrum.basicSet b) := by
  refine ⟨fun hu ↦ ?_, fun ⟨a, b, hYa, hbO, hab⟩ ↦ ?_⟩
  · let FY : Order.PFilter A := pfilterOfSet Y
    let H : Order.PFilter A := conseqFilter u.toPFilter FY
    have hHO : closedOfPFilter H ⊆ O := by
      intro v hv
      have hYeq : Y = closedOfPFilter FY :=
        (closedOfPFilter_pfilterOfSet_of_isClosed hY).symm
      have hrel : ultrafilterRel A u Y v := by
        rw [hYeq, ultrafilterRel_closedOfPFilter_iff]
        exact mem_closedOfPFilter.mp hv
      exact (TFrame.mem_fullTCondi_iff.mp hu) Y Set.Subset.rfl v hrel
    obtain ⟨b, hbO, hHb⟩ := exists_mem_idealOfOpen_subset_basicSet
      (isClosed_closedOfPFilter H) hO hHO
    have hbH : b ∈ H := closedOfPFilter_subset_basicSet_iff.mp hHb
    obtain ⟨a, haFY, habu⟩ := mem_conseqFilter_iff.mp hbH
    refine ⟨a, b, mem_pfilterOfSet.mp haFY, mem_idealOfOpen.mp hbO, ?_⟩
    exact mem_fullTCondi_ultrafilterRel_basicSet_iff.mpr habu
  · exact (TFrame.fullTCondi_anti_left hYa) ((TFrame.fullTCondi_mono_right hbO) hab)

/-- Closed-open section formula for `TFrame.fullTCondi (ultrafilterRel A)`. -/
theorem fullTCondi_ultrafilterRel_closed_open_eq
    {Y O : Set (StoneSpectrum A)} (hY : IsClosed Y) (hO : IsOpen O) :
    TFrame.fullTCondi (ultrafilterRel A) Y O =
      ⋃ a ∈ pfilterOfSet Y, ⋃ b ∈ idealOfOpen O, StoneSpectrum.basicSet (a ▷ b) := by
  ext u
  rw [mem_fullTCondi_ultrafilterRel_closed_open_iff hY hO]
  simp only [Set.mem_iUnion, mem_pfilterOfSet, mem_idealOfOpen,
    mem_fullTCondi_ultrafilterRel_basicSet_iff, StoneSpectrum.mem_basicSet, exists_prop]
  exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ha, hb, hab⟩⟩

/-- Closed-subset characterization of `u ∈ U ▷_{T_A} V`: it holds if and only if for every closed
subset `Y ⊆ U` and every `v` with `ultrafilterRel A u Y v`, `v ∈ V`. -/
theorem mem_fullTCondi_ultrafilterRel_iff
    {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ TFrame.fullTCondi (ultrafilterRel A) U V ↔
      ∀ Y ⊆ U, IsClosed Y → ∀ v, ultrafilterRel A u Y v → v ∈ V := by
  rw [TFrame.mem_fullTCondi_iff]
  exact ⟨fun h Y hYU _ v hrel ↦ h Y hYU v hrel,
    fun h Z hZU v hrel ↦ h Z hZU (isClosed_of_ultrafilterRel hrel) v hrel⟩

/-- Closed-open approximation characterization: `u ∈ U ▷_{T_A} V` holds if and only if
`u ∈ Y ▷_{T_A} O` for all closed `Y ⊆ U` and open `O ⊇ V`. -/
theorem mem_fullTCondi_ultrafilterRel_iff_forall_closed_open
    {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ TFrame.fullTCondi (ultrafilterRel A) U V ↔
      ∀ Y ⊆ U, IsClosed Y → ∀ O, IsOpen O → V ⊆ O →
        u ∈ TFrame.fullTCondi (ultrafilterRel A) Y O := by
  refine ⟨fun hu Y hYU _ O _ hVO ↦
      (TFrame.fullTCondi_anti_left hYU) ((TFrame.fullTCondi_mono_right hVO) hu),
    fun h ↦ ?_⟩
  by_contra hnot
  rw [mem_fullTCondi_ultrafilterRel_iff] at hnot
  push Not at hnot
  obtain ⟨Y, hYU, hY, v, hrel, hvV⟩ := hnot
  have hvO : IsOpen ({v}ᶜ : Set (StoneSpectrum A)) := isClosed_singleton.isOpen_compl
  have hVO : V ⊆ ({v}ᶜ : Set (StoneSpectrum A)) := fun x hx hxv ↦ hvV (hxv ▸ hx)
  have huYO := h Y hYU hY ({v}ᶜ) hvO hVO
  exact (TFrame.mem_fullTCondi_iff.mp huYO) Y Set.Subset.rfl v hrel rfl

/-- The $\pi$-extension conditional operator `condiPi U V` on `Set (StoneSpectrum A)`:
the intersection over closed `Y ⊆ U` and open `O ⊇ V` of the union of `basicSet (a ▷ b)` over
`a ∈ pfilterOfSet Y` and `b ∈ idealOfOpen O`. -/
def condiPi (U V : Set (StoneSpectrum A)) : Set (StoneSpectrum A) :=
  ⋂ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ U}),
    ⋂ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ V ⊆ O}),
      ⋃ a ∈ pfilterOfSet Y.1, ⋃ b ∈ idealOfOpen O.1, StoneSpectrum.basicSet (a ▷ b)

/-- Definitional unfolding of `ConditionalAlgebra.condiPi`. -/
lemma condiPi_def (U V : Set (StoneSpectrum A)) :
    condiPi U V =
      ⋂ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ U}),
        ⋂ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ V ⊆ O}),
          ⋃ a ∈ pfilterOfSet Y.1, ⋃ b ∈ idealOfOpen O.1, StoneSpectrum.basicSet (a ▷ b) := rfl

@[simp, grind =]
lemma mem_condiPi_iff {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ condiPi U V ↔
      ∀ Y ⊆ U, IsClosed Y → ∀ O, IsOpen O → V ⊆ O →
        ∃ a ∈ pfilterOfSet Y, ∃ b ∈ idealOfOpen O, a ▷ b ∈ u := by
  simp only [condiPi_def, Set.mem_iInter, Set.mem_iUnion, StoneSpectrum.mem_basicSet, exists_prop,
    Subtype.forall, and_imp]
  exact ⟨fun h Y hYU hY O hO hVO ↦ h Y hY hYU O hO hVO,
    fun h Y hY hYU O hO hVO ↦ h Y hYU hY O hO hVO⟩

/-- On `StoneSpectrum A`, the complex conditional `TFrame.fullTCondi (ultrafilterRel A)` coincides
identically with `condiPi`. -/
theorem fullTCondi_ultrafilterRel_eq_condiPi (U V : Set (StoneSpectrum A)) :
    TFrame.fullTCondi (ultrafilterRel A) U V = condiPi U V := by
  ext u
  rw [mem_fullTCondi_ultrafilterRel_iff_forall_closed_open, mem_condiPi_iff]
  refine ⟨fun h Y hYU hY O hO hVO ↦ ?_, fun h Y hYU hY O hO hVO ↦ ?_⟩
  · have hmem := h Y hYU hY O hO hVO
    rw [fullTCondi_ultrafilterRel_closed_open_eq hY hO] at hmem
    simpa only [Set.mem_iUnion, StoneSpectrum.mem_basicSet, exists_prop] using hmem
  · rw [fullTCondi_ultrafilterRel_closed_open_eq hY hO]
    simpa only [Set.mem_iUnion, StoneSpectrum.mem_basicSet, exists_prop] using h Y hYU hY O hO hVO

/-- Condition `(C1)` for `condiPi`: `condiPi U Set.univ = Set.univ`. -/
@[simp, grind =]
theorem condiPi_univ_right (U : Set (StoneSpectrum A)) : condiPi U Set.univ = Set.univ := by
  rw [← fullTCondi_ultrafilterRel_eq_condiPi, TFrame.fullTCondi_univ_right]

/-- Condition `(C2)` for `condiPi`: `condiPi U V ∩ condiPi U W = condiPi U (V ∩ W)`. -/
@[simp, grind =]
theorem condiPi_inter (U V W : Set (StoneSpectrum A)) :
    condiPi U V ∩ condiPi U W = condiPi U (V ∩ W) := by
  simp only [← fullTCondi_ultrafilterRel_eq_condiPi, TFrame.fullTCondi_inter]

/-- Condition `(C3)` for `condiPi`: `condiPi (U ∪ V) W ⊆ condiPi U W ∩ condiPi V W`. -/
theorem union_condiPi_subset (U V W : Set (StoneSpectrum A)) :
    condiPi (U ∪ V) W ⊆ condiPi U W ∩ condiPi V W := by
  rw [← fullTCondi_ultrafilterRel_eq_condiPi, ← fullTCondi_ultrafilterRel_eq_condiPi,
    ← fullTCondi_ultrafilterRel_eq_condiPi]
  exact TFrame.union_fullTCondi_subset (ultrafilterRel A) U V W

/-- `condiPi` is antitone in its first argument. -/
theorem condiPi_anti_left {U₁ U₂ V : Set (StoneSpectrum A)} (h : U₁ ⊆ U₂) :
    condiPi U₂ V ⊆ condiPi U₁ V := by
  rw [← fullTCondi_ultrafilterRel_eq_condiPi, ← fullTCondi_ultrafilterRel_eq_condiPi]
  exact TFrame.fullTCondi_anti_left h

/-- `condiPi` is monotone in its second argument. -/
theorem condiPi_mono_right {U V₁ V₂ : Set (StoneSpectrum A)} (h : V₁ ⊆ V₂) :
    condiPi U V₁ ⊆ condiPi U V₂ := by
  rw [← fullTCondi_ultrafilterRel_eq_condiPi, ← fullTCondi_ultrafilterRel_eq_condiPi]
  exact TFrame.fullTCondi_mono_right h

/-- `condiPi` extends `▷` along Stone's basic-set embedding. -/
theorem condiPi_basicSet (a b : A) :
    condiPi (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b) =
      StoneSpectrum.basicSet (a ▷ b) := by
  rw [← fullTCondi_ultrafilterRel_eq_condiPi, fullTCondi_ultrafilterRel_basicSet]

/-- The conditional operation on `Em A` agrees with `condiPi` under
`TFrame.ComplexAlgebra.ofSet`. -/
theorem ofSet_symm_condi_ofSet_eq_condiPi (U V : Set (StoneSpectrum A)) :
    TFrame.ComplexAlgebra.ofSet.symm
        ((TFrame.ComplexAlgebra.ofSet U : Em A) ▷ TFrame.ComplexAlgebra.ofSet V) =
      condiPi U V := by
  rw [TFrame.ComplexAlgebra.condi_ofSet, Equiv.symm_apply_apply,
    fullTCondi_ultrafilterRel_eq_condiPi]

/-- For all `U, V : Em A`, `U ▷ V` in `Em A` is given by `condiPi`. -/
theorem em_condi_eq_condiPi (U V : Em A) :
    U ▷ V = TFrame.ComplexAlgebra.ofSet
      (condiPi (TFrame.ComplexAlgebra.ofSet.symm U) (TFrame.ComplexAlgebra.ofSet.symm V)) := by
  apply TFrame.ComplexAlgebra.ofSet.symm.injective
  rw [Equiv.symm_apply_apply, TFrame.ComplexAlgebra.ofSet_symm_condi,
    fullTCondi_ultrafilterRel_eq_condiPi]

variable (A) in
/-- Closure of conditional algebras under $\pi$-extensions: `Set (StoneSpectrum A)` equipped with
`condiPi` is a conditional algebra. -/
@[instance_reducible]
def piExtensionAlgebra : ConditionalAlgebra (Set (StoneSpectrum A)) :=
  mkConditionalAlgebraOfAntitone condiPi condiPi_univ_right condiPi_inter
    (fun _ _ _ h ↦ condiPi_anti_left h)

/-- Evaluating the conditional operator of `piExtensionAlgebra A` recovers `condiPi`. -/
lemma piExtensionAlgebra_condi (U V : Set (StoneSpectrum A)) :
    @ConditionalAlgebra.condi _ (piExtensionAlgebra A) U V = condiPi U V := rfl

end PiExtension

/-! ### The $\sigma$-extension, dual relation $G_\rightarrowtriangle$, and $\mathsf{CA}$ closure -/

section SigmaExtensionSection

variable {A : Type*} [ConditionalAlgebra A]

/-- The dual ternary relation $G_\rightarrowtriangle(u, Z, Y)$ on `StoneSpectrum A` associated with
the $\sigma$-extension: `∃ (I : Order.Ideal A) (F : Order.PFilter A),
Z = closedOfPFilter (complPFilter I) ∧ Y = closedOfPFilter F ∧ ∀ a ∈ I, ∀ b ∈ F, a ▷ b ∈ u`. -/
def condiSigmaRel (u : StoneSpectrum A) (Z Y : Set (StoneSpectrum A)) : Prop :=
  ∃ (I : Order.Ideal A) (F : Order.PFilter A),
    Z = closedOfPFilter (complPFilter I) ∧
      Y = closedOfPFilter F ∧
      ∀ a ∈ I, ∀ b ∈ F, a ▷ b ∈ u

/-- Definitional unfolding of `ConditionalAlgebra.condiSigmaRel`. -/
lemma condiSigmaRel_def (u : StoneSpectrum A) (Z Y : Set (StoneSpectrum A)) :
    condiSigmaRel u Z Y =
      ∃ (I : Order.Ideal A) (F : Order.PFilter A),
        Z = closedOfPFilter (complPFilter I) ∧
          Y = closedOfPFilter F ∧
          ∀ a ∈ I, ∀ b ∈ F, a ▷ b ∈ u := rfl

/-- Characterization of `ConditionalAlgebra.condiSigmaRel`. -/
lemma condiSigmaRel_iff {u : StoneSpectrum A} {Z Y : Set (StoneSpectrum A)} :
    condiSigmaRel u Z Y ↔
      ∃ (I : Order.Ideal A) (F : Order.PFilter A),
        Z = closedOfPFilter (complPFilter I) ∧
          Y = closedOfPFilter F ∧
          ∀ a ∈ I, ∀ b ∈ F, a ▷ b ∈ u := Iff.rfl

/-- Evaluation of `condiSigmaRel` on filter-closed sets `closedOfPFilter (complPFilter I)` and
`closedOfPFilter F`. -/
@[simp, grind =]
theorem condiSigmaRel_closedOfPFilter_iff {u : StoneSpectrum A}
    {I : Order.Ideal A} {F : Order.PFilter A} :
    condiSigmaRel u (closedOfPFilter (complPFilter I)) (closedOfPFilter F) ↔
      ∀ a ∈ I, ∀ b ∈ F, a ▷ b ∈ u := by
  refine ⟨fun ⟨I', F', hI, hF, hmem⟩ ↦ ?_, fun h ↦ ⟨I, F, rfl, rfl, h⟩⟩
  have hIeq : I = I' := complPFilter_injective (closedOfPFilter_injective hI)
  have hFeq : F = F' := closedOfPFilter_injective hF
  subst hIeq hFeq
  exact hmem

/-- If `condiSigmaRel u Z Y`, then `Z` is closed in `StoneSpectrum A`. -/
theorem isClosed_left_of_condiSigmaRel {u : StoneSpectrum A} {Z Y : Set (StoneSpectrum A)}
    (h : condiSigmaRel u Z Y) : IsClosed Z :=
  let ⟨I, _, hZ, _, _⟩ := h
  hZ ▸ isClosed_closedOfPFilter (complPFilter I)

/-- If `condiSigmaRel u Z Y`, then `Y` is closed in `StoneSpectrum A`. -/
theorem isClosed_right_of_condiSigmaRel {u : StoneSpectrum A} {Z Y : Set (StoneSpectrum A)}
    (h : condiSigmaRel u Z Y) : IsClosed Y :=
  let ⟨_, F, _, hY, _⟩ := h
  hY ▸ isClosed_closedOfPFilter F

/-- First-stage $\sigma$-extension conditional `condiSigmaOpenClosed O Y` on an open set `O` and a
closed set `Y`: `⋂ a ∈ idealOfOpen O, ⋂ b ∈ pfilterOfSet Y, StoneSpectrum.basicSet (a ▷ b)`. -/
def condiSigmaOpenClosed (O Y : Set (StoneSpectrum A)) : Set (StoneSpectrum A) :=
  ⋂ a ∈ idealOfOpen O, ⋂ b ∈ pfilterOfSet Y, StoneSpectrum.basicSet (a ▷ b)

/-- Definitional unfolding of `ConditionalAlgebra.condiSigmaOpenClosed`. -/
lemma condiSigmaOpenClosed_def (O Y : Set (StoneSpectrum A)) :
    condiSigmaOpenClosed O Y =
      ⋂ a ∈ idealOfOpen O, ⋂ b ∈ pfilterOfSet Y, StoneSpectrum.basicSet (a ▷ b) := rfl

@[simp, grind =]
lemma mem_condiSigmaOpenClosed_iff {O Y : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ condiSigmaOpenClosed O Y ↔
      ∀ a ∈ idealOfOpen O, ∀ b ∈ pfilterOfSet Y, a ▷ b ∈ u := by
  simp only [condiSigmaOpenClosed_def, Set.mem_iInter, StoneSpectrum.mem_basicSet]

/-- `condiSigmaOpenClosed` is antitone in its left (open) argument. -/
theorem condiSigmaOpenClosed_anti_left {O₁ O₂ Y : Set (StoneSpectrum A)} (h : O₁ ⊆ O₂) :
    condiSigmaOpenClosed O₂ Y ⊆ condiSigmaOpenClosed O₁ Y := fun _ hu ↦
  mem_condiSigmaOpenClosed_iff.mpr fun a ha b hb ↦ mem_condiSigmaOpenClosed_iff.mp hu a
    (mem_idealOfOpen.mpr ((mem_idealOfOpen.mp ha).trans h)) b hb

/-- `condiSigmaOpenClosed` is monotone in its right (closed) argument. -/
theorem condiSigmaOpenClosed_mono_right {O Y₁ Y₂ : Set (StoneSpectrum A)} (h : Y₁ ⊆ Y₂) :
    condiSigmaOpenClosed O Y₁ ⊆ condiSigmaOpenClosed O Y₂ := fun _ hu ↦
  mem_condiSigmaOpenClosed_iff.mpr fun a ha b hb ↦ mem_condiSigmaOpenClosed_iff.mp hu a ha b
    (mem_pfilterOfSet.mpr (h.trans (mem_pfilterOfSet.mp hb)))

/-- The $\sigma$-extension conditional operator `condiSigma U V` on `Set (StoneSpectrum A)`:
the union over open `O ⊇ U` and closed `Y ⊆ V` of `condiSigmaOpenClosed O Y`. -/
def condiSigma (U V : Set (StoneSpectrum A)) : Set (StoneSpectrum A) :=
  ⋃ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ U ⊆ O}),
    ⋃ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ V}),
      condiSigmaOpenClosed O.1 Y.1

/-- Definitional unfolding of `ConditionalAlgebra.condiSigma`. -/
lemma condiSigma_def (U V : Set (StoneSpectrum A)) :
    condiSigma U V =
      ⋃ (O : {O : Set (StoneSpectrum A) // IsOpen O ∧ U ⊆ O}),
        ⋃ (Y : {Y : Set (StoneSpectrum A) // IsClosed Y ∧ Y ⊆ V}),
          condiSigmaOpenClosed O.1 Y.1 := rfl

@[simp, grind =]
lemma mem_condiSigma_iff {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ condiSigma U V ↔
      ∃ O, IsOpen O ∧ U ⊆ O ∧ ∃ Y, IsClosed Y ∧ Y ⊆ V ∧
        ∀ a ∈ idealOfOpen O, ∀ b ∈ pfilterOfSet Y, a ▷ b ∈ u := by
  simp only [condiSigma_def, Set.mem_iUnion, mem_condiSigmaOpenClosed_iff, Subtype.exists,
    exists_prop]
  exact ⟨fun ⟨O, ⟨hO, hUO⟩, Y, ⟨hY, hYV⟩, h⟩ ↦ ⟨O, hO, hUO, Y, hY, hYV, h⟩,
    fun ⟨O, hO, hUO, Y, hY, hYV, h⟩ ↦ ⟨O, ⟨hO, hUO⟩, Y, ⟨hY, hYV⟩, h⟩⟩

/-- Relational characterization of `condiSigma` via `condiSigmaRel`:
`u ∈ condiSigma U V ↔ ∃ Z Y, condiSigmaRel u Z Y ∧ (Z ∩ U) ∪ (Y ∩ Vᶜ) = ∅`. -/
theorem mem_condiSigma_iff_exists_condiSigmaRel
    {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ condiSigma U V ↔
      ∃ Z Y, condiSigmaRel u Z Y ∧ (Z ∩ U) ∪ (Y ∩ Vᶜ) = ∅ := by
  rw [mem_condiSigma_iff]
  refine ⟨fun ⟨O, hO, hUO, Y, hY, hYV, hmem⟩ ↦ ?_, ?_⟩
  · refine ⟨Oᶜ, Y, ⟨idealOfOpen O, pfilterOfSet Y, ?_, ?_, hmem⟩, ?_⟩
    · exact compl_eq_closedOfPFilter_complPFilter_idealOfOpen hO
    · exact (closedOfPFilter_pfilterOfSet_of_isClosed hY).symm
    · rw [Set.union_empty_iff, ← Set.disjoint_iff_inter_eq_empty,
        ← Set.disjoint_iff_inter_eq_empty]
      exact ⟨Set.disjoint_compl_left_iff_subset.mpr hUO,
        Set.disjoint_compl_right_iff_subset.mpr hYV⟩
  · rintro ⟨Z, Y, ⟨I, F, rfl, rfl, hmem⟩, hemp⟩
    rw [Set.union_empty_iff, ← Set.disjoint_iff_inter_eq_empty,
      ← Set.disjoint_iff_inter_eq_empty] at hemp
    refine ⟨(closedOfPFilter (complPFilter I))ᶜ,
      isOpen_compl_closedOfPFilter_complPFilter I,
      Set.disjoint_left.mp hemp.1.symm,
      closedOfPFilter F, isClosed_closedOfPFilter F,
      Set.disjoint_compl_right_iff_subset.mp hemp.2, ?_⟩
    rw [idealOfOpen_compl_closedOfPFilter_complPFilter, pfilterOfSet_closedOfPFilter]
    exact hmem

/-- Disjointness variant of the `condiSigmaRel` characterization of `condiSigma`. -/
theorem mem_condiSigma_iff_exists_condiSigmaRel_disjoint
    {U V : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ condiSigma U V ↔
      ∃ Z Y, condiSigmaRel u Z Y ∧ Disjoint Z U ∧ Disjoint Y Vᶜ := by
  rw [mem_condiSigma_iff_exists_condiSigmaRel]
  simp only [Set.union_empty_iff, Set.disjoint_iff_inter_eq_empty]

/-- `condiSigma` is antitone in its first argument. -/
theorem condiSigma_anti_left {U₁ U₂ V : Set (StoneSpectrum A)} (h : U₁ ⊆ U₂) :
    condiSigma U₂ V ⊆ condiSigma U₁ V := fun _ hu ↦ by
  obtain ⟨O, hO, hU₂O, Y, hY, hYV, hmem⟩ := mem_condiSigma_iff.mp hu
  exact mem_condiSigma_iff.mpr ⟨O, hO, h.trans hU₂O, Y, hY, hYV, hmem⟩

/-- `condiSigma` is monotone in its second argument. -/
theorem condiSigma_mono_right {U V₁ V₂ : Set (StoneSpectrum A)} (h : V₁ ⊆ V₂) :
    condiSigma U V₁ ⊆ condiSigma U V₂ := fun _ hu ↦ by
  obtain ⟨O, hO, hUO, Y, hY, hYV₁, hmem⟩ := mem_condiSigma_iff.mp hu
  exact mem_condiSigma_iff.mpr ⟨O, hO, hUO, Y, hY, hYV₁.trans h, hmem⟩

/-- `condiSigma` extends `▷` along Stone's basic-set embedding:
`condiSigma (basicSet a) (basicSet b) = basicSet (a ▷ b)`. -/
theorem condiSigma_basicSet (a b : A) :
    condiSigma (StoneSpectrum.basicSet a) (StoneSpectrum.basicSet b) =
      StoneSpectrum.basicSet (a ▷ b) := by
  ext u
  rw [mem_condiSigma_iff, StoneSpectrum.mem_basicSet]
  refine ⟨fun ⟨O, _, haO, Y, _, hYb, hmem⟩ ↦ ?_, fun habu ↦ ?_⟩
  · exact hmem a (mem_idealOfOpen.mpr haO) b (mem_pfilterOfSet.mpr hYb)
  · refine ⟨StoneSpectrum.basicSet a, StoneSpectrum.isOpen_basicSet a, Set.Subset.rfl,
      StoneSpectrum.basicSet b, StoneSpectrum.isClosed_basicSet b, Set.Subset.rfl,
      fun a' ha' b' hb' ↦ ?_⟩
    have ha'a : a' ≤ a := StoneSpectrum.basicSet_subset_iff.mp (mem_idealOfOpen.mp ha')
    have hbb' : b ≤ b' := StoneSpectrum.basicSet_subset_iff.mp (mem_pfilterOfSet.mp hb')
    exact u.mem_of_le (condi_le_condi ha'a hbb') habu

/-- Condition `(C1)` for `condiSigma`: `condiSigma U Set.univ = Set.univ`. -/
@[simp, grind =]
theorem condiSigma_univ_right (U : Set (StoneSpectrum A)) : condiSigma U Set.univ = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun u ↦ mem_condiSigma_iff_exists_condiSigmaRel.mpr ?_
  refine ⟨∅, Set.univ, ⟨⊤, ⊥, ?_, ?_, fun a _ b hb ↦ ?_⟩, ?_⟩
  · rw [complPFilter_top, closedOfPFilter_top]
  · rw [closedOfPFilter_bot]
  · rw [Order.PFilter.mem_bot.mp hb, condi_top]
    exact u.top_mem
  · simp

/-- Condition `(C2)` for `condiSigma`: `condiSigma U V ∩ condiSigma U W = condiSigma U (V ∩ W)`. -/
@[simp, grind =]
theorem condiSigma_inter (U V W : Set (StoneSpectrum A)) :
    condiSigma U V ∩ condiSigma U W = condiSigma U (V ∩ W) := by
  refine Set.Subset.antisymm (fun u ⟨huV, huW⟩ ↦ ?_)
    (Set.subset_inter (condiSigma_mono_right Set.inter_subset_left)
      (condiSigma_mono_right Set.inter_subset_right))
  obtain ⟨Z₁, Y₁, ⟨I₁, F₁, rfl, rfl, hmem₁⟩, hdisj₁⟩ :=
    mem_condiSigma_iff_exists_condiSigmaRel_disjoint.mp huV
  obtain ⟨Z₂, Y₂, ⟨I₂, F₂, rfl, rfl, hmem₂⟩, hdisj₂⟩ :=
    mem_condiSigma_iff_exists_condiSigmaRel_disjoint.mp huW
  refine mem_condiSigma_iff_exists_condiSigmaRel_disjoint.mpr
    ⟨closedOfPFilter (complPFilter (I₁ ⊓ I₂)), closedOfPFilter (F₁ ⊔ F₂),
      condiSigmaRel_closedOfPFilter_iff.mpr fun a ha b hb ↦ ?_, ?_, ?_⟩
  · obtain ⟨c, hc, d, hd, hcd⟩ := pfilter_mem_sup_iff_exists.mp hb
    have hinf : a ▷ (c ⊓ d) ∈ u := by
      rw [← condi_inf]
      exact u.inf_mem_iff.mpr ⟨hmem₁ a ha.1 c hc, hmem₂ a ha.2 d hd⟩
    exact u.mem_of_le (condi_mono_right hcd) hinf
  · rw [closedOfPFilter_complPFilter_inf, Set.disjoint_union_left]
    exact ⟨hdisj₁.1, hdisj₂.1⟩
  · rw [closedOfPFilter_sup, Set.compl_inter, Set.disjoint_union_right]
    exact ⟨Set.disjoint_of_subset_left Set.inter_subset_left hdisj₁.2,
      Set.disjoint_of_subset_left Set.inter_subset_right hdisj₂.2⟩

/-- Condition `(C3)` for `condiSigma`: `condiSigma (U ∪ V) W ⊆ condiSigma U W ∩ condiSigma V W`. -/
theorem sup_condiSigma_subset (U V W : Set (StoneSpectrum A)) :
    condiSigma (U ∪ V) W ⊆ condiSigma U W ∩ condiSigma V W :=
  Set.subset_inter (condiSigma_anti_left Set.subset_union_left)
    (condiSigma_anti_left Set.subset_union_right)

end SigmaExtensionSection

/-- The $\sigma$-extension conditional algebra
$(\mathcal{P}(\mathrm{Ul}(A)), \rightarrowtriangle^\sigma)$ of a conditional algebra `A`. -/
def SigmaExtension (A : Type*) [ConditionalAlgebra A] : Type _ := Set (StoneSpectrum A)

namespace SigmaExtension

variable {A : Type*} [ConditionalAlgebra A]

/-- Canonical equivalence identifying `Set (StoneSpectrum A)` with `SigmaExtension A`. -/
def ofSet : Set (StoneSpectrum A) ≃ SigmaExtension A := Equiv.refl (Set (StoneSpectrum A))

/-- Power-set `BooleanAlgebra` structure on `SigmaExtension A`. -/
instance instBooleanAlgebra : BooleanAlgebra (SigmaExtension A) :=
  inferInstanceAs (BooleanAlgebra (Set (StoneSpectrum A)))

/-- Point membership on `SigmaExtension A` inherited from `Set (StoneSpectrum A)`. -/
instance instMembership : Membership (StoneSpectrum A) (SigmaExtension A) :=
  inferInstanceAs (Membership (StoneSpectrum A) (Set (StoneSpectrum A)))

/-- `SigmaExtension A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (SigmaExtension A) :=
  let ⟨u⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  ⟨⊥, ⊤, fun h ↦ Set.notMem_empty u (by
    have hu : u ∈ (⊥ : SigmaExtension A) := by rw [h]; trivial
    exact hu)⟩

/-- `SigmaExtension A` is a conditional algebra under `condiSigma`, witnessing closure of
conditional algebras under $\sigma$-extensions. -/
instance instConditionalAlgebra : ConditionalAlgebra (SigmaExtension A) where
  condi U V := ofSet (condiSigma (ofSet.symm U) (ofSet.symm V))
  condi_top U := condiSigma_univ_right U
  condi_inf U V W := condiSigma_inter U V W
  sup_condi_le U V W := sup_condiSigma_subset U V W

@[ext] theorem ext {U V : SigmaExtension A} (h : ∀ u, u ∈ U ↔ u ∈ V) : U = V := Set.ext h
@[simp, grind =] lemma mem_ofSet_iff {U : Set (StoneSpectrum A)} {u : StoneSpectrum A} :
    u ∈ (ofSet U : SigmaExtension A) ↔ u ∈ U := Iff.rfl
@[simp, grind =] lemma mem_ofSet_symm_iff {U : SigmaExtension A} {u : StoneSpectrum A} :
    u ∈ (ofSet.symm U : Set (StoneSpectrum A)) ↔ u ∈ U := Iff.rfl
@[simp, grind =] lemma ofSet_top : (ofSet Set.univ : SigmaExtension A) = ⊤ := rfl
@[simp, grind =] lemma ofSet_bot : (ofSet ∅ : SigmaExtension A) = ⊥ := rfl
@[simp, grind =] lemma ofSet_compl (U : Set (StoneSpectrum A)) :
    (ofSet Uᶜ : SigmaExtension A) = (ofSet U)ᶜ := rfl
@[simp, grind =] lemma ofSet_union (U V : Set (StoneSpectrum A)) :
    (ofSet (U ∪ V) : SigmaExtension A) = ofSet U ⊔ ofSet V := rfl
@[simp, grind =] lemma ofSet_inter (U V : Set (StoneSpectrum A)) :
    (ofSet (U ∩ V) : SigmaExtension A) = ofSet U ⊓ ofSet V := rfl
@[simp, grind =] lemma ofSet_le_ofSet {U V : Set (StoneSpectrum A)} :
    (ofSet U : SigmaExtension A) ≤ ofSet V ↔ U ⊆ V := Iff.rfl
@[simp, grind =] lemma condi_ofSet (U V : Set (StoneSpectrum A)) :
    (ofSet U ▷ ofSet V : SigmaExtension A) = ofSet (condiSigma U V) := rfl
@[simp, grind =] lemma ofSet_symm_condi (U V : SigmaExtension A) :
    (ofSet.symm (U ▷ V) : Set (StoneSpectrum A)) = condiSigma (ofSet.symm U) (ofSet.symm V) := rfl

end SigmaExtension

section SigmaHomAndComparison

variable {A : Type*} [ConditionalAlgebra A]

variable (A) in
/-- Stone embedding of `A` into its $\sigma$-extension `SigmaExtension A`. -/
def stoneSigmaCondHom : ConditionalHom A (SigmaExtension A) where
  toFun a := SigmaExtension.ofSet (StoneSpectrum.basicSet a)
  map_sup' a b := by rw [StoneSpectrum.basicSet_sup, SigmaExtension.ofSet_union]
  map_inf' a b := by rw [StoneSpectrum.basicSet_inf, SigmaExtension.ofSet_inter]
  map_top' := by rw [StoneSpectrum.basicSet_top, SigmaExtension.ofSet_top]
  map_bot' := by rw [StoneSpectrum.basicSet_bot, SigmaExtension.ofSet_bot]
  map_condi' a b := by rw [SigmaExtension.condi_ofSet, condiSigma_basicSet]

@[simp, grind =] lemma stoneSigmaCondHom_apply (a : A) :
    stoneSigmaCondHom A a = SigmaExtension.ofSet (StoneSpectrum.basicSet a) := rfl

/-- Membership characterization for `ConditionalAlgebra.stoneSigmaCondHom`. -/
lemma mem_stoneSigmaCondHom_iff {a : A} {u : StoneSpectrum A} :
    u ∈ stoneSigmaCondHom A a ↔ a ∈ u := by
  rw [stoneSigmaCondHom_apply, SigmaExtension.mem_ofSet_iff, StoneSpectrum.mem_basicSet]

/-- The Stone representation homomorphism `ConditionalAlgebra.stoneSigmaCondHom A` is injective. -/
theorem stoneSigmaCondHom_injective : Function.Injective (stoneSigmaCondHom A) := fun _ _ h ↦
  StoneSpectrum.basicSet_injective (SigmaExtension.ofSet.injective h)

/-- `ConditionalAlgebra.stoneSigmaCondHom A` reflects and preserves order. -/
theorem stoneSigmaCondHom_le_iff {a b : A} :
    stoneSigmaCondHom A a ≤ stoneSigmaCondHom A b ↔ a ≤ b := by
  rw [stoneSigmaCondHom_apply, stoneSigmaCondHom_apply, SigmaExtension.ofSet_le_ofSet,
    StoneSpectrum.basicSet_subset_iff]

/-- **Comparison $\sigma \le \pi$**: For all `U, V : Set (StoneSpectrum A)`,
`condiSigma U V ⊆ condiPi U V`. -/
theorem condiSigma_subset_condiPi (U V : Set (StoneSpectrum A)) :
    condiSigma U V ⊆ condiPi U V := by
  intro u hu
  rw [mem_condiSigma_iff] at hu
  rw [mem_condiPi_iff]
  obtain ⟨O, hO, hUO, Y₀, hY₀, hY₀V, hmem⟩ := hu
  intro Y hYU hY O' hO' hVO'
  obtain ⟨a, haY, haO⟩ := exists_mem_pfilterOfSet_mem_idealOfOpen hY hO (hYU.trans hUO)
  obtain ⟨b, hbY₀, hbO'⟩ := exists_mem_pfilterOfSet_mem_idealOfOpen hY₀ hO' (hY₀V.trans hVO')
  exact ⟨a, haY, b, hbO', hmem a haO b hbY₀⟩

/-- Comparison between `condiSigma` and `TFrame.fullTCondi (ultrafilterRel A)`. -/
theorem condiSigma_subset_fullTCondi_ultrafilterRel (U V : Set (StoneSpectrum A)) :
    condiSigma U V ⊆ TFrame.fullTCondi (ultrafilterRel A) U V := by
  rw [fullTCondi_ultrafilterRel_eq_condiPi]
  exact condiSigma_subset_condiPi U V

end SigmaHomAndComparison

/-- A conditional algebra `A` is smooth if its $\pi$- and $\sigma$-extensions coincide for all
pairs of subsets of `StoneSpectrum A`. -/
def IsSmooth (A : Type*) [ConditionalAlgebra A] : Prop :=
  ∀ U V : Set (StoneSpectrum A), condiSigma U V = condiPi U V

/-- Definitional unfolding of `ConditionalAlgebra.IsSmooth`. -/
lemma isSmooth_def (A : Type*) [ConditionalAlgebra A] :
    IsSmooth A = ∀ U V : Set (StoneSpectrum A), condiSigma U V = condiPi U V := rfl

/-- `IsSmooth A` holds iff `condiPi U V ⊆ condiSigma U V` for all `U, V`. -/
theorem isSmooth_iff_subset {A : Type*} [ConditionalAlgebra A] :
    IsSmooth A ↔ ∀ U V : Set (StoneSpectrum A), condiPi U V ⊆ condiSigma U V :=
  ⟨fun h U V ↦ (h U V).superset,
    fun h U V ↦ Set.Subset.antisymm (condiSigma_subset_condiPi U V) (h U V)⟩

end ConditionalAlgebra

end Papers.arxiv_2404_13480
