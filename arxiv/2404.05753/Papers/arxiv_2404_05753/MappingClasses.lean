module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "On a useful lemma that
   relates quasi-nonexpansive and demicontractive mappings in Hilbert spaces", arXiv:2404.05753
   (v1), https://arxiv.org/abs/2404.05753. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonexpansive-Type Self-Mapping Classes, Inclusion Relations, and Venn Diagram Classification

This module formalizes the self-mapping operator classes $\mathcal{NE}$, $\mathcal{QNE}$,
$\mathcal{SPC}$, and $\mathcal{DC}$, their inclusion relations, concrete interval and half-line
benchmark mappings, compiled-source discrepancy disproofs and sharp repairs, and the complete
$16$-atom Boolean Venn diagram classification for Sections 1 and 2 of `arXiv:2404.05753v1` under
standard Lean axioms.

## Main declarations

- `IsKDemicontractiveOn`, `isKDemicontractiveOn_def`, `isKDemicontractiveOn_iff`,
  `isKDemicontractiveOn_iff_isDemicontractiveOn`, `IsKDemicontractiveOn.mono_const`
- `nonexpansiveClass`, `nonexpansiveClass_def`, `mem_nonexpansiveClass_iff`,
  `quasiNonexpansiveClass`, `quasiNonexpansiveClass_def`, `mem_quasiNonexpansiveClass_iff`,
  `strictlyPseudocontractiveClass`, `strictlyPseudocontractiveClass_def`,
  `mem_strictlyPseudocontractiveClass_iff`, `exists_isStrictlyPseudocontractiveOn_iff_Ioo`,
  `exists_isStrictlyPseudocontractiveOn_iff_Ico`, `demicontractiveClass`,
  `demicontractiveClass_def`, `mem_demicontractiveClass_iff`,
  `exists_isKDemicontractiveOn_iff_isDemicontractiveOn`, `exists_isKDemicontractiveOn_iff_Ico`
- `nonexpansiveClass_subset_strictlyPseudocontractiveClass`,
  `quasiNonexpansiveClass_subset_demicontractiveClass`,
  `nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass`,
  `nonexpansiveClass_inter_demicontractiveClass_eq`,
  `mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass`,
  `IsStrictlyPseudocontractiveOn.continuousOn`
- `unitShiftMap`, `isNonexpansiveOn_unitShiftMap_Icc`, `fixedPointsOn_unitShiftMap_Icc`,
  `not_isQuasiNonexpansiveOn_unitShiftMap_Icc`, `not_mapsTo_unitShiftMap_Icc`,
  `unitShiftMap_notMem_nonexpansiveClass_Icc`,
  `strictlyPseudocontractiveClass_Icc_subset_demicontractiveClass_Icc`,
  `nonexpansiveClass_Icc_subset_quasiNonexpansiveClass_Icc`,
  `unitShiftMap_mem_nonexpansiveClass_Ici`, `fixedPointsOn_unitShiftMap_Ici`,
  `unitShiftMap_notMem_quasiNonexpansiveClass_Ici`,
  `unitShiftMap_notMem_demicontractiveClass_Ici`,
  `not_nonexpansiveClass_subset_quasiNonexpansiveClass_Ici`
- `twoSubMap`, `twoSubMap_mem_nonexpansiveClass`, `twoSubMap_mem_quasiNonexpansiveClass`,
  `fixedPointsOn_twoSubMap`, `nonexpansiveClass_inter_quasiNonexpansiveClass_nonempty`
- `invMap`, `mapsTo_invMap`, `fixedPointsOn_invMap`, `fixedPointsOn_invMap_nonempty`,
  `isStrictlyPseudocontractiveOn_invMap`, `invMap_mem_strictlyPseudocontractiveClass`,
  `invMap_notMem_nonexpansiveClass`, `nonexpansiveClass_ssubset_strictlyPseudocontractiveClass`,
  `invMap_mem_demicontractiveClass`, `invMap_notMem_quasiNonexpansiveClass`
- `rationalMap`, `mapsTo_rationalMap`, `fixedPointsOn_rationalMap`,
  `fixedPointsOn_rationalMap_nonempty`, `rationalMap_mem_quasiNonexpansiveClass`,
  `rationalMap_notMem_nonexpansiveClass`, `isStrictlyPseudocontractiveOn_rationalMap`,
  `rationalMap_mem_strictlyPseudocontractiveClass`,
  `not_isStrictlyPseudocontractiveOn_rationalMap_of_lt`, `stepHalfMap`,
  `fixedPointsOn_stepHalfMap_Icc`, `stepHalfMap_mem_quasiNonexpansiveClass_Icc`,
  `stepHalfMap_notMem_nonexpansiveClass_Icc`,
  `stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc`,
  `not_quasiNonexpansiveClass_subset_strictlyPseudocontractiveClass_Icc`
- `piecewiseConstMap`, `piecewiseConstMap_eq_ite_lt_of_le_one`, `mapsTo_piecewiseConstMap_Icc`,
  `fixedPointsOn_piecewiseConstMap_Icc`, `fixedPointsOn_piecewiseConstMap_Icc_nonempty`,
  `isKDemicontractiveOn_piecewiseConstMap_Icc`, `piecewiseConstMap_mem_demicontractiveClass_Icc`,
  `piecewiseConstMap_notMem_nonexpansiveClass_Icc`,
  `piecewiseConstMap_notMem_quasiNonexpansiveClass_Icc`,
  `piecewiseConstMap_notMem_strictlyPseudocontractiveClass_Icc`,
  `quasiNonexpansiveClass_ssubset_demicontractiveClass`
- `hasClassProfile`, `piecewiseLinearShiftMap`, `reflectedClampMap`, `twoMulAddOneMap`,
  `exists_hasClassProfile_Ici_iff`, `exists_selfMap_hasClassProfile_Ici_iff`,
  `exists_hilbert_hasClassProfile_iff`

## Source correspondence

Anchored to `CMI_2024_1_Lemma.tex` (`arXiv:2404.05753v1`):
- `\label{def1}`:
  `IsKDemicontractiveOn`, `nonexpansiveClass`, `quasiNonexpansiveClass`,
  `strictlyPseudocontractiveClass`, `demicontractiveClass`
- `\label{ex0}`: `unitShiftMap`, `isNonexpansiveOn_unitShiftMap_Icc`,
  `fixedPointsOn_unitShiftMap_Icc`, `not_isQuasiNonexpansiveOn_unitShiftMap_Icc`,
  `not_mapsTo_unitShiftMap_Icc`, `nonexpansiveClass_Icc_subset_quasiNonexpansiveClass_Icc`,
  `unitShiftMap_mem_nonexpansiveClass_Ici`, `unitShiftMap_notMem_quasiNonexpansiveClass_Ici`
- `\label{ex1}`: `twoSubMap`, `twoSubMap_mem_nonexpansiveClass`,
  `twoSubMap_mem_quasiNonexpansiveClass`, `fixedPointsOn_twoSubMap`
- `\label{lem1}`:
  `nonexpansiveClass_subset_strictlyPseudocontractiveClass`,
  `quasiNonexpansiveClass_subset_demicontractiveClass`
- `\label{ex2}`: `invMap`, `fixedPointsOn_invMap_nonempty`, `isStrictlyPseudocontractiveOn_invMap`,
  `invMap_mem_strictlyPseudocontractiveClass`, `invMap_notMem_nonexpansiveClass`,
  `nonexpansiveClass_ssubset_strictlyPseudocontractiveClass`, `invMap_mem_demicontractiveClass`,
  `invMap_notMem_quasiNonexpansiveClass`
- `\label{ex3}`: `rationalMap`, `fixedPointsOn_rationalMap_nonempty`,
  `rationalMap_mem_quasiNonexpansiveClass`, `rationalMap_notMem_nonexpansiveClass`,
  `isStrictlyPseudocontractiveOn_rationalMap`, `rationalMap_mem_strictlyPseudocontractiveClass`,
  `stepHalfMap`, `stepHalfMap_mem_quasiNonexpansiveClass_Icc`,
  `stepHalfMap_notMem_nonexpansiveClass_Icc`,
  `stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc`
- `\label{ex4}`: `piecewiseConstMap`, `fixedPointsOn_piecewiseConstMap_Icc_nonempty`,
  `piecewiseConstMap_mem_demicontractiveClass_Icc`,
  `piecewiseConstMap_notMem_nonexpansiveClass_Icc`,
  `piecewiseConstMap_notMem_quasiNonexpansiveClass_Icc`,
  `piecewiseConstMap_notMem_strictlyPseudocontractiveClass_Icc`,
  `quasiNonexpansiveClass_ssubset_demicontractiveClass`
- Figure 1 (`CMI_2024_1_Lemma.tex:285-314`): `hasClassProfile`, `piecewiseLinearShiftMap`,
  `reflectedClampMap`, `twoMulAddOneMap`, `exists_hasClassProfile_Ici_iff`,
  `exists_selfMap_hasClassProfile_Ici_iff`, `exists_hilbert_hasClassProfile_iff`

## Formalization Notes

1. In `\label{ex0}` (`arXiv:2404.05753v1`), $T_1(x) = 1 + x$ does not map $C = [0, 1]$ into
   $[0, 1]$ ($T_1(1) = 2 \notin [0, 1]$); moreover, on any nonempty compact interval $[a, b]$,
   every continuous self-map has a fixed point by the intermediate value theorem, so
   $\mathcal{NE} \subseteq \mathcal{QNE}$ and $\mathcal{SPC} \subseteq \mathcal{DC}$ on $[a, b]$.
   Replacing $[0, 1]$ by the closed convex ray $[0, \infty)$ repairs $T_1$ as a genuine self-map in
   $\mathcal{NE} \setminus \mathcal{QNE}$.
2. In `\label{ex3}` (`arXiv:2404.05753v1`), Claim 4 asserts $T_4 \notin \mathcal{SPC}$ for
   $T_4(x) = (x^2 + 2)/(x + 1)$ on $[0, 2]$ by testing $(x, y) = (0, 1/3)$ and inferring a
   contradiction from $5/12 > 1/3$ and $k > 0$, overlooking $+k(3/4)^2$ on the right-hand side
   (satisfied for $k \ge 1/9$). In fact, $T_4$ is $(1/3)$-strictly pseudocontractive on both
   $[0, 2]$ and $[0, \infty)$, with $1/3$ sharp. The discontinuous monotone step self-map
   `stepHalfMap` repairs $\mathcal{QNE} \setminus (\mathcal{NE} \cup \mathcal{SPC})$ on both
   $[0, 2]$ and $[0, \infty)$.
3. In Figure 1 (`arXiv:2404.05753v1`, lines 285–314), the rectangles depict
   $\mathcal{NE} \cap \mathcal{DC} \not\subseteq \mathcal{QNE}$, place $T_3$ in
   $\mathcal{SPC} \setminus \mathcal{DC}$ despite $\mathrm{Fix}(T_3) = \{1\} \ne \emptyset$
   forcing $T_3 \in \mathcal{DC}$, and place $T_4$ outside $\mathcal{SPC}$. We prove
   $\mathcal{NE} \cap \mathcal{DC} = \mathcal{NE} \cap \mathcal{QNE}$ and characterize all
   realizable Boolean membership profiles on $[0, \infty)$ ($8$ out of $16$ atoms).
-/

@[expose] public section

namespace Papers.arxiv_2404_05753

section MappingClasses

variable {E : Type*} [NormedAddCommGroup E]

/-- Paper-literal $k$-demicontractivity on $C \subseteq E$ with positive constant $0 < k < 1$:
$C \cap \mathrm{Fix}(T)$ is nonempty, $0 < k < 1$, and
$\|T(x) - y\|^2 \le \|x - y\|^2 + k \|x - T(x)\|^2$ for all $x \in C$ and
$y \in C \cap \mathrm{Fix}(T)$. -/
def IsKDemicontractiveOn (C : Set E) (k : ℝ) (T : E → E) : Prop :=
  (fixedPointsOn C T).Nonempty ∧ 0 < k ∧ k < 1 ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ fixedPointsOn C T →
      ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖x - T x‖ ^ 2

theorem isKDemicontractiveOn_def (C : Set E) (k : ℝ) (T : E → E) :
    IsKDemicontractiveOn C k T = ((fixedPointsOn C T).Nonempty ∧ 0 < k ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ fixedPointsOn C T →
        ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖x - T x‖ ^ 2) := rfl

@[simp, grind =]
theorem isKDemicontractiveOn_iff {C : Set E} {k : ℝ} {T : E → E} :
    IsKDemicontractiveOn C k T ↔ (fixedPointsOn C T).Nonempty ∧ 0 < k ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ fixedPointsOn C T →
        ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖x - T x‖ ^ 2 := Iff.rfl

/-- `IsKDemicontractiveOn` is equivalent to `0 < k` together with `IsDemicontractiveOn`. -/
theorem isKDemicontractiveOn_iff_isDemicontractiveOn {C : Set E} {k : ℝ} {T : E → E} :
    IsKDemicontractiveOn C k T ↔ 0 < k ∧ IsDemicontractiveOn C k T := by
  rw [isKDemicontractiveOn_iff, isDemicontractiveOn_iff]; tauto

/-- Monotonicity of `IsKDemicontractiveOn` in the constant $0 < k_1 \le k_2 < 1$. -/
theorem IsKDemicontractiveOn.mono_const {C : Set E} {k₁ k₂ : ℝ} {T : E → E}
    (hT : IsKDemicontractiveOn C k₁ T) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    IsKDemicontractiveOn C k₂ T := by
  rw [isKDemicontractiveOn_iff_isDemicontractiveOn] at hT ⊢
  exact ⟨lt_of_lt_of_le hT.1 hk₁₂, hT.2.mono_const hk₁₂ hk₂⟩

/-- The class $\mathcal{NE}$ of nonexpansive self-mappings $T : C \to C$. -/
def nonexpansiveClass (C : Set E) : Set (E → E) := {T | Set.MapsTo T C C ∧ IsNonexpansiveOn C T}

theorem nonexpansiveClass_def (C : Set E) :
    nonexpansiveClass C = {T | Set.MapsTo T C C ∧ IsNonexpansiveOn C T} := rfl

@[simp, grind =]
theorem mem_nonexpansiveClass_iff {C : Set E} {T : E → E} :
    T ∈ nonexpansiveClass C ↔ Set.MapsTo T C C ∧ IsNonexpansiveOn C T := Iff.rfl

/-- The class $\mathcal{QNE}$ of quasi-nonexpansive self-mappings $T : C \to C$. -/
def quasiNonexpansiveClass (C : Set E) : Set (E → E) :=
  {T | Set.MapsTo T C C ∧ IsQuasiNonexpansiveOn C T}

theorem quasiNonexpansiveClass_def (C : Set E) :
    quasiNonexpansiveClass C = {T | Set.MapsTo T C C ∧ IsQuasiNonexpansiveOn C T} := rfl

@[simp, grind =]
theorem mem_quasiNonexpansiveClass_iff {C : Set E} {T : E → E} :
    T ∈ quasiNonexpansiveClass C ↔ Set.MapsTo T C C ∧ IsQuasiNonexpansiveOn C T := Iff.rfl

/-- The class $\mathcal{SPC}$ of Browder–Petryshyn $k$-strictly pseudocontractive self-mappings
$T : C \to C$. -/
def strictlyPseudocontractiveClass (C : Set E) : Set (E → E) :=
  {T | Set.MapsTo T C C ∧ ∃ k, IsStrictlyPseudocontractiveOn C k T}

theorem strictlyPseudocontractiveClass_def (C : Set E) :
    strictlyPseudocontractiveClass C =
      {T | Set.MapsTo T C C ∧ ∃ k, IsStrictlyPseudocontractiveOn C k T} := rfl

@[simp, grind =]
theorem mem_strictlyPseudocontractiveClass_iff {C : Set E} {T : E → E} :
    T ∈ strictlyPseudocontractiveClass C ↔
      Set.MapsTo T C C ∧ ∃ k, IsStrictlyPseudocontractiveOn C k T := Iff.rfl

/-- Existence of $k < 1$ making $T$ $k$-strictly pseudocontractive on $C$ is equivalent to
existence of such a $k \in (0, 1)$. -/
theorem exists_isStrictlyPseudocontractiveOn_iff_Ioo {C : Set E} {T : E → E} :
    (∃ k, IsStrictlyPseudocontractiveOn C k T) ↔
      ∃ k ∈ Set.Ioo (0 : ℝ) 1, IsStrictlyPseudocontractiveOn C k T := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hk1 : k < 1 := (isStrictlyPseudocontractiveOn_iff.mp hk).1
  exact ⟨max k (1 / 2), ⟨lt_max_of_lt_right (by norm_num), max_lt hk1 (by norm_num)⟩,
    hk.mono_const (le_max_left k (1 / 2)) (max_lt hk1 (by norm_num))⟩

/-- Existence of $k < 1$ making $T$ $k$-strictly pseudocontractive on $C$ is equivalent to
existence of such a $k \in [0, 1)$. -/
theorem exists_isStrictlyPseudocontractiveOn_iff_Ico {C : Set E} {T : E → E} :
    (∃ k, IsStrictlyPseudocontractiveOn C k T) ↔
      ∃ k ∈ Set.Ico (0 : ℝ) 1, IsStrictlyPseudocontractiveOn C k T := by
  refine ⟨fun h ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  obtain ⟨k, hkIoo, hk⟩ := exists_isStrictlyPseudocontractiveOn_iff_Ioo.mp h
  exact ⟨k, ⟨hkIoo.1.le, hkIoo.2⟩, hk⟩

/-- The class $\mathcal{DC}$ of $k$-demicontractive self-mappings $T : C \to C$. -/
def demicontractiveClass (C : Set E) : Set (E → E) :=
  {T | Set.MapsTo T C C ∧ ∃ k, IsKDemicontractiveOn C k T}

theorem demicontractiveClass_def (C : Set E) :
    demicontractiveClass C = {T | Set.MapsTo T C C ∧ ∃ k, IsKDemicontractiveOn C k T} := rfl

@[simp, grind =]
theorem mem_demicontractiveClass_iff {C : Set E} {T : E → E} :
    T ∈ demicontractiveClass C ↔ Set.MapsTo T C C ∧ ∃ k, IsKDemicontractiveOn C k T := Iff.rfl

/-- Existence of $0 < k < 1$ with `IsKDemicontractiveOn C k T` is equivalent to existence of
$k < 1$ with `IsDemicontractiveOn C k T`. -/
theorem exists_isKDemicontractiveOn_iff_isDemicontractiveOn {C : Set E} {T : E → E} :
    (∃ k, IsKDemicontractiveOn C k T) ↔ ∃ k, IsDemicontractiveOn C k T := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, (isKDemicontractiveOn_iff_isDemicontractiveOn.mp hk).2⟩, fun ⟨k, hk⟩ ↦
    ⟨max k (1 / 2), isKDemicontractiveOn_iff_isDemicontractiveOn.mpr
      ⟨lt_max_of_lt_right (by norm_num),
        hk.mono_const (le_max_left k (1 / 2)) (max_lt (isDemicontractiveOn_iff.mp hk).2.1
          (by norm_num))⟩⟩⟩

/-- Existence of $0 < k < 1$ with `IsKDemicontractiveOn C k T` is equivalent to existence of
$k \in [0, 1)$ with `IsDemicontractiveOn C k T`. -/
theorem exists_isKDemicontractiveOn_iff_Ico {C : Set E} {T : E → E} :
    (∃ k, IsKDemicontractiveOn C k T) ↔
      ∃ k ∈ Set.Ico (0 : ℝ) 1, IsDemicontractiveOn C k T := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦
    exists_isKDemicontractiveOn_iff_isDemicontractiveOn.mpr ⟨k, hk⟩⟩
  obtain ⟨hk0, hdemi⟩ := isKDemicontractiveOn_iff_isDemicontractiveOn.mp hk
  exact ⟨k, ⟨hk0.le, (isDemicontractiveOn_iff.mp hdemi).2.1⟩, hdemi⟩

/-- Inclusion $\mathcal{NE} \subseteq \mathcal{SPC}$ on any subset $C \subseteq E$. -/
theorem nonexpansiveClass_subset_strictlyPseudocontractiveClass (C : Set E) :
    nonexpansiveClass C ⊆ strictlyPseudocontractiveClass C := fun _ hT ↦ by
  obtain ⟨hMaps, hNE⟩ := mem_nonexpansiveClass_iff.mp hT
  exact mem_strictlyPseudocontractiveClass_iff.mpr
    ⟨hMaps, 0, hNE.isStrictlyPseudocontractiveOn_zero⟩

/-- Inclusion $\mathcal{QNE} \subseteq \mathcal{DC}$ on any subset $C \subseteq E$. -/
theorem quasiNonexpansiveClass_subset_demicontractiveClass (C : Set E) :
    quasiNonexpansiveClass C ⊆ demicontractiveClass C := fun _ hT ↦ by
  obtain ⟨hMaps, hQNE⟩ := mem_quasiNonexpansiveClass_iff.mp hT
  rw [mem_demicontractiveClass_iff, exists_isKDemicontractiveOn_iff_isDemicontractiveOn]
  exact ⟨hMaps, 0, hQNE.isDemicontractiveOn_zero⟩

/-- Every nonexpansive self-map that is also demicontractive on $C$ has a fixed point in $C$ and
is therefore quasi-nonexpansive: $\mathcal{NE} \cap \mathcal{DC} \subseteq \mathcal{QNE}$. -/
theorem nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass (C : Set E) :
    nonexpansiveClass C ∩ demicontractiveClass C ⊆ quasiNonexpansiveClass C := by
  rintro T ⟨hNE, hDC⟩
  obtain ⟨hMaps, hNE'⟩ := mem_nonexpansiveClass_iff.mp hNE
  obtain ⟨_, k, hk⟩ := mem_demicontractiveClass_iff.mp hDC
  exact mem_quasiNonexpansiveClass_iff.mpr
    ⟨hMaps, hNE'.isQuasiNonexpansiveOn (isKDemicontractiveOn_iff.mp hk).1⟩

/-- Exact intersection identity $\mathcal{NE} \cap \mathcal{DC} = \mathcal{NE} \cap \mathcal{QNE}$
on any subset $C \subseteq E$. -/
theorem nonexpansiveClass_inter_demicontractiveClass_eq (C : Set E) :
    nonexpansiveClass C ∩ demicontractiveClass C =
      nonexpansiveClass C ∩ quasiNonexpansiveClass C :=
  Set.Subset.antisymm
    (fun _ hT ↦
      ⟨hT.1, nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass C hT⟩)
    (Set.inter_subset_inter_right _ (quasiNonexpansiveClass_subset_demicontractiveClass C))

/-- Every strictly pseudocontractive self-map on $C$ with a nonempty fixed-point set in $C$
belongs to $\mathcal{DC}$. -/
theorem mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass {C : Set E} {T : E → E}
    (hSPC : T ∈ strictlyPseudocontractiveClass C) (hF : (fixedPointsOn C T).Nonempty) :
    T ∈ demicontractiveClass C := by
  obtain ⟨hMaps, k, hk⟩ := mem_strictlyPseudocontractiveClass_iff.mp hSPC
  rw [mem_demicontractiveClass_iff, exists_isKDemicontractiveOn_iff_isDemicontractiveOn]
  exact ⟨hMaps, k, hk.isDemicontractiveOn hF⟩

/-- Every $k$-strictly pseudocontractive map on $C \subseteq E$ is continuous on $C$ (Lipschitz on
$C$ with constant $(1 + \sqrt{\max(k, 0)})/(1 - \sqrt{\max(k, 0)})$). -/
theorem IsStrictlyPseudocontractiveOn.continuousOn {C : Set E} {k : ℝ} {T : E → E}
    (hT : IsStrictlyPseudocontractiveOn C k T) : ContinuousOn T C := by
  have hk1 : k < 1 := (isStrictlyPseudocontractiveOn_iff.mp hT).1
  set k' : ℝ := max k 0
  have hk'0 : 0 ≤ k' := le_max_right k 0
  have hk'1 : k' < 1 := max_lt hk1 zero_lt_one
  have hT' : IsStrictlyPseudocontractiveOn C k' T := hT.mono_const (le_max_left k 0) hk'1
  set r : ℝ := Real.sqrt k'
  have hr0 : 0 ≤ r := Real.sqrt_nonneg k'
  have hr_sq : r ^ 2 = k' := Real.sq_sqrt hk'0
  have hr1 : r < 1 := by nlinarith [hr0, hr_sq, hk'1]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  set L : ℝ := (1 + r) / (1 - r)
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hden.le
  refine (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_ :
    LipschitzOnWith (Real.toNNReal L) T C).continuousOn
  rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm]
  have hineq := (isStrictlyPseudocontractiveOn_iff.mp hT').2 hx hy
  have htri_sq : ‖(x - y) - (T x - T y)‖ ^ 2 ≤ (‖x - y‖ + ‖T x - T y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x - y) (T x - T y)) 2
  have hsq : ‖T x - T y‖ ^ 2 ≤ (‖x - y‖ + r * (‖x - y‖ + ‖T x - T y‖)) ^ 2 :=
    calc ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k' * ‖(x - y) - (T x - T y)‖ ^ 2 := hineq
      _ ≤ ‖x - y‖ ^ 2 + r ^ 2 * (‖x - y‖ + ‖T x - T y‖) ^ 2 := by rw [hr_sq]; gcongr
      _ ≤ (‖x - y‖ + r * (‖x - y‖ + ‖T x - T y‖)) ^ 2 := by
          nlinarith [show 0 ≤ ‖x - y‖ * (r * (‖x - y‖ + ‖T x - T y‖)) by positivity]
  have hlin : ‖T x - T y‖ ≤ ‖x - y‖ + r * (‖x - y‖ + ‖T x - T y‖) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hmul : ‖T x - T y‖ * (1 - r) ≤ (1 + r) * ‖x - y‖ := by linarith
  exact ((le_div_iff₀ hden).mpr hmul).trans_eq (by dsimp [L]; ring)

end MappingClasses

/-! ### Unit Shift $T_1(x) = 1 + x$, Compact-Interval No-Go Theorem, and Half-Line Repair -/

section UnitShiftExample

/-- The unit shift map $T_1(x) = 1 + x$ on $\mathbb{R}$. -/
def unitShiftMap (x : ℝ) : ℝ := 1 + x

theorem unitShiftMap_def : unitShiftMap = fun x : ℝ ↦ 1 + x := rfl

@[simp, grind =]
theorem unitShiftMap_apply (x : ℝ) : unitShiftMap x = 1 + x := rfl

/-- As a metric map, $T_1(x) = 1 + x$ is nonexpansive on $[0, 1]$. -/
theorem isNonexpansiveOn_unitShiftMap_Icc :
    IsNonexpansiveOn (Set.Icc (0 : ℝ) 1) unitShiftMap := by
  rw [isNonexpansiveOn_iff]; intro x _ y _; simp only [unitShiftMap_apply]
  rw [show 1 + x - (1 + y) = x - y by ring]

/-- The fixed-point set of $T_1(x) = 1 + x$ on $[0, 1]$ is empty. -/
theorem fixedPointsOn_unitShiftMap_Icc :
    fixedPointsOn (Set.Icc (0 : ℝ) 1) unitShiftMap = ∅ := by
  ext x; simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, unitShiftMap_apply,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h⟩; linarith

/-- Because $T_1$ has no fixed points in $[0, 1]$, it is not quasi-nonexpansive on $[0, 1]$. -/
theorem not_isQuasiNonexpansiveOn_unitShiftMap_Icc :
    ¬ IsQuasiNonexpansiveOn (Set.Icc (0 : ℝ) 1) unitShiftMap := by
  rw [isQuasiNonexpansiveOn_iff, fixedPointsOn_unitShiftMap_Icc]; rintro ⟨⟨_, hx⟩, _⟩; exact hx

/-- Discrepancy witness for $T_1$ on $[0, 1]$: $T_1(x) = 1 + x$ does not map $[0, 1]$ into $[0, 1]$
since $T_1(1) = 2 \notin [0, 1]$. -/
theorem not_mapsTo_unitShiftMap_Icc :
    ¬ Set.MapsTo unitShiftMap (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := fun h ↦ by
  have h1 : unitShiftMap 1 ∈ Set.Icc (0 : ℝ) 1 := h ⟨by norm_num, by norm_num⟩
  rw [unitShiftMap_apply] at h1; linarith [h1.2]

/-- Under the self-mapping requirement $T : C \to C$, $T_1(x) = 1 + x$ does not belong to
$\mathcal{NE}$ on $[0, 1]$. -/
theorem unitShiftMap_notMem_nonexpansiveClass_Icc :
    unitShiftMap ∉ nonexpansiveClass (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_mapsTo_unitShiftMap_Icc (mem_nonexpansiveClass_iff.mp h).1

private lemma fixedPointsOn_Icc_nonempty_of_continuousOn {a b : ℝ} (hab : a ≤ b) {T : ℝ → ℝ}
    (hMaps : Set.MapsTo T (Set.Icc a b) (Set.Icc a b)) (hCont : ContinuousOn T (Set.Icc a b)) :
    (fixedPointsOn (Set.Icc a b) T).Nonempty := by
  have ha : T a ∈ Set.Icc a b := hMaps ⟨le_rfl, hab⟩
  have hb : T b ∈ Set.Icc a b := hMaps ⟨hab, le_rfl⟩
  have hg_cont : ContinuousOn (fun x ↦ x - T x) (Set.Icc a b) := continuousOn_id.sub hCont
  obtain ⟨c, hcIcc, hgc⟩ := intermediate_value_Icc hab hg_cont
    ⟨sub_nonpos.mpr ha.1, sub_nonneg.mpr hb.2⟩
  refine ⟨c, mem_fixedPointsOn_iff.mpr ⟨hcIcc, ?_⟩⟩
  change T c = c; linarith [show c - T c = 0 from hgc]

/-- Sharp compact-interval obstruction: on any nonempty compact interval
$[a, b] \subseteq \mathbb{R}$, every strictly pseudocontractive self-map is continuous and hence
has a fixed point in $[a, b]$ by the intermediate value theorem, forcing
$\mathcal{SPC} \subseteq \mathcal{DC}$. -/
theorem strictlyPseudocontractiveClass_Icc_subset_demicontractiveClass_Icc {a b : ℝ}
    (hab : a ≤ b) :
    strictlyPseudocontractiveClass (Set.Icc a b) ⊆ demicontractiveClass (Set.Icc a b) := by
  intro T hSPC
  obtain ⟨hMaps, _, hk⟩ := mem_strictlyPseudocontractiveClass_iff.mp hSPC
  exact mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass hSPC
    (fixedPointsOn_Icc_nonempty_of_continuousOn hab hMaps
      (IsStrictlyPseudocontractiveOn.continuousOn hk))

/-- Sharp compact-interval obstruction: on any nonempty compact interval
$[a, b] \subseteq \mathbb{R}$, every nonexpansive self-map has a fixed point in $[a, b]$, so
$\mathcal{NE} \subseteq \mathcal{QNE}$ and no self-map on $[a, b]$ can separate $\mathcal{NE}$ from
$\mathcal{QNE}$. -/
theorem nonexpansiveClass_Icc_subset_quasiNonexpansiveClass_Icc {a b : ℝ} (hab : a ≤ b) :
    nonexpansiveClass (Set.Icc a b) ⊆ quasiNonexpansiveClass (Set.Icc a b) := fun _ hNE ↦
  nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass (Set.Icc a b)
    ⟨hNE, strictlyPseudocontractiveClass_Icc_subset_demicontractiveClass_Icc hab
      (nonexpansiveClass_subset_strictlyPseudocontractiveClass (Set.Icc a b) hNE)⟩

/-- Repaired self-mapping property on the closed convex ray $[0, \infty)$:
$T_1(x) = 1 + x$ belongs to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem unitShiftMap_mem_nonexpansiveClass_Ici :
    unitShiftMap ∈ nonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]
  refine ⟨fun x hx ↦ by simp only [Set.mem_Ici, unitShiftMap_apply] at hx ⊢; linarith,
    fun x _ y _ ↦ ?_⟩
  simp only [unitShiftMap_apply]; rw [show 1 + x - (1 + y) = x - y by ring]

/-- The fixed-point set of $T_1(x) = 1 + x$ on $[0, \infty)$ is empty. -/
theorem fixedPointsOn_unitShiftMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) unitShiftMap = ∅ := by
  ext x; simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, unitShiftMap_apply,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h⟩; linarith

/-- On $[0, \infty)$, $T_1(x) = 1 + x$ does not belong to $\mathcal{QNE}$. -/
theorem unitShiftMap_notMem_quasiNonexpansiveClass_Ici :
    unitShiftMap ∉ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff, fixedPointsOn_unitShiftMap_Ici]
  rintro ⟨_, ⟨_, hx⟩, _⟩; exact hx

/-- On $[0, \infty)$, $T_1(x) = 1 + x$ does not belong to $\mathcal{DC}$. -/
theorem unitShiftMap_notMem_demicontractiveClass_Ici :
    unitShiftMap ∉ demicontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_demicontractiveClass_iff]; rintro ⟨_, _, hk⟩
  obtain ⟨⟨_, hx⟩, _⟩ := isKDemicontractiveOn_iff.mp hk
  rw [fixedPointsOn_unitShiftMap_Ici] at hx; exact hx

/-- Repaired separation on $[0, \infty)$: $\mathcal{NE} \not\subseteq \mathcal{QNE}$. -/
theorem not_nonexpansiveClass_subset_quasiNonexpansiveClass_Ici :
    ¬ (nonexpansiveClass (Set.Ici (0 : ℝ)) ⊆ quasiNonexpansiveClass (Set.Ici (0 : ℝ))) :=
  fun h ↦ unitShiftMap_notMem_quasiNonexpansiveClass_Ici (h unitShiftMap_mem_nonexpansiveClass_Ici)

end UnitShiftExample

/-! ### Reflection $T_2(x) = 2 - x$ on $[0, 2]$ -/

section TwoSubExample

/-- The reflection map $T_2(x) = 2 - x$ on $\mathbb{R}$. -/
def twoSubMap (x : ℝ) : ℝ := 2 - x

theorem twoSubMap_def : twoSubMap = fun x : ℝ ↦ 2 - x := rfl

@[simp, grind =]
theorem twoSubMap_apply (x : ℝ) : twoSubMap x = 2 - x := rfl

/-- The reflection $T_2(x) = 2 - x$ belongs to $\mathcal{NE}$ on $[0, 2]$. -/
theorem twoSubMap_mem_nonexpansiveClass :
    twoSubMap ∈ nonexpansiveClass (Set.Icc (0 : ℝ) 2) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [Set.mem_Icc, twoSubMap_apply]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · simp only [twoSubMap_apply]; rw [show 2 - x - (2 - y) = -(x - y) by ring, norm_neg]

/-- The fixed-point set of $T_2(x) = 2 - x$ on $[0, 2]$ is $\{1\}$. -/
theorem fixedPointsOn_twoSubMap :
    fixedPointsOn (Set.Icc (0 : ℝ) 2) twoSubMap = {1} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, twoSubMap_apply,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- The reflection $T_2(x) = 2 - x$ belongs to $\mathcal{QNE}$ on $[0, 2]$. -/
theorem twoSubMap_mem_quasiNonexpansiveClass :
    twoSubMap ∈ quasiNonexpansiveClass (Set.Icc (0 : ℝ) 2) := by
  obtain ⟨hMaps, hNE⟩ := mem_nonexpansiveClass_iff.mp twoSubMap_mem_nonexpansiveClass
  exact mem_quasiNonexpansiveClass_iff.mpr
    ⟨hMaps, hNE.isQuasiNonexpansiveOn ⟨1, by rw [fixedPointsOn_twoSubMap]; rfl⟩⟩

/-- On $[0, 2]$, the intersection $\mathcal{NE} \cap \mathcal{QNE}$ is nonempty. -/
theorem nonexpansiveClass_inter_quasiNonexpansiveClass_nonempty :
    (nonexpansiveClass (Set.Icc (0 : ℝ) 2) ∩
      quasiNonexpansiveClass (Set.Icc (0 : ℝ) 2)).Nonempty :=
  ⟨twoSubMap, twoSubMap_mem_nonexpansiveClass, twoSubMap_mem_quasiNonexpansiveClass⟩

end TwoSubExample

/-! ### Reciprocal Map $T_3(x) = 1 / x$ on $[1 / 2, 2]$ -/

section InvExample

/-- The reciprocal map $T_3(x) = 1 / x$ on $\mathbb{R}$. -/
noncomputable def invMap (x : ℝ) : ℝ := 1 / x

theorem invMap_def : invMap = fun x : ℝ ↦ 1 / x := rfl

@[simp, grind =]
theorem invMap_apply (x : ℝ) : invMap x = 1 / x := rfl

/-- The reciprocal map $T_3(x) = 1 / x$ maps $[1 / 2, 2]$ into $[1 / 2, 2]$. -/
theorem mapsTo_invMap : Set.MapsTo invMap (Set.Icc (1 / 2 : ℝ) 2) (Set.Icc (1 / 2 : ℝ) 2) := by
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [Set.mem_Icc, invMap_apply]
  exact ⟨(le_div_iff₀ hx0).mpr (by linarith [hx.2]), (div_le_iff₀ hx0).mpr (by linarith [hx.1])⟩

/-- The fixed-point set of $T_3(x) = 1 / x$ on $[1 / 2, 2]$ is $\{1\}$. -/
theorem fixedPointsOn_invMap : fixedPointsOn (Set.Icc (1 / 2 : ℝ) 2) invMap = {1} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, invMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hmul : 1 = x * x := (div_eq_iff hx0.ne').mp hfp
  nlinarith

/-- The fixed-point set of $T_3(x) = 1 / x$ on $[1 / 2, 2]$ is nonempty. -/
theorem fixedPointsOn_invMap_nonempty :
    (fixedPointsOn (Set.Icc (1 / 2 : ℝ) 2) invMap).Nonempty := by
  rw [fixedPointsOn_invMap]; exact Set.singleton_nonempty 1

/-- The reciprocal map $T_3(x) = 1 / x$ is $(3 / 5)$-strictly pseudocontractive on $[1 / 2, 2]$. -/
theorem isStrictlyPseudocontractiveOn_invMap :
    IsStrictlyPseudocontractiveOn (Set.Icc (1 / 2 : ℝ) 2) (3 / 5) invMap := by
  rw [isStrictlyPseudocontractiveOn_iff]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hxy : 1 / 4 ≤ x * y := by nlinarith [hx.1, hy.1]
  have hxy0 : 0 < x * y := by positivity
  simp only [invMap_apply, Real.norm_eq_abs, sq_abs]
  have hdiff1 : 1 / x - 1 / y = -(x - y) / (x * y) := by field_simp; ring
  have hdiff2 : x - y - -(x - y) / (x * y) = (x - y) * (x * y + 1) / (x * y) := by
    field_simp [hxy0.ne']; ring
  rw [hdiff1, hdiff2, div_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hxy0)]
  have hkey : 0 ≤ ((x * y) ^ 2 + 3 / 5 * (x * y + 1) ^ 2 - 1) * (x - y) ^ 2 :=
    mul_nonneg (by nlinarith [hxy]) (sq_nonneg (x - y))
  have htarget :
      ((x - y) ^ 2 + 3 / 5 * ((x - y) * (x * y + 1)) ^ 2 / (x * y) ^ 2) * (x * y) ^ 2 -
        (-(x - y)) ^ 2 = ((x * y) ^ 2 + 3 / 5 * (x * y + 1) ^ 2 - 1) * (x - y) ^ 2 := by
    field_simp [hxy0.ne']
  linarith

/-- The reciprocal map $T_3(x) = 1 / x$ belongs to $\mathcal{SPC}$ on $[1 / 2, 2]$. -/
theorem invMap_mem_strictlyPseudocontractiveClass :
    invMap ∈ strictlyPseudocontractiveClass (Set.Icc (1 / 2 : ℝ) 2) :=
  mem_strictlyPseudocontractiveClass_iff.mpr
    ⟨mapsTo_invMap, 3 / 5, isStrictlyPseudocontractiveOn_invMap⟩

/-- The reciprocal map $T_3(x) = 1 / x$ does not belong to $\mathcal{NE}$ on $[1 / 2, 2]$
(witnessed at $x = 1 / 2$ and $y = 1$). -/
theorem invMap_notMem_nonexpansiveClass :
    invMap ∉ nonexpansiveClass (Set.Icc (1 / 2 : ℝ) 2) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]; rintro ⟨_, hNE⟩
  have h := hNE (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 2)
  simp only [invMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- Strict inclusion $\mathcal{NE} \subsetneq \mathcal{SPC}$ on $[1 / 2, 2]$. -/
theorem nonexpansiveClass_ssubset_strictlyPseudocontractiveClass :
    nonexpansiveClass (Set.Icc (1 / 2 : ℝ) 2) ⊂
      strictlyPseudocontractiveClass (Set.Icc (1 / 2 : ℝ) 2) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨nonexpansiveClass_subset_strictlyPseudocontractiveClass _, fun h ↦
      invMap_notMem_nonexpansiveClass (h ▸ invMap_mem_strictlyPseudocontractiveClass)⟩

/-- Because $T_3 \in \mathcal{SPC}$ and $\mathrm{Fix}(T_3) = \{1\} \ne \emptyset$, $T_3$ also
belongs to $\mathcal{DC}$ on $[1 / 2, 2]$. -/
theorem invMap_mem_demicontractiveClass :
    invMap ∈ demicontractiveClass (Set.Icc (1 / 2 : ℝ) 2) :=
  mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass
    invMap_mem_strictlyPseudocontractiveClass fixedPointsOn_invMap_nonempty

/-- The reciprocal map $T_3(x) = 1 / x$ is not quasi-nonexpansive on $[1 / 2, 2]$
(witnessed at $x = 1 / 2$ and fixed point $p = 1$). -/
theorem invMap_notMem_quasiNonexpansiveClass :
    invMap ∉ quasiNonexpansiveClass (Set.Icc (1 / 2 : ℝ) 2) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff]; rintro ⟨_, _, hQNE⟩
  have h := hQNE (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (by rw [fixedPointsOn_invMap]; rfl)
  simp only [invMap_apply, Real.norm_eq_abs] at h; norm_num at h

end InvExample

/-! ### Rational Map $T_4(x) = (x^2 + 2)/(x + 1)$ and Monotone Step Repair -/

section RationalExample

/-- The rational map $T_4(x) = (x^2 + 2) / (x + 1)$ on $\mathbb{R}$. -/
noncomputable def rationalMap (x : ℝ) : ℝ := (x ^ 2 + 2) / (x + 1)

theorem rationalMap_def : rationalMap = fun x : ℝ ↦ (x ^ 2 + 2) / (x + 1) := rfl

@[simp, grind =]
theorem rationalMap_apply (x : ℝ) : rationalMap x = (x ^ 2 + 2) / (x + 1) := rfl

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ maps $[0, 2]$ into $[0, 2]$. -/
theorem mapsTo_rationalMap :
    Set.MapsTo rationalMap (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) := fun x hx ↦ by
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  rw [Set.mem_Icc, rationalMap_apply]
  exact ⟨div_nonneg (by positivity) hx1.le, (div_le_iff₀ hx1).mpr (by nlinarith [hx.1, hx.2])⟩

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_rationalMap_Ici :
    Set.MapsTo rationalMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x hx ↦ by
  rw [Set.mem_Ici, rationalMap_apply]
  exact div_nonneg (by positivity) (by linarith [Set.mem_Ici.mp hx])

/-- The fixed-point set of $T_4(x) = (x^2 + 2) / (x + 1)$ on $[0, \infty)$ is $\{2\}$. -/
theorem fixedPointsOn_rationalMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) rationalMap = {2} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt, rationalMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hmul : x ^ 2 + 2 = x * (x + 1) := (div_eq_iff (by linarith : x + 1 ≠ 0)).mp hfp
  linarith

/-- The fixed-point set of $T_4(x) = (x^2 + 2) / (x + 1)$ on $[0, 2]$ is $\{2\}$. -/
theorem fixedPointsOn_rationalMap :
    fixedPointsOn (Set.Icc (0 : ℝ) 2) rationalMap = {2} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, rationalMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hmul : x ^ 2 + 2 = x * (x + 1) := (div_eq_iff (by linarith [hx.1] : x + 1 ≠ 0)).mp hfp
  linarith

/-- The fixed-point set of $T_4(x) = (x^2 + 2) / (x + 1)$ on $[0, 2]$ is nonempty. -/
theorem fixedPointsOn_rationalMap_nonempty :
    (fixedPointsOn (Set.Icc (0 : ℝ) 2) rationalMap).Nonempty := by
  rw [fixedPointsOn_rationalMap]; exact Set.singleton_nonempty 2

private lemma isQuasiNonexpansiveOn_rationalMap_Ici :
    IsQuasiNonexpansiveOn (Set.Ici (0 : ℝ)) rationalMap := by
  rw [isQuasiNonexpansiveOn_iff, fixedPointsOn_rationalMap_Ici]
  refine ⟨Set.singleton_nonempty 2, fun x hx p hp ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hp]
  have hx0 : 0 ≤ x := hx
  have hx1 : 0 < x + 1 := by linarith
  simp only [rationalMap_apply, Real.norm_eq_abs]
  have hsub : (x ^ 2 + 2) / (x + 1) - 2 = x / (x + 1) * (x - 2) := by field_simp; ring
  rw [hsub, abs_mul, abs_of_nonneg (div_nonneg hx0 hx1.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hx1).mpr (by linarith))

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ belongs to $\mathcal{QNE}$ on $[0, 2]$. -/
theorem rationalMap_mem_quasiNonexpansiveClass :
    rationalMap ∈ quasiNonexpansiveClass (Set.Icc (0 : ℝ) 2) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff, fixedPointsOn_rationalMap]
  refine ⟨mapsTo_rationalMap, Set.singleton_nonempty 2, fun _ hx _ hp ↦ ?_⟩
  have hqne := (isQuasiNonexpansiveOn_iff.mp isQuasiNonexpansiveOn_rationalMap_Ici).2 hx.1
  rw [fixedPointsOn_rationalMap_Ici] at hqne
  exact hqne hp

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ belongs to $\mathcal{QNE}$ on $[0, \infty)$. -/
theorem rationalMap_mem_quasiNonexpansiveClass_Ici :
    rationalMap ∈ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) :=
  mem_quasiNonexpansiveClass_iff.mpr ⟨mapsTo_rationalMap_Ici, isQuasiNonexpansiveOn_rationalMap_Ici⟩

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ does not belong to $\mathcal{NE}$ on $[0, 2]$
(witnessed at $x = 0$ and $y = 1 / 3$, where $|T_4(0) - T_4(1 / 3)| = 5 / 12 > 1 / 3$). -/
theorem rationalMap_notMem_nonexpansiveClass :
    rationalMap ∉ nonexpansiveClass (Set.Icc (0 : ℝ) 2) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]; rintro ⟨_, hNE⟩
  have h := hNE (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2) (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 2)
  simp only [rationalMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ does not belong to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem rationalMap_notMem_nonexpansiveClass_Ici :
    rationalMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]; rintro ⟨_, hNE⟩
  have h := hNE (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 / 3 : ℝ) ∈ Set.Ici 0)
  simp only [rationalMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- Exact $(1 / 3)$-strict pseudocontractivity of $T_4(x) = (x^2 + 2) / (x + 1)$ on $[0, \infty)$:
for all $x, y \ge 0$,
$\|x - y\|^2 + \frac{1}{3}\|(x - y) - (T_4 x - T_4 y)\|^2 - \|T_4 x - T_4 y\|^2 =
\frac{6(xy + x + y)(x - y)^2}{(x + 1)^2(y + 1)^2} \ge 0$. -/
theorem isStrictlyPseudocontractiveOn_rationalMap_Ici :
    IsStrictlyPseudocontractiveOn (Set.Ici (0 : ℝ)) (1 / 3) rationalMap := by
  rw [isStrictlyPseudocontractiveOn_iff]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  simp only [rationalMap_apply, Real.norm_eq_abs, sq_abs]
  have hid : (x - y) ^ 2 + 1 / 3 * (x - y - ((x ^ 2 + 2) / (x + 1) - (y ^ 2 + 2) / (y + 1))) ^ 2 -
      ((x ^ 2 + 2) / (x + 1) - (y ^ 2 + 2) / (y + 1)) ^ 2 =
      6 * (x * y + x + y) * (x - y) ^ 2 / ((x + 1) * (y + 1)) ^ 2 := by
    field_simp [hx1.ne', hy1.ne']; ring
  have hnonneg : 0 ≤ 6 * (x * y + x + y) * (x - y) ^ 2 / ((x + 1) * (y + 1)) ^ 2 := by positivity
  linarith

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ is $(1 / 3)$-strictly pseudocontractive on $[0, 2]$. -/
theorem isStrictlyPseudocontractiveOn_rationalMap :
    IsStrictlyPseudocontractiveOn (Set.Icc (0 : ℝ) 2) (1 / 3) rationalMap :=
  isStrictlyPseudocontractiveOn_iff.mpr ⟨by norm_num, fun _ hx _ hy ↦
    (isStrictlyPseudocontractiveOn_iff.mp isStrictlyPseudocontractiveOn_rationalMap_Ici).2
      hx.1 hy.1⟩

/-- $T_4(x) = (x^2 + 2) / (x + 1)$ belongs to $\mathcal{SPC}$ on $[0, 2]$. -/
theorem rationalMap_mem_strictlyPseudocontractiveClass :
    rationalMap ∈ strictlyPseudocontractiveClass (Set.Icc (0 : ℝ) 2) :=
  mem_strictlyPseudocontractiveClass_iff.mpr
    ⟨mapsTo_rationalMap, 1 / 3, isStrictlyPseudocontractiveOn_rationalMap⟩

/-- $T_4$ also belongs to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem rationalMap_mem_strictlyPseudocontractiveClass_Ici :
    rationalMap ∈ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) :=
  mem_strictlyPseudocontractiveClass_iff.mpr
    ⟨mapsTo_rationalMap_Ici, 1 / 3, isStrictlyPseudocontractiveOn_rationalMap_Ici⟩

/-- Sharpness of the constant $k = 1 / 3$ for $T_4$ on $[0, 2]$: for every $k < 1 / 3$, $T_4$ is
not $k$-strictly pseudocontractive on $[0, 2]$ (as $y \to 0^+$ with $x = 0$, the ratio approaches
$1 / 3$). -/
theorem not_isStrictlyPseudocontractiveOn_rationalMap_of_lt {k : ℝ} (hk : k < 1 / 3) :
    ¬ IsStrictlyPseudocontractiveOn (Set.Icc (0 : ℝ) 2) k rationalMap := by
  rw [isStrictlyPseudocontractiveOn_iff]; rintro ⟨_, hspc⟩
  set δ : ℝ := 1 / 3 - k
  have hδ : 0 < δ := sub_pos.mpr hk
  set y : ℝ := min 1 (δ / 3)
  have hy0 : 0 < y := lt_min zero_lt_one (by positivity)
  have hy1 : y ≤ 1 := min_le_left 1 (δ / 3)
  have hyδ : y ≤ δ / 3 := min_le_right 1 (δ / 3)
  have h := hspc ⟨le_rfl, by norm_num⟩ ⟨hy0.le, by linarith⟩
  simp only [rationalMap_apply, Real.norm_eq_abs, sq_abs] at h
  have hy_pos1 : 0 < y + 1 := by linarith
  have hdiff : (0 ^ 2 + 2) / (0 + 1) - (y ^ 2 + 2) / (y + 1) = y * (2 - y) / (y + 1) := by
    field_simp [hy_pos1.ne']; ring
  have hres : 0 - y - y * (2 - y) / (y + 1) = -(3 * y / (y + 1)) := by
    field_simp [hy_pos1.ne']; ring
  rw [hdiff, hres] at h
  have hmul : (y * (2 - y)) ^ 2 ≤ y ^ 2 * (y + 1) ^ 2 + k * (3 * y) ^ 2 := by
    have h' : (y * (2 - y)) ^ 2 / (y + 1) ^ 2 ≤
        (y ^ 2 * (y + 1) ^ 2 + k * (3 * y) ^ 2) / (y + 1) ^ 2 := by
      have hlhs : (y * (2 - y) / (y + 1)) ^ 2 = (y * (2 - y)) ^ 2 / (y + 1) ^ 2 := div_pow _ _ 2
      have hrhs : (0 - y) ^ 2 + k * (-(3 * y / (y + 1))) ^ 2 =
          (y ^ 2 * (y + 1) ^ 2 + k * (3 * y) ^ 2) / (y + 1) ^ 2 := by
        field_simp [hy_pos1.ne']; ring
      linarith
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hy_pos1)).mp h'
  have hcancel : (2 - y) ^ 2 ≤ (y + 1) ^ 2 + 9 * (1 / 3 - δ) := by
    have hk_def : k = 1 / 3 - δ := by ring
    rw [hk_def] at hmul; nlinarith [sq_pos_of_pos hy0, hmul]
  nlinarith [hy0, hy1, hyδ]

/-- Repaired witness separating $\mathcal{QNE}$ from $\mathcal{NE} \cup \mathcal{SPC}$ on $[0, 2]$
and $[0, \infty)$: $S(x) = 0$ for $x < 1$ and $S(x) = 1 / 2$ for $x \ge 1$. -/
noncomputable def stepHalfMap (x : ℝ) : ℝ := if x < 1 then 0 else 1 / 2

theorem stepHalfMap_def : stepHalfMap = fun x : ℝ ↦ if x < 1 then 0 else 1 / 2 := rfl

@[simp, grind =]
theorem stepHalfMap_apply (x : ℝ) : stepHalfMap x = if x < 1 then 0 else 1 / 2 := rfl

/-- `stepHalfMap` maps $[0, 2]$ into $[0, 2]$. -/
theorem mapsTo_stepHalfMap_Icc :
    Set.MapsTo stepHalfMap (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 2) := fun x _ ↦ by
  rw [Set.mem_Icc, stepHalfMap_apply]; split_ifs <;> norm_num

/-- `stepHalfMap` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_stepHalfMap_Ici :
    Set.MapsTo stepHalfMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x _ ↦ by
  rw [Set.mem_Ici, stepHalfMap_apply]; split_ifs <;> norm_num

/-- The fixed-point set of `stepHalfMap` on $[0, 2]$ is $\{0\}$. -/
theorem fixedPointsOn_stepHalfMap_Icc :
    fixedPointsOn (Set.Icc (0 : ℝ) 2) stepHalfMap = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, stepHalfMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  split_ifs at hfp; · exact hfp.symm
  · linarith

/-- The fixed-point set of `stepHalfMap` on $[0, \infty)$ is $\{0\}$. -/
theorem fixedPointsOn_stepHalfMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) stepHalfMap = {0} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt, stepHalfMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  split_ifs at hfp; · exact hfp.symm
  · linarith

private lemma isQuasiNonexpansiveOn_stepHalfMap_Ici :
    IsQuasiNonexpansiveOn (Set.Ici (0 : ℝ)) stepHalfMap := by
  rw [isQuasiNonexpansiveOn_iff, fixedPointsOn_stepHalfMap_Ici]
  refine ⟨Set.singleton_nonempty 0, fun x hx p hp ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hp]
  have hx0 : 0 ≤ x := hx
  simp only [stepHalfMap_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx0]
  split_ifs with hlt
  · simp [hx0]
  · rw [abs_of_nonneg (by norm_num)]; linarith

/-- `stepHalfMap` belongs to $\mathcal{QNE}$ on $[0, 2]$. -/
theorem stepHalfMap_mem_quasiNonexpansiveClass_Icc :
    stepHalfMap ∈ quasiNonexpansiveClass (Set.Icc (0 : ℝ) 2) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff, fixedPointsOn_stepHalfMap_Icc]
  refine ⟨mapsTo_stepHalfMap_Icc, Set.singleton_nonempty 0, fun _ hx _ hp ↦ ?_⟩
  have hqne := (isQuasiNonexpansiveOn_iff.mp isQuasiNonexpansiveOn_stepHalfMap_Ici).2 hx.1
  rw [fixedPointsOn_stepHalfMap_Ici] at hqne
  exact hqne hp

/-- `stepHalfMap` belongs to $\mathcal{QNE}$ on $[0, \infty)$. -/
theorem stepHalfMap_mem_quasiNonexpansiveClass_Ici :
    stepHalfMap ∈ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) :=
  mem_quasiNonexpansiveClass_iff.mpr ⟨mapsTo_stepHalfMap_Ici, isQuasiNonexpansiveOn_stepHalfMap_Ici⟩

private lemma not_continuousOn_of_jump {T : ℝ → ℝ} {C : Set ℝ} {x₀ y₀ y₁ : ℝ}
    (hx₀ : x₀ ∈ C) (hleft : ∀ ε > 0, ∃ x ∈ C, |x - x₀| < ε ∧ T x = y₀)
    (hy₀ : T x₀ = y₁) (hne : y₀ ≠ y₁) : ¬ ContinuousOn T C := by
  intro hcont
  have hpos : 0 < |y₀ - y₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont x₀ hx₀ |y₀ - y₁| hpos
  obtain ⟨x, hxC, hxδ, hTx⟩ := hleft δ hδ
  have hlt := hball x hxC (by simpa [Real.dist_eq] using hxδ)
  rw [Real.dist_eq, hTx, hy₀] at hlt
  exact lt_irrefl _ hlt

private lemma not_continuousOn_stepHalfMap {C : Set ℝ} (hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ C) :
    ¬ ContinuousOn stepHalfMap C := by
  refine not_continuousOn_of_jump (x₀ := 1) (y₀ := 0) (y₁ := 1 / 2)
    (hsub ⟨by norm_num, le_rfl⟩) (fun ε hε ↦ ?_) (by norm_num [stepHalfMap_apply]) (by norm_num)
  set d : ℝ := min (1 / 2) (ε / 2)
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 / 2 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  refine ⟨1 - d, hsub ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd0]; linarith
  · rw [stepHalfMap_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h

/-- `stepHalfMap` does not belong to $\mathcal{SPC}$ on $[0, 2]$ (as it is discontinuous at $1$). -/
theorem stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc :
    stepHalfMap ∉ strictlyPseudocontractiveClass (Set.Icc (0 : ℝ) 2) := by
  rw [mem_strictlyPseudocontractiveClass_iff]; rintro ⟨_, _, hk⟩
  exact not_continuousOn_stepHalfMap
    (fun _ hx ↦ Set.mem_Icc.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (IsStrictlyPseudocontractiveOn.continuousOn hk)

/-- `stepHalfMap` does not belong to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem stepHalfMap_notMem_strictlyPseudocontractiveClass_Ici :
    stepHalfMap ∉ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_strictlyPseudocontractiveClass_iff]; rintro ⟨_, _, hk⟩
  exact not_continuousOn_stepHalfMap
    (fun _ hx ↦ Set.mem_Ici.mpr (by linarith [hx.1]))
    (IsStrictlyPseudocontractiveOn.continuousOn hk)

/-- `stepHalfMap` does not belong to $\mathcal{NE}$ on $[0, 2]$. -/
theorem stepHalfMap_notMem_nonexpansiveClass_Icc :
    stepHalfMap ∉ nonexpansiveClass (Set.Icc (0 : ℝ) 2) :=
  fun h ↦ stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc
    (nonexpansiveClass_subset_strictlyPseudocontractiveClass _ h)

/-- `stepHalfMap` does not belong to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem stepHalfMap_notMem_nonexpansiveClass_Ici :
    stepHalfMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) :=
  fun h ↦ stepHalfMap_notMem_strictlyPseudocontractiveClass_Ici
    (nonexpansiveClass_subset_strictlyPseudocontractiveClass _ h)

/-- Repaired separation on $[0, 2]$: $\mathcal{QNE} \not\subseteq \mathcal{SPC}$. -/
theorem not_quasiNonexpansiveClass_subset_strictlyPseudocontractiveClass_Icc :
    ¬ (quasiNonexpansiveClass (Set.Icc (0 : ℝ) 2) ⊆
      strictlyPseudocontractiveClass (Set.Icc (0 : ℝ) 2)) :=
  fun h ↦ stepHalfMap_notMem_strictlyPseudocontractiveClass_Icc
    (h stepHalfMap_mem_quasiNonexpansiveClass_Icc)

end RationalExample

/-! ### Piecewise-Constant Map $T_5$ Separating $\mathcal{DC}$ from $\mathcal{QNE}$ -/

section PiecewiseConstExample

/-- Piecewise-constant map $T_5(x) = 1 / 4$ if $x = 1$ and $7 / 8$ otherwise, agreeing on $[0, 1]$
with $T_5(x) = 7 / 8$ for $0 \le x < 1$ and $T_5(1) = 1 / 4$. -/
noncomputable def piecewiseConstMap (x : ℝ) : ℝ := if x = 1 then 1 / 4 else 7 / 8

theorem piecewiseConstMap_def :
    piecewiseConstMap = fun x : ℝ ↦ if x = 1 then 1 / 4 else 7 / 8 := rfl

@[simp, grind =]
theorem piecewiseConstMap_apply (x : ℝ) :
    piecewiseConstMap x = if x = 1 then 1 / 4 else 7 / 8 := rfl

/-- For every $x \le 1$, `piecewiseConstMap x` coincides with `if x < 1 then 7 / 8 else 1 / 4`. -/
theorem piecewiseConstMap_eq_ite_lt_of_le_one {x : ℝ} (hx : x ≤ 1) :
    piecewiseConstMap x = if x < 1 then 7 / 8 else 1 / 4 := by
  rw [piecewiseConstMap_apply]
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [hlt, hlt.ne]
  · simp

/-- `piecewiseConstMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_piecewiseConstMap_Icc :
    Set.MapsTo piecewiseConstMap (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := fun x _ ↦ by
  rw [Set.mem_Icc, piecewiseConstMap_apply]; split_ifs <;> norm_num

/-- `piecewiseConstMap` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_piecewiseConstMap_Ici :
    Set.MapsTo piecewiseConstMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x _ ↦ by
  rw [Set.mem_Ici, piecewiseConstMap_apply]; split_ifs <;> norm_num

/-- The fixed-point set of `piecewiseConstMap` on $[0, 1]$ is $\{7 / 8\}$. -/
theorem fixedPointsOn_piecewiseConstMap_Icc :
    fixedPointsOn (Set.Icc (0 : ℝ) 1) piecewiseConstMap = {7 / 8} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Icc, Function.IsFixedPt, piecewiseConstMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  split_ifs at hfp; · linarith
  · exact hfp.symm

/-- The fixed-point set of `piecewiseConstMap` on $[0, 1]$ is nonempty. -/
theorem fixedPointsOn_piecewiseConstMap_Icc_nonempty :
    (fixedPointsOn (Set.Icc (0 : ℝ) 1) piecewiseConstMap).Nonempty := by
  rw [fixedPointsOn_piecewiseConstMap_Icc]; exact Set.singleton_nonempty (7 / 8)

/-- The fixed-point set of `piecewiseConstMap` on $[0, \infty)$ is $\{7 / 8\}$. -/
theorem fixedPointsOn_piecewiseConstMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) piecewiseConstMap = {7 / 8} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt, piecewiseConstMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  split_ifs at hfp; · linarith
  · exact hfp.symm

private lemma isKDemicontractiveOn_piecewiseConstMap_Ici :
    IsKDemicontractiveOn (Set.Ici (0 : ℝ)) (2 / 3) piecewiseConstMap := by
  rw [isKDemicontractiveOn_iff, fixedPointsOn_piecewiseConstMap_Ici]
  refine ⟨Set.singleton_nonempty (7 / 8), by norm_num, by norm_num, fun x _ y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy, piecewiseConstMap_apply]
  split_ifs with hx1
  · subst hx1; simp only [Real.norm_eq_abs, sq_abs]; norm_num
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- `piecewiseConstMap` is $(2 / 3)$-demicontractive on $[0, 1]$. -/
theorem isKDemicontractiveOn_piecewiseConstMap_Icc :
    IsKDemicontractiveOn (Set.Icc (0 : ℝ) 1) (2 / 3) piecewiseConstMap := by
  rw [isKDemicontractiveOn_iff, fixedPointsOn_piecewiseConstMap_Icc]
  refine ⟨Set.singleton_nonempty (7 / 8), by norm_num, by norm_num, fun _ hx _ hy ↦ ?_⟩
  have h := (isKDemicontractiveOn_iff.mp isKDemicontractiveOn_piecewiseConstMap_Ici).2.2.2 hx.1
  rw [fixedPointsOn_piecewiseConstMap_Ici] at h
  exact h hy

/-- `piecewiseConstMap` belongs to $\mathcal{DC}$ on $[0, 1]$. -/
theorem piecewiseConstMap_mem_demicontractiveClass_Icc :
    piecewiseConstMap ∈ demicontractiveClass (Set.Icc (0 : ℝ) 1) :=
  mem_demicontractiveClass_iff.mpr
    ⟨mapsTo_piecewiseConstMap_Icc, 2 / 3, isKDemicontractiveOn_piecewiseConstMap_Icc⟩

/-- `piecewiseConstMap` belongs to $\mathcal{DC}$ on $[0, \infty)$. -/
theorem piecewiseConstMap_mem_demicontractiveClass_Ici :
    piecewiseConstMap ∈ demicontractiveClass (Set.Ici (0 : ℝ)) :=
  mem_demicontractiveClass_iff.mpr
    ⟨mapsTo_piecewiseConstMap_Ici, 2 / 3, isKDemicontractiveOn_piecewiseConstMap_Ici⟩

/-- `piecewiseConstMap` does not belong to $\mathcal{QNE}$ on $[0, 1]$
(witnessed at $x = 1$ and fixed point $y = 7 / 8$, where $5 / 8 > 1 / 8$). -/
theorem piecewiseConstMap_notMem_quasiNonexpansiveClass_Icc :
    piecewiseConstMap ∉ quasiNonexpansiveClass (Set.Icc (0 : ℝ) 1) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff,
    fixedPointsOn_piecewiseConstMap_Icc]
  rintro ⟨_, _, hqne⟩
  have h := hqne (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (Set.mem_singleton (7 / 8))
  simp only [piecewiseConstMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- `piecewiseConstMap` does not belong to $\mathcal{QNE}$ on $[0, \infty)$. -/
theorem piecewiseConstMap_notMem_quasiNonexpansiveClass_Ici :
    piecewiseConstMap ∉ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff,
    fixedPointsOn_piecewiseConstMap_Ici]
  rintro ⟨_, _, hqne⟩
  have h := hqne (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (Set.mem_singleton (7 / 8))
  simp only [piecewiseConstMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- `piecewiseConstMap` does not belong to $\mathcal{NE}$ on $[0, 1]$. -/
theorem piecewiseConstMap_notMem_nonexpansiveClass_Icc :
    piecewiseConstMap ∉ nonexpansiveClass (Set.Icc (0 : ℝ) 1) := fun hNE ↦
  piecewiseConstMap_notMem_quasiNonexpansiveClass_Icc
    (nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass _
      ⟨hNE, piecewiseConstMap_mem_demicontractiveClass_Icc⟩)

/-- `piecewiseConstMap` does not belong to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem piecewiseConstMap_notMem_nonexpansiveClass_Ici :
    piecewiseConstMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) := fun hNE ↦
  piecewiseConstMap_notMem_quasiNonexpansiveClass_Ici
    (nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass _
      ⟨hNE, piecewiseConstMap_mem_demicontractiveClass_Ici⟩)

private lemma not_continuousOn_piecewiseConstMap {C : Set ℝ} (hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ C) :
    ¬ ContinuousOn piecewiseConstMap C := by
  refine not_continuousOn_of_jump (x₀ := 1) (y₀ := 7 / 8) (y₁ := 1 / 4)
    (hsub ⟨by norm_num, le_rfl⟩) (fun ε hε ↦ ?_) (by norm_num [piecewiseConstMap_apply])
    (by norm_num)
  set d : ℝ := min (1 / 2) (ε / 2)
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 / 2 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  refine ⟨1 - d, hsub ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd0]; linarith
  · rw [piecewiseConstMap_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)

/-- `piecewiseConstMap` does not belong to $\mathcal{SPC}$ on $[0, 1]$. -/
theorem piecewiseConstMap_notMem_strictlyPseudocontractiveClass_Icc :
    piecewiseConstMap ∉ strictlyPseudocontractiveClass (Set.Icc (0 : ℝ) 1) := by
  rw [mem_strictlyPseudocontractiveClass_iff]; rintro ⟨_, _, hk⟩
  exact not_continuousOn_piecewiseConstMap
    (fun _ hx ↦ Set.mem_Icc.mpr ⟨by linarith [hx.1], hx.2⟩)
    (IsStrictlyPseudocontractiveOn.continuousOn hk)

/-- `piecewiseConstMap` does not belong to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem piecewiseConstMap_notMem_strictlyPseudocontractiveClass_Ici :
    piecewiseConstMap ∉ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_strictlyPseudocontractiveClass_iff]; rintro ⟨_, _, hk⟩
  exact not_continuousOn_piecewiseConstMap
    (fun _ hx ↦ Set.mem_Ici.mpr (by linarith [hx.1]))
    (IsStrictlyPseudocontractiveOn.continuousOn hk)

/-- Strict inclusion $\mathcal{QNE} \subsetneq \mathcal{DC}$ on $[0, 1]$. -/
theorem quasiNonexpansiveClass_ssubset_demicontractiveClass :
    quasiNonexpansiveClass (Set.Icc (0 : ℝ) 1) ⊂
      demicontractiveClass (Set.Icc (0 : ℝ) 1) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨quasiNonexpansiveClass_subset_demicontractiveClass _, fun h ↦
      piecewiseConstMap_notMem_quasiNonexpansiveClass_Icc
        (h ▸ piecewiseConstMap_mem_demicontractiveClass_Icc)⟩

end PiecewiseConstExample

/-! ### Complete $16$-Atom Boolean Venn Classification on $[0, \infty)$ and Hilbert Spaces -/

section VennClassification

/-- Boolean membership profile `(bNE, bSPC, bQNE, bDC)` of an operator $T : E \to E$ with respect
to $(\mathcal{NE}, \mathcal{SPC}, \mathcal{QNE}, \mathcal{DC})$ on $C \subseteq E$. -/
def hasClassProfile {E : Type*} [NormedAddCommGroup E] (C : Set E) (T : E → E)
    (bNE bSPC bQNE bDC : Bool) : Prop :=
  (T ∈ nonexpansiveClass C ↔ bNE = true) ∧
    (T ∈ strictlyPseudocontractiveClass C ↔ bSPC = true) ∧
    (T ∈ quasiNonexpansiveClass C ↔ bQNE = true) ∧
    (T ∈ demicontractiveClass C ↔ bDC = true)

theorem hasClassProfile_def {E : Type*} [NormedAddCommGroup E] (C : Set E) (T : E → E)
    (bNE bSPC bQNE bDC : Bool) :
    hasClassProfile C T bNE bSPC bQNE bDC =
      ((T ∈ nonexpansiveClass C ↔ bNE = true) ∧
        (T ∈ strictlyPseudocontractiveClass C ↔ bSPC = true) ∧
        (T ∈ quasiNonexpansiveClass C ↔ bQNE = true) ∧
        (T ∈ demicontractiveClass C ↔ bDC = true)) := rfl

@[simp, grind =]
theorem hasClassProfile_iff {E : Type*} [NormedAddCommGroup E] {C : Set E} {T : E → E}
    {bNE bSPC bQNE bDC : Bool} :
    hasClassProfile C T bNE bSPC bQNE bDC ↔
      (T ∈ nonexpansiveClass C ↔ bNE = true) ∧
        (T ∈ strictlyPseudocontractiveClass C ↔ bSPC = true) ∧
        (T ∈ quasiNonexpansiveClass C ↔ bQNE = true) ∧
        (T ∈ demicontractiveClass C ↔ bDC = true) := Iff.rfl

/-- Necessary Boolean constraints satisfied by `hasClassProfile C T bNE bSPC bQNE bDC` on any
subset $C$ of any normed group $E$:
$\mathcal{NE} \subseteq \mathcal{SPC}$, $\mathcal{QNE} \subseteq \mathcal{DC}$, and
$\mathcal{NE} \cap \mathcal{DC} \subseteq \mathcal{QNE}$. -/
theorem hasClassProfile_constraints {E : Type*} [NormedAddCommGroup E] {C : Set E} {T : E → E}
    {bNE bSPC bQNE bDC : Bool} (h : hasClassProfile C T bNE bSPC bQNE bDC) :
    (bNE = true → bSPC = true) ∧ (bQNE = true → bDC = true) ∧
      (bNE = true → bDC = true → bQNE = true) := by
  obtain ⟨hNE, hSPC, hQNE, hDC⟩ := hasClassProfile_iff.mp h
  refine ⟨fun hbNE ↦ hSPC.mp (nonexpansiveClass_subset_strictlyPseudocontractiveClass C
      (hNE.mpr hbNE)),
    fun hbQNE ↦ hDC.mp (quasiNonexpansiveClass_subset_demicontractiveClass C (hQNE.mpr hbQNE)),
    fun hbNE hbDC ↦ hQNE.mp
      (nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass C
        ⟨hNE.mpr hbNE, hDC.mpr hbDC⟩)⟩

/-- Piecewise-linear fixed-point-free strictly pseudocontractive self-map
$P(x) = \max(4 - 2x, x + 1)$ on $[0, \infty)$, witnessing $\mathcal{SPC} \setminus
(\mathcal{NE} \cup \mathcal{QNE} \cup \mathcal{DC})$. -/
def piecewiseLinearShiftMap (x : ℝ) : ℝ := max (4 - 2 * x) (x + 1)

theorem piecewiseLinearShiftMap_def :
    piecewiseLinearShiftMap = fun x : ℝ ↦ max (4 - 2 * x) (x + 1) := rfl

@[simp, grind =]
theorem piecewiseLinearShiftMap_apply (x : ℝ) :
    piecewiseLinearShiftMap x = max (4 - 2 * x) (x + 1) := rfl

/-- Reflected clamped self-map $R(x) = \max(3 - 2x, 0)$ on $[0, \infty)$, witnessing
$(\mathcal{SPC} \cap \mathcal{DC}) \setminus (\mathcal{NE} \cup \mathcal{QNE})$. -/
def reflectedClampMap (x : ℝ) : ℝ := max (3 - 2 * x) 0

theorem reflectedClampMap_def : reflectedClampMap = fun x : ℝ ↦ max (3 - 2 * x) 0 := rfl

@[simp, grind =]
theorem reflectedClampMap_apply (x : ℝ) : reflectedClampMap x = max (3 - 2 * x) 0 := rfl

/-- Expanding affine self-map $A(x) = 2x + 1$ on $[0, \infty)$, witnessing the exterior atom
outside $\mathcal{NE} \cup \mathcal{SPC} \cup \mathcal{QNE} \cup \mathcal{DC}$. -/
def twoMulAddOneMap (x : ℝ) : ℝ := 2 * x + 1

theorem twoMulAddOneMap_def : twoMulAddOneMap = fun x : ℝ ↦ 2 * x + 1 := rfl

@[simp, grind =]
theorem twoMulAddOneMap_apply (x : ℝ) : twoMulAddOneMap x = 2 * x + 1 := rfl

private lemma isStrictlyPseudocontractiveOn_of_slope_bounds {C : Set ℝ} {T : ℝ → ℝ}
    (hbound : ∀ x ∈ C, ∀ y ∈ C, -2 * (x - y) ^ 2 ≤ (T x - T y) * (x - y) ∧
      (T x - T y) * (x - y) ≤ (x - y) ^ 2) :
    IsStrictlyPseudocontractiveOn C (1 / 3) T := by
  rw [isStrictlyPseudocontractiveOn_iff]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  obtain ⟨hlow, hhigh⟩ := hbound x hx y hy
  simp only [Real.norm_eq_abs, sq_abs]
  set d : ℝ := x - y
  set u : ℝ := T x - T y
  have hd_pos : 0 < d ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod : (u - d) * (u + 2 * d) * d ^ 2 ≤ 0 := by
    rw [show (u - d) * (u + 2 * d) * d ^ 2 = ((u - d) * d) * ((u + 2 * d) * d) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hprod' : (u - d) * (u + 2 * d) ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos hpos hd_pos]
  have hid : d ^ 2 + 1 / 3 * (d - u) ^ 2 - u ^ 2 = -(2 / 3) * ((u - d) * (u + 2 * d)) := by ring
  linarith

/-- `piecewiseLinearShiftMap` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_piecewiseLinearShiftMap_Ici :
    Set.MapsTo piecewiseLinearShiftMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x hx ↦ by
  have hx0 : 0 ≤ x := hx
  rw [Set.mem_Ici, piecewiseLinearShiftMap_apply]
  exact le_trans (by linarith) (le_max_right (4 - 2 * x) (x + 1))

/-- `piecewiseLinearShiftMap` has no fixed points on $[0, \infty)$. -/
theorem fixedPointsOn_piecewiseLinearShiftMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) piecewiseLinearShiftMap = ∅ := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt,
    piecewiseLinearShiftMap_apply, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hfp⟩; linarith [le_max_right (4 - 2 * x) (x + 1)]

/-- `piecewiseLinearShiftMap` is $(1 / 3)$-strictly pseudocontractive on $[0, \infty)$. -/
theorem isStrictlyPseudocontractiveOn_piecewiseLinearShiftMap_Ici :
    IsStrictlyPseudocontractiveOn (Set.Ici (0 : ℝ)) (1 / 3) piecewiseLinearShiftMap := by
  refine isStrictlyPseudocontractiveOn_of_slope_bounds fun x _ y _ ↦ ?_
  simp only [piecewiseLinearShiftMap_apply]
  rcases le_or_gt (4 - 2 * x) (x + 1) with hx | hx <;>
    rcases le_or_gt (4 - 2 * y) (y + 1) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; exact ⟨by nlinarith [sq_nonneg (x - y)], by linarith⟩
  · rw [max_eq_right hx, max_eq_left hy.le]; exact ⟨by nlinarith [hx, hy], by nlinarith [hx, hy]⟩
  · rw [max_eq_left hx.le, max_eq_right hy]; exact ⟨by nlinarith [hx, hy], by nlinarith [hx, hy]⟩
  · rw [max_eq_left hx.le, max_eq_left hy.le]
    exact ⟨by linarith, by nlinarith [sq_nonneg (x - y)]⟩

/-- `piecewiseLinearShiftMap` belongs to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem piecewiseLinearShiftMap_mem_strictlyPseudocontractiveClass_Ici :
    piecewiseLinearShiftMap ∈ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) :=
  mem_strictlyPseudocontractiveClass_iff.mpr ⟨mapsTo_piecewiseLinearShiftMap_Ici, 1 / 3,
    isStrictlyPseudocontractiveOn_piecewiseLinearShiftMap_Ici⟩

/-- `piecewiseLinearShiftMap` does not belong to $\mathcal{NE}$ on $[0, \infty)$
(witnessed at $x = 0$ and $y = 1$, where $|4 - 2| = 2 > 1$). -/
theorem piecewiseLinearShiftMap_notMem_nonexpansiveClass_Ici :
    piecewiseLinearShiftMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_nonexpansiveClass_iff, isNonexpansiveOn_iff]; rintro ⟨_, hNE⟩
  have h := hNE (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
  simp only [piecewiseLinearShiftMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- `piecewiseLinearShiftMap` does not belong to $\mathcal{DC}$ on $[0, \infty)$. -/
theorem piecewiseLinearShiftMap_notMem_demicontractiveClass_Ici :
    piecewiseLinearShiftMap ∉ demicontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_demicontractiveClass_iff]; rintro ⟨_, _, hk⟩
  obtain ⟨⟨_, hx⟩, _⟩ := isKDemicontractiveOn_iff.mp hk
  rw [fixedPointsOn_piecewiseLinearShiftMap_Ici] at hx; exact hx

/-- `piecewiseLinearShiftMap` does not belong to $\mathcal{QNE}$ on $[0, \infty)$. -/
theorem piecewiseLinearShiftMap_notMem_quasiNonexpansiveClass_Ici :
    piecewiseLinearShiftMap ∉ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) :=
  fun h ↦ piecewiseLinearShiftMap_notMem_demicontractiveClass_Ici
    (quasiNonexpansiveClass_subset_demicontractiveClass _ h)

/-- `reflectedClampMap` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_reflectedClampMap_Ici :
    Set.MapsTo reflectedClampMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x _ ↦ by
  rw [Set.mem_Ici, reflectedClampMap_apply]; exact le_max_right (3 - 2 * x) 0

/-- The fixed-point set of `reflectedClampMap` on $[0, \infty)$ is $\{1\}$. -/
theorem fixedPointsOn_reflectedClampMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) reflectedClampMap = {1} := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt, reflectedClampMap_apply,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun h ↦ by subst h; norm_num⟩
  rcases le_or_gt (3 - 2 * x) 0 with hx | hx
  · rw [max_eq_right hx] at hfp; linarith
  · rw [max_eq_left hx.le] at hfp; linarith

/-- `reflectedClampMap` is $(1 / 3)$-strictly pseudocontractive on $[0, \infty)$. -/
theorem isStrictlyPseudocontractiveOn_reflectedClampMap_Ici :
    IsStrictlyPseudocontractiveOn (Set.Ici (0 : ℝ)) (1 / 3) reflectedClampMap := by
  refine isStrictlyPseudocontractiveOn_of_slope_bounds fun x _ y _ ↦ ?_
  simp only [reflectedClampMap_apply]
  rcases le_or_gt (3 - 2 * x) 0 with hx | hx <;> rcases le_or_gt (3 - 2 * y) 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    exact ⟨by nlinarith [sq_nonneg (x - y)], by simpa using sq_nonneg (x - y)⟩
  · rw [max_eq_right hx, max_eq_left hy.le]; exact ⟨by nlinarith [hx, hy], by nlinarith [hx, hy]⟩
  · rw [max_eq_left hx.le, max_eq_right hy]; exact ⟨by nlinarith [hx, hy], by nlinarith [hx, hy]⟩
  · rw [max_eq_left hx.le, max_eq_left hy.le]
    exact ⟨by linarith, by nlinarith [sq_nonneg (x - y)]⟩

/-- `reflectedClampMap` belongs to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem reflectedClampMap_mem_strictlyPseudocontractiveClass_Ici :
    reflectedClampMap ∈ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) :=
  mem_strictlyPseudocontractiveClass_iff.mpr ⟨mapsTo_reflectedClampMap_Ici, 1 / 3,
    isStrictlyPseudocontractiveOn_reflectedClampMap_Ici⟩

/-- `reflectedClampMap` belongs to $\mathcal{DC}$ on $[0, \infty)$. -/
theorem reflectedClampMap_mem_demicontractiveClass_Ici :
    reflectedClampMap ∈ demicontractiveClass (Set.Ici (0 : ℝ)) :=
  mem_demicontractiveClass_of_mem_strictlyPseudocontractiveClass
    reflectedClampMap_mem_strictlyPseudocontractiveClass_Ici
    ⟨1, by rw [fixedPointsOn_reflectedClampMap_Ici]; rfl⟩

/-- `reflectedClampMap` does not belong to $\mathcal{QNE}$ on $[0, \infty)$
(witnessed at $x = 0$ and fixed point $p = 1$, where $|3 - 1| = 2 > 1$). -/
theorem reflectedClampMap_notMem_quasiNonexpansiveClass_Ici :
    reflectedClampMap ∉ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff,
    fixedPointsOn_reflectedClampMap_Ici]
  rintro ⟨_, _, hqne⟩
  have h := hqne (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_singleton 1)
  simp only [reflectedClampMap_apply, Real.norm_eq_abs] at h; norm_num at h

/-- `reflectedClampMap` does not belong to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem reflectedClampMap_notMem_nonexpansiveClass_Ici :
    reflectedClampMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) :=
  fun hNE ↦ reflectedClampMap_notMem_quasiNonexpansiveClass_Ici
    (nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass _
      ⟨hNE, reflectedClampMap_mem_demicontractiveClass_Ici⟩)

/-- `twoMulAddOneMap` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_twoMulAddOneMap_Ici :
    Set.MapsTo twoMulAddOneMap (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := fun x hx ↦ by
  have hx0 : 0 ≤ x := hx; rw [Set.mem_Ici, twoMulAddOneMap_apply]; linarith

/-- `twoMulAddOneMap` has no fixed points on $[0, \infty)$. -/
theorem fixedPointsOn_twoMulAddOneMap_Ici :
    fixedPointsOn (Set.Ici (0 : ℝ)) twoMulAddOneMap = ∅ := by
  ext x; simp only [mem_fixedPointsOn_iff, Set.mem_Ici, Function.IsFixedPt, twoMulAddOneMap_apply,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _⟩; linarith

/-- `twoMulAddOneMap` does not belong to $\mathcal{SPC}$ on $[0, \infty)$. -/
theorem twoMulAddOneMap_notMem_strictlyPseudocontractiveClass_Ici :
    twoMulAddOneMap ∉ strictlyPseudocontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_strictlyPseudocontractiveClass_iff]; rintro ⟨_, _, hk⟩
  obtain ⟨_, hspc⟩ := isStrictlyPseudocontractiveOn_iff.mp hk
  have h := hspc (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
  simp only [twoMulAddOneMap_apply, Real.norm_eq_abs, sq_abs] at h; linarith

/-- `twoMulAddOneMap` does not belong to $\mathcal{NE}$ on $[0, \infty)$. -/
theorem twoMulAddOneMap_notMem_nonexpansiveClass_Ici :
    twoMulAddOneMap ∉ nonexpansiveClass (Set.Ici (0 : ℝ)) :=
  fun h ↦ twoMulAddOneMap_notMem_strictlyPseudocontractiveClass_Ici
    (nonexpansiveClass_subset_strictlyPseudocontractiveClass _ h)

/-- `twoMulAddOneMap` does not belong to $\mathcal{DC}$ on $[0, \infty)$. -/
theorem twoMulAddOneMap_notMem_demicontractiveClass_Ici :
    twoMulAddOneMap ∉ demicontractiveClass (Set.Ici (0 : ℝ)) := by
  rw [mem_demicontractiveClass_iff]; rintro ⟨_, _, hk⟩
  obtain ⟨⟨_, hx⟩, _⟩ := isKDemicontractiveOn_iff.mp hk
  rw [fixedPointsOn_twoMulAddOneMap_Ici] at hx; exact hx

/-- `twoMulAddOneMap` does not belong to $\mathcal{QNE}$ on $[0, \infty)$. -/
theorem twoMulAddOneMap_notMem_quasiNonexpansiveClass_Ici :
    twoMulAddOneMap ∉ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) :=
  fun h ↦ twoMulAddOneMap_notMem_demicontractiveClass_Ici
    (quasiNonexpansiveClass_subset_demicontractiveClass _ h)

private lemma id_mem_nonexpansiveClass_Ici :
    (id : ℝ → ℝ) ∈ nonexpansiveClass (Set.Ici (0 : ℝ)) :=
  mem_nonexpansiveClass_iff.mpr ⟨fun _ hx ↦ hx, isNonexpansiveOn_iff.mpr fun _ _ _ _ ↦ le_rfl⟩

private lemma id_mem_quasiNonexpansiveClass_Ici :
    (id : ℝ → ℝ) ∈ quasiNonexpansiveClass (Set.Ici (0 : ℝ)) := by
  obtain ⟨hMaps, hNE⟩ := mem_nonexpansiveClass_iff.mp id_mem_nonexpansiveClass_Ici
  exact mem_quasiNonexpansiveClass_iff.mpr
    ⟨hMaps, hNE.isQuasiNonexpansiveOn ⟨0, mem_fixedPointsOn_iff.mpr ⟨le_rfl, rfl⟩⟩⟩

/-- Self-mapping $16$-atom Boolean Venn diagram characterization on $[0, \infty) \subseteq
\mathbb{R}$: a Boolean membership profile `(bNE, bSPC, bQNE, bDC)` for
$(\mathcal{NE}, \mathcal{SPC}, \mathcal{QNE}, \mathcal{DC})$ is realized by a self-mapping
$T : [0, \infty) \to [0, \infty)$ if and only if $\mathcal{NE} \subseteq \mathcal{SPC}$,
$\mathcal{QNE} \subseteq \mathcal{DC}$, and $\mathcal{NE} \cap \mathcal{DC} \subseteq \mathcal{QNE}$
hold (identifying all $8$ realizable atoms and ruling out all $8$ impossible atoms). -/
theorem exists_selfMap_hasClassProfile_Ici_iff (bNE bSPC bQNE bDC : Bool) :
    (∃ T : ℝ → ℝ, Set.MapsTo T (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) ∧
      hasClassProfile (Set.Ici (0 : ℝ)) T bNE bSPC bQNE bDC) ↔
      ((bNE = true → bSPC = true) ∧ (bQNE = true → bDC = true) ∧
        (bNE = true → bDC = true → bQNE = true)) := by
  refine ⟨fun ⟨_, _, hprof⟩ ↦ hasClassProfile_constraints hprof, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  cases bNE <;> cases bSPC <;> cases bQNE <;> cases bDC
  · refine ⟨twoMulAddOneMap, mapsTo_twoMulAddOneMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false]
    exact ⟨twoMulAddOneMap_notMem_nonexpansiveClass_Ici,
      twoMulAddOneMap_notMem_strictlyPseudocontractiveClass_Ici,
      twoMulAddOneMap_notMem_quasiNonexpansiveClass_Ici,
      twoMulAddOneMap_notMem_demicontractiveClass_Ici⟩
  · refine ⟨piecewiseConstMap, mapsTo_piecewiseConstMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨piecewiseConstMap_notMem_nonexpansiveClass_Ici,
      piecewiseConstMap_notMem_strictlyPseudocontractiveClass_Ici,
      piecewiseConstMap_notMem_quasiNonexpansiveClass_Ici,
      piecewiseConstMap_mem_demicontractiveClass_Ici⟩
  · exact absurd (h2 rfl) Bool.false_ne_true
  · refine ⟨stepHalfMap, mapsTo_stepHalfMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨stepHalfMap_notMem_nonexpansiveClass_Ici,
      stepHalfMap_notMem_strictlyPseudocontractiveClass_Ici,
      stepHalfMap_mem_quasiNonexpansiveClass_Ici,
      quasiNonexpansiveClass_subset_demicontractiveClass _
        stepHalfMap_mem_quasiNonexpansiveClass_Ici⟩
  · refine ⟨piecewiseLinearShiftMap, mapsTo_piecewiseLinearShiftMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨piecewiseLinearShiftMap_notMem_nonexpansiveClass_Ici,
      piecewiseLinearShiftMap_mem_strictlyPseudocontractiveClass_Ici,
      piecewiseLinearShiftMap_notMem_quasiNonexpansiveClass_Ici,
      piecewiseLinearShiftMap_notMem_demicontractiveClass_Ici⟩
  · refine ⟨reflectedClampMap, mapsTo_reflectedClampMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨reflectedClampMap_notMem_nonexpansiveClass_Ici,
      reflectedClampMap_mem_strictlyPseudocontractiveClass_Ici,
      reflectedClampMap_notMem_quasiNonexpansiveClass_Ici,
      reflectedClampMap_mem_demicontractiveClass_Ici⟩
  · exact absurd (h2 rfl) Bool.false_ne_true
  · refine ⟨rationalMap, mapsTo_rationalMap_Ici, hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨rationalMap_notMem_nonexpansiveClass_Ici,
      rationalMap_mem_strictlyPseudocontractiveClass_Ici,
      rationalMap_mem_quasiNonexpansiveClass_Ici,
      quasiNonexpansiveClass_subset_demicontractiveClass _
        rationalMap_mem_quasiNonexpansiveClass_Ici⟩
  · exact absurd (h1 rfl) Bool.false_ne_true
  · exact absurd (h1 rfl) Bool.false_ne_true
  · exact absurd (h1 rfl) Bool.false_ne_true
  · exact absurd (h1 rfl) Bool.false_ne_true
  · refine ⟨unitShiftMap, (mem_nonexpansiveClass_iff.mp unitShiftMap_mem_nonexpansiveClass_Ici).1,
      hasClassProfile_iff.mpr ?_⟩
    simp only [Bool.false_eq_true, iff_false, iff_true]
    exact ⟨unitShiftMap_mem_nonexpansiveClass_Ici,
      nonexpansiveClass_subset_strictlyPseudocontractiveClass _
        unitShiftMap_mem_nonexpansiveClass_Ici,
      unitShiftMap_notMem_quasiNonexpansiveClass_Ici,
      unitShiftMap_notMem_demicontractiveClass_Ici⟩
  · exact absurd (h3 rfl rfl) Bool.false_ne_true
  · exact absurd (h2 rfl) Bool.false_ne_true
  · refine ⟨id, fun _ hx ↦ hx, hasClassProfile_iff.mpr ?_⟩
    simp only [iff_true]
    exact ⟨id_mem_nonexpansiveClass_Ici,
      nonexpansiveClass_subset_strictlyPseudocontractiveClass _ id_mem_nonexpansiveClass_Ici,
      id_mem_quasiNonexpansiveClass_Ici,
      quasiNonexpansiveClass_subset_demicontractiveClass _ id_mem_quasiNonexpansiveClass_Ici⟩

/-- Complete $16$-atom Boolean Venn diagram characterization on $[0, \infty) \subseteq \mathbb{R}$:
a Boolean membership profile `(bNE, bSPC, bQNE, bDC)` for
$(\mathcal{NE}, \mathcal{SPC}, \mathcal{QNE}, \mathcal{DC})$ is realized on $[0, \infty)$ if and
only if `(bNE → bSPC) ∧ (bQNE → bDC) ∧ (bNE → bDC → bQNE)`. -/
theorem exists_hasClassProfile_Ici_iff (bNE bSPC bQNE bDC : Bool) :
    (∃ T : ℝ → ℝ, hasClassProfile (Set.Ici (0 : ℝ)) T bNE bSPC bQNE bDC) ↔
      ((bNE = true → bSPC = true) ∧ (bQNE = true → bDC = true) ∧
        (bNE = true → bDC = true → bQNE = true)) := by
  refine ⟨fun ⟨_, hprof⟩ ↦ hasClassProfile_constraints hprof, fun h ↦ ?_⟩
  obtain ⟨T, _, hprof⟩ := (exists_selfMap_hasClassProfile_Ici_iff bNE bSPC bQNE bDC).mpr h
  exact ⟨T, hprof⟩

/-- Complete Hilbert-space Boolean Venn diagram characterization: a Boolean membership profile
`(bNE, bSPC, bQNE, bDC)` for $(\mathcal{NE}, \mathcal{SPC}, \mathcal{QNE}, \mathcal{DC})$ is
realized by a self-mapping $T : C \to C$ on a nonempty closed convex subset $C$ of some real
Hilbert space $H$ if and only if `(bNE → bSPC) ∧ (bQNE → bDC) ∧ (bNE → bDC → bQNE)`. -/
theorem exists_hilbert_hasClassProfile_iff (bNE bSPC bQNE bDC : Bool) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (C : Set H) (T : H → H),
        C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Set.MapsTo T C C ∧
          hasClassProfile C T bNE bSPC bQNE bDC) ↔
      ((bNE = true → bSPC = true) ∧ (bQNE = true → bDC = true) ∧
        (bNE = true → bDC = true → bQNE = true)) := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, hprof⟩ ↦ hasClassProfile_constraints hprof,
    fun h ↦ ?_⟩
  obtain ⟨T, hMaps, hprof⟩ := (exists_selfMap_hasClassProfile_Ici_iff bNE bSPC bQNE bDC).mpr h
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, Set.Ici (0 : ℝ), T,
    ⟨0, Set.mem_Ici.mpr le_rfl⟩, isClosed_Ici, convex_Ici 0, hMaps, hprof⟩

end VennClassification

end Papers.arxiv_2404_05753
