module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Akalın, M. Özkoç, "On
   $e^*$-$\theta$-$D$-sets and Related Topics", arXiv:2403.01604,
   https://arxiv.org/abs/2403.01604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01604.Preliminaries
public import Mathlib.Data.List.TFAE

/-!
# Section 4: On $e^*$-$\theta$-$D_i$ and $e^*\theta$-$T_i$ topological spaces

This module formalizes Section 4 (`main.tex:255-591`, excluding Example 4.3 which is in
`Examples.lean`, and reusing Lemma 4.18, Definition 4.22, and Remark 4.23 from
`Preliminaries.lean`) of D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics*
(`arXiv:2403.01604`), under standard Lean axioms.

## Main results

- **Definition 4.1 & Remark 4.2**: `IsEStarThetaDSet` and `IsEStarThetaOpen.isEStarThetaDSet`.
- **Definitions 4.4–4.9 & Remark 4.10**: the six separation axioms `IsEStarThetaD0`,
  `IsEStarThetaD1`, `IsEStarThetaD2`, `IsEStarThetaT0`, `IsEStarThetaT1`, `IsEStarThetaT2`
  and all implications in the diagram of Remark 4.10.
- **Theorem 4.11, Theorem 4.12, Corollary 4.13**: equivalence of all six separation axioms
  (`isEStarThetaSeparation_tfae`).
- **Definitions 4.14–4.15 & Theorem 4.16**: $e^*$-$\theta$-neighborhoods (`IsEStarThetaNhds`),
  $e^*$-$\theta$-cc points (`IsEStarThetaCCPoint`), and their non-existence in nontrivial
  $e^*$-$\theta$-$D_1$ spaces (`not_isEStarThetaCCPoint_of_isEStarThetaD1`).
- **Definition 4.17 & Theorem 4.19**: quasi $e^*$-$\theta$-closed sets (`IsQuasiEStarThetaClosed`),
  symmetry of $e^*$-$\theta$-closure on singletons (`mem_eStarThetaClosure_singleton_symm`), and
  quasi $e^*$-$\theta$-closedness of singletons (`isQuasiEStarThetaClosed_singleton`).
- **Definition 4.20 & Theorem 4.21**: $e^*$-$\theta$-$T_{1/2}$ spaces (`IsEStarThetaTHalf`) and
  their equivalence with $e^*\theta$-$T_1$ spaces (`isEStarThetaTHalf_iff_isEStarThetaT1`).
- **Theorems 4.24–4.26**: preservation of $e^*$-$\theta$-$D$-sets and $e^*$-$\theta$-$D_1$ spaces
  under weakly $e^*$-irresolute surjections/bijections (`isEStarThetaDSet_preimage`,
  `isEStarThetaD1_of_weaklyEStarIrresolute_bijective`,
  `isEStarThetaD1_iff_exists_weaklyEStarIrresolute_surjection`).
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section EStarThetaDSet

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 4.1** (`main.tex:258-260`):
A subset $A \subseteq X$ is an **$e^*$-$\theta$-$D$-set** ($A \in e^*\theta D(X)$) if there exist
$U, V \in e^*\theta O(X)$ with $U \neq X$ and $A = U \setminus V$. -/
def IsEStarThetaDSet (A : Set X) : Prop :=
  ∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ U ≠ Set.univ ∧ A = U \ V

/-- Explicit equational unfolding of `IsEStarThetaDSet`. -/
lemma isEStarThetaDSet_def (A : Set X) :
    IsEStarThetaDSet A =
      (∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ U ≠ Set.univ ∧ A = U \ V) := by
  rfl

/-- Characterization of `IsEStarThetaDSet`. -/
@[simp]
lemma isEStarThetaDSet_iff {A : Set X} :
    IsEStarThetaDSet A ↔
      ∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ U ≠ Set.univ ∧ A = U \ V := by
  rfl

/-- **Remark 4.2** (`main.tex:261-263`):
Every $e^*$-$\theta$-open subset $U \neq X$ is an $e^*$-$\theta$-$D$-set. -/
theorem IsEStarThetaOpen.isEStarThetaDSet {U : Set X} (hU : IsEStarThetaOpen U)
    (hne : U ≠ Set.univ) : IsEStarThetaDSet U :=
  ⟨U, ∅, hU, isEStarThetaOpen_empty, hne, sdiff_empty.symm⟩

end EStarThetaDSet

section SeparationAxioms

/-- **Definition 4.4** (`main.tex:269-271`):
A topological space $X$ is **$e^*$-$\theta$-$D_0$** if for any distinct points $x, y \in X$,
there exists an $e^*$-$\theta$-$D$-set containing $x$ but not $y$, or one containing $y$
but not $x$. -/
def IsEStarThetaD0 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∨
    (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V)

/-- Explicit equational unfolding of `IsEStarThetaD0`. -/
lemma isEStarThetaD0_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaD0 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∨
        (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V)) := by
  rfl

/-- **Definition 4.5** (`main.tex:273-276`):
A topological space $X$ is **$e^*$-$\theta$-$D_1$** if for any distinct points $x, y \in X$,
there exist $e^*$-$\theta$-$D$-sets $U, V$ with $x \in U$, $y \notin U$, $y \in V$,
and $x \notin V$. -/
def IsEStarThetaD1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∧
    (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V)

/-- Explicit equational unfolding of `IsEStarThetaD1`. -/
lemma isEStarThetaD1_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaD1 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V)) := by
  rfl

/-- **Definition 4.6** (`main.tex:278-281`):
A topological space $X$ is **$e^*$-$\theta$-$D_2$** if any two distinct points $x, y \in X$
lie in disjoint $e^*$-$\theta$-$D$-sets. -/
def IsEStarThetaD2 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V : Set X, IsEStarThetaDSet U ∧ IsEStarThetaDSet V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- Explicit equational unfolding of `IsEStarThetaD2`. -/
lemma isEStarThetaD2_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaD2 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsEStarThetaDSet U ∧ IsEStarThetaDSet V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint U V) := by
  rfl

/-- **Definition 4.7** (`main.tex:283-286`, citing Ayhan & Özkoç; correcting the typographical
"and" in `main.tex:285` to "or", matching `main.tex:321, 351-365`):
A topological space $X$ is **$e^*\theta$-$T_0$** if for any distinct points $x, y \in X$,
there exists an $e^*$-$\theta$-open set containing $x$ but not $y$, or one containing $y$
but not $x$. -/
def IsEStarThetaT0 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∨
    (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V)

/-- Explicit equational unfolding of `IsEStarThetaT0`. -/
lemma isEStarThetaT0_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaT0 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∨
        (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V)) := by
  rfl

/-- **Definition 4.8** (`main.tex:288-291`, citing Ayhan & Özkoç):
A topological space $X$ is **$e^*\theta$-$T_1$** if for any distinct points $x, y \in X$,
there exist $e^*$-$\theta$-open sets $U, V$ with $x \in U$, $y \notin U$, $y \in V$,
and $x \notin V$. -/
def IsEStarThetaT1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∧
    (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V)

/-- Explicit equational unfolding of `IsEStarThetaT1`. -/
lemma isEStarThetaT1_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaT1 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V)) := by
  rfl

/-- **Definition 4.9** (`main.tex:293-296`, citing Ayhan & Özkoç):
A topological space $X$ is **$e^*\theta$-$T_2$** if any two distinct points $x, y \in X$
lie in disjoint $e^*$-$\theta$-open sets. -/
def IsEStarThetaT2 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- Explicit equational unfolding of `IsEStarThetaT2`. -/
lemma isEStarThetaT2_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaT2 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint U V) := by
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of `IsEStarThetaD0`. -/
@[simp]
lemma isEStarThetaD0_iff :
    IsEStarThetaD0 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∨
        (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V) := by
  rfl

/-- Characterization of `IsEStarThetaD1`. -/
@[simp]
lemma isEStarThetaD1_iff :
    IsEStarThetaD1 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaDSet U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarThetaDSet V ∧ y ∈ V ∧ x ∉ V) := by
  rfl

/-- Characterization of `IsEStarThetaD2`. -/
@[simp]
lemma isEStarThetaD2_iff :
    IsEStarThetaD2 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsEStarThetaDSet U ∧ IsEStarThetaDSet V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint U V := by
  rfl

/-- Characterization of `IsEStarThetaT0`. -/
@[simp]
lemma isEStarThetaT0_iff :
    IsEStarThetaT0 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∨
        (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V) := by
  rfl

/-- Characterization of `IsEStarThetaT1`. -/
@[simp]
lemma isEStarThetaT1_iff :
    IsEStarThetaT1 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarThetaOpen V ∧ y ∈ V ∧ x ∉ V) := by
  rfl

/-- Characterization of `IsEStarThetaT2`. -/
@[simp]
lemma isEStarThetaT2_iff :
    IsEStarThetaT2 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsEStarThetaOpen U ∧ IsEStarThetaOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint U V := by
  rfl

/-- **Remark 4.10 ($T_2 \Rightarrow T_1$)** (`main.tex:297-306`). -/
theorem IsEStarThetaT2.isEStarThetaT1 (hX : IsEStarThetaT2 X) : IsEStarThetaT1 X := by
  rw [isEStarThetaT1_iff]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := isEStarThetaT2_iff.mp hX hxy
  exact ⟨⟨U, hU, hxU, disjoint_left.mp hdisj.symm hyV⟩,
    ⟨V, hV, hyV, disjoint_left.mp hdisj hxU⟩⟩

/-- **Remark 4.10 ($T_1 \Rightarrow T_0$)** (`main.tex:297-306`). -/
theorem IsEStarThetaT1.isEStarThetaT0 (hX : IsEStarThetaT1 X) : IsEStarThetaT0 X :=
  isEStarThetaT0_iff.mpr fun _ _ hxy ↦ Or.inl (isEStarThetaT1_iff.mp hX hxy).1

/-- **Remark 4.10 ($D_2 \Rightarrow D_1$)** (`main.tex:297-306`). -/
theorem IsEStarThetaD2.isEStarThetaD1 (hX : IsEStarThetaD2 X) : IsEStarThetaD1 X := by
  rw [isEStarThetaD1_iff]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := isEStarThetaD2_iff.mp hX hxy
  exact ⟨⟨U, hU, hxU, disjoint_left.mp hdisj.symm hyV⟩,
    ⟨V, hV, hyV, disjoint_left.mp hdisj hxU⟩⟩

/-- **Remark 4.10 ($D_1 \Rightarrow D_0$)** (`main.tex:297-306`). -/
theorem IsEStarThetaD1.isEStarThetaD0 (hX : IsEStarThetaD1 X) : IsEStarThetaD0 X :=
  isEStarThetaD0_iff.mpr fun _ _ hxy ↦ Or.inl (isEStarThetaD1_iff.mp hX hxy).1

/-- **Remark 4.10 ($T_2 \Rightarrow D_2$)** (`main.tex:297-306`). -/
theorem IsEStarThetaT2.isEStarThetaD2 (hX : IsEStarThetaT2 X) : IsEStarThetaD2 X := by
  rw [isEStarThetaD2_iff]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := isEStarThetaT2_iff.mp hX hxy
  have hUne : U ≠ Set.univ := fun h ↦ disjoint_left.mp hdisj.symm hyV (h ▸ mem_univ y)
  have hVne : V ≠ Set.univ := fun h ↦ disjoint_left.mp hdisj hxU (h ▸ mem_univ x)
  exact ⟨U, V, hU.isEStarThetaDSet hUne, hV.isEStarThetaDSet hVne, hxU, hyV, hdisj⟩

/-- **Remark 4.10 ($T_1 \Rightarrow D_1$)** (`main.tex:297-306`). -/
theorem IsEStarThetaT1.isEStarThetaD1 (hX : IsEStarThetaT1 X) : IsEStarThetaD1 X := by
  rw [isEStarThetaD1_iff]
  intro x y hxy
  obtain ⟨⟨U, hU, hxU, hyU⟩, ⟨V, hV, hyV, hxV⟩⟩ := isEStarThetaT1_iff.mp hX hxy
  have hUne : U ≠ Set.univ := fun h ↦ hyU (h ▸ mem_univ y)
  have hVne : V ≠ Set.univ := fun h ↦ hxV (h ▸ mem_univ x)
  exact ⟨⟨U, hU.isEStarThetaDSet hUne, hxU, hyU⟩, ⟨V, hV.isEStarThetaDSet hVne, hyV, hxV⟩⟩

/-- **Remark 4.10 ($T_0 \Rightarrow D_0$)** (`main.tex:297-306`). -/
theorem IsEStarThetaT0.isEStarThetaD0 (hX : IsEStarThetaT0 X) : IsEStarThetaD0 X := by
  rw [isEStarThetaD0_iff]
  intro x y hxy
  rcases isEStarThetaT0_iff.mp hX hxy with ⟨U, hU, hxU, hyU⟩ | ⟨V, hV, hyV, hxV⟩
  · have hUne : U ≠ Set.univ := fun h ↦ hyU (h ▸ mem_univ y)
    exact Or.inl ⟨U, hU.isEStarThetaDSet hUne, hxU, hyU⟩
  · have hVne : V ≠ Set.univ := fun h ↦ hxV (h ▸ mem_univ x)
    exact Or.inr ⟨V, hV.isEStarThetaDSet hVne, hyV, hxV⟩

/-- **Theorem 4.11** (`main.tex:310-312`, citing Ayhan & Özkoç):
Every $e^*\theta$-$T_0$ space is $e^*\theta$-$T_2$. -/
theorem IsEStarThetaT0.isEStarThetaT2 (hX : IsEStarThetaT0 X) : IsEStarThetaT2 X := by
  rw [isEStarThetaT2_iff]
  intro x y hxy
  rcases isEStarThetaT0_iff.mp hX hxy with ⟨W, hW, hxW, hyW⟩ | ⟨W, hW, hyW, hxW⟩
  · obtain ⟨R, hR, hxR, hRW⟩ :=
      isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp hW x hxW
    have hRc : IsEStarRegular Rᶜ := isEStarRegular_compl_iff.mpr hR
    exact ⟨R, Rᶜ, hR.isEStarThetaOpen, hRc.isEStarThetaOpen, hxR,
      fun hyR ↦ hyW (hRW hyR), disjoint_compl_right⟩
  · obtain ⟨R, hR, hyR, hRW⟩ :=
      isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp hW y hyW
    have hRc : IsEStarRegular Rᶜ := isEStarRegular_compl_iff.mpr hR
    exact ⟨Rᶜ, R, hRc.isEStarThetaOpen, hR.isEStarThetaOpen,
      fun hxR ↦ hxW (hRW hxR), hyR, disjoint_compl_left⟩

private lemma exists_isEStarThetaOpen_of_isEStarThetaDSet_sep {a b : X} {A : Set X}
    (hA : IsEStarThetaDSet A) (haA : a ∈ A) (hbA : b ∉ A) :
    (∃ U : Set X, IsEStarThetaOpen U ∧ a ∈ U ∧ b ∉ U) ∨
    (∃ V : Set X, IsEStarThetaOpen V ∧ b ∈ V ∧ a ∉ V) := by
  obtain ⟨M, N, hM, hN, _, rfl⟩ := isEStarThetaDSet_iff.mp hA
  by_cases hbM : b ∈ M
  · have hbN : b ∈ N := by
      by_contra hbN
      exact hbA ⟨hbM, hbN⟩
    exact Or.inr ⟨N, hN, hbN, haA.2⟩
  · exact Or.inl ⟨M, hM, haA.1, hbM⟩

/-- **Theorem 4.12** (`main.tex:340-365`):
Every $e^*$-$\theta$-$D_0$ space is $e^*\theta$-$T_0$. -/
theorem IsEStarThetaD0.isEStarThetaT0 (hX : IsEStarThetaD0 X) : IsEStarThetaT0 X := by
  rw [isEStarThetaT0_iff]
  intro x y hxy
  rcases isEStarThetaD0_iff.mp hX hxy with ⟨A, hA, hxA, hyA⟩ | ⟨B, hB, hyB, hxB⟩
  · exact exists_isEStarThetaOpen_of_isEStarThetaDSet_sep hA hxA hyA
  · exact (exists_isEStarThetaOpen_of_isEStarThetaDSet_sep hB hyB hxB).symm

/-- **Corollary 4.13** (`main.tex:367-369`):
All six separation axioms of Remark 4.10 ($e^*\theta$-$T_2$, $e^*\theta$-$T_1$,
$e^*\theta$-$T_0$, $e^*$-$\theta$-$D_2$, $e^*$-$\theta$-$D_1$, $e^*$-$\theta$-$D_0$) are
equivalent. -/
theorem isEStarThetaSeparation_tfae :
    List.TFAE
      [ IsEStarThetaT2 X,
        IsEStarThetaT1 X,
        IsEStarThetaT0 X,
        IsEStarThetaD2 X,
        IsEStarThetaD1 X,
        IsEStarThetaD0 X ] := by
  tfae_have 1 → 2 := IsEStarThetaT2.isEStarThetaT1
  tfae_have 2 → 3 := IsEStarThetaT1.isEStarThetaT0
  tfae_have 3 → 1 := IsEStarThetaT0.isEStarThetaT2
  tfae_have 1 → 4 := IsEStarThetaT2.isEStarThetaD2
  tfae_have 4 → 5 := IsEStarThetaD2.isEStarThetaD1
  tfae_have 5 → 6 := IsEStarThetaD1.isEStarThetaD0
  tfae_have 6 → 3 := IsEStarThetaD0.isEStarThetaT0
  tfae_finish

end SeparationAxioms

section NhdsAndCCPoints

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 4.14** (`main.tex:371-373`):
A subset $N \subseteq X$ is an **$e^*$-$\theta$-neighborhood** of $x \in X$ if there exists
$U \in e^*\theta O(X)$ with $x \in U \subseteq N$. -/
def IsEStarThetaNhds (x : X) (N : Set X) : Prop :=
  ∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ U ⊆ N

/-- Explicit equational unfolding of `IsEStarThetaNhds`. -/
lemma isEStarThetaNhds_def (x : X) (N : Set X) :
    IsEStarThetaNhds x N = (∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ U ⊆ N) := by
  rfl

/-- Characterization of `IsEStarThetaNhds`. -/
@[simp]
lemma isEStarThetaNhds_iff {x : X} {N : Set X} :
    IsEStarThetaNhds x N ↔ ∃ U : Set X, IsEStarThetaOpen U ∧ x ∈ U ∧ U ⊆ N := by
  rfl

/-- **Definition 4.15** (`main.tex:375-377`):
A point $x \in X$ is an **$e^*$-$\theta$-cc point** if $X$ is its only
$e^*$-$\theta$-neighborhood. -/
def IsEStarThetaCCPoint (x : X) : Prop :=
  ∀ N : Set X, IsEStarThetaNhds x N → N = Set.univ

/-- Explicit equational unfolding of `IsEStarThetaCCPoint`. -/
lemma isEStarThetaCCPoint_def (x : X) :
    IsEStarThetaCCPoint x = (∀ N : Set X, IsEStarThetaNhds x N → N = Set.univ) := by
  rfl

/-- Characterization of `IsEStarThetaCCPoint`. -/
@[simp]
lemma isEStarThetaCCPoint_iff {x : X} :
    IsEStarThetaCCPoint x ↔ ∀ N : Set X, IsEStarThetaNhds x N → N = Set.univ := by
  rfl

/-- **Theorem 4.16** (`main.tex:379-404`):
A nontrivial $e^*$-$\theta$-$D_1$ space has no $e^*$-$\theta$-cc point.
(Nontriviality is tacitly used at `main.tex:384`, "Let $x, y \in X$ and $x \neq y$".) -/
theorem not_isEStarThetaCCPoint_of_isEStarThetaD1 [Nontrivial X]
    (hX : IsEStarThetaD1 X) (x : X) : ¬ IsEStarThetaCCPoint x := by
  intro hcc
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨A, hA, hxA, _⟩ := (isEStarThetaD1_iff.mp hX hyx.symm).1
  obtain ⟨U, V, hU, _, hUne, rfl⟩ := isEStarThetaDSet_iff.mp hA
  have hnhds : IsEStarThetaNhds x U := ⟨U, hU, hxA.1, Subset.rfl⟩
  exact hUne (isEStarThetaCCPoint_iff.mp hcc U hnhds)

end NhdsAndCCPoints

section QuasiClosed

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 4.17** (`main.tex:406-408`):
A subset $A \subseteq X$ is **quasi $e^*$-$\theta$-closed** ($A \in qe^*\theta C(X)$) if
$e^*\text{-}\mathrm{cl}_\theta(A) \subseteq U$ whenever $A \subseteq U$ and
$U \in e^*\theta O(X)$. -/
def IsQuasiEStarThetaClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsEStarThetaOpen U → A ⊆ U → eStarThetaClosure A ⊆ U

/-- Explicit equational unfolding of `IsQuasiEStarThetaClosed`. -/
lemma isQuasiEStarThetaClosed_def (A : Set X) :
    IsQuasiEStarThetaClosed A =
      (∀ U : Set X, IsEStarThetaOpen U → A ⊆ U → eStarThetaClosure A ⊆ U) := by
  rfl

/-- Characterization of `IsQuasiEStarThetaClosed`. -/
@[simp]
lemma isQuasiEStarThetaClosed_iff {A : Set X} :
    IsQuasiEStarThetaClosed A ↔
      ∀ U : Set X, IsEStarThetaOpen U → A ⊆ U → eStarThetaClosure A ⊆ U := by
  rfl

/-- **Theorem 4.19(a)** (`main.tex:414-444`):
For any $x, y \in X$, $x \in e^*\text{-}\mathrm{cl}_\theta(\{y\})$ implies
$y \in e^*\text{-}\mathrm{cl}_\theta(\{x\})$. -/
theorem mem_eStarThetaClosure_singleton_symm {x y : X}
    (h : x ∈ eStarThetaClosure ({y} : Set X)) : y ∈ eStarThetaClosure ({x} : Set X) := by
  by_contra hynot
  rw [mem_eStarThetaClosure_iff] at hynot
  push Not at hynot
  obtain ⟨V, hV, hyV, hdisj⟩ := hynot
  have hUreg : IsEStarRegular (eStarClosure V) :=
    isEStarOpen_iff_isEStarRegular_eStarClosure.mp hV
  have hUcreg : IsEStarRegular (eStarClosure V)ᶜ := isEStarRegular_compl_iff.mpr hUreg
  have hxUc : x ∈ (eStarClosure V)ᶜ := by
    intro hxU
    have hmem : x ∈ (∅ : Set X) := hdisj ▸ ⟨hxU, mem_singleton x⟩
    exact hmem
  have hne := (mem_eStarThetaClosure_iff.mp h) (eStarClosure V)ᶜ
    (isEStarRegular_iff.mp hUcreg).1 hxUc
  rw [(isEStarRegular_iff.mp hUcreg).2.eStarClosure_eq] at hne
  obtain ⟨z, hzUc, hzy⟩ := hne
  exact hzUc ((mem_singleton_iff.mp hzy) ▸ subset_eStarClosure hyV)

/-- **Theorem 4.19(b)** (`main.tex:414, 418, 447-465`):
For every $x \in X$, the singleton $\{x\}$ is quasi $e^*$-$\theta$-closed. -/
theorem isQuasiEStarThetaClosed_singleton (x : X) :
    IsQuasiEStarThetaClosed ({x} : Set X) := by
  rw [isQuasiEStarThetaClosed_iff]
  intro U hU hxU
  obtain ⟨V, hV, hxV, hVU⟩ :=
    isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp hU x (singleton_subset_iff.mp hxU)
  have hclV : eStarThetaClosure V = V := by
    rw [← IsEStarOpen.eStarClosure_eq_eStarThetaClosure (isEStarRegular_iff.mp hV).1,
      (isEStarRegular_iff.mp hV).2.eStarClosure_eq]
  calc
    eStarThetaClosure ({x} : Set X) ⊆ eStarThetaClosure V :=
      eStarThetaClosure_mono (singleton_subset_iff.mpr hxV)
    _ = V := hclV
    _ ⊆ U := hVU

end QuasiClosed

section THalf

/-- **Definition 4.20** (`main.tex:468-470`):
A topological space $X$ is **$e^*$-$\theta$-$T_{1/2}$** if every quasi $e^*$-$\theta$-closed
subset of $X$ is $e^*$-$\theta$-closed. -/
def IsEStarThetaTHalf (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsQuasiEStarThetaClosed A → IsEStarThetaClosed A

/-- Explicit equational unfolding of `IsEStarThetaTHalf`. -/
lemma isEStarThetaTHalf_def (X : Type*) [TopologicalSpace X] :
    IsEStarThetaTHalf X = (∀ A : Set X, IsQuasiEStarThetaClosed A → IsEStarThetaClosed A) := by
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of `IsEStarThetaTHalf`. -/
@[simp]
lemma isEStarThetaTHalf_iff :
    IsEStarThetaTHalf X ↔ ∀ A : Set X, IsQuasiEStarThetaClosed A → IsEStarThetaClosed A := by
  rfl

/-- **Theorem 4.21** (`main.tex:472-516`):
A topological space $X$ is $e^*$-$\theta$-$T_{1/2}$ if and only if it is $e^*\theta$-$T_1$. -/
theorem isEStarThetaTHalf_iff_isEStarThetaT1 :
    IsEStarThetaTHalf X ↔ IsEStarThetaT1 X := by
  constructor
  · intro hHalf
    rw [isEStarThetaT1_iff]
    intro x y hxy
    have hxcl : IsEStarThetaClosed ({x} : Set X) :=
      isEStarThetaTHalf_iff.mp hHalf {x} (isQuasiEStarThetaClosed_singleton x)
    have hycl : IsEStarThetaClosed ({y} : Set X) :=
      isEStarThetaTHalf_iff.mp hHalf {y} (isQuasiEStarThetaClosed_singleton y)
    exact ⟨⟨{y}ᶜ, isEStarThetaOpen_compl_iff.mpr hycl, hxy, not_not.mpr rfl⟩,
      ⟨{x}ᶜ, isEStarThetaOpen_compl_iff.mpr hxcl, hxy.symm, not_not.mpr rfl⟩⟩
  · intro hT1
    rw [isEStarThetaTHalf_iff]
    intro A hA
    rw [isEStarThetaClosed_iff_subset]
    intro x hxcl
    by_contra hxA
    have hcov : ∀ a : A, ∃ V : Set X, IsEStarThetaOpen V ∧ a.1 ∈ V ∧ x ∉ V := fun a ↦
      have hax : a.1 ≠ x := fun h ↦ hxA (h ▸ a.2)
      (isEStarThetaT1_iff.mp hT1 hax).1
    choose V hV haV hxV using hcov
    have hWopen : IsEStarThetaOpen (⋃ a : A, V a) := IsEStarThetaOpen.iUnion hV
    have hAW : A ⊆ ⋃ a : A, V a := fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, haV ⟨a, ha⟩⟩
    have hxW : x ∈ ⋃ a : A, V a := isQuasiEStarThetaClosed_iff.mp hA _ hWopen hAW hxcl
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hxW
    exact hxV a hxa

end THalf

section WeaklyIrresolutePreservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Theorem 4.24** (`main.tex:524-540`):
If $f : X \to Y$ is a weakly $e^*$-irresolute surjection and $A \in e^*\theta D(Y)$, then
$f^{-1}(A) \in e^*\theta D(X)$. -/
theorem isEStarThetaDSet_preimage {f : X → Y} (hf : IsWeaklyEStarIrresolute f)
    (hsurj : Function.Surjective f) {A : Set Y} (hA : IsEStarThetaDSet A) :
    IsEStarThetaDSet (f ⁻¹' A) := by
  obtain ⟨U, V, hU, hV, hUne, rfl⟩ := isEStarThetaDSet_iff.mp hA
  have hpre := ((isWeaklyEStarIrresolute_tfae f).out 1 3).mp hf
  have hpreU : IsEStarThetaOpen (f ⁻¹' U) := hpre U hU
  have hpreV : IsEStarThetaOpen (f ⁻¹' V) := hpre V hV
  have hpreUne : f ⁻¹' U ≠ Set.univ := by
    intro heq
    apply hUne
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ f ⁻¹' U := heq ▸ mem_univ x
    exact hx
  exact ⟨f ⁻¹' U, f ⁻¹' V, hpreU, hpreV, hpreUne, preimage_sdiff f U V⟩

/-- **Theorem 4.25** (`main.tex:541-555`):
If $Y$ is $e^*$-$\theta$-$D_1$ and $f : X \to Y$ is a weakly $e^*$-irresolute bijection, then
$X$ is $e^*$-$\theta$-$D_1$. -/
theorem isEStarThetaD1_of_weaklyEStarIrresolute_bijective {f : X → Y}
    (hY : IsEStarThetaD1 Y) (hf : IsWeaklyEStarIrresolute f) (hbij : Function.Bijective f) :
    IsEStarThetaD1 X := by
  rw [isEStarThetaD1_iff]
  intro x y hxy
  have hfxy : f x ≠ f y := fun heq ↦ hxy (hbij.1 heq)
  obtain ⟨⟨U, hU, hfxU, hfyU⟩, ⟨V, hV, hfyV, hfxV⟩⟩ := isEStarThetaD1_iff.mp hY hfxy
  exact ⟨⟨f ⁻¹' U, isEStarThetaDSet_preimage hf hbij.2 hU, hfxU, hfyU⟩,
    ⟨f ⁻¹' V, isEStarThetaDSet_preimage hf hbij.2 hV, hfyV, hfxV⟩⟩

end WeaklyIrresolutePreservation

section SurjectionCharacterization

universe u

/-- **Theorem 4.26** (`main.tex:556-591`):
A topological space $X$ is $e^*$-$\theta$-$D_1$ if and only if for each pair of distinct points
$x, y \in X$, there exists a weakly $e^*$-irresolute surjection $f : X \to Y$ onto an
$e^*$-$\theta$-$D_1$ space $Y$ with $f(x) \neq f(y)$. -/
theorem isEStarThetaD1_iff_exists_weaklyEStarIrresolute_surjection
    {X : Type u} [TopologicalSpace X] :
    IsEStarThetaD1 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ (Y : Type u) (_ : TopologicalSpace Y) (f : X → Y),
          IsWeaklyEStarIrresolute f ∧ Function.Surjective f ∧ IsEStarThetaD1 Y ∧ f x ≠ f y := by
  constructor
  · intro hX x y hxy
    exact ⟨X, inferInstance, id, isWeaklyEStarIrresolute_id, Function.surjective_id, hX, hxy⟩
  · intro h
    rw [isEStarThetaD1_iff]
    intro x y hxy
    obtain ⟨Y, _, f, hf, hsurj, hY, hfxy⟩ := h hxy
    obtain ⟨⟨U, hU, hfxU, hfyU⟩, ⟨V, hV, hfyV, hfxV⟩⟩ := isEStarThetaD1_iff.mp hY hfxy
    exact ⟨⟨f ⁻¹' U, isEStarThetaDSet_preimage hf hsurj hU, hfxU, hfyU⟩,
      ⟨f ⁻¹' V, isEStarThetaDSet_preimage hf hsurj hV, hfyV, hfxV⟩⟩

end SurjectionCharacterization

end Papers.arxiv_2403_01604
