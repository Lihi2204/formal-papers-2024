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

public import Papers.arxiv_2403_01604.KernelAndContinuity

/-!
# $e^*$-$R_1$ topological spaces

This module formalizes Section 6 (`$e^*$-$R_1$ space`, `main.tex:933-1090`) of D. Akalın and
M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics* (`arXiv:2403.01604`), under standard Lean
axioms.

## Main declarations and correspondence with the source paper

- `IsEStarR1` (Definition 6.1): $e^*$-$R_1$ topological spaces.
- `isEStarR1_iff_forall_eStarThetaClosure_singleton_eq` (Theorem 6.4): a space $X$ is $e^*$-$R_1$
  if and only if $e^*\text{-}\mathrm{cl}_\theta(\{x\}) = e^*\text{-}\mathrm{cl}(\{x\})$ for all
  $x \in X$.
- `isEStarR1_iff_forall_isEStarOpen_eStarThetaClosure_singleton_subset` (Theorem 6.5): a space $X$
  is $e^*$-$R_1$ if and only if $e^*\text{-}\mathrm{cl}_\theta(\{x\}) \subseteq A$ for every
  $e^*$-open set $A$ and every $x \in A$.
- `isEStarR1_of_isThetaSEStarContinuous_surjective` (Theorem 6.6): the image of a topological
  space under a $\theta$-$S$-$e^*$-continuous surjection is $e^*$-$R_1$.
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section EStarR1Spaces

/-- A topological space $X$ is **$e^*$-$R_1$** if whenever two points $x, y \in X$ have distinct
singleton $e^*$-closures, their singleton $e^*$-closures can be separated by disjoint $e^*$-open
sets. -/
def IsEStarR1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, eStarClosure ({x} : Set X) ≠ eStarClosure ({y} : Set X) →
    ∃ U V : Set X,
      IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧
        eStarClosure ({x} : Set X) ⊆ U ∧ eStarClosure ({y} : Set X) ⊆ V

/-- Explicit equational unfolding of `IsEStarR1`. -/
lemma isEStarR1_def (X : Type*) [TopologicalSpace X] :
    IsEStarR1 X =
      (∀ x y : X, eStarClosure ({x} : Set X) ≠ eStarClosure ({y} : Set X) →
        ∃ U V : Set X,
          IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧
            eStarClosure ({x} : Set X) ⊆ U ∧ eStarClosure ({y} : Set X) ⊆ V) := by
  rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `IsEStarR1`. -/
@[simp]
lemma isEStarR1_iff :
    IsEStarR1 X ↔
      ∀ x y : X, eStarClosure ({x} : Set X) ≠ eStarClosure ({y} : Set X) →
        ∃ U V : Set X,
          IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧
            eStarClosure ({x} : Set X) ⊆ U ∧ eStarClosure ({y} : Set X) ⊆ V := by
  rfl

/-- A topological space $X$ is $e^*$-$R_1$ if and only if
$e^*\text{-}\mathrm{cl}_\theta(\{x\}) = e^*\text{-}\mathrm{cl}(\{x\})$ for every $x \in X$. -/
theorem isEStarR1_iff_forall_eStarThetaClosure_singleton_eq :
    IsEStarR1 X ↔ ∀ x : X, eStarThetaClosure ({x} : Set X) = eStarClosure ({x} : Set X) := by
  constructor
  · intro hR1 x
    refine Subset.antisymm (fun y hy ↦ ?_) eStarClosure_subset_eStarThetaClosure
    by_contra hyncl
    have hne : eStarClosure ({x} : Set X) ≠ eStarClosure ({y} : Set X) := fun heq ↦
      hyncl (heq ▸ subset_eStarClosure (mem_singleton y))
    obtain ⟨U, V, hU, hV, hdisj, hxU, hyV⟩ := isEStarR1_iff.mp hR1 x y hne
    have hclV_sub : eStarClosure V ⊆ Uᶜ :=
      eStarClosure_minimal hdisj.subset_compl_left (isEStarClosed_compl_iff.mpr hU)
    have hyV' : y ∈ V := hyV (subset_eStarClosure (mem_singleton y))
    obtain ⟨z, hzclV, hzx⟩ := mem_eStarThetaClosure_iff.mp hy V hV hyV'
    have hxUc : x ∈ Uᶜ := hclV_sub ((mem_singleton_iff.mp hzx) ▸ hzclV)
    exact hxUc (hxU (subset_eStarClosure (mem_singleton x)))
  · intro h
    rw [isEStarR1_iff]
    have hsep :
        ∀ {a b : X},
          (∃ z : X, z ∈ eStarClosure ({a} : Set X) ∧ z ∉ eStarClosure ({b} : Set X)) →
          ∃ U V : Set X,
            IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧
              eStarClosure ({a} : Set X) ⊆ U ∧ eStarClosure ({b} : Set X) ⊆ V := by
      rintro a b ⟨z, hza, hzb⟩
      rw [← h a] at hza
      rw [← h b] at hzb
      rw [mem_eStarThetaClosure_iff_forall_isEStarRegular] at hza hzb
      push Not at hzb
      obtain ⟨U, hU, hzU, hUdisj⟩ := hzb
      have hbU : b ∉ U := fun hb ↦ by
        have hmem : b ∈ (∅ : Set X) := hUdisj ▸ ⟨hb, mem_singleton b⟩
        exact hmem
      obtain ⟨w, hwU, hwa⟩ := hza U hU hzU
      have haU : a ∈ U := (mem_singleton_iff.mp hwa) ▸ hwU
      have hUopen : IsEStarOpen U := (isEStarRegular_iff.mp hU).1
      have hUclosed : IsEStarClosed U := (isEStarRegular_iff.mp hU).2
      have hUcopen : IsEStarOpen Uᶜ := isEStarOpen_compl_iff.mpr hUclosed
      have hUcclosed : IsEStarClosed Uᶜ := isEStarClosed_compl_iff.mpr hUopen
      exact ⟨U, Uᶜ, hUopen, hUcopen, disjoint_compl_right,
        eStarClosure_minimal (singleton_subset_iff.mpr haU) hUclosed,
        eStarClosure_minimal (singleton_subset_iff.mpr hbU) hUcclosed⟩
    intro x y hne
    by_cases hsub : eStarClosure ({x} : Set X) ⊆ eStarClosure ({y} : Set X)
    · have hnsub : ¬ eStarClosure ({y} : Set X) ⊆ eStarClosure ({x} : Set X) := fun h' ↦
        hne (Subset.antisymm hsub h')
      rw [not_subset] at hnsub
      obtain ⟨U, V, hU, hV, hdisj, hyU, hxV⟩ := hsep hnsub
      exact ⟨V, U, hV, hU, hdisj.symm, hxV, hyU⟩
    · rw [not_subset] at hsub
      exact hsep hsub

/-- A topological space $X$ is $e^*$-$R_1$ if and only if for every $e^*$-open set $A \subseteq X$
and every $x \in A$, $e^*\text{-}\mathrm{cl}_\theta(\{x\}) \subseteq A$. -/
theorem isEStarR1_iff_forall_isEStarOpen_eStarThetaClosure_singleton_subset :
    IsEStarR1 X ↔
      ∀ A : Set X, IsEStarOpen A → ∀ x ∈ A, eStarThetaClosure ({x} : Set X) ⊆ A := by
  constructor
  · intro hR1 A hA x hxA y hy
    by_contra hyA
    have hyAc : eStarClosure ({y} : Set X) ⊆ Aᶜ :=
      eStarClosure_minimal (singleton_subset_iff.mpr hyA) (isEStarClosed_compl_iff.mpr hA)
    have hEq : eStarThetaClosure ({y} : Set X) = eStarClosure ({y} : Set X) :=
      isEStarR1_iff_forall_eStarThetaClosure_singleton_eq.mp hR1 y
    have hxy : x ∈ eStarThetaClosure ({y} : Set X) := mem_eStarThetaClosure_singleton_symm_aux hy
    exact hyAc (hEq ▸ hxy) hxA
  · intro h
    rw [isEStarR1_iff_forall_eStarThetaClosure_singleton_eq]
    intro x
    refine Subset.antisymm (fun y hy ↦ ?_) eStarClosure_subset_eStarThetaClosure
    by_contra hyncl
    rw [mem_eStarClosure_iff] at hyncl
    push Not at hyncl
    obtain ⟨A, hA, hyA, hAdisj⟩ := hyncl
    have hxA : x ∉ A := fun hx ↦ by
      have hmem : x ∈ (∅ : Set X) := hAdisj ▸ ⟨hx, mem_singleton x⟩
      exact hmem
    have hsub : eStarThetaClosure ({y} : Set X) ⊆ A := h A hA y hyA
    exact hxA (hsub (mem_eStarThetaClosure_singleton_symm_aux hy))

/-- If $f : X \to Y$ is a $\theta$-$S$-$e^*$-continuous surjection, then $Y$ is an $e^*$-$R_1$
space. -/
theorem isEStarR1_of_isThetaSEStarContinuous_surjective {f : X → Y}
    (hf : IsThetaSEStarContinuous f) (hsurj : Function.Surjective f) :
    IsEStarR1 Y := by
  rw [isEStarR1_iff_forall_isEStarOpen_eStarThetaClosure_singleton_subset]
  intro V hV y hyV
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨U, _, hxU, hcl⟩ := isThetaSEStarContinuous_iff.mp hf x V hV hyV
  have hsub : ({f x} : Set Y) ⊆ f '' U := singleton_subset_iff.mpr ⟨x, hxU, rfl⟩
  exact (eStarThetaClosure_mono hsub).trans hcl

end EStarR1Spaces

end Papers.arxiv_2403_01604
