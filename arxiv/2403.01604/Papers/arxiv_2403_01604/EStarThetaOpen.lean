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

/-!
# Section 3: On $e^*$-$\theta$-open sets

This module formalizes Section 3 (`On $e^*$-$\theta$-open sets`, `main.tex:184-254`) of
D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics* (`arXiv:2403.01604`),
under standard Lean axioms.

## Main results

- **Definition 3.1**: `IsThetaComplEStarOpen` ($\theta$-$c$-$e^*$-open sets) and
  `IsThetaComplEStarClosed` ($\theta$-$c$-$e^*$-closed sets).
- **Remark 3.2**: equivalence of $\theta$-$c$-$e^*$-open (resp. closed) and
  $e^*$-$\theta$-open (resp. closed) sets (`isThetaComplEStarOpen_iff_isEStarThetaOpen`,
  `isThetaComplEStarClosed_iff_isEStarThetaClosed`).
- **Theorem 3.3**: for every $e^*$-open set $A$,
  $e^*\text{-}\mathrm{int}(e^*\text{-}\mathrm{cl}_\theta(A))$ is $e^*$-$\theta$-open
  (`isEStarThetaOpen_eStarInterior_eStarThetaClosure`).
- **Theorem 3.4**: $e^*\theta O(X) = e^*R(X)$ iff $e^*\text{-}\mathrm{cl}_\theta(A) \in e^*R(X)$
  for every $A \subseteq X$ (`isEStarThetaOpen_iff_isEStarRegular_iff_forall_eStarThetaClosure`).
- **Theorem 3.5**: every $e^*$-$\theta$-open set is a union of $e^*$-regular sets
  (`exists_sUnion_isEStarRegular_of_isEStarThetaOpen`).
- **Corollary 3.6**: every $e^*$-$\theta$-closed set is an intersection of $e^*$-regular sets
  (`exists_sInter_isEStarRegular_of_isEStarThetaClosed`).
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section Section3

variable {X : Type*} [TopologicalSpace X]

/-- **Definition 3.1 (first part)** (`main.tex:185-187`):
A subset $A \subseteq X$ is **$\theta$-complement $e^*$-open** ($\theta$-$c$-$e^*$-open) if
there exists $U \subseteq X$ such that $A^c = e^*\text{-}\mathrm{cl}_\theta(U)$. -/
def IsThetaComplEStarOpen (A : Set X) : Prop :=
  ∃ U : Set X, Aᶜ = eStarThetaClosure U

/-- Explicit equational unfolding of `IsThetaComplEStarOpen`. -/
lemma isThetaComplEStarOpen_def (A : Set X) :
    IsThetaComplEStarOpen A = (∃ U : Set X, Aᶜ = eStarThetaClosure U) := by
  rfl

/-- Characterization of `IsThetaComplEStarOpen`. -/
@[simp]
lemma isThetaComplEStarOpen_iff {A : Set X} :
    IsThetaComplEStarOpen A ↔ ∃ U : Set X, Aᶜ = eStarThetaClosure U := by
  rfl

/-- **Definition 3.1 (second part)** (`main.tex:185-187`):
A subset $A \subseteq X$ is **$\theta$-complement $e^*$-closed** ($\theta$-$c$-$e^*$-closed) if
its complement $A^c$ is $\theta$-complement $e^*$-open. -/
def IsThetaComplEStarClosed (A : Set X) : Prop :=
  IsThetaComplEStarOpen Aᶜ

/-- Explicit equational unfolding of `IsThetaComplEStarClosed`. -/
lemma isThetaComplEStarClosed_def (A : Set X) :
    IsThetaComplEStarClosed A = IsThetaComplEStarOpen Aᶜ := by
  rfl

/-- Characterization of `IsThetaComplEStarClosed`. -/
@[simp]
lemma isThetaComplEStarClosed_iff {A : Set X} :
    IsThetaComplEStarClosed A ↔ IsThetaComplEStarOpen Aᶜ := by
  rfl

/-- **Remark 3.2 (open case)** (`main.tex:188-190`):
A subset $A \subseteq X$ is $\theta$-complement $e^*$-open if and only if it is
$e^*$-$\theta$-open. -/
theorem isThetaComplEStarOpen_iff_isEStarThetaOpen {A : Set X} :
    IsThetaComplEStarOpen A ↔ IsEStarThetaOpen A := by
  constructor
  · rintro ⟨U, hU⟩
    rw [isEStarThetaOpen_iff, hU]
    exact isEStarThetaClosed_eStarThetaClosure U
  · intro hA
    exact ⟨Aᶜ, isEStarThetaClosed_iff.mp (isEStarThetaOpen_iff.mp hA)⟩

/-- **Remark 3.2 (closed case)** (`main.tex:188-190`):
A subset $A \subseteq X$ is $\theta$-complement $e^*$-closed if and only if it is
$e^*$-$\theta$-closed. -/
theorem isThetaComplEStarClosed_iff_isEStarThetaClosed {A : Set X} :
    IsThetaComplEStarClosed A ↔ IsEStarThetaClosed A := by
  rw [isThetaComplEStarClosed_iff, isThetaComplEStarOpen_iff_isEStarThetaOpen,
    isEStarThetaOpen_compl_iff]

/-- **Theorem 3.3** (`main.tex:191-208`):
If $A \subseteq X$ is $e^*$-open, then $e^*\text{-}\mathrm{int}(e^*\text{-}\mathrm{cl}_\theta(A))$
is $e^*$-$\theta$-open. -/
theorem isEStarThetaOpen_eStarInterior_eStarThetaClosure {A : Set X} (hA : IsEStarOpen A) :
    IsEStarThetaOpen (eStarInterior (eStarThetaClosure A)) := by
  have hcl_closed : IsEStarClosed (eStarClosure A) := isEStarClosed_eStarClosure
  have hcompl_open : IsEStarOpen (eStarClosure A)ᶜ := isEStarOpen_compl_iff.mpr hcl_closed
  have h1 : eStarClosure (eStarClosure A)ᶜ = eStarThetaClosure (eStarClosure A)ᶜ :=
    IsEStarOpen.eStarClosure_eq_eStarThetaClosure hcompl_open
  have h2 : (eStarInterior (eStarThetaClosure A))ᶜ = eStarThetaClosure (eStarClosure A)ᶜ := by
    rw [← IsEStarOpen.eStarClosure_eq_eStarThetaClosure hA, compl_eStarInterior, h1]
  exact isThetaComplEStarOpen_iff_isEStarThetaOpen.mp ⟨(eStarClosure A)ᶜ, h2⟩

/-- **Theorem 3.4** (`main.tex:209-229`):
In a topological space $X$, the notion of $e^*$-$\theta$-open is equivalent to the notion of
$e^*$-regular if and only if $e^*\text{-}\mathrm{cl}_\theta(A)$ is $e^*$-regular for every
$A \subseteq X$. -/
theorem isEStarThetaOpen_iff_isEStarRegular_iff_forall_eStarThetaClosure :
    (∀ U : Set X, IsEStarThetaOpen U ↔ IsEStarRegular U) ↔
      ∀ A : Set X, IsEStarRegular (eStarThetaClosure A) := by
  constructor
  · intro h A
    have h1 : IsEStarThetaClosed (eStarThetaClosure A) := isEStarThetaClosed_eStarThetaClosure A
    have hcompl_open : IsEStarThetaOpen (eStarThetaClosure A)ᶜ :=
      isEStarThetaOpen_compl_iff.mpr h1
    have hcompl_reg : IsEStarRegular (eStarThetaClosure A)ᶜ := (h _).mp hcompl_open
    have h2 : IsEStarThetaOpen (eStarThetaClosure A) :=
      isEStarThetaOpen_iff.mpr hcompl_reg.isEStarThetaClosed
    exact isEStarRegular_iff_isEStarThetaOpen_and_isEStarThetaClosed.mpr ⟨h2, h1⟩
  · intro h U
    refine ⟨fun hU ↦ ?_, fun hU ↦ hU.isEStarThetaOpen⟩
    obtain ⟨A, hA⟩ := isThetaComplEStarOpen_iff_isEStarThetaOpen.mpr hU
    have hUc : IsEStarRegular Uᶜ := hA ▸ h A
    exact isEStarRegular_compl_iff.mp hUc

/-- **Theorem 3.5** (`main.tex:230-249`):
Every $e^*$-$\theta$-open subset $B \subseteq X$ is a union of $e^*$-regular sets. -/
theorem exists_sUnion_isEStarRegular_of_isEStarThetaOpen {B : Set X} (hB : IsEStarThetaOpen B) :
    ∃ S : Set (Set X), (∀ R ∈ S, IsEStarRegular R) ∧ B = ⋃₀ S := by
  obtain ⟨A, hA⟩ := isThetaComplEStarOpen_iff_isEStarThetaOpen.mpr hB
  have hBeq : B = (eStarThetaClosure A)ᶜ := by
    rw [← hA, compl_compl]
  refine ⟨{R : Set X | IsEStarRegular R ∧ R ⊆ B}, fun _ hR ↦ hR.1, ?_⟩
  refine Subset.antisymm (fun x hxB ↦ ?_) (sUnion_subset fun _ hR ↦ hR.2)
  have hxnot : x ∉ eStarThetaClosure A := by
    rw [hBeq] at hxB
    exact hxB
  rw [mem_eStarThetaClosure_iff] at hxnot
  push Not at hxnot
  obtain ⟨W, hW, hxW, hdisj⟩ := hxnot
  have hregW : IsEStarRegular (eStarClosure W) :=
    isEStarOpen_iff_isEStarRegular_eStarClosure.mp hW
  have hint_eq : eStarClosure W = eStarInterior (eStarClosure W) :=
    (isEStarRegular_iff.mp hregW).1.eStarInterior_eq.symm
  refine ⟨eStarInterior (eStarClosure W), ⟨?_, ?_⟩, ?_⟩
  · rw [← hint_eq]
    exact hregW
  · rw [← hint_eq, hBeq]
    intro y hyW hycl
    have hne := (mem_eStarThetaClosure_iff_forall_isEStarRegular.mp hycl)
      (eStarClosure W) hregW hyW
    rw [hdisj] at hne
    exact hne.ne_empty rfl
  · rw [← hint_eq]
    exact subset_eStarClosure hxW

/-- **Corollary 3.6** (`main.tex:251-253`):
Every $e^*$-$\theta$-closed subset $B \subseteq X$ is an intersection of $e^*$-regular sets. -/
theorem exists_sInter_isEStarRegular_of_isEStarThetaClosed {B : Set X}
    (hB : IsEStarThetaClosed B) :
    ∃ S : Set (Set X), (∀ R ∈ S, IsEStarRegular R) ∧ B = ⋂₀ S := by
  obtain ⟨S, hS, hBc⟩ :=
    exists_sUnion_isEStarRegular_of_isEStarThetaOpen (isEStarThetaOpen_compl_iff.mpr hB)
  refine ⟨compl '' S, ?_, ?_⟩
  · rintro _ ⟨R, hRS, rfl⟩
    exact isEStarRegular_compl_iff.mpr (hS R hRS)
  · rw [← compl_sUnion, ← hBc, compl_compl]

end Section3

end Papers.arxiv_2403_01604
