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

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import PaperLib.Topology.GeneralizedOpen.EStarOpen
public import Mathlib.Data.List.TFAE

/-!
# Preliminaries on $e^*$-regular sets, $e^*$-$\theta$-closure, and weakly $e^*$-irresolute maps

This module formalizes Section 2 (`Preliminaries`, `main.tex:87-180`) together with Lemma 4.18
(`main.tex:410-412`), Definition 4.22 (`main.tex:518-520`), and Remark 4.23 (`main.tex:521-523`)
of D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics* (`arXiv:2403.01604`),
building directly on `TopologicalSpace.IsEStarOpen`, `TopologicalSpace.IsEStarClosed`,
`TopologicalSpace.eStarClosure`, and `TopologicalSpace.eStarInterior` from
`PaperLib.Topology.GeneralizedOpen.EStarOpen`.

It also states and proves the sharp repair for Theorem 2.5 (`main.tex:129-134`):
conditions `(a)` ($e^*$-regularity) and `(b)` are equivalent to the repaired condition `(c')`
quantifying over open sets $U$, whereas the literal condition `(c)` quantifying over all
$e^*$-open sets $U$ is refuted in `Theorem25Counterexample.lean` (`not_theorem2_5_literal`).
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section BasicDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$e^*$-regular** ($A \in e^*R(X)$) if it is both $e^*$-open and
$e^*$-closed (`main.tex:95`). -/
def IsEStarRegular (A : Set X) : Prop :=
  IsEStarOpen A ∧ IsEStarClosed A

/-- Explicit equational unfolding of `IsEStarRegular`. -/
lemma isEStarRegular_def (A : Set X) :
    IsEStarRegular A = (IsEStarOpen A ∧ IsEStarClosed A) := by
  rfl

/-- Characterization of `IsEStarRegular`. -/
@[simp]
lemma isEStarRegular_iff {A : Set X} :
    IsEStarRegular A ↔ IsEStarOpen A ∧ IsEStarClosed A := by
  rfl

/-- The **$e^*$-$\theta$-closure** $e^*\text{-}\mathrm{cl}_\theta(A)$ of a subset $A \subseteq X$
consists of all $x \in X$ such that $e^*\text{-}\mathrm{cl}(U) \cap A \neq \emptyset$ for every
$e^*$-open set $U$ containing $x$ (`main.tex:99-101`, correcting the typographical `$= \emptyset$`
to `$\neq \emptyset$`, consistent with `main.tex:239, 411, 424, 973, 1037`). -/
def eStarThetaClosure (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsEStarOpen U → x ∈ U → (eStarClosure U ∩ A).Nonempty}

/-- Explicit equational unfolding of `eStarThetaClosure`. -/
lemma eStarThetaClosure_def (A : Set X) :
    eStarThetaClosure A =
      {x : X | ∀ U : Set X, IsEStarOpen U → x ∈ U → (eStarClosure U ∩ A).Nonempty} := by
  rfl

/-- Membership characterization of `eStarThetaClosure`. -/
@[simp]
lemma mem_eStarThetaClosure_iff {x : X} {A : Set X} :
    x ∈ eStarThetaClosure A ↔
      ∀ U : Set X, IsEStarOpen U → x ∈ U → (eStarClosure U ∩ A).Nonempty := by
  rfl

/-- A subset $A \subseteq X$ is **$e^*$-$\theta$-closed** ($A \in e^*\theta C(X)$) if
$A = e^*\text{-}\mathrm{cl}_\theta(A)$ (`main.tex:101`). -/
def IsEStarThetaClosed (A : Set X) : Prop :=
  A = eStarThetaClosure A

/-- Explicit equational unfolding of `IsEStarThetaClosed`. -/
lemma isEStarThetaClosed_def (A : Set X) :
    IsEStarThetaClosed A = (A = eStarThetaClosure A) := by
  rfl

/-- Characterization of `IsEStarThetaClosed`. -/
@[simp]
lemma isEStarThetaClosed_iff {A : Set X} :
    IsEStarThetaClosed A ↔ A = eStarThetaClosure A := by
  rfl

/-- A subset $A \subseteq X$ is **$e^*$-$\theta$-open** ($A \in e^*\theta O(X)$) if its
complement $A^c$ is $e^*$-$\theta$-closed (`main.tex:101`). -/
def IsEStarThetaOpen (A : Set X) : Prop :=
  IsEStarThetaClosed Aᶜ

/-- Explicit equational unfolding of `IsEStarThetaOpen`. -/
lemma isEStarThetaOpen_def (A : Set X) :
    IsEStarThetaOpen A = IsEStarThetaClosed Aᶜ := by
  rfl

/-- Characterization of `IsEStarThetaOpen`. -/
@[simp]
lemma isEStarThetaOpen_iff {A : Set X} :
    IsEStarThetaOpen A ↔ IsEStarThetaClosed Aᶜ := by
  rfl

/-- Complement duality: $A^c$ is $e^*$-$\theta$-open iff $A$ is $e^*$-$\theta$-closed. -/
theorem isEStarThetaOpen_compl_iff {A : Set X} :
    IsEStarThetaOpen Aᶜ ↔ IsEStarThetaClosed A := by
  simp only [isEStarThetaOpen_iff, compl_compl]

/-- Complement duality: $A^c$ is $e^*$-$\theta$-closed iff $A$ is $e^*$-$\theta$-open. -/
theorem isEStarThetaClosed_compl_iff {A : Set X} :
    IsEStarThetaClosed Aᶜ ↔ IsEStarThetaOpen A :=
  Iff.rfl

/-- Complement duality for $e^*$-regular sets. -/
theorem isEStarRegular_compl_iff {A : Set X} :
    IsEStarRegular Aᶜ ↔ IsEStarRegular A := by
  simp only [isEStarRegular_iff, isEStarOpen_compl_iff, isEStarClosed_compl_iff, and_comm]

theorem isEStarRegular_empty : IsEStarRegular (∅ : Set X) :=
  ⟨isEStarOpen_empty, isEStarClosed_empty⟩

theorem isEStarRegular_univ : IsEStarRegular (Set.univ : Set X) :=
  ⟨isEStarOpen_univ, isEStarClosed_univ⟩

/-- Every subset $A \subseteq X$ is contained in $e^*\text{-}\mathrm{cl}_\theta(A)$. -/
theorem subset_eStarThetaClosure {A : Set X} : A ⊆ eStarThetaClosure A :=
  fun x hx _ _ hxU ↦ ⟨x, subset_eStarClosure hxU, hx⟩

/-- $e^*\text{-}\mathrm{cl}(A) \subseteq e^*\text{-}\mathrm{cl}_\theta(A)$ for every $A$. -/
theorem eStarClosure_subset_eStarThetaClosure {A : Set X} :
    eStarClosure A ⊆ eStarThetaClosure A := fun _ hx U hU hxU ↦ by
  obtain ⟨y, hyU, hyA⟩ := mem_eStarClosure_iff.mp hx U hU hxU
  exact ⟨y, subset_eStarClosure hyU, hyA⟩

/-- Monotonicity of $e^*\text{-}\mathrm{cl}_\theta$. -/
@[mono, gcongr]
theorem eStarThetaClosure_mono {A B : Set X} (hAB : A ⊆ B) :
    eStarThetaClosure A ⊆ eStarThetaClosure B := fun _ hx U hU hxU ↦
  (hx U hU hxU).mono (inter_subset_inter_right _ hAB)

/-- $A$ is $e^*$-$\theta$-closed iff $e^*\text{-}\mathrm{cl}_\theta(A) \subseteq A$. -/
theorem isEStarThetaClosed_iff_subset {A : Set X} :
    IsEStarThetaClosed A ↔ eStarThetaClosure A ⊆ A :=
  ⟨fun h ↦ h ▸ Subset.rfl, fun h ↦ Subset.antisymm subset_eStarThetaClosure h⟩

/-- $A$ is $e^*$-$\theta$-open iff every $x \in A$ has an $e^*$-open neighborhood $U$ with
$e^*\text{-}\mathrm{cl}(U) \subseteq A$. -/
theorem isEStarThetaOpen_iff_forall_exists_eStarClosure_subset {A : Set X} :
    IsEStarThetaOpen A ↔ ∀ x ∈ A, ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ eStarClosure U ⊆ A := by
  rw [isEStarThetaOpen_iff, isEStarThetaClosed_iff_subset]
  constructor
  · intro h x hx
    have hx' : x ∉ eStarThetaClosure Aᶜ := fun hc ↦ h hc hx
    rw [mem_eStarThetaClosure_iff] at hx'
    push Not at hx'
    obtain ⟨U, hU, hxU, hdisj⟩ := hx'
    refine ⟨U, hU, hxU, fun y hyU ↦ ?_⟩
    by_contra hyA
    have hmem : y ∈ (∅ : Set X) := hdisj ▸ ⟨hyU, hyA⟩
    exact hmem
  · intro h x hx
    by_contra hxA
    obtain ⟨U, hU, hxU, hclU⟩ := h x (not_not.mp hxA)
    obtain ⟨y, hyU, hyAc⟩ := hx U hU hxU
    exact hyAc (hclU hyU)

/-- Every singleton $\{x\}$ is $e^*$-closed in any topological space. -/
theorem isEStarClosed_singleton {x : X} : IsEStarClosed ({x} : Set X) := by
  rw [isEStarClosed_iff_interior_closure_deltaInterior_subset]
  by_cases hx : x ∈ deltaInterior ({x} : Set X)
  · obtain ⟨U, hU, hxU, hUx⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hx
    have hUeq : U = {x} := Subset.antisymm hUx (singleton_subset_iff.mpr hxU)
    have hreg : IsRegularOpen ({x} : Set X) := hUeq ▸ hU
    have hdi : deltaInterior ({x} : Set X) = {x} :=
      Subset.antisymm deltaInterior_subset (singleton_subset_iff.mpr hx)
    rw [hdi, hreg.interior_closure]
  · have hdi : deltaInterior ({x} : Set X) = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      have hyx : y = x := deltaInterior_subset hy
      exact hx (hyx ▸ hy)
    rw [hdi, closure_empty, interior_empty]
    exact empty_subset _

/-- Every singleton equals its own $e^*$-closure. -/
@[simp]
theorem eStarClosure_singleton {x : X} : eStarClosure ({x} : Set X) = {x} :=
  isEStarClosed_singleton.eStarClosure_eq

end BasicDefs

section Section2Theorems

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 2.1(a)** (`main.tex:105-106`, citing Farhan & Yang 2015):
$A \in e^*O(X)$ if and only if $e^*\text{-}\mathrm{cl}(A) \in e^*R(X)$. -/
theorem isEStarOpen_iff_isEStarRegular_eStarClosure {A : Set X} :
    IsEStarOpen A ↔ IsEStarRegular (eStarClosure A) := by
  constructor
  · intro hA
    refine ⟨?_, isEStarClosed_eStarClosure⟩
    rw [isEStarOpen_iff] at hA ⊢
    have hcl : eStarClosure A ⊆ closure (interior (deltaClosure A)) :=
      eStarClosure_subset_closure.trans (closure_minimal hA isClosed_closure)
    exact hcl.trans (closure_mono (interior_mono (deltaClosure_mono subset_eStarClosure)))
  · intro hcl
    rw [isEStarOpen_iff]
    have h1 : A ⊆ closure (interior (deltaClosure (eStarClosure A))) :=
      subset_eStarClosure.trans (isEStarOpen_iff.mp hcl.1)
    have h2 : deltaClosure (eStarClosure A) ⊆ deltaClosure A := by
      have : eStarClosure A ⊆ deltaClosure A :=
        eStarClosure_subset_closure.trans closure_subset_deltaClosure
      exact (deltaClosure_mono this).trans deltaClosure_idem.subset
    exact h1.trans (closure_mono (interior_mono h2))

/-- **Theorem 2.1(b)** (`main.tex:105, 107`, citing Farhan & Yang 2015):
$A \in e^*C(X)$ if and only if $e^*\text{-}\mathrm{int}(A) \in e^*R(X)$. -/
theorem isEStarClosed_iff_isEStarRegular_eStarInterior {A : Set X} :
    IsEStarClosed A ↔ IsEStarRegular (eStarInterior A) := by
  rw [isEStarClosed_iff, isEStarOpen_iff_isEStarRegular_eStarClosure, ← compl_eStarInterior,
    isEStarRegular_compl_iff]

/-- **Corollary 2.2(a)** (`main.tex:110-112`):
$A$ is $e^*$-$\theta$-open in $X$ iff for each $x \in A$ there exists $U \in e^*R(X)$ with
$x \in U \subseteq A$. -/
theorem isEStarThetaOpen_iff_forall_exists_isEStarRegular {A : Set X} :
    IsEStarThetaOpen A ↔ ∀ x ∈ A, ∃ U : Set X, IsEStarRegular U ∧ x ∈ U ∧ U ⊆ A := by
  rw [isEStarThetaOpen_iff_forall_exists_eStarClosure_subset]
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, hclU⟩ := h x hx
    exact ⟨eStarClosure U, isEStarOpen_iff_isEStarRegular_eStarClosure.mp hU,
      subset_eStarClosure hxU, hclU⟩
  · intro h x hx
    obtain ⟨U, hU, hxU, hUA⟩ := h x hx
    exact ⟨U, hU.1, hxU, hU.2.eStarClosure_eq.subset.trans hUA⟩

/-- **Corollary 2.2(b)** (`main.tex:110, 113`):
An arbitrary union of $e^*$-$\theta$-open sets is $e^*$-$\theta$-open. -/
theorem IsEStarThetaOpen.iUnion {ι : Sort*} {A : ι → Set X}
    (hA : ∀ i, IsEStarThetaOpen (A i)) : IsEStarThetaOpen (⋃ i, A i) := by
  rw [isEStarThetaOpen_iff_forall_exists_isEStarRegular]
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨U, hU, hxU, hUA⟩ := isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp (hA i) x hxi
  exact ⟨U, hU, hxU, hUA.trans (subset_iUnion A i)⟩

/-- `sUnion` form of Corollary 2.2(b). -/
theorem IsEStarThetaOpen.sUnion {S : Set (Set X)}
    (hS : ∀ A ∈ S, IsEStarThetaOpen A) : IsEStarThetaOpen (⋃₀ S) := by
  rw [sUnion_eq_iUnion]
  exact IsEStarThetaOpen.iUnion fun A ↦ hS A.1 A.2

/-- **Remark 2.8 (first arrow)** (`main.tex:145-147`): every $e^*$-regular set is
$e^*$-$\theta$-open. -/
theorem IsEStarRegular.isEStarThetaOpen {A : Set X} (hA : IsEStarRegular A) :
    IsEStarThetaOpen A :=
  isEStarThetaOpen_iff_forall_exists_isEStarRegular.mpr fun _ hx ↦ ⟨A, hA, hx, Subset.rfl⟩

/-- **Remark 2.8 (second arrow)** (`main.tex:145-147`): every $e^*$-$\theta$-open set is
$e^*$-open. -/
theorem IsEStarThetaOpen.isEStarOpen {A : Set X} (hA : IsEStarThetaOpen A) : IsEStarOpen A := by
  have heq : A = ⋃₀ {U : Set X | IsEStarRegular U ∧ U ⊆ A} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hU ↦ hU.2)
    obtain ⟨U, hU, hxU, hUA⟩ := isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp hA x hx
    exact ⟨U, ⟨hU, hUA⟩, hxU⟩
  rw [heq]
  exact IsEStarOpen.sUnion fun _ hU ↦ hU.1.1

/-- Every $e^*$-$\theta$-closed set is $e^*$-closed. -/
theorem IsEStarThetaClosed.isEStarClosed {A : Set X} (hA : IsEStarThetaClosed A) :
    IsEStarClosed A :=
  isEStarClosed_iff.mpr (isEStarThetaOpen_compl_iff.mpr hA).isEStarOpen

/-- **Theorem 2.3(a)** (`main.tex:117-120`):
If $A \in e^*O(X)$, then $e^*\text{-}\mathrm{cl}(A) = e^*\text{-}\mathrm{cl}_\theta(A)$. -/
theorem IsEStarOpen.eStarClosure_eq_eStarThetaClosure {A : Set X} (hA : IsEStarOpen A) :
    eStarClosure A = eStarThetaClosure A := by
  refine Subset.antisymm eStarClosure_subset_eStarThetaClosure fun x hx ↦ ?_
  by_contra hxcl
  have hR : IsEStarRegular (eStarClosure A) :=
    isEStarOpen_iff_isEStarRegular_eStarClosure.mp hA
  have hRc : IsEStarRegular (eStarClosure A)ᶜ := isEStarRegular_compl_iff.mpr hR
  obtain ⟨y, hy1, hy2⟩ := hx (eStarClosure A)ᶜ hRc.1 hxcl
  rw [hRc.2.eStarClosure_eq] at hy1
  exact hy1 (subset_eStarClosure hy2)

/-- Every $e^*$-regular set is $e^*$-$\theta$-closed. -/
theorem IsEStarRegular.isEStarThetaClosed {A : Set X} (hA : IsEStarRegular A) :
    IsEStarThetaClosed A := by
  rw [isEStarThetaClosed_iff, ← IsEStarOpen.eStarClosure_eq_eStarThetaClosure hA.1,
    hA.2.eStarClosure_eq]

/-- **Theorem 2.3(b)** (`main.tex:117, 121-122`):
$A \in e^*R(X)$ iff $A$ is both $e^*$-$\theta$-open and $e^*$-$\theta$-closed. -/
theorem isEStarRegular_iff_isEStarThetaOpen_and_isEStarThetaClosed {A : Set X} :
    IsEStarRegular A ↔ IsEStarThetaOpen A ∧ IsEStarThetaClosed A :=
  ⟨fun h ↦ ⟨h.isEStarThetaOpen, h.isEStarThetaClosed⟩,
    fun ⟨ho, hc⟩ ↦ ⟨ho.isEStarOpen, hc.isEStarClosed⟩⟩

/-- **Lemma 4.18** (`main.tex:410-412`, citing Ekici 2009):
$x \in e^*\text{-}\mathrm{cl}_\theta(A)$ iff $U \cap A \neq \emptyset$ for every
$U \in e^*R(X)$ containing $x$. -/
theorem mem_eStarThetaClosure_iff_forall_isEStarRegular {x : X} {A : Set X} :
    x ∈ eStarThetaClosure A ↔ ∀ U : Set X, IsEStarRegular U → x ∈ U → (U ∩ A).Nonempty := by
  constructor
  · intro hx U hU hxU
    simpa only [hU.2.eStarClosure_eq] using hx U hU.1 hxU
  · intro h U hU hxU
    exact h (eStarClosure U) (isEStarOpen_iff_isEStarRegular_eStarClosure.mp hU)
      (subset_eStarClosure hxU)

/-- **Theorem 2.9 (first equality)** (`main.tex:148-150`):
$e^*\text{-}\mathrm{cl}_\theta(A) =
\bigcap \{V \mid A \subseteq V \text{ and } V \in e^*\theta C(X)\}$. -/
theorem eStarThetaClosure_eq_sInter_isEStarThetaClosed (A : Set X) :
    eStarThetaClosure A = ⋂₀ {V : Set X | A ⊆ V ∧ IsEStarThetaClosed V} := by
  refine Subset.antisymm ?_ ?_
  · refine subset_sInter fun V ⟨hAV, hV⟩ ↦ ?_
    exact (eStarThetaClosure_mono hAV).trans hV.symm.subset
  · intro x hx
    rw [mem_eStarThetaClosure_iff_forall_isEStarRegular]
    intro U hU hxU
    by_contra hne
    have hAUc : A ⊆ Uᶜ := fun a ha haU ↦ hne ⟨a, haU, ha⟩
    have hUc : IsEStarThetaClosed Uᶜ := (isEStarRegular_compl_iff.mpr hU).isEStarThetaClosed
    exact (mem_sInter.mp hx Uᶜ ⟨hAUc, hUc⟩) hxU

/-- **Theorem 2.9 (second equality)** (`main.tex:148-152`):
$e^*\text{-}\mathrm{cl}_\theta(A) = \bigcap \{V \mid A \subseteq V \text{ and } V \in e^*R(X)\}$. -/
theorem eStarThetaClosure_eq_sInter_isEStarRegular (A : Set X) :
    eStarThetaClosure A = ⋂₀ {V : Set X | A ⊆ V ∧ IsEStarRegular V} := by
  refine Subset.antisymm ?_ ?_
  · rw [eStarThetaClosure_eq_sInter_isEStarThetaClosed]
    exact sInter_subset_sInter fun V ⟨hAV, hV⟩ ↦ ⟨hAV, hV.isEStarThetaClosed⟩
  · intro x hx
    rw [mem_eStarThetaClosure_iff_forall_isEStarRegular]
    intro U hU hxU
    by_contra hne
    have hAUc : A ⊆ Uᶜ := fun a ha haU ↦ hne ⟨a, haU, ha⟩
    exact (mem_sInter.mp hx Uᶜ ⟨hAUc, isEStarRegular_compl_iff.mpr hU⟩) hxU

/-- **Remark 2.10(a)** (`main.tex:156-158`): arbitrary intersection of $e^*$-$\theta$-closed sets
is $e^*$-$\theta$-closed. -/
theorem IsEStarThetaClosed.sInter {S : Set (Set X)}
    (hS : ∀ A ∈ S, IsEStarThetaClosed A) : IsEStarThetaClosed (⋂₀ S) := by
  rw [← isEStarThetaOpen_compl_iff, compl_sInter]
  exact IsEStarThetaOpen.sUnion fun B hB ↦ by
    obtain ⟨A, hAS, rfl⟩ := hB
    exact isEStarThetaOpen_compl_iff.mpr (hS A hAS)

/-- Indexed intersection form of Remark 2.10(a). -/
theorem IsEStarThetaClosed.iInter {ι : Sort*} {A : ι → Set X}
    (hA : ∀ i, IsEStarThetaClosed (A i)) : IsEStarThetaClosed (⋂ i, A i) := by
  rw [← isEStarThetaOpen_compl_iff, compl_iInter]
  exact IsEStarThetaOpen.iUnion fun i ↦ isEStarThetaOpen_compl_iff.mpr (hA i)

/-- **Remark 2.10(b)** (`main.tex:159`): `Set.univ` is $e^*$-$\theta$-closed. -/
theorem isEStarThetaClosed_univ : IsEStarThetaClosed (Set.univ : Set X) :=
  isEStarRegular_univ.isEStarThetaClosed

/-- **Remark 2.10(b)** (`main.tex:159`): `∅` is $e^*$-$\theta$-closed. -/
theorem isEStarThetaClosed_empty : IsEStarThetaClosed (∅ : Set X) :=
  isEStarRegular_empty.isEStarThetaClosed

theorem isEStarThetaOpen_univ : IsEStarThetaOpen (Set.univ : Set X) :=
  isEStarRegular_univ.isEStarThetaOpen

theorem isEStarThetaOpen_empty : IsEStarThetaOpen (∅ : Set X) :=
  isEStarRegular_empty.isEStarThetaOpen

@[simp]
theorem eStarThetaClosure_empty : eStarThetaClosure (∅ : Set X) = ∅ :=
  isEStarThetaClosed_empty.symm

@[simp]
theorem eStarThetaClosure_univ : eStarThetaClosure (Set.univ : Set X) = Set.univ :=
  isEStarThetaClosed_univ.symm

/-- For every subset $A \subseteq X$, $e^*\text{-}\mathrm{cl}_\theta(A)$ is
$e^*$-$\theta$-closed. -/
theorem isEStarThetaClosed_eStarThetaClosure (A : Set X) :
    IsEStarThetaClosed (eStarThetaClosure A) := by
  rw [eStarThetaClosure_eq_sInter_isEStarThetaClosed]
  exact IsEStarThetaClosed.sInter fun _ hV ↦ hV.2

/-- **Theorem 2.14** (`main.tex:178-180`):
$e^*\text{-}\mathrm{cl}_\theta(e^*\text{-}\mathrm{cl}_\theta(A)) =
e^*\text{-}\mathrm{cl}_\theta(A)$. -/
theorem eStarThetaClosure_idem (A : Set X) :
    eStarThetaClosure (eStarThetaClosure A) = eStarThetaClosure A :=
  (isEStarThetaClosed_eStarThetaClosure A).symm

/-- **Theorem 2.13** (`main.tex:173-177`):
For a subset $A \subseteq X$, the following are equivalent:
(a) $A \in e^*R(X)$;
(b) $A = e^*\text{-}\mathrm{cl}(e^*\text{-}\mathrm{int}(A))$;
(c) $A = e^*\text{-}\mathrm{int}(e^*\text{-}\mathrm{cl}(A))$. -/
theorem isEStarRegular_tfae (A : Set X) :
    List.TFAE
      [ IsEStarRegular A,
        A = eStarClosure (eStarInterior A),
        A = eStarInterior (eStarClosure A) ] := by
  tfae_have 1 → 2 := fun h ↦ by rw [h.1.eStarInterior_eq, h.2.eStarClosure_eq]
  tfae_have 2 → 1 := fun h ↦
    h ▸ isEStarOpen_iff_isEStarRegular_eStarClosure.mp isEStarOpen_eStarInterior
  tfae_have 1 → 3 := fun h ↦ by rw [h.2.eStarClosure_eq, h.1.eStarInterior_eq]
  tfae_have 3 → 1 := fun h ↦
    h ▸ isEStarClosed_iff_isEStarRegular_eStarInterior.mp isEStarClosed_eStarClosure
  tfae_finish

/-- Symmetry of $e^*$-$\theta$-closure on singletons (also proved as Theorem 4.19(a) in
`SeparationAxioms.lean`). -/
theorem mem_eStarThetaClosure_singleton_symm_aux {x y : X}
    (h : x ∈ eStarThetaClosure ({y} : Set X)) : y ∈ eStarThetaClosure ({x} : Set X) := by
  rw [mem_eStarThetaClosure_iff_forall_isEStarRegular] at h ⊢
  intro U hU hyU
  by_contra hne
  have hxU : x ∉ U := fun hx ↦ hne ⟨x, hx, mem_singleton x⟩
  have hUc : IsEStarRegular Uᶜ := isEStarRegular_compl_iff.mpr hU
  obtain ⟨z, hzUc, hzy⟩ := h Uᶜ hUc hxU
  exact hzUc ((mem_singleton_iff.mp hzy) ▸ hyU)

end Section2Theorems

section EStarRegularSpaceAndErratum

/-- **Definition 2.4** (`main.tex:125-128`, citing Farhan & Yang 2015):
A topological space $X$ is **$e^*$-regular** if for each closed set $F \subseteq X$ and each
$x \notin F$, there exist disjoint $e^*$-open sets $U, V$ with $x \in U$ and $F \subseteq V$. -/
def IsEStarRegularSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (F : Set X), IsClosed F → ∀ x ∉ F,
    ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧ x ∈ U ∧ F ⊆ V

/-- Explicit equational unfolding of `IsEStarRegularSpace`. -/
lemma isEStarRegularSpace_def (X : Type*) [TopologicalSpace X] :
    IsEStarRegularSpace X =
      (∀ (F : Set X), IsClosed F → ∀ x ∉ F,
        ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧ x ∈ U ∧ F ⊆ V) := by
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of `IsEStarRegularSpace`. -/
@[simp]
lemma isEStarRegularSpace_iff :
    IsEStarRegularSpace X ↔
      ∀ (F : Set X), IsClosed F → ∀ x ∉ F,
        ∃ U V : Set X, IsEStarOpen U ∧ IsEStarOpen V ∧ Disjoint U V ∧ x ∈ U ∧ F ⊆ V := by
  rfl

/-- **Theorem 2.5 (sharp repair)** (`main.tex:129-134`, see `README.md#formalization-notes`):
For any topological space $X$, the following are equivalent:
(a) $X$ is $e^*$-regular;
(b) for each $x \in X$ and each open $U \ni x$, there exists $V \in e^*O(X)$ with
    $x \in V \subseteq e^*\text{-}\mathrm{cl}(V) \subseteq U$;
(c') for each **open** $U \subseteq X$ and each $x \in U$, there exists $V \in e^*R(X)$ with
    $x \in V \subseteq U$. -/
theorem isEStarRegularSpace_tfae_repaired :
    List.TFAE
      [ IsEStarRegularSpace X,
        ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
          ∃ V : Set X, IsEStarOpen V ∧ x ∈ V ∧ eStarClosure V ⊆ U,
        ∀ (U : Set X), IsOpen U → ∀ x ∈ U,
          ∃ V : Set X, IsEStarRegular V ∧ x ∈ V ∧ V ⊆ U ] := by
  tfae_have 1 → 2 := fun hReg x U hU hxU ↦ by
    obtain ⟨V, W, hV, hW, hdisj, hxV, hUcW⟩ := hReg Uᶜ hU.isClosed_compl x (not_not.mpr hxU)
    refine ⟨V, hV, hxV, ?_⟩
    have hVWc : V ⊆ Wᶜ := hdisj.subset_compl_right
    have hWcClosed : IsEStarClosed Wᶜ := isEStarClosed_compl_iff.mpr hW
    exact (eStarClosure_minimal hVWc hWcClosed).trans (compl_subset_comm.mp hUcW)
  tfae_have 2 → 3 := fun h U hU x hxU ↦ by
    obtain ⟨V, hV, hxV, hclV⟩ := h x U hU hxU
    exact ⟨eStarClosure V, isEStarOpen_iff_isEStarRegular_eStarClosure.mp hV,
      subset_eStarClosure hxV, hclV⟩
  tfae_have 3 → 1 := fun h F hF x hxF ↦ by
    obtain ⟨V, hV, hxV, hVF⟩ := h Fᶜ hF.isOpen_compl x hxF
    exact ⟨V, Vᶜ, hV.1, isEStarOpen_compl_iff.mpr hV.2, disjoint_compl_right, hxV,
      subset_compl_comm.mp hVF⟩
  tfae_finish

/-- The sound direction `(c) → (a)` of literal Theorem 2.5 (`main.tex:129-134`):
if every $e^*$-open set is a union of $e^*$-regular sets, then $X$ is $e^*$-regular. -/
theorem isEStarRegularSpace_of_forall_isEStarOpen_exists_isEStarRegular
    (h : ∀ U : Set X, IsEStarOpen U → ∀ x ∈ U,
      ∃ V : Set X, IsEStarRegular V ∧ x ∈ V ∧ V ⊆ U) :
    IsEStarRegularSpace X :=
  (isEStarRegularSpace_tfae_repaired.out 3 1).mp fun U (hU : IsOpen U) ↦ h U hU.isEStarOpen

end EStarRegularSpaceAndErratum

section IrresoluteMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Definition 2.6** (`main.tex:135-137`, citing Ekici 2008):
A function $f : X \to Y$ is **$e^*$-irresolute** if $f^{-1}(V) \in e^*O(X)$ for every
$V \in e^*O(Y)$. -/
def IsEStarIrresolute (f : X → Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsEStarOpen V → IsEStarOpen (f ⁻¹' V)

/-- Explicit equational unfolding of `IsEStarIrresolute`. -/
lemma isEStarIrresolute_def (f : X → Y) :
    IsEStarIrresolute f = (∀ ⦃V : Set Y⦄, IsEStarOpen V → IsEStarOpen (f ⁻¹' V)) := by
  rfl

/-- Characterization of `IsEStarIrresolute`. -/
@[simp]
lemma isEStarIrresolute_iff {f : X → Y} :
    IsEStarIrresolute f ↔ ∀ ⦃V : Set Y⦄, IsEStarOpen V → IsEStarOpen (f ⁻¹' V) := by
  rfl

/-- **Definition 4.22 (first part)** (`main.tex:518-520`, citing Özkoç & Atasever 2019):
A function $f : X \to Y$ is **weakly $e^*$-irresolute** if for each $x \in X$ and each
$V \in e^*O(Y)$ containing $f(x)$, there exists $U \in e^*O(X)$ containing $x$ such that
$f(U) \subseteq e^*\text{-}\mathrm{cl}(V)$. -/
def IsWeaklyEStarIrresolute (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
    ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' U ⊆ eStarClosure V

/-- Explicit equational unfolding of `IsWeaklyEStarIrresolute`. -/
lemma isWeaklyEStarIrresolute_def (f : X → Y) :
    IsWeaklyEStarIrresolute f =
      (∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' U ⊆ eStarClosure V) := by
  rfl

/-- Characterization of `IsWeaklyEStarIrresolute`. -/
@[simp]
lemma isWeaklyEStarIrresolute_iff {f : X → Y} :
    IsWeaklyEStarIrresolute f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' U ⊆ eStarClosure V := by
  rfl

/-- **Definition 4.22 (second part)** (`main.tex:518-520`, correcting the typographical
`$f[e^*\text{-}cl(V)] \subseteq V$` to `$f[e^*\text{-}cl(U)] \subseteq V$`):
A function $f : X \to Y$ is **strongly $e^*$-irresolute** if for each $x \in X$ and each
$V \in e^*O(Y)$ containing $f(x)$, there exists $U \in e^*O(X)$ containing $x$ such that
$f(e^*\text{-}\mathrm{cl}(U)) \subseteq V$. -/
def IsStronglyEStarIrresolute (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
    ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' eStarClosure U ⊆ V

/-- Explicit equational unfolding of `IsStronglyEStarIrresolute`. -/
lemma isStronglyEStarIrresolute_def (f : X → Y) :
    IsStronglyEStarIrresolute f =
      (∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' eStarClosure U ⊆ V) := by
  rfl

/-- Characterization of `IsStronglyEStarIrresolute`. -/
@[simp]
lemma isStronglyEStarIrresolute_iff {f : X → Y} :
    IsStronglyEStarIrresolute f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' eStarClosure U ⊆ V := by
  rfl

/-- **Theorem 2.7** (`main.tex:138-144`, citing Özkoç & Atasever 2019) and
**Remark 4.23** (`main.tex:521-523`):
For a function $f : X \to Y$, the following are equivalent:
(a) $f$ is weakly $e^*$-irresolute;
(b) $f(e^*\text{-}\mathrm{cl}(A)) \subseteq e^*\text{-}\mathrm{cl}_\theta(f(A))$ for all $A$;
(c) $f^{-1}(V)$ is $e^*$-$\theta$-open for every $e^*$-$\theta$-open $V \subseteq Y$;
(d) $f^{-1}(F)$ is $e^*$-$\theta$-closed for every $e^*$-$\theta$-closed $F \subseteq Y$. -/
theorem isWeaklyEStarIrresolute_tfae (f : X → Y) :
    List.TFAE
      [ IsWeaklyEStarIrresolute f,
        ∀ A : Set X, f '' eStarClosure A ⊆ eStarThetaClosure (f '' A),
        ∀ V : Set Y, IsEStarThetaOpen V → IsEStarThetaOpen (f ⁻¹' V),
        ∀ F : Set Y, IsEStarThetaClosed F → IsEStarThetaClosed (f ⁻¹' F) ] := by
  tfae_have 1 → 2 := fun hf A y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_eStarThetaClosure_iff]
    intro V hV hfxV
    obtain ⟨U, hU, hxU, hUcl⟩ := hf x V hV hfxV
    obtain ⟨a, haU, haA⟩ := mem_eStarClosure_iff.mp hx U hU hxU
    exact ⟨f a, hUcl ⟨a, haU, rfl⟩, ⟨a, haA, rfl⟩⟩
  tfae_have 2 → 3 := fun hf V hV ↦ by
    have hpre_closed : ∀ F : Set Y, IsEStarThetaClosed F → IsEStarClosed (f ⁻¹' F) := by
      intro F hF
      have hsub : eStarClosure (f ⁻¹' F) ⊆ f ⁻¹' F := by
        rw [← image_subset_iff]
        calc
          f '' eStarClosure (f ⁻¹' F) ⊆ eStarThetaClosure (f '' (f ⁻¹' F)) := hf (f ⁻¹' F)
          _ ⊆ eStarThetaClosure F := eStarThetaClosure_mono (image_preimage_subset f F)
          _ = F := hF.symm
      exact eStarClosure_eq_self_iff.mp (Subset.antisymm hsub subset_eStarClosure)
    rw [isEStarThetaOpen_iff_forall_exists_isEStarRegular]
    intro x hx
    obtain ⟨R, hR, hfxR, hRV⟩ :=
      isEStarThetaOpen_iff_forall_exists_isEStarRegular.mp hV (f x) hx
    refine ⟨f ⁻¹' R, ⟨?_, hpre_closed R hR.isEStarThetaClosed⟩, hfxR, preimage_mono hRV⟩
    rw [← isEStarClosed_compl_iff, ← preimage_compl]
    exact hpre_closed Rᶜ (isEStarRegular_compl_iff.mpr hR).isEStarThetaClosed
  tfae_have 3 → 4 := fun hf F hF ↦ by
    rw [← isEStarThetaOpen_compl_iff, ← preimage_compl]
    exact hf Fᶜ (isEStarThetaOpen_compl_iff.mpr hF)
  tfae_have 4 → 3 := fun hf V hV ↦ by
    rw [isEStarThetaOpen_iff, ← preimage_compl]
    exact hf Vᶜ hV
  tfae_have 3 → 1 := fun hf x V hV hfxV ↦ by
    have hR : IsEStarRegular (eStarClosure V) :=
      isEStarOpen_iff_isEStarRegular_eStarClosure.mp hV
    have hpre : IsEStarThetaOpen (f ⁻¹' eStarClosure V) := hf _ hR.isEStarThetaOpen
    exact ⟨f ⁻¹' eStarClosure V, hpre.isEStarOpen, subset_eStarClosure hfxV,
      image_preimage_subset f (eStarClosure V)⟩
  tfae_finish

/-- The identity map is weakly $e^*$-irresolute. -/
theorem isWeaklyEStarIrresolute_id : IsWeaklyEStarIrresolute (id : X → X) :=
  (isWeaklyEStarIrresolute_tfae id).out 3 1 |>.mp fun _ hV ↦ hV

end IrresoluteMaps

end Papers.arxiv_2403_01604
