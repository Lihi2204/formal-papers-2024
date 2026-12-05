module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Ayhan, "Strong Forms of Weakly
   e-continuous Functions", arXiv:2405.09294, https://arxiv.org/abs/2405.09294. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import PaperLib.Topology.GeneralizedOpen.Preopen
public import PaperLib.Topology.Sets.IdealTopology.ThetaOpen

/-!
# Section 2 Preliminaries: $e$-Regular Sets and $e$-$\theta$-Closure Calculus

This module formalizes the set-level definitions and preliminary lemmas of Section 2
(`sample-BSPM.tex:39-70`) and Lemma 3.1 (`sample-BSPM.tex:396-398`) of B. S. Ayhan,
*Strong Forms of Weakly $e$-continuous Functions* (`arXiv:2405.09294v1`).

We build directly on the canonical generalized open set hierarchy from `PaperLib`:
- `TopologicalSpace.IsRegularOpen`, `TopologicalSpace.IsRegularClosed`
- `TopologicalSpace.deltaInterior`, `TopologicalSpace.deltaClosure`, `TopologicalSpace.IsDeltaOpen`,
  `TopologicalSpace.IsDeltaClosed`
- `TopologicalSpace.IsSemiOpen`, `TopologicalSpace.IsSemiClosed`, `TopologicalSpace.semiClosure`,
  `TopologicalSpace.semiInterior`
- `TopologicalSpace.IsPreopen`, `TopologicalSpace.IsPreclosed`, `TopologicalSpace.preClosure`,
  `TopologicalSpace.preInterior`
- `TopologicalSpace.IsBOpen`, `TopologicalSpace.IsBClosed`
- `TopologicalSpace.IsEOpen`, `TopologicalSpace.IsEClosed`, `TopologicalSpace.eClosure`,
  `TopologicalSpace.eInterior`
- `TopologicalSpace.IsAOpen`, `TopologicalSpace.IsAClosed`, `TopologicalSpace.aClosure`,
  `TopologicalSpace.aInterior`
- `TopologicalSpace.IsThetaOpen`, `TopologicalSpace.IsThetaClosed`,
  `TopologicalSpace.thetaClosure`, `TopologicalSpace.velickoThetaInterior`

## Main Definitions and Lemmas

- `bClosure`, `bInterior`, `IsBRegular`, `isBRegular_bClosure`: $b$-closure, $b$-interior, and
  $b$-regular sets.
- `IsERegular`, `isERegular_eClosure`: $e$-regular sets ($e$-open and $e$-closed) and the fact that
  the $e$-closure of any $e$-open set is $e$-regular.
- `eThetaClosure`, `eThetaInterior`, `IsEThetaClosed`, `IsEThetaOpen`: $e$-$\theta$-closure,
  $e$-$\theta$-interior, $e$-$\theta$-closed sets, and $e$-$\theta$-open sets.
- Lemma 2.1 (`\label{*}`, `sample-BSPM.tex:54-66`): all ten fundamental properties of
  $e$-$\theta$-closure.
- Lemma 2.2 (`\label{bsa}`, `sample-BSPM.tex:68-70`): `IsOpen.closure_eq_thetaClosure`.
- Lemma 3.1 (`\label{5}`, `sample-BSPM.tex:396-398`): `isEOpen_inter_of_isAOpen_isEOpen`.
-/

public section

namespace Papers.arxiv_2405_09294

open Set TopologicalSpace PaperLib.TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-! ### Section 2: $b$-closure, $b$-regular sets, and $e$-regular sets -/

/-- The **$b$-closure** $b\mathrm{cl}(A)$ of $A \subseteq X$ (`sample-BSPM.tex:42`) is the
intersection of all $b$-closed sets of $X$ containing $A$. -/
def bClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsBClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `bClosure`. -/
lemma bClosure_def (A : Set X) :
    bClosure A = ⋂₀ {F : Set X | IsBClosed F ∧ A ⊆ F} := by
  rfl

/-- Every subset $A \subseteq X$ is contained in its $b$-closure. -/
theorem subset_bClosure (A : Set X) : A ⊆ bClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The $b$-closure is monotone. -/
@[mono, gcongr]
theorem bClosure_mono {A B : Set X} (h : A ⊆ B) : bClosure A ⊆ bClosure B :=
  subset_sInter fun _ hF ↦ sInter_subset_of_mem ⟨hF.1, h.trans hF.2⟩

/-- Minimality of `bClosure`: if $F$ is $b$-closed and $A \subseteq F$, then
$b\mathrm{cl}(A) \subseteq F$. -/
theorem bClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsBClosed F) :
    bClosure A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩

/-- An arbitrary union of $b$-open sets is $b$-open. -/
theorem isBOpen_sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsBOpen s) :
    IsBOpen (⋃₀ S) :=
  isBOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isBOpen_iff.mp (hS s hs)).trans <| union_subset_union
      (closure_mono (interior_mono (subset_sUnion_of_mem hs)))
      (interior_mono (closure_mono (subset_sUnion_of_mem hs)))

/-- An arbitrary intersection of $b$-closed sets is $b$-closed. -/
theorem isBClosed_sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsBClosed s) :
    IsBClosed (⋂₀ S) := by
  rw [isBClosed_iff, compl_sInter]
  exact isBOpen_sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isBClosed_iff.mp (hS s hsS)

/-- For every subset $A \subseteq X$, $b\mathrm{cl}(A)$ is $b$-closed. -/
theorem isBClosed_bClosure (A : Set X) : IsBClosed (bClosure A) :=
  isBClosed_sInter fun _ hF ↦ hF.1

/-- The **$b$-interior** $b\mathrm{int}(A)$ of $A \subseteq X$ (`sample-BSPM.tex:42`) is the union
of all $b$-open sets of $X$ contained in $A$. -/
def bInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsBOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `bInterior`. -/
lemma bInterior_def (A : Set X) :
    bInterior A = ⋃₀ {U : Set X | IsBOpen U ∧ U ⊆ A} := by
  rfl

/-- A subset $A \subseteq X$ is **$b$-regular** (`sample-BSPM.tex:84-85`) if it is both $b$-open
and $b$-closed. -/
def IsBRegular (A : Set X) : Prop :=
  IsBOpen A ∧ IsBClosed A

/-- Explicit equational unfolding of `IsBRegular`. -/
lemma isBRegular_def (A : Set X) : IsBRegular A = (IsBOpen A ∧ IsBClosed A) := by
  rfl

/-- Unfolding characterization of `IsBRegular`. -/
@[simp]
lemma isBRegular_iff {A : Set X} : IsBRegular A ↔ IsBOpen A ∧ IsBClosed A := by
  rfl

/-- Every clopen set is $b$-regular. -/
theorem IsClopen.isBRegular {A : Set X} (hA : IsClopen A) : IsBRegular A :=
  isBRegular_iff.mpr ⟨hA.2.isSemiOpen.isBOpen, hA.1.isSemiClosed.isBClosed⟩

/-- For any $b$-open set $U \subseteq X$, its $b$-closure $b\mathrm{cl}(U)$ is $b$-regular. -/
theorem isBRegular_bClosure {U : Set X} (hU : IsBOpen U) :
    IsBRegular (bClosure U) := by
  rw [isBRegular_iff]
  refine ⟨?_, isBClosed_bClosure U⟩
  have hF_bclosed : IsBClosed (closure (interior U) ∪ interior (closure U)) := by
    rw [isBClosed_iff, isBOpen_iff]
    intro x hx
    have hsub : closure (interior U) ∪ interior (closure U) ⊆ closure U :=
      union_subset (closure_mono interior_subset) interior_subset
    have hcl : closure (closure (interior U) ∪ interior (closure U)) ⊆ closure U :=
      closure_minimal hsub isClosed_closure
    have hint : interior (closure (closure (interior U) ∪ interior (closure U))) ⊆
        interior (closure U) :=
      interior_mono hcl
    have hx' : x ∈ (interior (closure (closure (interior U) ∪ interior (closure U))))ᶜ :=
      fun h ↦ hx (Or.inr (hint h))
    rw [← closure_compl, ← interior_compl] at hx'
    exact Or.inl hx'
  have hsub : bClosure U ⊆ closure (interior U) ∪ interior (closure U) :=
    bClosure_minimal (isBOpen_iff.mp hU) hF_bclosed
  rw [isBOpen_iff]
  exact hsub.trans (union_subset_union
    (closure_mono (interior_mono (subset_bClosure U)))
    (interior_mono (closure_mono (subset_bClosure U))))

/-- A subset $A \subseteq X$ is **$e$-regular** (`sample-BSPM.tex:46`, denoted $A \in eR(X)$) if it
is both $e$-open and $e$-closed. -/
def IsERegular (A : Set X) : Prop :=
  IsEOpen A ∧ IsEClosed A

/-- Explicit equational unfolding of `IsERegular`. -/
lemma isERegular_def (A : Set X) : IsERegular A = (IsEOpen A ∧ IsEClosed A) := by
  rfl

/-- Unfolding characterization of `IsERegular`. -/
@[simp]
lemma isERegular_iff {A : Set X} : IsERegular A ↔ IsEOpen A ∧ IsEClosed A := by
  rfl

/-- Every $e$-regular set is $e$-open. -/
theorem IsERegular.isEOpen {A : Set X} (hA : IsERegular A) : IsEOpen A :=
  (isERegular_iff.mp hA).1

/-- Every $e$-regular set is $e$-closed. -/
theorem IsERegular.isEClosed {A : Set X} (hA : IsERegular A) : IsEClosed A :=
  (isERegular_iff.mp hA).2

/-- The complement of an $e$-regular set is $e$-regular. -/
theorem IsERegular.compl {A : Set X} (hA : IsERegular A) : IsERegular Aᶜ :=
  isERegular_iff.mpr ⟨isEClosed_iff.mp hA.isEClosed, by
    rw [isEClosed_iff, compl_compl]
    exact hA.isEOpen⟩

/-- Symmetry of $e$-regularity under complement. -/
theorem isERegular_compl_iff {A : Set X} : IsERegular Aᶜ ↔ IsERegular A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsERegular.compl⟩

/-- The empty set is $e$-regular. -/
theorem isERegular_empty : IsERegular (∅ : Set X) :=
  isERegular_iff.mpr ⟨isEOpen_empty, isEClosed_empty⟩

/-- The whole space `Set.univ` is $e$-regular. -/
theorem isERegular_univ : IsERegular (Set.univ : Set X) :=
  isERegular_iff.mpr ⟨isEOpen_univ, isEClosed_univ⟩

/-- Every clopen set is $e$-regular. -/
theorem IsClopen.isERegular {A : Set X} (hA : IsClopen A) : IsERegular A :=
  isERegular_iff.mpr ⟨hA.2.isEOpen, hA.1.isEClosed⟩

/-- Every $e$-regular set equals its $e$-closure. -/
theorem IsERegular.eClosure_eq {A : Set X} (hA : IsERegular A) : eClosure A = A :=
  hA.isEClosed.eClosure_eq

/-- For any $e$-open set $U \subseteq X$, its $e$-closure $e\text{-}\mathrm{cl}(U)$ is $e$-regular
(both $e$-open and $e$-closed). -/
theorem isERegular_eClosure {U : Set X} (hU : IsEOpen U) :
    IsERegular (eClosure U) := by
  rw [isERegular_iff]
  refine ⟨?_, isEClosed_eClosure⟩
  have hF_eclosed : IsEClosed (closure (deltaInterior U) ∪ interior (deltaClosure U)) := by
    rw [isEClosed_iff, isEOpen_iff]
    intro x hx
    have hsub : closure (deltaInterior U) ∪ interior (deltaClosure U) ⊆ deltaClosure U :=
      union_subset
        (closure_minimal (deltaInterior_subset.trans subset_deltaClosure) isClosed_deltaClosure)
        interior_subset
    have hdcl : deltaClosure (closure (deltaInterior U) ∪ interior (deltaClosure U)) ⊆
        deltaClosure U :=
      deltaClosure_minimal hsub isDeltaClosed_deltaClosure
    have hint : interior (deltaClosure (closure (deltaInterior U) ∪ interior (deltaClosure U))) ⊆
        interior (deltaClosure U) :=
      interior_mono hdcl
    have hx' : x ∈ (interior (deltaClosure
        (closure (deltaInterior U) ∪ interior (deltaClosure U))))ᶜ :=
      fun h ↦ hx (Or.inr (hint h))
    rw [← closure_compl, ← deltaInterior_compl] at hx'
    exact Or.inl hx'
  have hsub : eClosure U ⊆ closure (deltaInterior U) ∪ interior (deltaClosure U) :=
    eClosure_minimal (isEOpen_iff.mp hU) hF_eclosed
  rw [isEOpen_iff]
  exact hsub.trans (union_subset_union
    (closure_mono (deltaInterior_mono subset_eClosure))
    (interior_mono (deltaClosure_mono subset_eClosure)))

/-- Characterization of $e$-closure membership via $e$-open neighborhoods. -/
theorem mem_eClosure_iff {x : X} {A : Set X} :
    x ∈ eClosure A ↔ ∀ U : Set X, IsEOpen U → x ∈ U → (U ∩ A).Nonempty := by
  constructor
  · intro hx U hU hxU
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hAF : A ⊆ Uᶜ := subset_compl_iff_disjoint_left.mpr (disjoint_iff_inter_eq_empty.mpr hne)
    have hUc : IsEClosed Uᶜ := by rw [isEClosed_iff, compl_compl]; exact hU
    exact eClosure_minimal hAF hUc hx hxU
  · intro h
    rw [eClosure_def, mem_sInter]
    rintro F ⟨hF, hAF⟩
    by_contra hxF
    obtain ⟨z, hzFc, hzA⟩ := h Fᶜ (isEClosed_iff.mp hF) hxF
    exact hzFc (hAF hzA)

/-- Complement relationship between `eClosure` and `eInterior`. -/
theorem compl_eClosure (A : Set X) : (eClosure A)ᶜ = eInterior Aᶜ := by
  ext x
  simp only [mem_compl_iff, mem_eClosure_iff, eInterior_def, mem_sUnion, not_forall,
    not_nonempty_iff_eq_empty]
  constructor
  · rintro ⟨U, hU, hxU, hUA⟩
    exact ⟨U, ⟨hU, subset_compl_iff_disjoint_right.mpr
      (disjoint_iff_inter_eq_empty.mpr hUA)⟩, hxU⟩
  · rintro ⟨U, ⟨hU, hUA⟩, hxU⟩
    exact ⟨U, hU, hxU, disjoint_iff_inter_eq_empty.mp
      (subset_compl_iff_disjoint_right.mp hUA)⟩

/-! ### Section 2: $e$-$\theta$-closure, $e$-$\theta$-interior, and Lemma 2.1 -/

/-- The **$e$-$\theta$-closure** $e\text{-}\mathrm{cl}_\theta(A)$ of $A \subseteq X$
(`sample-BSPM.tex:44`) is the set of all points $x \in X$ such that
$e\text{-}\mathrm{cl}(U) \cap A \neq \emptyset$ for every $e$-open set $U$ containing $x$. -/
def eThetaClosure (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsEOpen U → x ∈ U → (eClosure U ∩ A).Nonempty}

/-- Explicit equational unfolding of `eThetaClosure`. -/
lemma eThetaClosure_def (A : Set X) :
    eThetaClosure A = {x : X | ∀ U : Set X, IsEOpen U → x ∈ U → (eClosure U ∩ A).Nonempty} := by
  rfl

/-- Unfolding characterization of membership in `eThetaClosure`. -/
@[simp]
lemma mem_eThetaClosure_iff {x : X} {A : Set X} :
    x ∈ eThetaClosure A ↔ ∀ U : Set X, IsEOpen U → x ∈ U → (eClosure U ∩ A).Nonempty := by
  rfl

/-- The **$e$-$\theta$-interior** $e\text{-}\mathrm{int}_\theta(A)$ of $A \subseteq X$
(`sample-BSPM.tex:44`) is the set of all points $x \in X$ for which there exists an $e$-open set
$U$ containing $x$ such that $e\text{-}\mathrm{cl}(U) \subseteq A$. -/
def eThetaInterior (A : Set X) : Set X :=
  {x : X | ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ eClosure U ⊆ A}

/-- Explicit equational unfolding of `eThetaInterior`. -/
lemma eThetaInterior_def (A : Set X) :
    eThetaInterior A = {x : X | ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ eClosure U ⊆ A} := by
  rfl

/-- Unfolding characterization of membership in `eThetaInterior`. -/
@[simp]
lemma mem_eThetaInterior_iff {x : X} {A : Set X} :
    x ∈ eThetaInterior A ↔ ∃ U : Set X, IsEOpen U ∧ x ∈ U ∧ eClosure U ⊆ A := by
  rfl

/-- A subset $A \subseteq X$ is **$e$-$\theta$-closed** (`sample-BSPM.tex:44`, denoted
$A \in e\theta C(X)$) if $A = e\text{-}\mathrm{cl}_\theta(A)$. -/
def IsEThetaClosed (A : Set X) : Prop :=
  eThetaClosure A = A

/-- Explicit equational unfolding of `IsEThetaClosed`. -/
lemma isEThetaClosed_def (A : Set X) : IsEThetaClosed A = (eThetaClosure A = A) := by
  rfl

/-- Unfolding characterization of `IsEThetaClosed`. -/
@[simp]
lemma isEThetaClosed_iff {A : Set X} : IsEThetaClosed A ↔ eThetaClosure A = A := by
  rfl

/-- A subset $A \subseteq X$ is **$e$-$\theta$-open** (`sample-BSPM.tex:44`, denoted
$A \in e\theta O(X)$) if its complement $X \setminus A$ is $e$-$\theta$-closed. -/
def IsEThetaOpen (A : Set X) : Prop :=
  IsEThetaClosed Aᶜ

/-- Explicit equational unfolding of `IsEThetaOpen`. -/
lemma isEThetaOpen_def (A : Set X) : IsEThetaOpen A = IsEThetaClosed Aᶜ := by
  rfl

/-- Unfolding characterization of `IsEThetaOpen`. -/
@[simp]
lemma isEThetaOpen_iff {A : Set X} : IsEThetaOpen A ↔ IsEThetaClosed Aᶜ := by
  rfl

/-- Complement characterization of `IsEThetaOpen` and `IsEThetaClosed`. -/
theorem isEThetaOpen_compl_iff {A : Set X} : IsEThetaOpen Aᶜ ↔ IsEThetaClosed A := by
  rw [isEThetaOpen_iff, compl_compl]

/-- Complement characterization of `IsEThetaClosed` and `IsEThetaOpen`. -/
theorem isEThetaClosed_compl_iff {A : Set X} : IsEThetaClosed Aᶜ ↔ IsEThetaOpen A := by
  rw [isEThetaOpen_iff]

/-- **Lemma 2.1(1)** (`\label{*}`, `sample-BSPM.tex:56`):
For any subset $A \subseteq X$, $A \subseteq e\text{-}\mathrm{cl}(A) \subseteq
e\text{-}\mathrm{cl}_\theta(A)$. -/
theorem subset_eClosure_and_eClosure_subset_eThetaClosure (A : Set X) :
    A ⊆ eClosure A ∧ eClosure A ⊆ eThetaClosure A := by
  refine ⟨subset_eClosure, fun x hx ↦ ?_⟩
  rw [mem_eThetaClosure_iff]
  intro U hU hxU
  obtain ⟨z, hzU, hzA⟩ := mem_eClosure_iff.mp hx U hU hxU
  exact ⟨z, subset_eClosure hzU, hzA⟩

/-- Every subset $A \subseteq X$ is contained in its $e$-$\theta$-closure. -/
theorem subset_eThetaClosure (A : Set X) : A ⊆ eThetaClosure A :=
  (subset_eClosure_and_eClosure_subset_eThetaClosure A).1.trans
    (subset_eClosure_and_eClosure_subset_eThetaClosure A).2

/-- The $e$-closure of $A$ is contained in the $e$-$\theta$-closure of $A$. -/
theorem eClosure_subset_eThetaClosure (A : Set X) : eClosure A ⊆ eThetaClosure A :=
  (subset_eClosure_and_eClosure_subset_eThetaClosure A).2

/-- **Lemma 2.1(7)** (`\label{*}`, `sample-BSPM.tex:62`):
$x \in e\text{-}\mathrm{cl}_\theta(A)$ if and only if $(A \cap U).\mathrm{Nonempty}$ for all
$e$-regular sets $U$ containing $x$. -/
theorem mem_eThetaClosure_iff_forall_isERegular {x : X} {A : Set X} :
    x ∈ eThetaClosure A ↔ ∀ U : Set X, IsERegular U → x ∈ U → (A ∩ U).Nonempty := by
  rw [mem_eThetaClosure_iff]
  constructor
  · intro hx U hU hxU
    rw [inter_comm, ← hU.eClosure_eq]
    exact hx U hU.isEOpen hxU
  · intro h U hU hxU
    rw [inter_comm]
    exact h (eClosure U) (isERegular_eClosure hU) (subset_eClosure hxU)

/-- Characterization of `eThetaInterior` via $e$-regular neighborhoods. -/
theorem mem_eThetaInterior_iff_exists_isERegular {x : X} {A : Set X} :
    x ∈ eThetaInterior A ↔ ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ U ⊆ A := by
  rw [mem_eThetaInterior_iff]
  constructor
  · rintro ⟨U, hU, hxU, hUA⟩
    exact ⟨eClosure U, isERegular_eClosure hU, subset_eClosure hxU, hUA⟩
  · rintro ⟨U, hU, hxU, hUA⟩
    exact ⟨U, hU.isEOpen, hxU, hU.eClosure_eq.symm ▸ hUA⟩

/-- **Lemma 2.1(4)** (`\label{*}`, `sample-BSPM.tex:59`):
If $A \subseteq B$, then $e\text{-}\mathrm{cl}_\theta(A) \subseteq
e\text{-}\mathrm{cl}_\theta(B)$. -/
@[mono, gcongr]
theorem eThetaClosure_mono {A B : Set X} (hAB : A ⊆ B) :
    eThetaClosure A ⊆ eThetaClosure B := by
  intro x hx
  rw [mem_eThetaClosure_iff] at hx ⊢
  exact fun U hU hxU ↦ (hx U hU hxU).mono (inter_subset_inter_right _ hAB)

/-- Monotonicity of `eThetaInterior`. -/
@[mono, gcongr]
theorem eThetaInterior_mono {A B : Set X} (hAB : A ⊆ B) :
    eThetaInterior A ⊆ eThetaInterior B := by
  intro x hx
  rw [mem_eThetaInterior_iff] at hx ⊢
  rcases hx with ⟨U, hU, hxU, hUA⟩
  exact ⟨U, hU, hxU, hUA.trans hAB⟩

/-- The $e$-$\theta$-interior of $A$ is contained in $A$. -/
theorem eThetaInterior_subset (A : Set X) : eThetaInterior A ⊆ A := by
  intro x hx
  rcases mem_eThetaInterior_iff.mp hx with ⟨U, _, hxU, hUA⟩
  exact hUA (subset_eClosure hxU)

/-- **Lemma 2.1(5)** (`\label{*}`, `sample-BSPM.tex:60`):
$e\text{-}\mathrm{cl}_\theta(e\text{-}\mathrm{cl}_\theta(A)) = e\text{-}\mathrm{cl}_\theta(A)$. -/
@[simp]
theorem eThetaClosure_idem (A : Set X) :
    eThetaClosure (eThetaClosure A) = eThetaClosure A := by
  apply Subset.antisymm _ (subset_eThetaClosure _)
  intro x hx
  rw [mem_eThetaClosure_iff_forall_isERegular] at hx ⊢
  intro U hU hxU
  obtain ⟨y, hy_cl, hyU⟩ := hx U hU hxU
  exact mem_eThetaClosure_iff_forall_isERegular.mp hy_cl U hU hyU

/-- **Lemma 2.1(2)** (`\label{*}`, `sample-BSPM.tex:57`):
For every subset $A \subseteq X$, $e\text{-}\mathrm{cl}_\theta(A)$ is $e$-$\theta$-closed. -/
theorem isEThetaClosed_eThetaClosure (A : Set X) : IsEThetaClosed (eThetaClosure A) :=
  isEThetaClosed_iff.mpr (eThetaClosure_idem A)

/-- **Lemma 2.1(3)** (`\label{*}`, `sample-BSPM.tex:58`):
If $A$ is $e$-$\theta$-closed, then $A = e\text{-}\mathrm{cl}_\theta(A)$. -/
theorem IsEThetaClosed.eq_eThetaClosure {A : Set X} (hA : IsEThetaClosed A) :
    A = eThetaClosure A :=
  (isEThetaClosed_iff.mp hA).symm

/-- If $A$ is $e$-$\theta$-closed, then $e\text{-}\mathrm{cl}_\theta(A) = A$. -/
theorem IsEThetaClosed.eThetaClosure_eq {A : Set X} (hA : IsEThetaClosed A) :
    eThetaClosure A = A :=
  isEThetaClosed_iff.mp hA

/-- A subset $A$ is $e$-$\theta$-closed iff $e\text{-}\mathrm{cl}_\theta(A) \subseteq A$. -/
theorem isEThetaClosed_iff_subset {A : Set X} :
    IsEThetaClosed A ↔ eThetaClosure A ⊆ A := by
  rw [isEThetaClosed_iff]
  exact ⟨fun h ↦ h.subset, fun h ↦ Subset.antisymm h (subset_eThetaClosure A)⟩

/-- **Lemma 2.1(6)** (`\label{*}`, `sample-BSPM.tex:61`):
$e\text{-}\mathrm{cl}_\theta(X \setminus A) = X \setminus e\text{-}\mathrm{int}_\theta(A)$. -/
theorem eThetaClosure_compl (A : Set X) :
    eThetaClosure Aᶜ = (eThetaInterior A)ᶜ := by
  ext x
  simp only [mem_eThetaClosure_iff, mem_compl_iff, mem_eThetaInterior_iff, not_exists, not_and]
  constructor
  · intro h U hU hxU hsub
    obtain ⟨z, hzU, hzAc⟩ := h U hU hxU
    exact hzAc (hsub hzU)
  · intro h U hU hxU
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    refine h U hU hxU fun z hz ↦ by_contra fun hzA ↦ ?_
    have hzEmpty : z ∈ (∅ : Set X) := hne ▸ ⟨hz, hzA⟩
    exact hzEmpty

/-- Dual of Lemma 2.1(6):
$(e\text{-}\mathrm{cl}_\theta(A))^c = e\text{-}\mathrm{int}_\theta(A^c)$. -/
theorem compl_eThetaClosure (A : Set X) :
    (eThetaClosure A)ᶜ = eThetaInterior Aᶜ := by
  rw [← compl_inj_iff, compl_compl, ← eThetaClosure_compl, compl_compl]

/-- Dual of Lemma 2.1(6):
$e\text{-}\mathrm{int}_\theta(A^c) = (e\text{-}\mathrm{cl}_\theta(A))^c$. -/
theorem eThetaInterior_compl (A : Set X) :
    eThetaInterior Aᶜ = (eThetaClosure A)ᶜ :=
  (compl_eThetaClosure A).symm

/-- Dual of Lemma 2.1(6):
$(e\text{-}\mathrm{int}_\theta(A))^c = e\text{-}\mathrm{cl}_\theta(A^c)$. -/
theorem compl_eThetaInterior (A : Set X) :
    (eThetaInterior A)ᶜ = eThetaClosure Aᶜ :=
  (eThetaClosure_compl A).symm

/-- **Lemma 2.1(9)** (`\label{*}`, `sample-BSPM.tex:64`):
$A \in e\theta O(X)$ if and only if for all $x \in A$ there exists $U \in eR(X, x)$ such that
$U \subseteq A$. -/
theorem isEThetaOpen_iff_forall_exists_isERegular {A : Set X} :
    IsEThetaOpen A ↔ ∀ x ∈ A, ∃ U : Set X, IsERegular U ∧ x ∈ U ∧ U ⊆ A := by
  rw [isEThetaOpen_iff, isEThetaClosed_iff_subset, eThetaClosure_compl, compl_subset_comm,
    compl_compl]
  simp only [subset_def, mem_eThetaInterior_iff_exists_isERegular]

/-- Characterization of $e$-$\theta$-open sets as fixed points of `eThetaInterior`. -/
theorem isEThetaOpen_iff_eThetaInterior_eq {A : Set X} :
    IsEThetaOpen A ↔ eThetaInterior A = A := by
  rw [isEThetaOpen_iff, isEThetaClosed_iff, eThetaClosure_compl, compl_inj_iff]

/-- Every $e$-regular set is $e$-$\theta$-open (`sample-BSPM.tex:48`). -/
theorem IsERegular.isEThetaOpen {A : Set X} (hA : IsERegular A) : IsEThetaOpen A :=
  isEThetaOpen_iff_forall_exists_isERegular.mpr fun _ hx ↦ ⟨A, hA, hx, Subset.rfl⟩

/-- Every $e$-regular set is $e$-$\theta$-closed. -/
theorem IsERegular.isEThetaClosed {A : Set X} (hA : IsERegular A) : IsEThetaClosed A :=
  isEThetaOpen_compl_iff.mp hA.compl.isEThetaOpen

/-- Every $e$-$\theta$-open set is $e$-open (`sample-BSPM.tex:48`). -/
theorem IsEThetaOpen.isEOpen {A : Set X} (hA : IsEThetaOpen A) : IsEOpen A := by
  have hEq : A = ⋃₀ {U : Set X | IsERegular U ∧ U ⊆ A} := by
    ext x
    simp only [mem_sUnion]
    exact ⟨fun hx ↦ by
      obtain ⟨U, hU, hxU, hUA⟩ := isEThetaOpen_iff_forall_exists_isERegular.mp hA x hx
      exact ⟨U, ⟨hU, hUA⟩, hxU⟩,
      fun ⟨U, ⟨_, hUA⟩, hxU⟩ ↦ hUA hxU⟩
  rw [hEq]
  exact IsEOpen.sUnion fun _ hU ↦ hU.1.isEOpen

/-- Every $e$-$\theta$-closed set is $e$-closed. -/
theorem IsEThetaClosed.isEClosed {A : Set X} (hA : IsEThetaClosed A) : IsEClosed A :=
  isEClosed_iff.mpr (isEThetaClosed_compl_iff.mp (by rwa [compl_compl])).isEOpen

/-- For any subset $A \subseteq X$, $e\text{-}\mathrm{int}_\theta(A)$ is $e$-$\theta$-open. -/
theorem isEThetaOpen_eThetaInterior (A : Set X) : IsEThetaOpen (eThetaInterior A) := by
  rw [isEThetaOpen_iff, compl_eThetaInterior]
  exact isEThetaClosed_eThetaClosure Aᶜ

/-- **Lemma 2.1(8)** (`\label{*}`, `sample-BSPM.tex:63`):
$e\text{-}\mathrm{cl}_\theta(A) = \bigcap \{V \mid A \subseteq V \wedge V \in eR(X)\} =
\bigcap \{V \mid A \subseteq V \wedge V \in e\theta C(X)\}$. -/
theorem eThetaClosure_eq_sInter_isERegular (A : Set X) :
    eThetaClosure A = ⋂₀ {V : Set X | A ⊆ V ∧ IsERegular V} := by
  ext x
  simp only [mem_eThetaClosure_iff_forall_isERegular, mem_sInter]
  constructor
  · rintro hx V ⟨hAV, hV⟩
    by_contra hxV
    obtain ⟨z, hzA, hzVc⟩ := hx Vᶜ hV.compl hxV
    exact hzVc (hAV hzA)
  · intro h U hU hxU
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hAUc : A ⊆ Uᶜ :=
      subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr hne)
    exact h Uᶜ ⟨hAUc, hU.compl⟩ hxU

/-- Second equality of **Lemma 2.1(8)** (`\label{*}`, `sample-BSPM.tex:63`). -/
theorem eThetaClosure_eq_sInter_isEThetaClosed (A : Set X) :
    eThetaClosure A = ⋂₀ {V : Set X | A ⊆ V ∧ IsEThetaClosed V} := by
  apply Subset.antisymm
  · refine subset_sInter fun V ⟨hAV, hV⟩ ↦ ?_
    rw [← hV.eThetaClosure_eq]
    exact eThetaClosure_mono hAV
  · exact sInter_subset_of_mem ⟨subset_eThetaClosure A, isEThetaClosed_eThetaClosure A⟩

/-- Combined statement of **Lemma 2.1(8)** (`\label{*}`, `sample-BSPM.tex:63`). -/
theorem eThetaClosure_eq_sInter_isERegular_and_isEThetaClosed (A : Set X) :
    eThetaClosure A = ⋂₀ {V : Set X | A ⊆ V ∧ IsERegular V} ∧
      ⋂₀ {V : Set X | A ⊆ V ∧ IsERegular V} = ⋂₀ {V : Set X | A ⊆ V ∧ IsEThetaClosed V} :=
  ⟨eThetaClosure_eq_sInter_isERegular A,
    (eThetaClosure_eq_sInter_isERegular A).symm.trans (eThetaClosure_eq_sInter_isEThetaClosed A)⟩

/-- **Lemma 2.1(10)** (`\label{*}`, `sample-BSPM.tex:65`):
Any intersection of $e$-$\theta$-closed sets is $e$-$\theta$-closed, and any union of
$e$-$\theta$-open sets is $e$-$\theta$-open. -/
theorem isEThetaClosed_sInter {S : Set (Set X)} (hS : ∀ F ∈ S, IsEThetaClosed F) :
    IsEThetaClosed (⋂₀ S) := by
  rw [isEThetaClosed_iff_subset]
  refine subset_sInter fun F hFS ↦ ?_
  rw [← (hS F hFS).eThetaClosure_eq]
  exact eThetaClosure_mono (sInter_subset_of_mem hFS)

/-- Second part of **Lemma 2.1(10)** (`\label{*}`, `sample-BSPM.tex:65`):
Any union of $e$-$\theta$-open sets is $e$-$\theta$-open. -/
theorem isEThetaOpen_sUnion {S : Set (Set X)} (hS : ∀ U ∈ S, IsEThetaOpen U) :
    IsEThetaOpen (⋃₀ S) := by
  rw [isEThetaOpen_iff, compl_sUnion]
  exact isEThetaClosed_sInter fun _ ⟨U, hUS, hEq⟩ ↦ hEq ▸ isEThetaOpen_iff.mp (hS U hUS)

/-! ### Section 2: Lemma 2.2 and Lemma 3.1 -/

/-- **Lemma 2.2** (`\label{bsa}`, `sample-BSPM.tex:68-70`):
Let $A$ be a subset of a space $X$. If $A$ is an open set in $X$, then
$\mathrm{cl}(A) = \mathrm{cl}_\theta(A)$. -/
theorem IsOpen.closure_eq_thetaClosure {A : Set X} (hA : IsOpen A) :
    closure A = thetaClosure A := by
  apply Subset.antisymm (closure_subset_thetaClosure A)
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨z, hzclU, hzA⟩ := mem_thetaClosure_iff.mp hx U hU hxU
  rw [mem_closure_iff] at hzclU
  rw [inter_comm]
  exact hzclU A hA hzA

/-- **Lemma 3.1** (`\label{5}`, `sample-BSPM.tex:396-398`):
Let $X$ be a topological space and $A, B \subseteq X$. If $A \in aO(X)$ and $B \in eO(X)$, then
$A \cap B \in eO(X)$. -/
theorem isEOpen_inter_of_isAOpen_isEOpen {A B : Set X} (hA : IsAOpen A) (hB : IsEOpen B) :
    IsEOpen (A ∩ B) :=
  hA.inter_isEOpen hB

end Papers.arxiv_2405_09294
