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
# $e^*$-$\theta$-kernels, slightly $e^*$-$\theta$-$R_0$ spaces, and $\theta$-$S$-$e^*$-continuity

This module formalizes Section 5 (`Further properties`, `main.tex:592-931`) of D. Akalın and
M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics* (`arXiv:2403.01604`), under standard Lean
axioms.

## Main declarations and correspondence with the source paper

- `eStarThetaKer` (Definition 5.1): the $e^*$-$\theta$-kernel of a subset.
- `IsSlightlyEStarThetaR0` (Definition 5.4): slightly $e^*$-$\theta$-$R_0$ spaces.
- `eStarThetaKer_eq_setOf_inter_nonempty` (Theorem 5.7): characterization of $e^*$-$\theta$-kernels
  via $e^*$-$\theta$-closures of singletons.
- `isSlightlyEStarThetaR0_iff_forall_eStarThetaKer_ne_univ` (Theorem 5.8): kernel characterization
  of slightly $e^*$-$\theta$-$R_0$ spaces.
- `isSlightlyEStarThetaR0_prod` (Theorem 5.9): product permanence for slightly
  $e^*$-$\theta$-$R_0$ spaces.
- `IsSContinuous`, `IsThetaSEStarContinuous`, `IsSEStarContinuous` (Definition 5.10): $S$-,
  $\theta$-$S$-$e^*$-, and $S$-$e^*$-continuous functions.
- `IsEStarOpenMap` (Definition 5.11): $e^*$-open functions.
- `IsThetaSEStarContinuous.isSEStarContinuous`, `IsSContinuous.isSEStarContinuous` (Remark 5.12):
  implications among the three continuity notions.
- `isThetaSEStarContinuous_of_isSEStarContinuous_of_isEStarOpenMap` (Theorem 5.15):
  $S$-$e^*$-continuous $e^*$-open maps are $\theta$-$S$-$e^*$-continuous.
- `HasStronglyEStarThetaClosedGraph` (Definition 5.16) and `hasStronglyEStarThetaClosedGraph_iff`
  (Lemma 5.17): strongly $e^*$-$\theta$-closed graphs and their image characterization.
- `IsEStarT1` (Definition 5.18): $e^*$-$T_1$ spaces.
- `hasStronglyEStarThetaClosedGraph_of_isThetaSEStarContinuous` (Theorem 5.19):
  $\theta$-$S$-$e^*$-continuous weakly $e^*$-irresolute maps into $e^*$-$T_1$ spaces have strongly
  $e^*$-$\theta$-closed graphs.
- `isThetaSEStarContinuous_iff_forall_isEStarClosed` (Theorem 5.20) and
  `isThetaSEStarContinuous_iff_eStarThetaClosure_image_eStarClosure` (Corollary 5.21):
  characterizations of $\theta$-$S$-$e^*$-continuity for weakly $e^*$-irresolute maps.
- `isThetaSEStarContinuous_comp` (Theorem 5.22),
  `isThetaSEStarContinuous_of_comp_isOpenMap_surjective` (Theorem 5.23), and
  `isThetaSEStarContinuous_restrict` (Theorem 5.24): composition and restriction properties.
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section KernelAndSlightlyR0

/-- A topological space $X$ is **slightly $e^*$-$\theta$-$R_0$** if the intersection of all
$e^*$-$\theta$-closures of singletons in $X$ is empty. -/
def IsSlightlyEStarThetaR0 (X : Type*) [TopologicalSpace X] : Prop :=
  (⋂ x : X, eStarThetaClosure ({x} : Set X)) = ∅

/-- Explicit equational unfolding of `IsSlightlyEStarThetaR0`. -/
lemma isSlightlyEStarThetaR0_def (X : Type*) [TopologicalSpace X] :
    IsSlightlyEStarThetaR0 X = ((⋂ x : X, eStarThetaClosure ({x} : Set X)) = ∅) := by
  rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of `IsSlightlyEStarThetaR0`. -/
@[simp]
lemma isSlightlyEStarThetaR0_iff :
    IsSlightlyEStarThetaR0 X ↔ (⋂ x : X, eStarThetaClosure ({x} : Set X)) = ∅ := by
  rfl

/-- Set-theoretic intersection form of `IsSlightlyEStarThetaR0`. -/
theorem isSlightlyEStarThetaR0_iff_sInter :
    IsSlightlyEStarThetaR0 X ↔
      ⋂₀ {S : Set X | ∃ x : X, S = eStarThetaClosure ({x} : Set X)} = ∅ := by
  rw [isSlightlyEStarThetaR0_iff]
  have hEq :
      ⋂₀ {S : Set X | ∃ x : X, S = eStarThetaClosure ({x} : Set X)} =
        ⋂ x : X, eStarThetaClosure ({x} : Set X) := by
    ext y
    simp only [mem_sInter, mem_ofPred_eq, forall_exists_index, forall_eq_apply_imp_iff, mem_iInter]
  rw [hEq]

/-- The **$e^*$-$\theta$-kernel** of a subset $A \subseteq X$ is the intersection of all
$e^*$-$\theta$-open supersets of $A$. -/
def eStarThetaKer (A : Set X) : Set X :=
  ⋂₀ {U : Set X | IsEStarThetaOpen U ∧ A ⊆ U}

/-- Explicit equational unfolding of `eStarThetaKer`. -/
lemma eStarThetaKer_def (A : Set X) :
    eStarThetaKer A = ⋂₀ {U : Set X | IsEStarThetaOpen U ∧ A ⊆ U} := by
  rfl

/-- Membership characterization of `eStarThetaKer`. -/
@[simp]
lemma mem_eStarThetaKer_iff {x : X} {A : Set X} :
    x ∈ eStarThetaKer A ↔ ∀ U : Set X, IsEStarThetaOpen U → A ⊆ U → x ∈ U := by
  simp only [eStarThetaKer_def, mem_sInter, mem_ofPred_eq, and_imp]

/-- Every subset is contained in its $e^*$-$\theta$-kernel. -/
theorem subset_eStarThetaKer {A : Set X} : A ⊆ eStarThetaKer A :=
  fun _ hx ↦ mem_eStarThetaKer_iff.mpr fun _ _ hAU ↦ hAU hx

/-- The $e^*$-$\theta$-kernel of $A$ consists of all points whose singleton $e^*$-$\theta$-closure
meets $A$. -/
theorem eStarThetaKer_eq_setOf_inter_nonempty (A : Set X) :
    eStarThetaKer A = {x : X | (eStarThetaClosure ({x} : Set X) ∩ A).Nonempty} := by
  ext x
  rw [mem_eStarThetaKer_iff, mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hne
    have hAU : A ⊆ (eStarThetaClosure ({x} : Set X))ᶜ := fun a ha hmem ↦ hne ⟨a, hmem, ha⟩
    have hU : IsEStarThetaOpen (eStarThetaClosure ({x} : Set X))ᶜ :=
      isEStarThetaOpen_compl_iff.mpr (isEStarThetaClosed_eStarThetaClosure ({x} : Set X))
    exact hx _ hU hAU (subset_eStarThetaClosure (mem_singleton x))
  · rintro ⟨y, hycl, hyA⟩ U hU hAU
    by_contra hxU
    have hxUc : ({x} : Set X) ⊆ Uᶜ := singleton_subset_iff.mpr hxU
    have hUc : IsEStarThetaClosed Uᶜ := isEStarThetaOpen_iff.mp hU
    have hcl : eStarThetaClosure ({x} : Set X) ⊆ Uᶜ :=
      (eStarThetaClosure_mono hxUc).trans (isEStarThetaClosed_iff.mp hUc).symm.subset
    exact hcl hycl (hAU hyA)

/-- A topological space $X$ is slightly $e^*$-$\theta$-$R_0$ if and only if no singleton has
$e^*$-$\theta$-kernel equal to the whole space. -/
theorem isSlightlyEStarThetaR0_iff_forall_eStarThetaKer_ne_univ :
    IsSlightlyEStarThetaR0 X ↔ ∀ x : X, eStarThetaKer ({x} : Set X) ≠ Set.univ := by
  rw [isSlightlyEStarThetaR0_iff]
  constructor
  · intro hR0 y hy
    have hmem : y ∈ ⋂ x : X, eStarThetaClosure ({x} : Set X) := by
      refine mem_iInter.mpr fun x ↦ ?_
      have hx : x ∈ eStarThetaKer ({y} : Set X) := hy.symm ▸ mem_univ x
      rw [eStarThetaKer_eq_setOf_inter_nonempty] at hx
      obtain ⟨z, hzcl, hzy⟩ := hx
      exact (mem_singleton_iff.mp hzy) ▸ hzcl
    rw [hR0] at hmem
    exact hmem
  · intro hker
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hy
    apply hker y
    ext x
    simp only [mem_univ, iff_true]
    rw [eStarThetaKer_eq_setOf_inter_nonempty, mem_ofPred_eq]
    exact ⟨y, hy x, mem_singleton y⟩

private lemma deltaClosure_prod_univ (U : Set X) :
    deltaClosure (U ×ˢ (Set.univ : Set Y)) = deltaClosure U ×ˢ (Set.univ : Set Y) := by
  ext ⟨x, y⟩
  simp only [mem_deltaClosure_iff_forall_isRegularOpen, mem_prod, mem_univ, and_true]
  constructor
  · intro h V hV hxV
    obtain ⟨⟨a, b⟩, ⟨haV, _⟩, ⟨haU, _⟩⟩ :=
      h (V ×ˢ Set.univ) (hV.prod isRegularOpen_univ) ⟨hxV, trivial⟩
    exact ⟨a, haV, haU⟩
  · intro h W hW hxyW
    obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hsub⟩ := isOpen_prod_iff.mp hW.isOpen x y hxyW
    have hR₁ : IsRegularOpen (interior (closure V₁)) := isRegularOpen_interior_closure V₁
    have hxR₁ : x ∈ interior (closure V₁) := interior_maximal subset_closure hV₁ hxV₁
    have hyR₂ : y ∈ interior (closure V₂) := interior_maximal subset_closure hV₂ hyV₂
    have hprod_sub : interior (closure V₁) ×ˢ interior (closure V₂) ⊆ W := by
      calc
        interior (closure V₁) ×ˢ interior (closure V₂) =
            interior (closure V₁ ×ˢ closure V₂) := by rw [interior_prod_eq]
        _ = interior (closure (V₁ ×ˢ V₂)) := by rw [closure_prod_eq]
        _ ⊆ interior (closure W) := interior_mono (closure_mono hsub)
        _ = W := hW.interior_closure
    obtain ⟨a, haR₁, haU⟩ := h _ hR₁ hxR₁
    exact ⟨(a, y), hprod_sub ⟨haR₁, hyR₂⟩, ⟨haU, trivial⟩⟩

private lemma isEStarOpen_prod_univ {U : Set X} (hU : IsEStarOpen U) :
    IsEStarOpen (U ×ˢ (Set.univ : Set Y)) := by
  rw [isEStarOpen_iff] at hU ⊢
  rw [deltaClosure_prod_univ, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  exact prod_mono hU Subset.rfl

private lemma isEStarClosed_prod_univ {F : Set X} (hF : IsEStarClosed F) :
    IsEStarClosed (F ×ˢ (Set.univ : Set Y)) := by
  rw [isEStarClosed_iff] at hF ⊢
  have hcompl : (F ×ˢ (Set.univ : Set Y))ᶜ = Fᶜ ×ˢ (Set.univ : Set Y) := by
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_prod, mem_univ, and_true]
  rw [hcompl]
  exact isEStarOpen_prod_univ hF

private lemma isEStarRegular_prod_univ {R : Set X} (hR : IsEStarRegular R) :
    IsEStarRegular (R ×ˢ (Set.univ : Set Y)) :=
  isEStarRegular_iff.mpr
    ⟨isEStarOpen_prod_univ (isEStarRegular_iff.mp hR).1,
      isEStarClosed_prod_univ (isEStarRegular_iff.mp hR).2⟩

private lemma eStarThetaClosure_singleton_prod_subset (x : X) (y : Y) :
    eStarThetaClosure ({(x, y)} : Set (X × Y)) ⊆
      eStarThetaClosure ({x} : Set X) ×ˢ (Set.univ : Set Y) := by
  rintro ⟨a, b⟩ hab
  refine ⟨?_, trivial⟩
  rw [mem_eStarThetaClosure_iff_forall_isEStarRegular] at hab ⊢
  intro R hR haR
  obtain ⟨p, hpR, hpxy⟩ := hab (R ×ˢ Set.univ) (isEStarRegular_prod_univ hR) ⟨haR, trivial⟩
  have hp : p = (x, y) := mem_singleton_iff.mp hpxy
  rw [hp] at hpR
  exact ⟨x, hpR.1, mem_singleton x⟩

/-- If $X$ is slightly $e^*$-$\theta$-$R_0$, then the product space $X \times Y$ is slightly
$e^*$-$\theta$-$R_0$ for any topological space $Y$. -/
theorem isSlightlyEStarThetaR0_prod (hX : IsSlightlyEStarThetaR0 X) :
    IsSlightlyEStarThetaR0 (X × Y) := by
  rw [isSlightlyEStarThetaR0_iff] at hX ⊢
  ext ⟨a, b⟩
  simp only [mem_iInter, mem_empty_iff_false, iff_false]
  intro hab
  have ha : a ∈ ⋂ x : X, eStarThetaClosure ({x} : Set X) :=
    mem_iInter.mpr fun x ↦ (eStarThetaClosure_singleton_prod_subset x b (hab (x, b))).1
  rw [hX] at ha
  exact ha

end KernelAndSlightlyR0

section ContinuityNotions

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A function $f : X \to Y$ is **$S$-continuous** if for every $x \in X$ and every $e^*$-open set
$V \subseteq Y$ containing $f(x)$, there exists an open neighborhood $U$ of $x$ with
$\mathrm{cl}(f(U)) \subseteq V$. -/
def IsSContinuous (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure (f '' U) ⊆ V

/-- Explicit equational unfolding of `IsSContinuous`. -/
lemma isSContinuous_def (f : X → Y) :
    IsSContinuous f =
      (∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure (f '' U) ⊆ V) := by
  rfl

/-- Characterization of `IsSContinuous`. -/
@[simp]
lemma isSContinuous_iff {f : X → Y} :
    IsSContinuous f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure (f '' U) ⊆ V := by
  rfl

/-- A function $f : X \to Y$ is **$\theta$-$S$-$e^*$-continuous** if for every $x \in X$ and every
$e^*$-open set $V \subseteq Y$ containing $f(x)$, there exists an open neighborhood $U$ of $x$ with
$e^*\text{-}\mathrm{cl}_\theta(f(U)) \subseteq V$. -/
def IsThetaSEStarContinuous (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarThetaClosure (f '' U) ⊆ V

/-- Explicit equational unfolding of `IsThetaSEStarContinuous`. -/
lemma isThetaSEStarContinuous_def (f : X → Y) :
    IsThetaSEStarContinuous f =
      (∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarThetaClosure (f '' U) ⊆ V) := by
  rfl

/-- Characterization of `IsThetaSEStarContinuous`. -/
@[simp]
lemma isThetaSEStarContinuous_iff {f : X → Y} :
    IsThetaSEStarContinuous f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarThetaClosure (f '' U) ⊆ V := by
  rfl

/-- A function $f : X \to Y$ is **$S$-$e^*$-continuous** if for every $x \in X$ and every
$e^*$-open set $V \subseteq Y$ containing $f(x)$, there exists an open neighborhood $U$ of $x$ with
$e^*\text{-}\mathrm{cl}(f(U)) \subseteq V$. -/
def IsSEStarContinuous (f : X → Y) : Prop :=
  ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarClosure (f '' U) ⊆ V

/-- Explicit equational unfolding of `IsSEStarContinuous`. -/
lemma isSEStarContinuous_def (f : X → Y) :
    IsSEStarContinuous f =
      (∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarClosure (f '' U) ⊆ V) := by
  rfl

/-- Characterization of `IsSEStarContinuous`. -/
@[simp]
lemma isSEStarContinuous_iff {f : X → Y} :
    IsSEStarContinuous f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarClosure (f '' U) ⊆ V := by
  rfl

/-- A function $f : X \to Y$ is **$e^*$-open** if it maps every open subset of $X$ to an
$e^*$-open subset of $Y$. -/
def IsEStarOpenMap (f : X → Y) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → IsEStarOpen (f '' U)

/-- Explicit equational unfolding of `IsEStarOpenMap`. -/
lemma isEStarOpenMap_def (f : X → Y) :
    IsEStarOpenMap f = (∀ ⦃U : Set X⦄, IsOpen U → IsEStarOpen (f '' U)) := by
  rfl

/-- Characterization of `IsEStarOpenMap`. -/
@[simp]
lemma isEStarOpenMap_iff {f : X → Y} :
    IsEStarOpenMap f ↔ ∀ ⦃U : Set X⦄, IsOpen U → IsEStarOpen (f '' U) := by
  rfl

/-- Every $\theta$-$S$-$e^*$-continuous function is $S$-$e^*$-continuous. -/
theorem IsThetaSEStarContinuous.isSEStarContinuous {f : X → Y}
    (hf : IsThetaSEStarContinuous f) : IsSEStarContinuous f := fun x V hV hfxV ↦ by
  obtain ⟨U, hU, hxU, hcl⟩ := isThetaSEStarContinuous_iff.mp hf x V hV hfxV
  exact ⟨U, hU, hxU, eStarClosure_subset_eStarThetaClosure.trans hcl⟩

/-- Every $S$-continuous function is $S$-$e^*$-continuous. -/
theorem IsSContinuous.isSEStarContinuous {f : X → Y}
    (hf : IsSContinuous f) : IsSEStarContinuous f := fun x V hV hfxV ↦ by
  obtain ⟨U, hU, hxU, hcl⟩ := isSContinuous_iff.mp hf x V hV hfxV
  exact ⟨U, hU, hxU, eStarClosure_subset_closure.trans hcl⟩

/-- Every $S$-$e^*$-continuous and $e^*$-open function is $\theta$-$S$-$e^*$-continuous. -/
theorem isThetaSEStarContinuous_of_isSEStarContinuous_of_isEStarOpenMap {f : X → Y}
    (hse : IsSEStarContinuous f) (ho : IsEStarOpenMap f) : IsThetaSEStarContinuous f := by
  rw [isThetaSEStarContinuous_iff]
  intro x V hV hfxV
  obtain ⟨U, hU, hxU, hcl⟩ := isSEStarContinuous_iff.mp hse x V hV hfxV
  have hfU : IsEStarOpen (f '' U) := isEStarOpenMap_iff.mp ho hU
  refine ⟨U, hU, hxU, ?_⟩
  rw [← IsEStarOpen.eStarClosure_eq_eStarThetaClosure hfU]
  exact hcl

end ContinuityNotions

section ClosedGraphAndT1

/-- A topological space $X$ is **$e^*$-$T_1$** if for every pair of distinct points $x \neq y$,
there exist $e^*$-open sets $U \ni x$ and $V \ni y$ with $y \notin U$ and $x \notin V$. -/
def IsEStarT1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ y ∉ U) ∧
    (∃ V : Set X, IsEStarOpen V ∧ y ∈ V ∧ x ∉ V)

/-- Explicit equational unfolding of `IsEStarT1`. -/
lemma isEStarT1_def (X : Type*) [TopologicalSpace X] :
    IsEStarT1 X =
      (∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarOpen V ∧ y ∈ V ∧ x ∉ V)) := by
  rfl

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Characterization of `IsEStarT1`. -/
@[simp]
lemma isEStarT1_iff :
    IsEStarT1 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ y ∉ U) ∧
        (∃ V : Set X, IsEStarOpen V ∧ y ∈ V ∧ x ∉ V) := by
  rfl

/-- The graph of $f : X \to Y$ is **strongly $e^*$-$\theta$-closed** if for each point $(x, y)$
outside the graph of $f$, there exist $U \in e^*O(X)$ containing $x$ and $V \in e^*\theta O(Y)$
containing $y$ such that $(e^*\text{-}\mathrm{cl}(U) \times V) \cap G(f) = \emptyset$. -/
def HasStronglyEStarThetaClosedGraph (f : X → Y) : Prop :=
  ∀ (x : X) (y : Y), y ≠ f x →
    ∃ U : Set X, ∃ V : Set Y,
      IsEStarOpen U ∧ x ∈ U ∧ IsEStarThetaOpen V ∧ y ∈ V ∧
        Disjoint (eStarClosure U ×ˢ V) {p : X × Y | p.2 = f p.1}

/-- Explicit equational unfolding of `HasStronglyEStarThetaClosedGraph`. -/
lemma hasStronglyEStarThetaClosedGraph_def (f : X → Y) :
    HasStronglyEStarThetaClosedGraph f =
      (∀ (x : X) (y : Y), y ≠ f x →
        ∃ U : Set X, ∃ V : Set Y,
          IsEStarOpen U ∧ x ∈ U ∧ IsEStarThetaOpen V ∧ y ∈ V ∧
            Disjoint (eStarClosure U ×ˢ V) {p : X × Y | p.2 = f p.1}) := by
  rfl

/-- Image characterization of strongly $e^*$-$\theta$-closed graphs: the graph of $f$ is strongly
$e^*$-$\theta$-closed iff for every $y \neq f(x)$ there exist $U \in e^*O(X)$ with $x \in U$ and
$V \in e^*\theta O(Y)$ with $y \in V$ such that $f(e^*\text{-}\mathrm{cl}(U)) \cap V = \emptyset$.
-/
theorem hasStronglyEStarThetaClosedGraph_iff (f : X → Y) :
    HasStronglyEStarThetaClosedGraph f ↔
      ∀ (x : X) (y : Y), y ≠ f x →
        ∃ U : Set X, ∃ V : Set Y,
          IsEStarOpen U ∧ x ∈ U ∧ IsEStarThetaOpen V ∧ y ∈ V ∧
            Disjoint (f '' eStarClosure U) V := by
  rw [hasStronglyEStarThetaClosedGraph_def]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
    exists_congr fun U ↦ exists_congr fun V ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [Set.disjoint_left] at h ⊢
    rintro _ ⟨a, haU, rfl⟩ hfaV
    have hp : (a, f a) ∈ eStarClosure U ×ˢ V := ⟨haU, hfaV⟩
    exact h hp (mem_ofPred_eq.mpr rfl)
  · intro h
    rw [Set.disjoint_left] at h ⊢
    rintro ⟨a, b⟩ ⟨haU, hbV⟩ hba
    have hfa : b ∈ f '' eStarClosure U := ⟨a, haU, (mem_ofPred_eq.mp hba).symm⟩
    exact h hfa hbV

private lemma image_eStarClosure_subset_of_isWeaklyEStarIrresolute {f : X → Y}
    (hw : IsWeaklyEStarIrresolute f) :
    ∀ A : Set X, f '' eStarClosure A ⊆ eStarThetaClosure (f '' A) :=
  ((isWeaklyEStarIrresolute_tfae f).out 1 2).mp hw

/-- A $\theta$-$S$-$e^*$-continuous and weakly $e^*$-irresolute function into an $e^*$-$T_1$ space
has a strongly $e^*$-$\theta$-closed graph. -/
theorem hasStronglyEStarThetaClosedGraph_of_isThetaSEStarContinuous {f : X → Y}
    (ht : IsThetaSEStarContinuous f) (hw : IsWeaklyEStarIrresolute f) (hY : IsEStarT1 Y) :
    HasStronglyEStarThetaClosedGraph f := by
  rw [hasStronglyEStarThetaClosedGraph_iff]
  intro x y hy
  obtain ⟨⟨V, hV, hfxV, hyV⟩, _⟩ := isEStarT1_iff.mp hY hy.symm
  obtain ⟨U, hU, hxU, hclU⟩ := isThetaSEStarContinuous_iff.mp ht x V hV hfxV
  have hycl : y ∉ eStarThetaClosure (f '' U) := fun hc ↦ hyV (hclU hc)
  have himg : f '' eStarClosure U ⊆ eStarThetaClosure (f '' U) :=
    image_eStarClosure_subset_of_isWeaklyEStarIrresolute hw U
  refine ⟨U, (eStarThetaClosure (f '' U))ᶜ, hU.isEStarOpen, hxU,
    isEStarThetaOpen_compl_iff.mpr (isEStarThetaClosed_eStarThetaClosure (f '' U)), hycl, ?_⟩
  exact disjoint_compl_right.mono_left himg

/-- For a weakly $e^*$-irresolute function $f : X \to Y$, $\theta$-$S$-$e^*$-continuity is
equivalent to separating each point $x$ from every $e^*$-closed set $F \not\ni f(x)$ by an open
neighborhood $U$ of $x$ and an $e^*$-$\theta$-open superset $V$ of $F$ with
$f(e^*\text{-}\mathrm{cl}(U)) \cap V = \emptyset$. -/
theorem isThetaSEStarContinuous_iff_forall_isEStarClosed {f : X → Y}
    (hw : IsWeaklyEStarIrresolute f) :
    IsThetaSEStarContinuous f ↔
      ∀ (x : X) (F : Set Y), IsEStarClosed F → f x ∉ F →
        ∃ U : Set X, ∃ V : Set Y,
          IsOpen U ∧ x ∈ U ∧ IsEStarThetaOpen V ∧ F ⊆ V ∧
            Disjoint (f '' eStarClosure U) V := by
  constructor
  · intro ht x F hF hfxF
    have hFc : IsEStarOpen Fᶜ := isEStarOpen_compl_iff.mpr hF
    obtain ⟨U, hU, hxU, hcl⟩ := isThetaSEStarContinuous_iff.mp ht x Fᶜ hFc hfxF
    have himg : f '' eStarClosure U ⊆ eStarThetaClosure (f '' U) :=
      image_eStarClosure_subset_of_isWeaklyEStarIrresolute hw U
    refine ⟨U, (eStarThetaClosure (f '' U))ᶜ, hU, hxU,
      isEStarThetaOpen_compl_iff.mpr (isEStarThetaClosed_eStarThetaClosure (f '' U)),
      subset_compl_comm.mp hcl, disjoint_compl_right.mono_left himg⟩
  · intro h
    rw [isThetaSEStarContinuous_iff]
    intro x V hV hfxV
    have hVc : IsEStarClosed Vᶜ := isEStarClosed_compl_iff.mpr hV
    obtain ⟨U, W, hU, hxU, hW, hVcW, hdisj⟩ := h x Vᶜ hVc (not_not.mpr hfxV)
    have hfU_sub : f '' U ⊆ Wᶜ :=
      (image_mono subset_eStarClosure).trans hdisj.subset_compl_right
    have hWc_closed : IsEStarThetaClosed Wᶜ := isEStarThetaOpen_iff.mp hW
    have hcl_sub : eStarThetaClosure (f '' U) ⊆ V :=
      (eStarThetaClosure_mono hfU_sub).trans
        ((isEStarThetaClosed_iff.mp hWc_closed).symm.subset.trans (compl_subset_comm.mp hVcW))
    exact ⟨U, hU, hxU, hcl_sub⟩

/-- For a weakly $e^*$-irresolute function $f : X \to Y$, $\theta$-$S$-$e^*$-continuity is
equivalent to requiring $e^*\text{-}\mathrm{cl}_\theta(f(e^*\text{-}\mathrm{cl}(U))) \subseteq V$
for an open neighborhood $U$ of $x$ whenever $V \in e^*O(Y)$ contains $f(x)$. -/
theorem isThetaSEStarContinuous_iff_eStarThetaClosure_image_eStarClosure {f : X → Y}
    (hw : IsWeaklyEStarIrresolute f) :
    IsThetaSEStarContinuous f ↔
      ∀ (x : X) (V : Set Y), IsEStarOpen V → f x ∈ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ eStarThetaClosure (f '' eStarClosure U) ⊆ V := by
  constructor
  · intro ht x V hV hfxV
    obtain ⟨U, hU, hxU, hcl⟩ := isThetaSEStarContinuous_iff.mp ht x V hV hfxV
    have himg : f '' eStarClosure U ⊆ eStarThetaClosure (f '' U) :=
      image_eStarClosure_subset_of_isWeaklyEStarIrresolute hw U
    refine ⟨U, hU, hxU, ?_⟩
    calc
      eStarThetaClosure (f '' eStarClosure U) ⊆
          eStarThetaClosure (eStarThetaClosure (f '' U)) := eStarThetaClosure_mono himg
      _ = eStarThetaClosure (f '' U) := eStarThetaClosure_idem (f '' U)
      _ ⊆ V := hcl
  · intro h
    rw [isThetaSEStarContinuous_iff]
    intro x V hV hfxV
    obtain ⟨U, hU, hxU, hcl⟩ := h x V hV hfxV
    exact ⟨U, hU, hxU, (eStarThetaClosure_mono (image_mono subset_eStarClosure)).trans hcl⟩

/-- The composition $g \circ f$ of a continuous function $f$ with a $\theta$-$S$-$e^*$-continuous
function $g$ is $\theta$-$S$-$e^*$-continuous. -/
theorem isThetaSEStarContinuous_comp {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : IsThetaSEStarContinuous g) :
    IsThetaSEStarContinuous (g ∘ f) := by
  rw [isThetaSEStarContinuous_iff]
  intro x W hW hgfxW
  obtain ⟨V, hV, hfxV, hcl⟩ := isThetaSEStarContinuous_iff.mp hg (f x) W hW hgfxW
  refine ⟨f ⁻¹' V, hV.preimage hf, hfxV, ?_⟩
  have hsub : (g ∘ f) '' (f ⁻¹' V) ⊆ g '' V := by
    rw [image_comp]
    exact image_mono (image_preimage_subset f V)
  exact (eStarThetaClosure_mono hsub).trans hcl

/-- If $g \circ f$ is $\theta$-$S$-$e^*$-continuous and $f$ is an open surjection, then $g$ is
$\theta$-$S$-$e^*$-continuous. -/
theorem isThetaSEStarContinuous_of_comp_isOpenMap_surjective {f : X → Y} {g : Y → Z}
    (hgf : IsThetaSEStarContinuous (g ∘ f)) (ho : IsOpenMap f) (hs : Function.Surjective f) :
    IsThetaSEStarContinuous g := by
  rw [isThetaSEStarContinuous_iff]
  intro y W hW hgyW
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨U, hU, hxU, hcl⟩ := isThetaSEStarContinuous_iff.mp hgf x W hW hgyW
  refine ⟨f '' U, ho U hU, ⟨x, hxU, rfl⟩, ?_⟩
  rwa [← image_comp]

/-- The restriction of a $\theta$-$S$-$e^*$-continuous function to any subspace is
$\theta$-$S$-$e^*$-continuous. -/
theorem isThetaSEStarContinuous_restrict {f : X → Y}
    (hf : IsThetaSEStarContinuous f) (A : Set X) :
    IsThetaSEStarContinuous (A.domRestrict f) := by
  have hEq : A.domRestrict f = f ∘ Subtype.val := by
    ext x
    rfl
  rw [hEq]
  exact isThetaSEStarContinuous_comp continuous_subtype_val hf

end ClosedGraphAndT1

end Papers.arxiv_2403_01604
