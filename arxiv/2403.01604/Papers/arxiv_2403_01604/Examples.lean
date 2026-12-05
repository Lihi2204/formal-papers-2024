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

public import Papers.arxiv_2403_01604.EStarR1
public import Papers.arxiv_2403_01604.SeparationAxioms

/-!
# Examples and Counterexamples

This module formalizes all six finite-space examples and their accompanying separation remarks
from D. Akalın and M. Özkoç, *On $e^*$-$\theta$-$D$-sets and Related Topics*
(`arXiv:2403.01604`), under standard Lean axioms:

- **Remark 2.11 & Example 2.12** (`main.tex:161-167`): a 3-point space (`example2_12Topology` on
  `Fin 3`) where `{0}` and `{1}` are $e^*$-$\theta$-closed but `{0, 1}` is not.
- **Remark 4.2 & Example 4.3** (`main.tex:261-267`): a 4-point space (`example4_3Topology` on
  `Fin 4`) with $e^*\theta O(X) = 2^X \setminus \{\{1\}\}$ and
  $e^*\theta D(X) = 2^X \setminus \{X\}$, showing that `{1}` is an $e^*$-$\theta$-$D$-set that is
  not $e^*$-$\theta$-open.
- **Remark 5.2 & Example 5.3** (`main.tex:598-603`): a 4-point chain space (`example5_3Topology`
  on `Fin 4`) where $e^*\text{-}\mathrm{ker}_\theta(\{0, 1\}) = \{0, 1\} \neq X =
  \beta\text{-}\mathrm{ker}_\theta(\{0, 1\})$.
- **Remark 5.5 & Example 5.6** (`main.tex:607-615`): the same space `example5_3Topology` is
  slightly $e^*$-$\theta$-$R_0$ but not slightly $\beta$-$\theta$-$R_0$.
- **Example 5.13** (`main.tex:722-726`): the constant map `fun _ ↦ 2` on `example4_3Topology` is
  $S$-$e^*$-continuous but not $S$-continuous.
- **Remark 6.2 & Example 6.3** (`main.tex:937-943`): `example4_3Topology` is $e^*$-$R_1$ but not
  $\beta$-$R_1$.
-/

public section

namespace Papers.arxiv_2403_01604

open Set TopologicalSpace

section BetaNotions

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is **$\beta$-regular** ($A \in \beta R(X)$) if it is both
$\beta$-open and $\beta$-closed. -/
def IsBetaRegular (A : Set X) : Prop :=
  IsBetaOpen A ∧ IsBetaClosed A

/-- Explicit equational unfolding of `IsBetaRegular`. -/
lemma isBetaRegular_def (A : Set X) :
    IsBetaRegular A = (IsBetaOpen A ∧ IsBetaClosed A) := by
  rfl

/-- Characterization of `IsBetaRegular`. -/
@[simp]
lemma isBetaRegular_iff {A : Set X} :
    IsBetaRegular A ↔ IsBetaOpen A ∧ IsBetaClosed A := by
  rfl

/-- The **$\beta$-$\theta$-closure** $\beta\text{-}\mathrm{cl}_\theta(A)$ consists of all
$x \in X$ such that $\beta\text{-}\mathrm{cl}(U) \cap A \neq \emptyset$ for every $\beta$-open
set $U$ containing $x$. -/
def betaThetaClosure (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsBetaOpen U → x ∈ U → (betaClosure U ∩ A).Nonempty}

/-- Explicit equational unfolding of `betaThetaClosure`. -/
lemma betaThetaClosure_def (A : Set X) :
    betaThetaClosure A =
      {x : X | ∀ U : Set X, IsBetaOpen U → x ∈ U → (betaClosure U ∩ A).Nonempty} := by
  rfl

/-- Membership characterization of `betaThetaClosure`. -/
@[simp]
lemma mem_betaThetaClosure_iff {x : X} {A : Set X} :
    x ∈ betaThetaClosure A ↔
      ∀ U : Set X, IsBetaOpen U → x ∈ U → (betaClosure U ∩ A).Nonempty := by
  rfl

/-- A subset $A \subseteq X$ is **$\beta$-$\theta$-closed** if
$A = \beta\text{-}\mathrm{cl}_\theta(A)$. -/
def IsBetaThetaClosed (A : Set X) : Prop :=
  A = betaThetaClosure A

/-- Explicit equational unfolding of `IsBetaThetaClosed`. -/
lemma isBetaThetaClosed_def (A : Set X) :
    IsBetaThetaClosed A = (A = betaThetaClosure A) := by
  rfl

/-- Characterization of `IsBetaThetaClosed`. -/
@[simp]
lemma isBetaThetaClosed_iff {A : Set X} :
    IsBetaThetaClosed A ↔ A = betaThetaClosure A := by
  rfl

/-- A subset $A \subseteq X$ is **$\beta$-$\theta$-open** if its complement is
$\beta$-$\theta$-closed. -/
def IsBetaThetaOpen (A : Set X) : Prop :=
  IsBetaThetaClosed Aᶜ

/-- Explicit equational unfolding of `IsBetaThetaOpen`. -/
lemma isBetaThetaOpen_def (A : Set X) :
    IsBetaThetaOpen A = IsBetaThetaClosed Aᶜ := by
  rfl

/-- Characterization of `IsBetaThetaOpen`. -/
@[simp]
lemma isBetaThetaOpen_iff {A : Set X} :
    IsBetaThetaOpen A ↔ IsBetaThetaClosed Aᶜ := by
  rfl

/-- The **$\beta$-$\theta$-kernel** $\beta\text{-}\mathrm{ker}_\theta(A)$ is the intersection of
all $\beta$-$\theta$-open supersets of $A$. -/
def betaThetaKer (A : Set X) : Set X :=
  ⋂₀ {U : Set X | IsBetaThetaOpen U ∧ A ⊆ U}

/-- Explicit equational unfolding of `betaThetaKer`. -/
lemma betaThetaKer_def (A : Set X) :
    betaThetaKer A = ⋂₀ {U : Set X | IsBetaThetaOpen U ∧ A ⊆ U} := by
  rfl

/-- Membership characterization of `betaThetaKer`. -/
@[simp]
lemma mem_betaThetaKer_iff {x : X} {A : Set X} :
    x ∈ betaThetaKer A ↔ ∀ U : Set X, IsBetaThetaOpen U → A ⊆ U → x ∈ U := by
  simp only [betaThetaKer_def, mem_sInter, mem_ofPred_eq, and_imp]

end BetaNotions

section BetaSpaces

/-- A topological space $X$ is **slightly $\beta$-$\theta$-$R_0$** if the intersection of all
$\beta$-$\theta$-closures of singletons in $X$ is empty. -/
def IsSlightlyBetaThetaR0 (X : Type*) [TopologicalSpace X] : Prop :=
  (⋂ x : X, betaThetaClosure ({x} : Set X)) = ∅

/-- Explicit equational unfolding of `IsSlightlyBetaThetaR0`. -/
lemma isSlightlyBetaThetaR0_def (X : Type*) [TopologicalSpace X] :
    IsSlightlyBetaThetaR0 X = ((⋂ x : X, betaThetaClosure ({x} : Set X)) = ∅) := by
  rfl

/-- A topological space $X$ is **$\beta$-$R_1$** if whenever two points $x, y \in X$ have distinct
singleton $\beta$-closures, their singleton $\beta$-closures can be separated by disjoint
$\beta$-open sets. -/
def IsBetaR1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, betaClosure ({x} : Set X) ≠ betaClosure ({y} : Set X) →
    ∃ U V : Set X,
      IsBetaOpen U ∧ IsBetaOpen V ∧ Disjoint U V ∧
        betaClosure ({x} : Set X) ⊆ U ∧ betaClosure ({y} : Set X) ⊆ V

/-- Explicit equational unfolding of `IsBetaR1`. -/
lemma isBetaR1_def (X : Type*) [TopologicalSpace X] :
    IsBetaR1 X =
      (∀ x y : X, betaClosure ({x} : Set X) ≠ betaClosure ({y} : Set X) →
        ∃ U V : Set X,
          IsBetaOpen U ∧ IsBetaOpen V ∧ Disjoint U V ∧
            betaClosure ({x} : Set X) ⊆ U ∧ betaClosure ({y} : Set X) ⊆ V) := by
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of `IsSlightlyBetaThetaR0`. -/
@[simp]
lemma isSlightlyBetaThetaR0_iff :
    IsSlightlyBetaThetaR0 X ↔ (⋂ x : X, betaThetaClosure ({x} : Set X)) = ∅ := by
  rfl

/-- Characterization of `IsBetaR1`. -/
@[simp]
lemma isBetaR1_iff :
    IsBetaR1 X ↔
      ∀ x y : X, betaClosure ({x} : Set X) ≠ betaClosure ({y} : Set X) →
        ∃ U V : Set X,
          IsBetaOpen U ∧ IsBetaOpen V ∧ Disjoint U V ∧
            betaClosure ({x} : Set X) ⊆ U ∧ betaClosure ({y} : Set X) ⊆ V := by
  rfl

end BetaSpaces

section Example2_12

/-- The 3-point topology of Example 2.12 (`main.tex:165-167`) on `Fin 3` (`0, 1, 2` corresponding
to `1, 2, 3`): its open sets are `∅`, `{0}`, `{1}`, `{0, 1}`, and `Set.univ`. -/
@[instance_reducible]
def example2_12Topology : TopologicalSpace (Fin 3) where
  IsOpen U := (2 : Fin 3) ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter U V hU hV h := by rw [hU h.1, hV h.2, inter_univ]
  isOpen_sUnion S hS h := by
    obtain ⟨U, hUS, h2U⟩ := h
    exact eq_univ_of_subset (subset_sUnion_of_mem hUS) (hS U hUS h2U)

/-- Explicit open-set listing for `example2_12Topology`. -/
theorem isOpen_example2_12_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) example2_12Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = Set.univ := by
  constructor
  · intro hU
    by_cases h2 : (2 : Fin 3) ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hU h2))))
    · by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · refine Or.inr (Or.inl ?_)
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · refine Or.inl ?_
        ext x; fin_cases x <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl) h2 <;> simp at h2 ⊢

private lemma isClosed_example2_12_pair02 :
    @IsClosed (Fin 3) example2_12Topology {0, 2} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  rw [← isOpen_compl_iff]
  intro h2
  exact False.elim (h2 (Or.inr rfl))

private lemma isClosed_example2_12_pair12 :
    @IsClosed (Fin 3) example2_12Topology {1, 2} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  rw [← isOpen_compl_iff]
  intro h2
  exact False.elim (h2 (Or.inr rfl))

private lemma isClosed_example2_12_singleton2 :
    @IsClosed (Fin 3) example2_12Topology {2} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  rw [← isOpen_compl_iff]
  intro h2
  exact False.elim (h2 rfl)

private lemma isRegularOpen_example2_12_singleton0 :
    @IsRegularOpen (Fin 3) example2_12Topology {0} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  have hcl : closure ({0} : Set (Fin 3)) = {0, 2} := by
    refine Subset.antisymm (closure_minimal (by simp) isClosed_example2_12_pair02) ?_
    rintro x (rfl | rfl)
    · exact subset_closure rfl
    · rw [mem_closure_iff]
      intro O hO h2O
      rw [hO h2O]
      exact ⟨0, trivial, rfl⟩
  rw [isRegularOpen_iff, hcl]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by simp) (show IsOpen ({0} : Set (Fin 3)) from fun h ↦ by simp at h))
  have hsub : interior ({0, 2} : Set (Fin 3)) ⊆ {0, 2} := interior_subset
  rcases hsub hx with rfl | rfl
  · rfl
  · have hopenInt : IsOpen (interior ({0, 2} : Set (Fin 3))) := isOpen_interior
    have huniv : interior ({0, 2} : Set (Fin 3)) = Set.univ := hopenInt hx
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hsub (huniv ▸ mem_univ 1)
    simp at h1

private lemma isRegularOpen_example2_12_singleton1 :
    @IsRegularOpen (Fin 3) example2_12Topology {1} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  have hcl : closure ({1} : Set (Fin 3)) = {1, 2} := by
    refine Subset.antisymm (closure_minimal (by simp) isClosed_example2_12_pair12) ?_
    rintro x (rfl | rfl)
    · exact subset_closure rfl
    · rw [mem_closure_iff]
      intro O hO h2O
      rw [hO h2O]
      exact ⟨1, trivial, rfl⟩
  rw [isRegularOpen_iff, hcl]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by simp) (show IsOpen ({1} : Set (Fin 3)) from fun h ↦ by simp at h))
  have hsub : interior ({1, 2} : Set (Fin 3)) ⊆ {1, 2} := interior_subset
  rcases hsub hx with rfl | rfl
  · rfl
  · have hopenInt : IsOpen (interior ({1, 2} : Set (Fin 3))) := isOpen_interior
    have huniv : interior ({1, 2} : Set (Fin 3)) = Set.univ := hopenInt hx
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub (huniv ▸ mem_univ 0)
    simp at h0

private lemma isDeltaClosed_example2_12_singleton2 :
    @IsDeltaClosed (Fin 3) example2_12Topology {2} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  rw [isDeltaClosed_iff, isDeltaOpen_iff]
  intro x hx
  fin_cases x
  · exact ⟨{0}, isRegularOpen_example2_12_singleton0, rfl, fun y hy ↦ by simp_all⟩
  · exact ⟨{1}, isRegularOpen_example2_12_singleton1, rfl, fun y hy ↦ by simp_all⟩
  · exact False.elim (hx rfl)

private lemma not_isEStarOpen_example2_12_singleton2 :
    ¬ @IsEStarOpen (Fin 3) example2_12Topology {2} := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  intro h
  have hdcl : deltaClosure ({2} : Set (Fin 3)) = {2} :=
    isDeltaClosed_example2_12_singleton2.deltaClosure_eq
  have hint : interior ({2} : Set (Fin 3)) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have h2 : x = 2 := interior_subset hx
    subst h2
    have hopenInt : IsOpen (interior ({2} : Set (Fin 3))) := isOpen_interior
    have huniv : interior ({2} : Set (Fin 3)) = Set.univ := hopenInt hx
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := interior_subset (huniv ▸ mem_univ 0)
    simp at h0
  have hmem : (2 : Fin 3) ∈ closure (interior (deltaClosure ({2} : Set (Fin 3)))) :=
    isEStarOpen_iff.mp h rfl
  rw [hdcl, hint, closure_empty] at hmem
  exact hmem

/-- **Example 2.12** (`main.tex:165-167`): in `example2_12Topology`, `{0}` and `{1}` are
$e^*$-$\theta$-closed, whereas their union `{0, 1}` is not $e^*$-$\theta$-closed. -/
theorem example2_12_union_not_isEStarThetaClosed :
    @IsEStarThetaClosed (Fin 3) example2_12Topology {0} ∧
    @IsEStarThetaClosed (Fin 3) example2_12Topology {1} ∧
    ¬ @IsEStarThetaClosed (Fin 3) example2_12Topology ({0} ∪ {1}) := by
  let _ : TopologicalSpace (Fin 3) := example2_12Topology
  have h0reg : IsEStarRegular ({0} : Set (Fin 3)) :=
    isEStarRegular_iff.mpr
      ⟨(isRegularOpen_example2_12_singleton0.isOpen).isEStarOpen, isEStarClosed_singleton⟩
  have h1reg : IsEStarRegular ({1} : Set (Fin 3)) :=
    isEStarRegular_iff.mpr
      ⟨(isRegularOpen_example2_12_singleton1.isOpen).isEStarOpen, isEStarClosed_singleton⟩
  refine ⟨h0reg.isEStarThetaClosed, h1reg.isEStarThetaClosed, fun h01 ↦ ?_⟩
  have hcompl : ({0} ∪ {1} : Set (Fin 3))ᶜ = {2} := by
    ext x; fin_cases x <;> simp
  have h2open : IsEStarOpen ({2} : Set (Fin 3)) := by
    rw [← hcompl]
    exact (isEStarThetaOpen_compl_iff.mpr h01).isEStarOpen
  exact not_isEStarOpen_example2_12_singleton2 h2open

/-- **Remark 2.11** (`main.tex:161-163`): the union of two $e^*$-$\theta$-closed subsets need not
be $e^*$-$\theta$-closed. -/
theorem remark2_11_union_not_isEStarThetaClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A B : Set X),
      IsEStarThetaClosed A ∧ IsEStarThetaClosed B ∧ ¬ IsEStarThetaClosed (A ∪ B) :=
  ⟨Fin 3, example2_12Topology, {0}, {1}, example2_12_union_not_isEStarThetaClosed⟩

end Example2_12

section Example4_3_5_13_6_3

/-- The 4-point topology shared by Examples 4.3, 5.13, and 6.3 (`main.tex:265-267, 724-726,
941-943`) on `Fin 4` (`0, 1, 2, 3` corresponding to `a, b, c, d`): its open sets are `∅`, `{0}`,
`{2}`, `{0, 2}`, `{2, 3}`, `{0, 2, 3}`, and `Set.univ`. -/
@[instance_reducible]
def example4_3Topology : TopologicalSpace (Fin 4) where
  IsOpen U := ((1 : Fin 4) ∈ U → U = Set.univ) ∧ ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U)
  isOpen_univ := ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  isOpen_inter U V hU hV :=
    ⟨fun h ↦ by rw [hU.1 h.1, hV.1 h.2, inter_univ], fun h ↦ ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion S hS :=
    ⟨fun ⟨U, hUS, h1U⟩ ↦ eq_univ_of_subset (subset_sUnion_of_mem hUS) ((hS U hUS).1 h1U),
     fun ⟨U, hUS, h3U⟩ ↦ ⟨U, hUS, (hS U hUS).2 h3U⟩⟩

/-- Explicit open-set listing for `example4_3Topology`. -/
theorem isOpen_example4_3_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) example4_3Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = {2, 3} ∨ U = {0, 2, 3} ∨ U = Set.univ := by
  constructor
  · intro ⟨h1, h32⟩
    by_cases hm1 : (1 : Fin 4) ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1 hm1))))))
    · by_cases hm0 : (0 : Fin 4) ∈ U <;> by_cases hm2 : (2 : Fin 4) ∈ U <;>
        by_cases hm3 : (3 : Fin 4) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
      · exact False.elim (hm2 (h32 hm3))
      · refine Or.inr (Or.inl ?_)
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
      · exact False.elim (hm2 (h32 hm3))
      · refine Or.inl ?_
        ext x; fin_cases x <;> simp [hm0, hm1, hm2, hm3]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨fun h1 ↦ by simp at h1 ⊢, fun h3 ↦ by simp at h3 ⊢⟩

private lemma isRegularOpen_example4_3_singleton0 :
    @IsRegularOpen (Fin 4) example4_3Topology {0} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  have hcl01 : IsClosed ({0, 1} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    exact ⟨fun h1 ↦ False.elim (h1 (Or.inr rfl)), fun _ h2 ↦ by simp at h2⟩
  have hcl : closure ({0} : Set (Fin 4)) = {0, 1} := by
    refine Subset.antisymm (closure_minimal (by simp) hcl01) ?_
    rintro x (rfl | rfl)
    · exact subset_closure rfl
    · rw [mem_closure_iff]
      intro O hO h1O
      rw [hO.1 h1O]
      exact ⟨0, trivial, rfl⟩
  rw [isRegularOpen_iff, hcl]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by simp)
      (show IsOpen ({0} : Set (Fin 4)) from ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩))
  rcases interior_subset hx with rfl | rfl
  · rfl
  · have hopenInt : IsOpen (interior ({0, 1} : Set (Fin 4))) := isOpen_interior
    have huniv : interior ({0, 1} : Set (Fin 4)) = Set.univ := hopenInt.1 hx
    have h2 : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := interior_subset (huniv ▸ mem_univ 2)
    simp at h2

private lemma isRegularOpen_example4_3_pair23 :
    @IsRegularOpen (Fin 4) example4_3Topology {2, 3} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  have hcl123 : IsClosed ({1, 2, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    exact ⟨fun h1 ↦ False.elim (h1 (Or.inl rfl)), fun h3 ↦ False.elim (h3 (Or.inr (Or.inr rfl)))⟩
  have hcl : closure ({2, 3} : Set (Fin 4)) = {1, 2, 3} := by
    refine Subset.antisymm
      (closure_minimal (by intro x hx; rcases hx with rfl | rfl <;> simp) hcl123) ?_
    rintro x (rfl | rfl | rfl)
    · rw [mem_closure_iff]
      intro O hO h1O
      rw [hO.1 h1O]
      exact ⟨2, trivial, Or.inl rfl⟩
    · exact subset_closure (Or.inl rfl)
    · exact subset_closure (Or.inr rfl)
  rw [isRegularOpen_iff, hcl]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (by intro x hx; rcases hx with rfl | rfl <;> simp)
      (show IsOpen ({2, 3} : Set (Fin 4)) from ⟨fun h ↦ by simp at h, fun _ ↦ Or.inl rfl⟩))
  rcases interior_subset hx with rfl | rfl | rfl
  · have hopenInt : IsOpen (interior ({1, 2, 3} : Set (Fin 4))) := isOpen_interior
    have huniv : interior ({1, 2, 3} : Set (Fin 4)) = Set.univ := hopenInt.1 hx
    have h0 : (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) := interior_subset (huniv ▸ mem_univ 0)
    simp at h0
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isDeltaClosed_example4_3_singleton1 :
    @IsDeltaClosed (Fin 4) example4_3Topology {1} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  rw [isDeltaClosed_iff, isDeltaOpen_iff]
  intro x hx
  fin_cases x
  · exact ⟨{0}, isRegularOpen_example4_3_singleton0, rfl, fun y hy ↦ by simp_all⟩
  · exact False.elim (hx rfl)
  · exact ⟨{2, 3}, isRegularOpen_example4_3_pair23, Or.inl rfl, fun y hy ↦ by
      rcases hy with rfl | rfl <;> simp⟩
  · exact ⟨{2, 3}, isRegularOpen_example4_3_pair23, Or.inr rfl, fun y hy ↦ by
      rcases hy with rfl | rfl <;> simp⟩

private lemma not_isEStarOpen_example4_3_singleton1 :
    ¬ @IsEStarOpen (Fin 4) example4_3Topology {1} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  intro h
  have hdcl : deltaClosure ({1} : Set (Fin 4)) = {1} :=
    isDeltaClosed_example4_3_singleton1.deltaClosure_eq
  have hint : interior ({1} : Set (Fin 4)) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    have h1 : x = 1 := interior_subset hx
    subst h1
    have hopenInt : IsOpen (interior ({1} : Set (Fin 4))) := isOpen_interior
    have huniv : interior ({1} : Set (Fin 4)) = Set.univ := hopenInt.1 hx
    have h0 : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := interior_subset (huniv ▸ mem_univ 0)
    simp at h0
  have hmem : (1 : Fin 4) ∈ closure (interior (deltaClosure ({1} : Set (Fin 4)))) :=
    isEStarOpen_iff.mp h rfl
  rw [hdcl, hint, closure_empty] at hmem
  exact hmem

private lemma isEStarOpen_example4_3_of_ne_singleton1 {A : Set (Fin 4)} (hA : A ≠ {1}) :
    @IsEStarOpen (Fin 4) example4_3Topology A := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  rw [isEStarOpen_iff]
  have hopen0 : IsOpen ({0} : Set (Fin 4)) := ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hopen23 : IsOpen ({2, 3} : Set (Fin 4)) := ⟨fun h ↦ by simp at h, fun _ ↦ Or.inl rfl⟩
  have h1cl0 : (1 : Fin 4) ∈ closure ({0} : Set (Fin 4)) := by
    rw [mem_closure_iff]
    intro O hO h1O
    rw [hO.1 h1O]
    exact ⟨0, trivial, rfl⟩
  have h1cl23 : (1 : Fin 4) ∈ closure ({2, 3} : Set (Fin 4)) := by
    rw [mem_closure_iff]
    intro O hO h1O
    rw [hO.1 h1O]
    exact ⟨2, trivial, Or.inl rfl⟩
  have hsub23 :
      ∀ x : Fin 4, (x = 2 ∨ x = 3) → x ∈ A → ({2, 3} : Set (Fin 4)) ⊆ deltaClosure A := by
    intro x hx hxA y hy
    rw [mem_deltaClosure_iff_forall_isRegularOpen]
    intro U hU hyU
    have hU2 : (2 : Fin 4) ∈ U := by
      rcases hy with rfl | rfl
      · exact hyU
      · exact hU.isOpen.2 hyU
    have hU3 : (3 : Fin 4) ∈ U := by
      have h3cl : (3 : Fin 4) ∈ closure U := by
        rw [mem_closure_iff]
        intro O hO h3O
        exact ⟨2, hO.2 h3O, hU2⟩
      have h23cl : ({2, 3} : Set (Fin 4)) ⊆ closure U := by
        rintro z (rfl | rfl)
        · exact subset_closure hU2
        · exact h3cl
      rw [← hU.interior_closure]
      exact interior_maximal h23cl hopen23 (Or.inr rfl)
    rcases hx with rfl | rfl
    · exact ⟨2, hU2, hxA⟩
    · exact ⟨3, hU3, hxA⟩
  by_cases h0 : (0 : Fin 4) ∈ A
  · by_cases h23 : (2 : Fin 4) ∈ A ∨ (3 : Fin 4) ∈ A
    · have h0sub : ({0} : Set (Fin 4)) ⊆ interior (deltaClosure A) :=
        interior_maximal (singleton_subset_iff.mpr (subset_deltaClosure h0)) hopen0
      have h23sub : ({2, 3} : Set (Fin 4)) ⊆ interior (deltaClosure A) := by
        rcases h23 with h2 | h3
        · exact interior_maximal (hsub23 2 (Or.inl rfl) h2) hopen23
        · exact interior_maximal (hsub23 3 (Or.inr rfl) h3) hopen23
      intro x _
      fin_cases x
      · exact subset_closure (h0sub rfl)
      · exact closure_mono h0sub h1cl0
      · exact subset_closure (h23sub (Or.inl rfl))
      · exact subset_closure (h23sub (Or.inr rfl))
    · push Not at h23
      have h0sub : ({0} : Set (Fin 4)) ⊆ interior (deltaClosure A) :=
        interior_maximal (singleton_subset_iff.mpr (subset_deltaClosure h0)) hopen0
      intro x hxA
      fin_cases x
      · exact subset_closure (h0sub rfl)
      · exact closure_mono h0sub h1cl0
      · exact False.elim (h23.1 hxA)
      · exact False.elim (h23.2 hxA)
  · by_cases h23 : (2 : Fin 4) ∈ A ∨ (3 : Fin 4) ∈ A
    · have h23sub : ({2, 3} : Set (Fin 4)) ⊆ interior (deltaClosure A) := by
        rcases h23 with h2 | h3
        · exact interior_maximal (hsub23 2 (Or.inl rfl) h2) hopen23
        · exact interior_maximal (hsub23 3 (Or.inr rfl) h3) hopen23
      intro x hxA
      fin_cases x
      · exact False.elim (h0 hxA)
      · exact closure_mono h23sub h1cl23
      · exact subset_closure (h23sub (Or.inl rfl))
      · exact subset_closure (h23sub (Or.inr rfl))
    · push Not at h23
      have hAempty : A = ∅ := by
        by_contra hne
        apply hA
        ext x
        fin_cases x
        · simp [h0]
        · have h1 : (1 : Fin 4) ∈ A := by
            by_contra h1
            apply hne
            ext y
            fin_cases y <;> simp [h0, h1, h23.1, h23.2]
          simp [h1]
        · simp [h23.1]
        · simp [h23.2]
      rw [hAempty]
      exact empty_subset _

/-- Complete characterization of $e^*$-open sets in `example4_3Topology`:
$e^*O(X) = 2^X \setminus \{\{1\}\}$. -/
theorem isEStarOpen_example4_3_iff {A : Set (Fin 4)} :
    @IsEStarOpen (Fin 4) example4_3Topology A ↔ A ≠ {1} :=
  ⟨fun h heq ↦ not_isEStarOpen_example4_3_singleton1 (heq ▸ h),
   isEStarOpen_example4_3_of_ne_singleton1⟩

private lemma isEStarRegular_example4_3_of_ne {B : Set (Fin 4)}
    (h1 : B ≠ {1}) (h023 : B ≠ {0, 2, 3}) :
    @IsEStarRegular (Fin 4) example4_3Topology B := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  refine isEStarRegular_iff.mpr ⟨isEStarOpen_example4_3_iff.mpr h1, ?_⟩
  rw [isEStarClosed_iff, isEStarOpen_example4_3_iff]
  intro hc
  apply h023
  have hBeq : B = ({1} : Set (Fin 4))ᶜ := by rw [← hc, compl_compl]
  rw [hBeq]
  ext x; fin_cases x <;> simp

private lemma set_ne_of_mem_notMem {α : Type*} {A B : Set α} {x : α} (hA : x ∈ A) (hB : x ∉ B) :
    A ≠ B := fun h ↦ hB (h ▸ hA)

/-- **Example 4.3 (first equality)** (`main.tex:265-267`):
$e^*\theta O(X) = 2^X \setminus \{\{1\}\}$ in `example4_3Topology`. -/
theorem isEStarThetaOpen_example4_3_iff {A : Set (Fin 4)} :
    @IsEStarThetaOpen (Fin 4) example4_3Topology A ↔ A ≠ {1} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  constructor
  · intro hA
    exact isEStarOpen_example4_3_iff.mp hA.isEStarOpen
  · intro hAne
    by_cases hA : A = {0, 2, 3}
    · subst hA
      have h0 : IsEStarThetaOpen ({0} : Set (Fin 4)) :=
        (isEStarRegular_example4_3_of_ne
          (set_ne_of_mem_notMem (x := 0) rfl (by simp))
          (set_ne_of_mem_notMem (x := 2) (Or.inr (Or.inl rfl)) (by simp)).symm).isEStarThetaOpen
      have h23 : IsEStarThetaOpen ({2, 3} : Set (Fin 4)) :=
        (isEStarRegular_example4_3_of_ne
          (set_ne_of_mem_notMem (x := 2) (Or.inl rfl) (by simp))
          (set_ne_of_mem_notMem (x := 0) (Or.inl rfl) (by simp)).symm).isEStarThetaOpen
      have heq : ({0, 2, 3} : Set (Fin 4)) = ⋃ b : Bool, if b then {0} else {2, 3} := by
        ext x; fin_cases x <;> simp
      rw [heq]
      exact IsEStarThetaOpen.iUnion fun b ↦ by cases b <;> assumption
    · exact (isEStarRegular_example4_3_of_ne hAne hA).isEStarThetaOpen

/-- **Example 4.3 (second equality)** (`main.tex:265-267`):
$e^*\theta D(X) = 2^X \setminus \{X\}$ in `example4_3Topology`. -/
theorem isEStarThetaDSet_example4_3_iff {A : Set (Fin 4)} :
    @IsEStarThetaDSet (Fin 4) example4_3Topology A ↔ A ≠ Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  constructor
  · intro hA heq
    obtain ⟨U, V, _, _, hUne, rfl⟩ := isEStarThetaDSet_iff.mp hA
    apply hUne
    exact eq_univ_of_subset sdiff_subset heq
  · intro hAne
    by_cases h1 : A = {1}
    · subst h1
      rw [isEStarThetaDSet_iff]
      refine ⟨{0, 1}, {0},
        isEStarThetaOpen_example4_3_iff.mpr (set_ne_of_mem_notMem (x := 0) (Or.inl rfl) (by simp)),
        isEStarThetaOpen_example4_3_iff.mpr (set_ne_of_mem_notMem (x := 0) rfl (by simp)),
        (set_ne_of_mem_notMem (x := 2) (mem_univ 2) (by simp)).symm, ?_⟩
      ext x; fin_cases x <;> simp
    · exact (isEStarThetaOpen_example4_3_iff.mpr h1).isEStarThetaDSet hAne

/-- **Example 4.3** (`main.tex:265-267`): `{1}` is an $e^*$-$\theta$-$D$-set in
`example4_3Topology`, but is not $e^*$-$\theta$-open. -/
theorem example4_3_singleton_one :
    @IsEStarThetaDSet (Fin 4) example4_3Topology {1} ∧
    ¬ @IsEStarThetaOpen (Fin 4) example4_3Topology {1} :=
  ⟨isEStarThetaDSet_example4_3_iff.mpr
    (set_ne_of_mem_notMem (x := 0) (mem_univ 0) (by simp)).symm,
   fun h ↦ isEStarThetaOpen_example4_3_iff.mp h rfl⟩

/-- **Remark 4.2** (`main.tex:261-263`): an $e^*$-$\theta$-$D$-set need not be
$e^*$-$\theta$-open. -/
theorem remark4_2_dSet_not_isEStarThetaOpen :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsEStarThetaDSet A ∧ ¬ IsEStarThetaOpen A :=
  ⟨Fin 4, example4_3Topology, {1}, example4_3_singleton_one⟩

/-- **Example 5.13** (`main.tex:724-726`): the constant map `fun _ ↦ 2` on `example4_3Topology` is
$S$-$e^*$-continuous, but is not $S$-continuous. -/
theorem example5_13_const_two :
    @IsSEStarContinuous (Fin 4) (Fin 4) example4_3Topology example4_3Topology (fun _ ↦ 2) ∧
    ¬ @IsSContinuous (Fin 4) (Fin 4) example4_3Topology example4_3Topology (fun _ ↦ 2) := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  constructor
  · rw [isSEStarContinuous_iff]
    intro x V _ h2V
    refine ⟨Set.univ, isOpen_univ, mem_univ x, ?_⟩
    have himg : (fun _ : Fin 4 ↦ (2 : Fin 4)) '' Set.univ = {2} := by
      ext y; simp
    rw [himg, eStarClosure_singleton]
    exact singleton_subset_iff.mpr h2V
  · intro hS
    have hVopen : IsEStarOpen ({2} : Set (Fin 4)) :=
      isEStarOpen_example4_3_iff.mpr (set_ne_of_mem_notMem (x := 2) rfl (by simp))
    obtain ⟨U, _, h0U, hclU⟩ := isSContinuous_iff.mp hS 0 {2} hVopen rfl
    have h2img : (2 : Fin 4) ∈ (fun _ : Fin 4 ↦ (2 : Fin 4)) '' U := ⟨0, h0U, rfl⟩
    have h1cl : (1 : Fin 4) ∈ closure ((fun _ : Fin 4 ↦ (2 : Fin 4)) '' U) := by
      rw [mem_closure_iff]
      intro O hO h1O
      rw [hO.1 h1O]
      exact ⟨2, trivial, h2img⟩
    have h12 : (1 : Fin 4) ∈ ({2} : Set (Fin 4)) := hclU h1cl
    simp at h12

/-- **Remark 5.12 converse failure** (`main.tex:722`): an $S$-$e^*$-continuous function need not be
$S$-continuous. -/
theorem remark5_12_sEStarContinuous_not_sContinuous :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsSEStarContinuous f ∧ ¬ IsSContinuous f :=
  ⟨Fin 4, Fin 4, example4_3Topology, example4_3Topology, fun _ ↦ 2, example5_13_const_two⟩

private lemma isBetaOpen_example4_3_triple012 :
    @IsBetaOpen (Fin 4) example4_3Topology {0, 1, 2} := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  rw [isBetaOpen_iff]
  have hcl : closure ({0, 1, 2} : Set (Fin 4)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    fin_cases x
    · exact subset_closure (Or.inl rfl)
    · exact subset_closure (Or.inr (Or.inl rfl))
    · exact subset_closure (Or.inr (Or.inr rfl))
    · rw [mem_closure_iff]
      intro O hO h3O
      exact ⟨2, hO.2 h3O, Or.inr (Or.inr rfl)⟩
  rw [hcl, interior_univ, closure_univ]
  exact subset_univ _

private lemma two_mem_of_isBetaOpen_example4_3_three_mem {U : Set (Fin 4)}
    (hU : @IsBetaOpen (Fin 4) example4_3Topology U) (h3 : (3 : Fin 4) ∈ U) :
    (2 : Fin 4) ∈ U := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  by_contra h2
  have hcl013 : IsClosed ({0, 1, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    exact ⟨fun h1 ↦ False.elim (h1 (Or.inr (Or.inl rfl))),
      fun h3' ↦ False.elim (h3' (Or.inr (Or.inr rfl)))⟩
  have hUsub : U ⊆ {0, 1, 3} := fun x hx ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (h2 hx)
    · exact Or.inr (Or.inr rfl)
  have hclU : closure U ⊆ {0, 1, 3} := closure_minimal hUsub hcl013
  have hopenInt : IsOpen (interior (closure U)) := isOpen_interior
  have hintU : interior (closure U) ⊆ {0} := fun x hx ↦ by
    have hxcl : x ∈ ({0, 1, 3} : Set (Fin 4)) := hclU (interior_subset hx)
    rcases hxcl with rfl | rfl | rfl
    · rfl
    · have huniv : interior (closure U) = Set.univ := hopenInt.1 hx
      have h2mem : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) :=
        hclU (interior_subset (huniv ▸ mem_univ 2))
      simp at h2mem
    · have h2int : (2 : Fin 4) ∈ interior (closure U) := hopenInt.2 hx
      have h2mem : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := hclU (interior_subset h2int)
      simp at h2mem
  have hcl01 : IsClosed ({0, 1} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    exact ⟨fun h1 ↦ False.elim (h1 (Or.inr rfl)), fun _ h2' ↦ by simp at h2'⟩
  have h3mem : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) :=
    closure_minimal (hintU.trans (by simp)) hcl01 (isBetaOpen_iff.mp hU h3)
  simp at h3mem

/-- **Example 6.3** (`main.tex:941-943`): `example4_3Topology` is $e^*$-$R_1$, but is not
$\beta$-$R_1$. -/
theorem example6_3_eStarR1_not_betaR1 :
    @IsEStarR1 (Fin 4) example4_3Topology ∧ ¬ @IsBetaR1 (Fin 4) example4_3Topology := by
  let _ : TopologicalSpace (Fin 4) := example4_3Topology
  constructor
  · rw [isEStarR1_iff_forall_eStarThetaClosure_singleton_eq]
    intro x
    rw [eStarClosure_singleton]
    by_cases hx1 : x = 1
    · subst hx1
      refine Subset.antisymm (fun y hy ↦ ?_) subset_eStarThetaClosure
      have h01 : IsEStarRegular ({0, 1} : Set (Fin 4)) :=
        isEStarRegular_example4_3_of_ne
          (set_ne_of_mem_notMem (x := 0) (Or.inl rfl) (by simp))
          (set_ne_of_mem_notMem (x := 1) (Or.inr rfl) (by simp))
      have h12 : IsEStarRegular ({1, 2} : Set (Fin 4)) :=
        isEStarRegular_example4_3_of_ne
          (set_ne_of_mem_notMem (x := 2) (Or.inr rfl) (by simp))
          (set_ne_of_mem_notMem (x := 1) (Or.inl rfl) (by simp))
      have hsub01 : ({1} : Set (Fin 4)) ⊆ {0, 1} := singleton_subset_iff.mpr (Or.inr rfl)
      have hsub12 : ({1} : Set (Fin 4)) ⊆ {1, 2} := singleton_subset_iff.mpr (Or.inl rfl)
      have hy01 : y ∈ ({0, 1} : Set (Fin 4)) :=
        (eStarThetaClosure_mono hsub01).trans
          (isEStarThetaClosed_iff.mp h01.isEStarThetaClosed).symm.subset hy
      have hy12 : y ∈ ({1, 2} : Set (Fin 4)) :=
        (eStarThetaClosure_mono hsub12).trans
          (isEStarThetaClosed_iff.mp h12.isEStarThetaClosed).symm.subset hy
      rcases hy01 with rfl | rfl
      · simp at hy12
      · rfl
    · have hne1 : ({x} : Set (Fin 4)) ≠ {1} := set_ne_of_mem_notMem rfl hx1
      have hne023 : ({x} : Set (Fin 4)) ≠ {0, 2, 3} := by
        intro h
        have h0 : (0 : Fin 4) ∈ ({x} : Set (Fin 4)) := by rw [h]; exact Or.inl rfl
        have h2 : (2 : Fin 4) ∈ ({x} : Set (Fin 4)) := by rw [h]; exact Or.inr (Or.inl rfl)
        have h02 : (0 : Fin 4) = 2 :=
          (mem_singleton_iff.mp h0).trans (mem_singleton_iff.mp h2).symm
        simp at h02
      exact (isEStarThetaClosed_iff.mp
        (isEStarRegular_example4_3_of_ne hne1 hne023).isEStarThetaClosed).symm
  · intro hR1
    have h3cl2 : (3 : Fin 4) ∈ betaClosure ({2} : Set (Fin 4)) := by
      rw [mem_betaClosure_iff]
      intro U hU h3U
      exact ⟨2, two_mem_of_isBetaOpen_example4_3_three_mem hU h3U, rfl⟩
    have h2notcl3 : (2 : Fin 4) ∉ betaClosure ({3} : Set (Fin 4)) := by
      rw [mem_betaClosure_iff]
      push Not
      refine ⟨{0, 1, 2}, isBetaOpen_example4_3_triple012, Or.inr (Or.inr rfl), ?_⟩
      ext x; fin_cases x <;> simp
    have hne : betaClosure ({2} : Set (Fin 4)) ≠ betaClosure ({3} : Set (Fin 4)) := fun heq ↦
      h2notcl3 (heq ▸ subset_betaClosure rfl)
    obtain ⟨U, V, _, _, hdisj, h2U, h3V⟩ := isBetaR1_iff.mp hR1 2 3 hne
    exact Set.disjoint_left.mp hdisj (h2U h3cl2) (h3V (subset_betaClosure rfl))

/-- **Remark 6.2** (`main.tex:937-939`): an $e^*$-$R_1$ space need not be a $\beta$-$R_1$ space. -/
theorem remark6_2_eStarR1_not_betaR1 :
    ∃ (X : Type) (_ : TopologicalSpace X), IsEStarR1 X ∧ ¬ IsBetaR1 X :=
  ⟨Fin 4, example4_3Topology, example6_3_eStarR1_not_betaR1⟩

end Example4_3_5_13_6_3

section Example5_3_5_6

/-- The 4-point chain topology of Examples 5.3 and 5.6 (`main.tex:601-603, 611-615`) on `Fin 4`
(`0, 1, 2, 3` corresponding to `a, b, c, d`): its open sets are `∅`, `{0}`, `{0, 1}`, `{0, 1, 2}`,
and `Set.univ`. -/
@[instance_reducible]
def example5_3Topology : TopologicalSpace (Fin 4) where
  IsOpen U := ∀ i j : Fin 4, i ≤ j → j ∈ U → i ∈ U
  isOpen_univ := fun _ _ _ _ ↦ trivial
  isOpen_inter := fun _ _ hU hV i j hij h ↦ ⟨hU i j hij h.1, hV i j hij h.2⟩
  isOpen_sUnion := fun _ hS i j hij ⟨U, hUS, hjU⟩ ↦ ⟨U, hUS, hS U hUS i j hij hjU⟩

/-- Explicit open-set listing for `example5_3Topology`. -/
theorem isOpen_example5_3_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) example5_3Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ := by
  constructor
  · intro hU
    have hU' : ∀ i j : Fin 4, i ≤ j → j ∈ U → i ∈ U := hU
    by_cases h3 : (3 : Fin 4) ∈ U
    · refine Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun x ↦ ?_))))
      exact hU' x 3 (by fin_cases x <;> decide) h3
    · by_cases h2 : (2 : Fin 4) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x; fin_cases x
        · simp [hU' 0 2 (by decide) h2]
        · simp [hU' 1 2 (by decide) h2]
        · simp [h2]
        · simp [h3]
      · by_cases h1 : (1 : Fin 4) ∈ U
        · refine Or.inr (Or.inr (Or.inl ?_))
          ext x; fin_cases x
          · simp [hU' 0 1 (by decide) h1]
          · simp [h1]
          · simp [h2]
          · simp [h3]
        · by_cases h0 : (0 : Fin 4) ∈ U
          · refine Or.inr (Or.inl ?_)
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · refine Or.inl ?_
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    all_goals intro i j hij hj
    all_goals fin_cases i <;> fin_cases j <;> simp_all

private lemma zero_mem_of_isOpen_example5_3 {U : Set (Fin 4)}
    (hU : @IsOpen (Fin 4) example5_3Topology U) (hne : U.Nonempty) :
    (0 : Fin 4) ∈ U := by
  obtain ⟨j, hj⟩ := hne
  exact hU 0 j (Fin.zero_le j) hj

private lemma closure_eq_univ_of_zero_mem_example5_3 {A : Set (Fin 4)} (h0 : (0 : Fin 4) ∈ A) :
    @closure (Fin 4) example5_3Topology A = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun O hO hxO ↦ ?_
  exact ⟨0, zero_mem_of_isOpen_example5_3 hO ⟨x, hxO⟩, h0⟩

private lemma isRegularOpen_example5_3_iff {U : Set (Fin 4)} :
    @IsRegularOpen (Fin 4) example5_3Topology U ↔ U = ∅ ∨ U = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  constructor
  · intro hU
    rcases eq_empty_or_nonempty U with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h0 : (0 : Fin 4) ∈ U := zero_mem_of_isOpen_example5_3 hU.isOpen hne
      rw [← hU.interior_closure, closure_eq_univ_of_zero_mem_example5_3 h0, interior_univ]
  · rintro (rfl | rfl)
    · exact isRegularOpen_empty
    · exact isRegularOpen_univ

/-- **Example 5.3 ($e^*$-sets)** (`main.tex:601-603`): in `example5_3Topology`, every subset is
$e^*$-open, $e^*$-regular, and $e^*$-$\theta$-open. -/
theorem example5_3_all_eStar (A : Set (Fin 4)) :
    @IsEStarOpen (Fin 4) example5_3Topology A ∧
    @IsEStarRegular (Fin 4) example5_3Topology A ∧
    @IsEStarThetaOpen (Fin 4) example5_3Topology A := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  have hopen : ∀ B : Set (Fin 4), IsEStarOpen B := fun B ↦ by
    rcases eq_empty_or_nonempty B with rfl | ⟨b, hb⟩
    · exact isEStarOpen_empty
    · rw [isEStarOpen_iff]
      have hdcl : deltaClosure B = Set.univ := by
        refine eq_univ_iff_forall.mpr fun x ↦
          mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hxU ↦ ?_
        rcases isRegularOpen_example5_3_iff.mp hU with rfl | rfl
        · exact False.elim hxU
        · exact ⟨b, trivial, hb⟩
      rw [hdcl, interior_univ, closure_univ]
      exact subset_univ _
  have hreg : IsEStarRegular A := isEStarRegular_iff.mpr ⟨hopen A, isEStarClosed_iff.mpr (hopen Aᶜ)⟩
  exact ⟨hopen A, hreg, hreg.isEStarThetaOpen⟩

/-- **Example 5.3 ($\beta$-open sets)** (`main.tex:602`): in `example5_3Topology`, a subset $A$ is
$\beta$-open iff $A = \emptyset$ or $0 \in A$. -/
theorem isBetaOpen_example5_3_iff {A : Set (Fin 4)} :
    @IsBetaOpen (Fin 4) example5_3Topology A ↔ A = ∅ ∨ (0 : Fin 4) ∈ A := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  constructor
  · intro hA
    rcases eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_contra h0
      have hopen0 : IsOpen ({0} : Set (Fin 4)) := fun i j hij hj ↦ by
        rw [mem_singleton_iff] at hj ⊢
        subst hj
        exact le_antisymm hij (Fin.zero_le i)
      have hcl_sub : closure A ⊆ {0}ᶜ :=
        closure_minimal (fun x hx hx0 ↦ h0 (hx0 ▸ hx)) hopen0.isClosed_compl
      have hint_empty : interior (closure A) = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        have h0in := zero_mem_of_isOpen_example5_3 isOpen_interior ⟨x, hx⟩
        exact hcl_sub (interior_subset h0in) rfl
      have hmem : a ∈ closure (interior (closure A)) := isBetaOpen_iff.mp hA ha
      rw [hint_empty, closure_empty] at hmem
      exact hmem
  · rintro (rfl | h0)
    · exact isBetaOpen_empty
    · rw [isBetaOpen_iff, closure_eq_univ_of_zero_mem_example5_3 h0, interior_univ, closure_univ]
      exact subset_univ _

private lemma betaClosure_eq_univ_of_nonempty_betaOpen_example5_3 {U : Set (Fin 4)}
    (hU : @IsBetaOpen (Fin 4) example5_3Topology U) (hne : U.Nonempty) :
    @betaClosure (Fin 4) example5_3Topology U = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  have h0U : (0 : Fin 4) ∈ U := by
    rcases isBetaOpen_example5_3_iff.mp hU with rfl | h0
    · exact False.elim (hne.ne_empty rfl)
    · exact h0
  refine eq_univ_iff_forall.mpr fun x ↦ mem_betaClosure_iff.mpr fun V hV hxV ↦ ?_
  have h0V : (0 : Fin 4) ∈ V := by
    rcases isBetaOpen_example5_3_iff.mp hV with rfl | h0
    · exact False.elim hxV
    · exact h0
  exact ⟨0, h0V, h0U⟩

/-- **Example 5.3 ($\beta$-regular sets)** (`main.tex:602`): in `example5_3Topology`,
$\beta R(X) = \{\emptyset, X\}$. -/
theorem isBetaRegular_example5_3_iff {A : Set (Fin 4)} :
    @IsBetaRegular (Fin 4) example5_3Topology A ↔ A = ∅ ∨ A = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  constructor
  · intro hA
    rcases isBetaOpen_example5_3_iff.mp (isBetaRegular_iff.mp hA).1 with rfl | h0A
    · exact Or.inl rfl
    · rcases isBetaOpen_example5_3_iff.mp (isBetaClosed_iff.mp (isBetaRegular_iff.mp hA).2) with
        hc | h0Ac
      · exact Or.inr (compl_empty_iff.mp hc)
      · exact False.elim (h0Ac h0A)
  · rintro (rfl | rfl)
    · exact ⟨isBetaOpen_empty, isBetaClosed_empty⟩
    · exact ⟨isBetaOpen_univ, isBetaClosed_univ⟩

private lemma betaThetaClosure_eq_univ_of_nonempty_example5_3 {A : Set (Fin 4)} (hne : A.Nonempty) :
    @betaThetaClosure (Fin 4) example5_3Topology A = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  refine eq_univ_iff_forall.mpr fun x ↦ mem_betaThetaClosure_iff.mpr fun U hU hxU ↦ ?_
  rw [betaClosure_eq_univ_of_nonempty_betaOpen_example5_3 hU ⟨x, hxU⟩, univ_inter]
  exact hne

/-- **Example 5.3 ($\beta$-$\theta$-open sets)** (`main.tex:602`): in `example5_3Topology`,
$\beta\theta O(X) = \{\emptyset, X\}$. -/
theorem isBetaThetaOpen_example5_3_iff {A : Set (Fin 4)} :
    @IsBetaThetaOpen (Fin 4) example5_3Topology A ↔ A = ∅ ∨ A = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  constructor
  · intro hA
    rcases eq_empty_or_nonempty Aᶜ with hc | hne
    · exact Or.inr (compl_empty_iff.mp hc)
    · have heq : Aᶜ = Set.univ := by
        rw [isBetaThetaOpen_iff, isBetaThetaClosed_iff] at hA
        rw [hA, betaThetaClosure_eq_univ_of_nonempty_example5_3 hne]
      exact Or.inl (compl_univ_iff.mp heq)
  · rintro (rfl | rfl)
    · rw [isBetaThetaOpen_iff, compl_empty, isBetaThetaClosed_iff]
      exact (betaThetaClosure_eq_univ_of_nonempty_example5_3 ⟨0, trivial⟩).symm
    · rw [isBetaThetaOpen_iff, compl_univ, isBetaThetaClosed_iff]
      ext x
      simp only [mem_empty_iff_false, mem_betaThetaClosure_iff, inter_empty,
        Set.not_nonempty_empty, false_iff]
      intro h
      exact h Set.univ isBetaOpen_univ (mem_univ x)

/-- **Example 5.3** (`main.tex:601-603`): in `example5_3Topology`, for $A = \{0, 1\}$,
$e^*\text{-}\mathrm{ker}_\theta(A) = A \neq X = \beta\text{-}\mathrm{ker}_\theta(A)$. -/
theorem example5_3_ker_ne :
    @eStarThetaKer (Fin 4) example5_3Topology {0, 1} = {0, 1} ∧
    @betaThetaKer (Fin 4) example5_3Topology {0, 1} = Set.univ ∧
    @eStarThetaKer (Fin 4) example5_3Topology {0, 1} ≠
      @betaThetaKer (Fin 4) example5_3Topology {0, 1} := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  have hest : eStarThetaKer ({0, 1} : Set (Fin 4)) = {0, 1} := by
    refine Subset.antisymm (fun x hx ↦ ?_) subset_eStarThetaKer
    exact mem_eStarThetaKer_iff.mp hx {0, 1} (example5_3_all_eStar {0, 1}).2.2 Subset.rfl
  have hbeta : betaThetaKer ({0, 1} : Set (Fin 4)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ mem_betaThetaKer_iff.mpr fun U hU hsub ↦ ?_
    rcases isBetaThetaOpen_example5_3_iff.mp hU with rfl | rfl
    · exact False.elim (hsub (Or.inl rfl))
    · trivial
  refine ⟨hest, hbeta, ?_⟩
  rw [hest, hbeta]
  exact (set_ne_of_mem_notMem (x := 2) (mem_univ 2) (by simp)).symm

/-- **Remark 5.2** (`main.tex:598-600`): $e^*\text{-}\mathrm{ker}_\theta(A)$ and
$\beta\text{-}\mathrm{ker}_\theta(A)$ need not coincide. -/
theorem remark5_2_eStarThetaKer_ne_betaThetaKer :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      eStarThetaKer A ≠ betaThetaKer A :=
  ⟨Fin 4, example5_3Topology, {0, 1}, example5_3_ker_ne.2.2⟩

/-- **Example 5.6** (`main.tex:611-615`): `example5_3Topology` is slightly $e^*$-$\theta$-$R_0$,
but is not slightly $\beta$-$\theta$-$R_0$. -/
theorem example5_6_slightlyEStarThetaR0_not_slightlyBetaThetaR0 :
    @IsSlightlyEStarThetaR0 (Fin 4) example5_3Topology ∧
    ¬ @IsSlightlyBetaThetaR0 (Fin 4) example5_3Topology := by
  let _ : TopologicalSpace (Fin 4) := example5_3Topology
  constructor
  · rw [isSlightlyEStarThetaR0_iff]
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    have hcl0 : eStarThetaClosure ({0} : Set (Fin 4)) = {0} :=
      (isEStarThetaClosed_iff.mp (example5_3_all_eStar {0}).2.1.isEStarThetaClosed).symm
    have hcl1 : eStarThetaClosure ({1} : Set (Fin 4)) = {1} :=
      (isEStarThetaClosed_iff.mp (example5_3_all_eStar {1}).2.1.isEStarThetaClosed).symm
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨1, by rw [hcl1]; decide⟩
    · exact ⟨0, by rw [hcl0]; exact hy0⟩
  · intro hbeta
    rw [isSlightlyBetaThetaR0_iff] at hbeta
    have h0 : (0 : Fin 4) ∈ ⋂ x : Fin 4, betaThetaClosure ({x} : Set (Fin 4)) := by
      refine mem_iInter.mpr fun x ↦ ?_
      rw [betaThetaClosure_eq_univ_of_nonempty_example5_3 (singleton_nonempty x)]
      trivial
    rw [hbeta] at h0
    exact h0

/-- **Remark 5.5** (`main.tex:607-609`): a slightly $e^*$-$\theta$-$R_0$ space need not be a
slightly $\beta$-$\theta$-$R_0$ space. -/
theorem remark5_5_slightlyEStarThetaR0_not_slightlyBetaThetaR0 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsSlightlyEStarThetaR0 X ∧ ¬ IsSlightlyBetaThetaR0 X :=
  ⟨Fin 4, example5_3Topology, example5_6_slightlyEStarThetaR0_not_slightlyBetaThetaR0⟩

end Example5_3_5_6

end Papers.arxiv_2403_01604
