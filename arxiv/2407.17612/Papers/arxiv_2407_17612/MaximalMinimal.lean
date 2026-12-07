module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faical Yacine Issaka, Murad Özkoç,
   "Topologies derived from the old one via ideals", arXiv:2407.17612,
   https://arxiv.org/abs/2407.17612. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Separation.Basic

/-!
# Preliminaries, Maximal Ideals, and Minimal Ideals on Topological Spaces

This module formalizes the preliminaries on ideal topological spaces and the theory of maximal and
minimal ideals from Issaka and Özkoç (`arXiv:2407.17612`), covering the complement local-function
operator $\Psi$, Hayashi–Samuel spaces, infimum additivity for local functions and ideal
topologies, complement-principal ideals $\mathcal{I}_\epsilon(A)$, characterizations and topological
consequences of maximal ideals, and characterizations of minimal ideals together with three
sharpness repairs and counterexamples.

## Main declarations

- `Papers.arxiv_2407_17612.psiOp`, `psiOp_def`, `mem_psiOp_iff`,
  `subset_psiOp_iff_isOpen_idealTopology`: the Natkaniec $\Psi$-operator
  $\Psi(A) = (A^c)^*{}^c$ and its link to $\tau^*(\mathcal{I})$-openness.
- `Papers.arxiv_2407_17612.IsHayashiSamuel`, `isHayashiSamuel_def`, `isHayashiSamuel_iff`,
  `isHayashiSamuel_iff_inter_eq_singleton`: Hayashi–Samuel ideal spaces
  $\tau \cap \mathcal{I} = \{\emptyset\}$.
- `Papers.arxiv_2407_17612.localFunction_inf`, `isOpen_idealTopology_inf_iff`,
  `idealTopology_inf`: intersection-union law for local functions and ideal topologies
  $\tau^*(\mathcal{I} \cap \mathcal{J}) = \tau^*(\mathcal{I}) \sqcup \tau^*(\mathcal{J})$.
- `Papers.arxiv_2407_17612.complPrincipal`, `complPrincipal_def`, `mem_complPrincipal_iff`,
  `complPrincipal_eq_principal_compl`: the ideal $\mathcal{I}_\epsilon(A) = \{B \mid B \cap A =
  \emptyset\}$ and its equality with `Order.Ideal.principal Aᶜ`.
- `Papers.arxiv_2407_17612.isMaximal_iff_paper`, `isMaximal_iff_inter_mem`,
  `isMaximal_iff_mem_or_compl_mem`, `localFunction_eq_empty_or_compl_of_isMaximal`,
  `isClosed_or_isOpen_idealTopology_of_isMaximal`, `t0Space_idealTopology_of_isMaximal`:
  maximal-ideal characterizations and the $T_0$ separation theorem for $\tau^*(\mathcal{I})$.
- `Papers.arxiv_2407_17612.IsMinimal`, `isMinimal_iff`, `isMinimal_iff_isAtom`,
  `isMinimal_iff_paper`, `isMinimal_iff_ne_bot_and_forall_eq`, `isMinimal_tfae`,
  `isMinimal_iff_natCard_eq_two`, `isMinimal_iff_exists_ncard_eq_one`,
  `isMinimal_principal_singleton`: minimal-ideal characterizations and non-degenerate witnesses.
- `Papers.arxiv_2407_17612.isMinimal_principal_iff_isMaximal_complPrincipal_of_ne_univ`,
  `isMinimal_principal_iff_isMaximal_complPrincipal`,
  `isMaximal_of_eq_complPrincipal_singleton`, `isMaximal_iff_exists_singleton_complPrincipal`,
  `isMaximal_and_principal_iff_exists_singleton_complPrincipal`:
  duality between minimal principal ideals and maximal complement-principal ideals, and the
  finite-carrier and principal-ideal classifications of maximal ideals.
- `Papers.arxiv_2407_17612.exists_isProper_forall_eq_not_isMinimal`,
  `Papers.arxiv_2407_17612.exists_nonempty_complPrincipal_isMaximal_not_isMinimal_principal`,
  `Papers.arxiv_2407_17612.exists_infinite_isMaximal_ne_complPrincipal_singleton`:
  counterexamples showing necessity of the `I ≠ ⊥`, `A ≠ Set.univ` / `[Nontrivial X]`, and
  `[Finite X]` hypotheses.

## Source correspondence

- Preliminaries: `psiOp`, `IsHayashiSamuel`, `localFunction_inf`, `idealTopology_inf`, and
  `complPrincipal`; the elementary vanishing lemma for ideal members is reused from
  `TopologicalSpace.localFunction_mem_eq_empty` and principal ideals from `Order.Ideal.principal`.
- Maximal and minimal ideals on topological spaces: `isMaximal_iff_paper`,
  `isMaximal_iff_inter_mem`, `isMaximal_iff_mem_or_compl_mem`,
  `localFunction_eq_empty_or_compl_of_isMaximal`, `isClosed_or_isOpen_idealTopology_of_isMaximal`,
  `t0Space_idealTopology_of_isMaximal`, `IsMinimal`, `isMinimal_iff_ne_bot_and_forall_eq`,
  `isMinimal_tfae`, `isMinimal_principal_iff_isMaximal_complPrincipal_of_ne_univ`,
  `isMinimal_principal_iff_isMaximal_complPrincipal`,
  `isMaximal_iff_exists_singleton_complPrincipal`, and
  `isMaximal_and_principal_iff_exists_singleton_complPrincipal`.
-/

public section

namespace Papers.arxiv_2407_17612

open Set PaperLib

section Preliminaries

/-- The Natkaniec $\Psi$-operator $\Psi_{(\tau, \mathcal{I})}(A) := (A^c)^*{}^c$ associated with an
ideal $\mathcal{I}$ on a topological space $X$. -/
def psiOp {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) : Set X :=
  (TopologicalSpace.localFunction I Aᶜ)ᶜ

/-- Definitional equality unfolding `psiOp`. -/
lemma psiOp_def {X : Type*} [TopologicalSpace X] (I : Order.Ideal (Set X)) (A : Set X) :
    psiOp I A = (TopologicalSpace.localFunction I Aᶜ)ᶜ := by
  rfl

/-- Membership characterization for `psiOp`. -/
@[simp, grind =]
lemma mem_psiOp_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set X)} {A : Set X}
    {x : X} : x ∈ psiOp I A ↔ x ∉ TopologicalSpace.localFunction I Aᶜ := by
  rfl

/-- A subset $A \subseteq X$ is open in the ideal topology $\tau^*(\mathcal{I})$ if and only if
$A \subseteq \Psi_{(\tau, \mathcal{I})}(A)$. -/
theorem subset_psiOp_iff_isOpen_idealTopology {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} {A : Set X} :
    A ⊆ psiOp I A ↔ @IsOpen X (TopologicalSpace.idealTopology I) A := by
  rw [psiOp_def, Set.subset_compl_comm, TopologicalSpace.isOpen_idealTopology_iff]

/-- An ideal topological space $(X, \tau, \mathcal{I})$ is a **Hayashi–Samuel space** if the only
open member of $\mathcal{I}$ is the empty set. -/
def IsHayashiSamuel (X : Type*) [TopologicalSpace X] (I : Order.Ideal (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → U ∈ I → U = ∅

/-- Definitional equality unfolding `IsHayashiSamuel`. -/
lemma isHayashiSamuel_def (X : Type*) [TopologicalSpace X] (I : Order.Ideal (Set X)) :
    IsHayashiSamuel X I = (∀ U : Set X, IsOpen U → U ∈ I → U = ∅) := by
  rfl

/-- Unfolding iff characterization of `IsHayashiSamuel`. -/
@[grind =]
lemma isHayashiSamuel_iff {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set X)} :
    IsHayashiSamuel X I ↔ ∀ U : Set X, IsOpen U → U ∈ I → U = ∅ := by
  rfl

/-- An ideal topological space $(X, \tau, \mathcal{I})$ is Hayashi–Samuel if and only if
$\tau \cap \mathcal{I} = \{\emptyset\}$. -/
theorem isHayashiSamuel_iff_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} :
    IsHayashiSamuel X I ↔ {U : Set X | IsOpen U} ∩ (I : Set (Set X)) = {∅} := by
  rw [isHayashiSamuel_iff]
  constructor
  · intro h
    ext U
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hU, hUI⟩ ↦ h U hU hUI, ?_⟩
    rintro rfl
    exact ⟨isOpen_empty, I.bot_mem⟩
  · intro h U hU hUI
    have hmem : U ∈ ({U : Set X | IsOpen U} ∩ (I : Set (Set X))) := ⟨hU, hUI⟩
    rw [h, Set.mem_singleton_iff] at hmem
    exact hmem

/-- The local function of an intersection of two ideals equals the union of their local
functions: $A^*(\mathcal{I} \cap \mathcal{J}, \tau) = A^*(\mathcal{I}, \tau) \cup
A^*(\mathcal{J}, \tau)$. -/
theorem localFunction_inf {X : Type*} [TopologicalSpace X]
    (I J : Order.Ideal (Set X)) (A : Set X) :
    TopologicalSpace.localFunction (I ⊓ J) A =
      TopologicalSpace.localFunction I A ∪ TopologicalSpace.localFunction J A := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (TopologicalSpace.localFunction_antitone_ideal inf_le_left A)
      (TopologicalSpace.localFunction_antitone_ideal inf_le_right A))
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases TopologicalSpace.notMem_localFunction_iff.mp hnot.1 with ⟨U, hU, hxU, hAU⟩
  rcases TopologicalSpace.notMem_localFunction_iff.mp hnot.2 with ⟨V, hV, hxV, hAV⟩
  have hmem : A ∩ (U ∩ V) ∈ I ⊓ J := by
    rw [Order.Ideal.mem_inf]
    exact ⟨I.lower (Set.inter_subset_inter_right A Set.inter_subset_left) hAU,
      J.lower (Set.inter_subset_inter_right A Set.inter_subset_right) hAV⟩
  exact (TopologicalSpace.mem_localFunction_iff.mp hx) (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩ hmem

/-- Openness in the ideal topology of $\mathcal{I} \cap \mathcal{J}$ is equivalent to openness in
both $\tau^*(\mathcal{I})$ and $\tau^*(\mathcal{J})$. -/
theorem isOpen_idealTopology_inf_iff {X : Type*} [TopologicalSpace X]
    {I J : Order.Ideal (Set X)} {U : Set X} :
    @IsOpen X (TopologicalSpace.idealTopology (I ⊓ J)) U ↔
      @IsOpen X (TopologicalSpace.idealTopology I) U ∧
        @IsOpen X (TopologicalSpace.idealTopology J) U := by
  simp only [TopologicalSpace.isOpen_idealTopology_iff, localFunction_inf, Set.union_subset_iff]

/-- The ideal topology of an intersection of ideals $\mathcal{I} \cap \mathcal{J}$ has open sets
equal to the intersection $\tau^*(\mathcal{I}) \cap \tau^*(\mathcal{J})$, i.e. it equals the
lattice join `idealTopology I ⊔ idealTopology J` in `TopologicalSpace X`. -/
theorem idealTopology_inf {X : Type*} [TopologicalSpace X] (I J : Order.Ideal (Set X)) :
    TopologicalSpace.idealTopology (I ⊓ J) =
      TopologicalSpace.idealTopology I ⊔ TopologicalSpace.idealTopology J :=
  TopologicalSpace.ext (funext fun _ ↦ propext isOpen_idealTopology_inf_iff)

/-- The complement-principal ideal $\mathcal{I}_\epsilon(A) := \{B \subseteq X \mid
B \cap A = \emptyset\}$ associated with a subset $A \subseteq X$. -/
def complPrincipal {X : Type*} (A : Set X) : Order.Ideal (Set X) where
  toLowerSet := ⟨{B : Set X | B ∩ A = ∅}, fun _ _ hCB hBA ↦
    Set.eq_empty_of_subset (Set.inter_subset_inter_left A hCB) hBA⟩
  nonempty' := ⟨∅, Set.empty_inter A⟩
  directed' _ hB _ hC := ⟨_ ∪ _, by
    change (_ ∪ _) ∩ A = ∅
    change _ ∩ A = ∅ at hB hC
    rw [Set.union_inter_distrib_right, hB, hC, Set.empty_union],
    Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional equality unfolding the carrier of `complPrincipal`. -/
lemma complPrincipal_def {X : Type*} (A : Set X) :
    (complPrincipal A : Set (Set X)) = {B : Set X | B ∩ A = ∅} := by
  rfl

/-- Membership characterization for `complPrincipal`. -/
@[simp, grind =]
lemma mem_complPrincipal_iff {X : Type*} {A B : Set X} :
    B ∈ complPrincipal A ↔ B ∩ A = ∅ := by
  rfl

/-- The ideal `complPrincipal A` coincides with the principal ideal generated by $A^c$. -/
theorem complPrincipal_eq_principal_compl {X : Type*} (A : Set X) :
    complPrincipal A = Order.Ideal.principal Aᶜ := by
  ext B
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_complPrincipal_iff, Order.Ideal.mem_principal,
    ← Set.disjoint_iff_inter_eq_empty, Set.subset_compl_iff_disjoint_right]

end Preliminaries

section MaximalIdeals

/-- A proper ideal $\mathcal{I}$ on $X$ is maximal if and only if every ideal $\mathcal{J}$ with
$\mathcal{I} \le \mathcal{J}$ satisfies $\mathcal{I} = \mathcal{J}$ or $\mathcal{J} = \top$. -/
theorem isMaximal_iff_paper {X : Type*} (I : Order.Ideal (Set X)) [I.IsProper] :
    I.IsMaximal ↔ ∀ J : Order.Ideal (Set X), I ≤ J → I = J ∨ J = ⊤ := by
  constructor
  · intro h J hIJ
    rcases eq_or_lt_of_le hIJ with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (h.isCoatom.2 J hlt)
  · intro h
    refine Order.Ideal.isMaximal_iff_isCoatom.mpr ⟨‹I.IsProper›.ne_top, fun J hIJ ↦ ?_⟩
    exact (h J hIJ.le).resolve_left hIJ.ne

/-- A proper ideal $\mathcal{I}$ on $X$ is maximal if and only if it is prime: whenever
$A \cap B \in \mathcal{I}$, either $A \in \mathcal{I}$ or $B \in \mathcal{I}$. -/
theorem isMaximal_iff_inter_mem {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    I.IsMaximal ↔ ∀ A B : Set X, A ∩ B ∈ I → A ∈ I ∨ B ∈ I :=
  ⟨fun h A B hAB ↦ h.isPrime.mem_or_mem (x := A) (y := B) hAB,
    fun h ↦ (Order.Ideal.IsPrime.of_mem_or_mem (fun {A B} ↦ h A B)).isMaximal⟩

/-- A proper ideal $\mathcal{I}$ on $X$ is maximal if and only if $A \in \mathcal{I}$ or
$A^c \in \mathcal{I}$ for every $A \subseteq X$. -/
theorem isMaximal_iff_mem_or_compl_mem {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    I.IsMaximal ↔ ∀ A : Set X, A ∈ I ∨ Aᶜ ∈ I :=
  ⟨fun h A ↦ h.isPrime.mem_or_compl_mem (x := A),
    fun h ↦ (Order.Ideal.isPrime_of_mem_or_compl_mem (fun {A} ↦ h A)).isMaximal⟩

/-- If $\mathcal{I}$ is a maximal ideal on $(X, \tau)$, then for every subset $A \subseteq X$,
either $A^* = \emptyset$ or $(A^c)^* = \emptyset$. -/
theorem localFunction_eq_empty_or_compl_of_isMaximal {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} [I.IsMaximal] (A : Set X) :
    TopologicalSpace.localFunction I A = ∅ ∨ TopologicalSpace.localFunction I Aᶜ = ∅ :=
  ((Order.Ideal.IsMaximal.isPrime (I := I)).mem_or_compl_mem (x := A)).imp
    TopologicalSpace.localFunction_mem_eq_empty
    TopologicalSpace.localFunction_mem_eq_empty

/-- If $\mathcal{I}$ is a maximal ideal on $(X, \tau)$, then every subset $A \subseteq X$ is
closed or open in $\tau^*(\mathcal{I})$. -/
theorem isClosed_or_isOpen_idealTopology_of_isMaximal {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} [I.IsMaximal] (A : Set X) :
    @IsClosed X (TopologicalSpace.idealTopology I) A ∨
      @IsOpen X (TopologicalSpace.idealTopology I) A := by
  rcases localFunction_eq_empty_or_compl_of_isMaximal (I := I) A with hA | hAc
  · left
    rw [TopologicalSpace.isClosed_idealTopology_iff, hA]
    exact Set.empty_subset A
  · right
    rw [← subset_psiOp_iff_isOpen_idealTopology, psiOp_def, hAc, Set.compl_empty]
    exact Set.subset_univ A

/-- If $\mathcal{I}$ is a maximal ideal on $(X, \tau)$, then $(X, \tau^*(\mathcal{I}))$ is a $T_0$
space. -/
theorem t0Space_idealTopology_of_isMaximal {X : Type*} [TopologicalSpace X]
    {I : Order.Ideal (Set X)} [I.IsMaximal] :
    @T0Space X (TopologicalSpace.idealTopology I) := by
  refine @T0Space.mk X (TopologicalSpace.idealTopology I) fun x y hxy ↦ ?_
  rcases isClosed_or_isOpen_idealTopology_of_isMaximal (I := I) ({x} : Set X) with
    hclosed | hopen
  · by_contra hne
    have hmem : y ∈ ({x} : Set X)ᶜ := fun hy ↦ hne (Set.mem_singleton_iff.mp hy).symm
    have hopenCompl : @IsOpen X (TopologicalSpace.idealTopology I) ({x} : Set X)ᶜ :=
      @IsClosed.isOpen_compl X (TopologicalSpace.idealTopology I) ({x} : Set X) hclosed
    have hin := (@inseparable_iff_forall_isOpen X (TopologicalSpace.idealTopology I) x y).mp hxy
      ({x} : Set X)ᶜ hopenCompl
    exact (hin.mpr hmem) rfl
  · exact ((@inseparable_iff_forall_isOpen X (TopologicalSpace.idealTopology I) x y).mp hxy
      {x} hopen).mp rfl |>.symm

end MaximalIdeals

section MinimalIdeals

/-- A proper ideal $\mathcal{I} \neq \bot$ on $X$ is **minimal** if every ideal $\mathcal{J}$ with
$\mathcal{J} \le \mathcal{I}$ satisfies $\mathcal{I} = \mathcal{J}$ or $\mathcal{J} = \bot$. -/
@[mk_iff]
class IsMinimal {X : Type*} (I : Order.Ideal (Set X)) : Prop extends I.IsProper where
  /-- The ideal is strictly larger than the bottom ideal $\{\emptyset\}$. -/
  ne_bot : I ≠ ⊥
  /-- Every ideal contained in `I` equals `I` or `⊥`. -/
  minimal_le : ∀ ⦃J : Order.Ideal (Set X)⦄, J ≤ I → I = J ∨ J = ⊥

/-- An ideal `I` is minimal if and only if it is proper and an order atom in
`Order.Ideal (Set X)`. -/
theorem isMinimal_iff_isAtom {X : Type*} {I : Order.Ideal (Set X)} :
    IsMinimal I ↔ I.IsProper ∧ IsAtom I := by
  constructor
  · intro h
    exact ⟨h.toIsProper, h.ne_bot, fun J hJI ↦ (h.minimal_le hJI.le).resolve_left hJI.ne'⟩
  · rintro ⟨hprop, hatom⟩
    exact {
      toIsProper := hprop
      ne_bot := hatom.ne_bot
      minimal_le := fun J hJI ↦ (hatom.le_iff.mp hJI).elim Or.inr (Or.inl ∘ Eq.symm)
    }

/-- Characterization of `IsMinimal` for a proper ideal matching the paper's definition. -/
theorem isMinimal_iff_paper {X : Type*} (I : Order.Ideal (Set X)) [I.IsProper] :
    IsMinimal I ↔ I ≠ ⊥ ∧ ∀ J : Order.Ideal (Set X), J ≤ I → I = J ∨ J = ⊥ :=
  ⟨fun h ↦ ⟨h.ne_bot, fun J hJI ↦ h.minimal_le (J := J) hJI⟩,
    fun ⟨hne, hmin⟩ ↦ ⟨hne, fun J hJI ↦ hmin J hJI⟩⟩

private lemma mem_ideal_bot_iff {X : Type*} {A : Set X} :
    A ∈ (⊥ : Order.Ideal (Set X)) ↔ A = ∅ := by
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
    Set.subset_empty_iff]

private lemma ideal_ne_bot_iff {X : Type*} {I : Order.Ideal (Set X)} :
    I ≠ ⊥ ↔ ∃ A ∈ I, A ≠ ∅ := by
  rw [ne_eq, ← le_bot_iff]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    exact h fun A hA ↦ mem_ideal_bot_iff.mpr (hnone A hA)
  · rintro ⟨A, hAI, hAne⟩ hle
    exact hAne (mem_ideal_bot_iff.mp (hle hAI))

/-- A proper ideal $\mathcal{I}$ on $X$ is minimal if and only if $\mathcal{I} \neq \bot$ and
every two nonempty members of $\mathcal{I}$ are equal. -/
theorem isMinimal_iff_ne_bot_and_forall_eq {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    IsMinimal I ↔ I ≠ ⊥ ∧ ∀ A ∈ I, ∀ B ∈ I, A ≠ ∅ → B ≠ ∅ → A = B := by
  constructor
  · intro h
    refine ⟨h.ne_bot, fun A hAI B hBI hAne hBne ↦ ?_⟩
    have hPA_ne : Order.Ideal.principal A ≠ ⊥ :=
      ideal_ne_bot_iff.mpr ⟨A, Order.Ideal.mem_principal_self, hAne⟩
    have hPB_ne : Order.Ideal.principal B ≠ ⊥ :=
      ideal_ne_bot_iff.mpr ⟨B, Order.Ideal.mem_principal_self, hBne⟩
    have hIA : I = Order.Ideal.principal A :=
      (h.minimal_le (Order.Ideal.principal_le_iff.mpr hAI)).resolve_right hPA_ne
    have hIB : I = Order.Ideal.principal B :=
      (h.minimal_le (Order.Ideal.principal_le_iff.mpr hBI)).resolve_right hPB_ne
    have hPeq : Order.Ideal.principal A = Order.Ideal.principal B := hIA.symm.trans hIB
    refine Set.Subset.antisymm ?_ ?_
    · have hAB : A ∈ Order.Ideal.principal B := hPeq ▸ Order.Ideal.mem_principal_self
      exact Order.Ideal.mem_principal.mp hAB
    · have hBA : B ∈ Order.Ideal.principal A := hPeq.symm ▸ Order.Ideal.mem_principal_self
      exact Order.Ideal.mem_principal.mp hBA
  · rintro ⟨hne, heq⟩
    refine ⟨hne, fun J hJI ↦ ?_⟩
    rcases eq_or_ne J ⊥ with rfl | hJne
    · exact Or.inr rfl
    · left
      obtain ⟨B, hBJ, hBne⟩ := ideal_ne_bot_iff.mp hJne
      refine le_antisymm (fun C hCI ↦ ?_) hJI
      rcases eq_or_ne C ∅ with rfl | hCne
      · exact J.bot_mem
      · rw [heq C hCI B (hJI hBJ) hCne hBne]
        exact hBJ

/-- Without the hypothesis `I ≠ ⊥`, a proper ideal whose nonempty members are all equal need not
be minimal: `⊥` on `ℝ` is a counterexample. -/
theorem exists_isProper_forall_eq_not_isMinimal :
    ∃ (X : Type) (I : Order.Ideal (Set X)),
      I.IsProper ∧ (∀ A ∈ I, ∀ B ∈ I, A ≠ ∅ → B ≠ ∅ → A = B) ∧ ¬ IsMinimal I := by
  refine ⟨ℝ, ⊥, ?_, ?_, fun h ↦ h.ne_bot rfl⟩
  · rw [← Order.Ideal.principal_bot, Order.Ideal.isProper_principal_iff]
    exact Set.empty_ne_univ
  · intro A hA _ _ hAne _
    exact absurd (mem_ideal_bot_iff.mp hA) hAne

private lemma tfae_of_cycle_132 {P Q R : Prop} (hpr : P → R) (hrq : R → Q) (hqp : Q → P) :
    List.TFAE [P, Q, R] := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hp ↦ hrq (hpr hp), hqp⟩
  · exact ⟨hpr, fun hr ↦ hqp (hrq hr)⟩
  · exact ⟨hqp, fun hp ↦ hrq (hpr hp)⟩
  · exact Iff.rfl
  · exact ⟨fun hq ↦ hpr (hqp hq), hrq⟩
  · exact ⟨fun hr ↦ hqp (hrq hr), hpr⟩
  · exact ⟨hrq, fun hq ↦ hpr (hqp hq)⟩
  · exact Iff.rfl

/-- Equivalence of three characterizations of minimal proper ideals: minimality, cardinality $2$,
and generation by a singleton subset. -/
theorem isMinimal_tfae {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    List.TFAE [IsMinimal I, Cardinal.mk (I : Set (Set X)) = 2,
      ∃ A : Set X, A.encard = 1 ∧ I = Order.Ideal.principal A] := by
  refine tfae_of_cycle_132 ?_ ?_ ?_
  · intro hmin
    have hne := (isMinimal_iff_ne_bot_and_forall_eq.mp hmin).1
    have heq := (isMinimal_iff_ne_bot_and_forall_eq.mp hmin).2
    obtain ⟨A, hAI, hAne⟩ := ideal_ne_bot_iff.mp hne
    obtain ⟨x, hxA⟩ := Set.nonempty_iff_ne_empty.mpr hAne
    have hxI : ({x} : Set X) ∈ I := I.lower (Set.singleton_subset_iff.mpr hxA) hAI
    refine ⟨{x}, Set.encard_singleton x, ?_⟩
    refine le_antisymm (fun B hBI ↦ ?_) (Order.Ideal.principal_le_iff.mpr hxI)
    rcases eq_or_ne B ∅ with rfl | hBne
    · exact Order.Ideal.bot_mem _
    · rw [heq B hBI {x} hxI hBne (Set.singleton_ne_empty x)]
      exact Order.Ideal.mem_principal_self
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hA
    have hset : (Order.Ideal.principal ({x} : Set X) : Set (Set X)) = {∅, {x}} := by
      ext B
      simp only [SetLike.mem_coe, Order.Ideal.mem_principal, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.subset_singleton_iff_eq]
    rw [hset]
    have hnc : ({∅, {x}} : Set (Set X)).ncard = 2 :=
      Set.ncard_pair (Set.singleton_ne_empty x).symm
    rw [← Nat.card_coe_set_eq, ← Cardinal.toNat_mk] at hnc
    exact Cardinal.toNat_eq_ofNat.mp hnc
  · intro hcard
    have hnc : (I : Set (Set X)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq, ← Cardinal.toNat_mk, hcard]
      simp
    obtain ⟨A, B, hAB, hset⟩ := Set.ncard_eq_two.mp hnc
    have hempty : (∅ : Set X) ∈ (I : Set (Set X)) := I.bot_mem
    rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hempty
    have hform : ∃ C : Set X, C ≠ ∅ ∧ (I : Set (Set X)) = {∅, C} := by
      rcases hempty with rfl | rfl
      · exact ⟨B, hAB.symm, hset⟩
      · exact ⟨A, hAB, by rw [hset, Set.pair_comm]⟩
    obtain ⟨C, hCne, hIC⟩ := hform
    refine isMinimal_iff_ne_bot_and_forall_eq.mpr ⟨?_, ?_⟩
    · refine ideal_ne_bot_iff.mpr ⟨C, ?_, hCne⟩
      change C ∈ (I : Set (Set X))
      rw [hIC]
      exact Or.inr rfl
    · intro U hUI V hVI hUne hVne
      change U ∈ (I : Set (Set X)) at hUI
      change V ∈ (I : Set (Set X)) at hVI
      rw [hIC, Set.mem_insert_iff, Set.mem_singleton_iff] at hUI hVI
      rw [hUI.resolve_left hUne, hVI.resolve_left hVne]

/-- A proper ideal on $X$ is minimal if and only if its finite cardinality `Nat.card` is $2$. -/
theorem isMinimal_iff_natCard_eq_two {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    IsMinimal I ↔ Nat.card (I : Set (Set X)) = 2 := by
  have h12 : IsMinimal I ↔ Cardinal.mk (I : Set (Set X)) = 2 :=
    (isMinimal_tfae (I := I)).out 1 2
  rw [h12, ← Cardinal.toNat_eq_ofNat, Cardinal.toNat_mk]

/-- A proper ideal on $X$ is minimal if and only if it is the principal ideal generated by some
subset of `Set.ncard` equal to $1$. -/
theorem isMinimal_iff_exists_ncard_eq_one {X : Type*} {I : Order.Ideal (Set X)} [I.IsProper] :
    IsMinimal I ↔ ∃ A : Set X, A.ncard = 1 ∧ I = Order.Ideal.principal A := by
  have h13 : IsMinimal I ↔ ∃ A : Set X, A.encard = 1 ∧ I = Order.Ideal.principal A :=
    (isMinimal_tfae (I := I)).out 1 3
  rw [h13]
  refine exists_congr fun A ↦ and_congr_left fun _ ↦ ?_
  rw [Set.encard_eq_one, Set.ncard_eq_one]

/-- On any nontrivial type $X$, the principal ideal generated by any singleton `{x}` is minimal. -/
theorem isMinimal_principal_singleton {X : Type*} [Nontrivial X] (x : X) :
    IsMinimal (Order.Ideal.principal ({x} : Set X)) := by
  have hne : ({x} : Set X) ≠ Set.univ := by
    intro huniv
    obtain ⟨y, hy⟩ := exists_ne x
    have hy_mem : y ∈ ({x} : Set X) := huniv.symm ▸ Set.mem_univ y
    exact hy (Set.mem_singleton_iff.mp hy_mem)
  have hprop : (Order.Ideal.principal ({x} : Set X)).IsProper :=
    Order.Ideal.isProper_principal_iff.mpr hne
  have h13 : IsMinimal (Order.Ideal.principal ({x} : Set X)) ↔
      ∃ A : Set X, A.encard = 1 ∧ Order.Ideal.principal ({x} : Set X) = Order.Ideal.principal A :=
    (isMinimal_tfae (I := Order.Ideal.principal ({x} : Set X))).out 1 3
  exact h13.mpr ⟨{x}, Set.encard_singleton x, rfl⟩

/-- For any point $x \in X$, the complement-principal ideal `complPrincipal {x}` is maximal. -/
theorem isMaximal_complPrincipal_singleton {X : Type*} (x : X) :
    (complPrincipal ({x} : Set X)).IsMaximal := by
  have hprop : (complPrincipal ({x} : Set X)).IsProper := by
    refine Order.Ideal.isProper_of_notMem (p := {x}) ?_
    simp [Set.singleton_ne_empty]
  refine isMaximal_iff_mem_or_compl_mem.mpr fun B ↦ ?_
  by_cases hx : x ∈ B
  · right
    rw [mem_complPrincipal_iff, Set.inter_singleton_eq_empty]
    exact fun hxc ↦ hxc hx
  · left
    rw [mem_complPrincipal_iff, Set.inter_singleton_eq_empty]
    exact hx

/-- When $A \neq \mathrm{Set.univ}$, the principal ideal `Order.Ideal.principal A` is minimal if
and only if the complement-principal ideal `complPrincipal A` is maximal. -/
theorem isMinimal_principal_iff_isMaximal_complPrincipal_of_ne_univ {X : Type*} {A : Set X}
    (hA : A ≠ Set.univ) :
    IsMinimal (Order.Ideal.principal A) ↔ (complPrincipal A).IsMaximal := by
  have hprop : (Order.Ideal.principal A).IsProper := Order.Ideal.isProper_principal_iff.mpr hA
  constructor
  · intro hmin
    obtain ⟨B, hB, hP⟩ := ((isMinimal_tfae (I := Order.Ideal.principal A)).out 1 3).mp hmin
    have hAB : A = B := by
      refine Set.Subset.antisymm ?_ ?_
      · exact Order.Ideal.mem_principal.mp (hP ▸ Order.Ideal.mem_principal_self)
      · exact Order.Ideal.mem_principal.mp (hP.symm ▸ Order.Ideal.mem_principal_self)
    subst hAB
    obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hB
    exact isMaximal_complPrincipal_singleton x
  · intro hmax
    have hpropC : (complPrincipal A).IsProper := hmax.toIsProper
    have hAne : A.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hpropC.top_notMem
      change Set.univ ∈ complPrincipal A
      rw [mem_complPrincipal_iff, Set.univ_inter, hempty]
    obtain ⟨x, hxA⟩ := hAne
    have hx_notMem : ({x} : Set X) ∉ complPrincipal A := by
      rw [mem_complPrincipal_iff, Set.singleton_inter_of_mem hxA]
      exact Set.singleton_ne_empty x
    have hxc_mem : ({x} : Set X)ᶜ ∈ complPrincipal A :=
      (isMaximal_iff_mem_or_compl_mem.mp hmax {x}).resolve_left hx_notMem
    rw [mem_complPrincipal_iff] at hxc_mem
    have hAx : A = {x} := Set.Subset.antisymm
      (fun y hy ↦ by_contra fun hyx ↦ Set.eq_empty_iff_forall_notMem.mp hxc_mem y ⟨hyx, hy⟩)
      (Set.singleton_subset_iff.mpr hxA)
    subst hAx
    have h13 : IsMinimal (Order.Ideal.principal ({x} : Set X)) ↔
        ∃ B : Set X, B.encard = 1 ∧ Order.Ideal.principal ({x} : Set X) = Order.Ideal.principal B :=
      (isMinimal_tfae (I := Order.Ideal.principal ({x} : Set X))).out 1 3
    exact h13.mpr ⟨{x}, Set.encard_singleton x, rfl⟩

/-- On any nontrivial type $X$, the principal ideal `Order.Ideal.principal A` is minimal if and
only if `complPrincipal A` is maximal for every $A \subseteq X$. -/
theorem isMinimal_principal_iff_isMaximal_complPrincipal {X : Type*} [Nontrivial X] (A : Set X) :
    IsMinimal (Order.Ideal.principal A) ↔ (complPrincipal A).IsMaximal := by
  by_cases hA : A = Set.univ
  · subst hA
    refine iff_of_false ?_ ?_
    · intro hmin
      exact hmin.toIsProper.ne_top Order.Ideal.principal_top
    · intro hmax
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have hx_notMem : ({x} : Set X) ∉ complPrincipal Set.univ := by
        simp [Set.singleton_ne_empty]
      have hxc_mem : ({x} : Set X)ᶜ ∈ complPrincipal Set.univ :=
        (isMaximal_iff_mem_or_compl_mem.mp hmax {x}).resolve_left hx_notMem
      rw [mem_complPrincipal_iff, Set.inter_univ, Set.compl_empty_iff] at hxc_mem
      have hy_mem : y ∈ ({x} : Set X) := hxc_mem.symm ▸ Set.mem_univ y
      exact hxy (Set.mem_singleton_iff.mp hy_mem).symm
  · exact isMinimal_principal_iff_isMaximal_complPrincipal_of_ne_univ hA

/-- Without `A ≠ Set.univ` (or `[Nontrivial X]`), `complPrincipal A` can be maximal while
`Order.Ideal.principal A` is not proper and hence not minimal (witnessed on `Unit` with
`A = Set.univ`). -/
theorem exists_nonempty_complPrincipal_isMaximal_not_isMinimal_principal :
    ∃ (X : Type) (_ : Nonempty X) (A : Set X),
      (complPrincipal A).IsMaximal ∧ ¬ IsMinimal (Order.Ideal.principal A) := by
  refine ⟨Unit, ⟨()⟩, Set.univ, ?_, ?_⟩
  · have huniv : (Set.univ : Set Unit) = {()} := by
      ext u
      simp
    rw [huniv]
    exact isMaximal_complPrincipal_singleton ()
  · intro hmin
    exact hmin.toIsProper.ne_top Order.Ideal.principal_top

/-- Every ideal of the form `complPrincipal A` for a singleton `A` is maximal. -/
theorem isMaximal_of_eq_complPrincipal_singleton {X : Type*} {I : Order.Ideal (Set X)}
    {A : Set X} (hA : A.encard = 1) (hI : I = complPrincipal A) : I.IsMaximal := by
  obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hA
  subst hI
  exact isMaximal_complPrincipal_singleton x

/-- On a finite type $X$, a proper ideal $\mathcal{I}$ is maximal if and only if
$\mathcal{I} = \mathcal{I}_\epsilon(A)$ for some singleton subset $A \subseteq X$. -/
theorem isMaximal_iff_exists_singleton_complPrincipal {X : Type*} [Finite X]
    {I : Order.Ideal (Set X)} [I.IsProper] :
    I.IsMaximal ↔ ∃ A : Set X, A.encard = 1 ∧ I = complPrincipal A := by
  constructor
  · intro hmax
    have hex : ∃ x : X, ({x} : Set X) ∉ I := by
      by_contra hnone
      push Not at hnone
      have hsup : (⨆ x : X, ({x} : Set X)) ∈ I := Order.Ideal.iSup_mem_iff.mpr hnone
      have huniv : (⨆ x : X, ({x} : Set X)) = Set.univ := by
        ext y
        simp
      rw [huniv] at hsup
      exact ‹I.IsProper›.top_notMem hsup
    obtain ⟨x, hxI⟩ := hex
    have hle : I ≤ complPrincipal {x} := by
      intro B hBI
      rw [mem_complPrincipal_iff, Set.inter_singleton_eq_empty]
      intro hxB
      exact hxI (I.lower (Set.singleton_subset_iff.mpr hxB) hBI)
    have heq : I = complPrincipal {x} := by
      rcases (isMaximal_iff_paper I).mp hmax (complPrincipal {x}) hle with h | htop
      · exact h
      · exact absurd htop (isMaximal_complPrincipal_singleton x).toIsProper.ne_top
    exact ⟨{x}, Set.encard_singleton x, heq⟩
  · rintro ⟨A, hA, hI⟩
    exact isMaximal_of_eq_complPrincipal_singleton hA hI

/-- On an arbitrary type $X$, a proper ideal $\mathcal{I}$ is maximal and principal if and only if
$\mathcal{I} = \mathcal{I}_\epsilon(A)$ for some singleton subset $A \subseteq X$. -/
theorem isMaximal_and_principal_iff_exists_singleton_complPrincipal {X : Type*}
    {I : Order.Ideal (Set X)} [I.IsProper] :
    (I.IsMaximal ∧ ∃ S : Set X, I = Order.Ideal.principal S) ↔
      ∃ A : Set X, A.encard = 1 ∧ I = complPrincipal A := by
  constructor
  · rintro ⟨hmax, S, rfl⟩
    have hne : S ≠ Set.univ :=
      Order.Ideal.isProper_principal_iff.mp ‹(Order.Ideal.principal S).IsProper›
    obtain ⟨x, hxS⟩ : ∃ x : X, x ∉ S := by
      by_contra hnone
      push Not at hnone
      exact hne (Set.eq_univ_of_forall hnone)
    have hle : Order.Ideal.principal S ≤ complPrincipal {x} := by
      intro B hBS
      rw [mem_complPrincipal_iff, Set.inter_singleton_eq_empty]
      exact fun hxB ↦ hxS (Order.Ideal.mem_principal.mp hBS hxB)
    have heq : Order.Ideal.principal S = complPrincipal {x} := by
      rcases (isMaximal_iff_paper (Order.Ideal.principal S)).mp hmax
        (complPrincipal {x}) hle with h | htop
      · exact h
      · exact absurd htop (isMaximal_complPrincipal_singleton x).toIsProper.ne_top
    exact ⟨{x}, Set.encard_singleton x, heq⟩
  · rintro ⟨A, hA, hI⟩
    exact ⟨isMaximal_of_eq_complPrincipal_singleton hA hI, Aᶜ,
      hI.trans (complPrincipal_eq_principal_compl A)⟩

/-- On an infinite type such as `ℕ`, there exists a maximal ideal extending `Order.Ideal.finite ℕ`
which is not of the form `complPrincipal A` for any singleton `A`. -/
theorem exists_infinite_isMaximal_ne_complPrincipal_singleton :
    ∃ I : Order.Ideal (Set ℕ), I.IsMaximal ∧ ∀ A : Set ℕ, A.encard = 1 → I ≠ complPrincipal A := by
  have hprop : (Order.Ideal.finite ℕ).IsProper := by
    refine Order.Ideal.isProper_iff_top_notMem.mpr ?_
    rw [Set.top_eq_univ, Order.Ideal.mem_finite]
    exact Set.infinite_univ
  obtain ⟨I, hle, hmax⟩ := hprop.exists_le_maximal
  refine ⟨I, hmax, fun A hA hI ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hA
  have hmem : ({x} : Set ℕ) ∈ I := hle (Order.Ideal.mem_finite.mpr (Set.finite_singleton x))
  rw [hI, mem_complPrincipal_iff, Set.inter_self] at hmem
  exact Set.singleton_ne_empty x hmem

end MinimalIdeals

end Papers.arxiv_2407_17612
