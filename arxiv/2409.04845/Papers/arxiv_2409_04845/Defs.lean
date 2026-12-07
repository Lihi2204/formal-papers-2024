module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano,
   "Algebraic Representations of Entropy and Fixed-Parity Information Quantities",
   arXiv:2409.04845 (v1), https://arxiv.org/abs/2409.04845. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.MultiSet

/-!
# Core Definitions for Logarithmic Decomposition Atoms, Ideals, and Interior Loss

Core data structures and operations for Keenan J. A. Down and Pedro A. M. Mediano,
*Algebraic Representations of Entropy and Fixed-Parity Information Quantities*
(`arXiv:2409.04845v1`): decomposition atoms $\Delta\Omega$, atom degree and multiplication,
restriction, order ideals (upper-sets) and minimal generators, variable contents $\Delta X$,
interior loss signed measure $\mu$, and multivariate Shannon co-information.

## Main declarations

- `Papers.arxiv_2409_04845.deltaOmega`, `Papers.arxiv_2409_04845.atomDegree`,
  `Papers.arxiv_2409_04845.atomMul`, `Papers.arxiv_2409_04845.restrictAtoms`.
- `Papers.arxiv_2409_04845.IsAtomIdeal`, `Papers.arxiv_2409_04845.idealGen`,
  `Papers.arxiv_2409_04845.principalIdeal`, `Papers.arxiv_2409_04845.minGenerators`.
- `Papers.arxiv_2409_04845.varContent`, `Papers.arxiv_2409_04845.coInfoContent`.
- `Papers.arxiv_2409_04845.interiorLoss`, `Papers.arxiv_2409_04845.atomSetMeasure`,
  `Papers.arxiv_2409_04845.pmfCoInfoReal`.

## Source correspondence

In `main.tex` (`arXiv:2409.04845v1`):
- Definition 2 and Appendix A complex definition: `deltaOmega`, `card_deltaOmega`
  (recording the exact count $2^{|\Omega|} - |\Omega| - 1$ for nonempty finite $\Omega$,
  matching Corollary 17; Appendix A prose writes $2^{|\Omega|} - |\Omega|$).
- Definition 3: `varContent`, `mem_varContent_iff`, `coInfoContent`.
- Section 2.2 order ideals, degree, multiplication, and generators: `atomDegree`, `atomMul`,
  `IsAtomIdeal`, `idealGen`, `minGenerators`.
- Section 3 restriction definition: `restrictAtoms`, `principalIdeal`.
- Appendix A interior loss definition: `subsetSelfLog`, `interiorLoss`, `atomSetMeasure`.
- Section 1 co-information formula: `pmfCoInfoReal`.
-/

namespace Papers.arxiv_2409_04845

public section

noncomputable section

open scoped BigOperators ENNReal
open Finset InformationTheory PaperLib.InformationTheory

section BasicOps

variable {Ω : Type*}

/-- Degree of an atom $S \subseteq \Omega$, defined as its cardinality $|S|$. -/
@[expose] def atomDegree (S : Finset Ω) : ℕ := S.card

/-- Definitional unfolding of `atomDegree`. -/
lemma atomDegree_def (S : Finset Ω) : atomDegree S = S.card := rfl

/-- Multiplicative union operation $b_S b_T = b_{S \cup T}$ on subsets of $\Omega$. -/
@[expose] def atomMul [DecidableEq Ω] (S T : Finset Ω) : Finset Ω := S ∪ T

/-- Definitional unfolding of `atomMul`. -/
lemma atomMul_def [DecidableEq Ω] (S T : Finset Ω) : atomMul S T = S ∪ T := rfl

/-- Restriction $W_U = \{S \in W \mid S \subseteq U\}$ of a collection of atoms to $U$. -/
@[expose] def restrictAtoms [DecidableEq Ω] (W : Finset (Finset Ω)) (U : Finset Ω) :
    Finset (Finset Ω) :=
  W.filter fun S ↦ S ⊆ U

/-- Definitional unfolding of `restrictAtoms`. -/
lemma restrictAtoms_def [DecidableEq Ω] (W : Finset (Finset Ω)) (U : Finset Ω) :
    restrictAtoms W U = W.filter fun S ↦ S ⊆ U := rfl

/-- Membership characterization for `restrictAtoms`. -/
@[simp, grind =] lemma mem_restrictAtoms [DecidableEq Ω] {W : Finset (Finset Ω)}
    {U S : Finset Ω} : S ∈ restrictAtoms W U ↔ S ∈ W ∧ S ⊆ U := by
  simp [restrictAtoms_def]

/-- The minimal (inclusion-minimal) generating set of a collection of atoms `J`. -/
@[expose] def minGenerators [DecidableEq Ω] (J : Finset (Finset Ω)) : Finset (Finset Ω) :=
  J.filter fun S ↦ ∀ T ∈ J, T ⊆ S → T = S

/-- Definitional unfolding of `minGenerators`. -/
lemma minGenerators_def [DecidableEq Ω] (J : Finset (Finset Ω)) :
    minGenerators J = J.filter fun S ↦ ∀ T ∈ J, T ⊆ S → T = S := rfl

/-- Membership characterization for `minGenerators`. -/
@[simp, grind =] lemma mem_minGenerators [DecidableEq Ω] {J : Finset (Finset Ω)}
    {S : Finset Ω} : S ∈ minGenerators J ↔ S ∈ J ∧ ∀ T ∈ J, T ⊆ S → T = S := by
  simp [minGenerators_def]

end BasicOps

section AtomsAndIdeals

/-- The logarithmic decomposition complex $\Delta\Omega$ of all subsets $S \subseteq \Omega$ with
$|S| \ge 2$. -/
@[expose] def deltaOmega (Ω : Type*) [Fintype Ω] : Finset (Finset Ω) :=
  Finset.univ.filter fun S : Finset Ω ↦ 2 ≤ S.card

/-- Definitional unfolding of `deltaOmega`. -/
lemma deltaOmega_def (Ω : Type*) [Fintype Ω] :
    deltaOmega Ω = Finset.univ.filter fun S : Finset Ω ↦ 2 ≤ S.card := rfl

variable {Ω : Type*} [Fintype Ω]

/-- Membership characterization for `deltaOmega`. -/
@[simp, grind =] lemma mem_deltaOmega {S : Finset Ω} : S ∈ deltaOmega Ω ↔ 2 ≤ S.card := by
  simp [deltaOmega_def]

/-- Number of atoms in $\Delta\Omega$ for a nonempty finite outcome space $\Omega$ is
$2^{|\Omega|} - |\Omega| - 1$. -/
theorem card_deltaOmega [Nonempty Ω] :
    (deltaOmega Ω).card = 2 ^ Fintype.card Ω - Fintype.card Ω - 1 := by
  classical
  have hcompl : (Finset.univ : Finset (Finset Ω)) \ deltaOmega Ω =
      insert ∅ (Finset.univ.image singleton) := by
    ext S
    simp only [mem_sdiff, mem_univ, true_and, mem_deltaOmega, not_le, mem_insert, mem_image]
    constructor
    · intro hlt
      obtain h0 | h1 : S.card = 0 ∨ S.card = 1 := by omega
      · left; exact card_eq_zero.mp h0
      · obtain ⟨a, ha⟩ := card_eq_one.mp h1
        right; exact ⟨a, ha.symm⟩
    · rintro (rfl | ⟨a, rfl⟩) <;> simp
  have hsub : deltaOmega Ω ⊆ Finset.univ := filter_subset _ _
  have hdisj : (∅ : Finset Ω) ∉ Finset.univ.image (singleton : Ω → Finset Ω) := by simp
  have hinj : Set.InjOn (singleton : Ω → Finset Ω) ↑(Finset.univ : Finset Ω) :=
    fun _ _ _ _ h ↦ singleton_injective h
  have hcard_compl : ((Finset.univ : Finset (Finset Ω)) \ deltaOmega Ω).card =
      Fintype.card Ω + 1 := by
    rw [hcompl, card_insert_of_notMem hdisj, card_image_of_injOn hinj, card_univ, add_comm]
  have hsum := card_sdiff_add_card_eq_card hsub
  rw [hcard_compl, card_univ, Fintype.card_finset] at hsum
  omega

/-- Predicate asserting that `J` is an order ideal (upper-set) inside $\Delta\Omega$:
`J ⊆ deltaOmega Ω` and `J` is upward-closed under subset inclusion within $\Delta\Omega$. -/
@[expose] def IsAtomIdeal (J : Finset (Finset Ω)) : Prop :=
  J ⊆ deltaOmega Ω ∧ ∀ ⦃S T : Finset Ω⦄, S ∈ J → T ∈ deltaOmega Ω → S ⊆ T → T ∈ J

/-- Definitional unfolding of `IsAtomIdeal`. -/
lemma isAtomIdeal_def (J : Finset (Finset Ω)) :
    IsAtomIdeal J =
      (J ⊆ deltaOmega Ω ∧ ∀ ⦃S T : Finset Ω⦄, S ∈ J → T ∈ deltaOmega Ω → S ⊆ T → T ∈ J) := rfl

/-- Equivalence characterization of `IsAtomIdeal`. -/
@[grind =] lemma isAtomIdeal_iff {J : Finset (Finset Ω)} :
    IsAtomIdeal J ↔
      J ⊆ deltaOmega Ω ∧ ∀ ⦃S T : Finset Ω⦄, S ∈ J → T ∈ deltaOmega Ω → S ⊆ T → T ∈ J :=
  Iff.rfl

/-- The order ideal $\langle G \rangle \subseteq \Delta\Omega$ generated by `G : Finset (Finset Ω)`.
-/
@[expose] def idealGen [DecidableEq Ω] (G : Finset (Finset Ω)) : Finset (Finset Ω) :=
  (deltaOmega Ω).filter fun T ↦ ∃ g ∈ G, g ⊆ T

/-- Definitional unfolding of `idealGen`. -/
lemma idealGen_def [DecidableEq Ω] (G : Finset (Finset Ω)) :
    idealGen G = (deltaOmega Ω).filter fun T ↦ ∃ g ∈ G, g ⊆ T := rfl

/-- Membership characterization for `idealGen`. -/
@[simp, grind =] lemma mem_idealGen [DecidableEq Ω] {G : Finset (Finset Ω)} {T : Finset Ω} :
    T ∈ idealGen G ↔ T ∈ deltaOmega Ω ∧ ∃ g ∈ G, g ⊆ T := by
  simp [idealGen_def]

/-- Every generated collection `idealGen G` is an `IsAtomIdeal`. -/
theorem isAtomIdeal_idealGen [DecidableEq Ω] (G : Finset (Finset Ω)) :
    IsAtomIdeal (idealGen G) := by
  refine ⟨filter_subset _ _, fun S T hS hT hST ↦ ?_⟩
  rcases mem_idealGen.mp hS with ⟨_, g, hgG, hgS⟩
  exact mem_idealGen.mpr ⟨hT, g, hgG, hgS.trans hST⟩

/-- Restricted principal ideal
$\langle S \rangle_U = \{T \in \Delta\Omega \mid S \subseteq T \subseteq U\}$. -/
@[expose] def principalIdeal [DecidableEq Ω] (U S : Finset Ω) : Finset (Finset Ω) :=
  restrictAtoms (idealGen {S}) U

/-- Definitional unfolding of `principalIdeal`. -/
lemma principalIdeal_def [DecidableEq Ω] (U S : Finset Ω) :
    principalIdeal U S = restrictAtoms (idealGen {S}) U := rfl

/-- Membership characterization for `principalIdeal`. -/
@[simp, grind =] lemma mem_principalIdeal [DecidableEq Ω] {U S T : Finset Ω} :
    T ∈ principalIdeal U S ↔ 2 ≤ T.card ∧ S ⊆ T ∧ T ⊆ U := by
  simp [principalIdeal_def, and_assoc]

/-- The logarithmic content $\Delta X \subseteq \Delta\Omega$ of a discrete variable
$X : \Omega \to \alpha$, consisting of all atoms $S \in \Delta\Omega$ containing two outcomes
separated by $X$. -/
@[expose] def varContent {α : Type*} [DecidableEq α] (X : Ω → α) : Finset (Finset Ω) :=
  (deltaOmega Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂

/-- Definitional unfolding of `varContent`. -/
lemma varContent_def {α : Type*} [DecidableEq α] (X : Ω → α) :
    varContent X = (deltaOmega Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂ := rfl

/-- Membership characterization for `varContent`. -/
@[simp, grind =] lemma mem_varContent_iff {α : Type*} [DecidableEq α] {X : Ω → α} {S : Finset Ω} :
    S ∈ varContent X ↔ 2 ≤ S.card ∧ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂ := by
  simp [varContent_def]

/-- Co-information content $\bigcap_{i \in s} \Delta X_i$ of a finite family of variables on
$\Omega$. -/
@[expose] def coInfoContent [DecidableEq Ω] {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (X : ι → Ω → α) : Finset (Finset Ω) :=
  (deltaOmega Ω).filter fun S ↦ ∀ i ∈ s, S ∈ varContent (X i)

/-- Definitional unfolding of `coInfoContent`. -/
lemma coInfoContent_def [DecidableEq Ω] {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (X : ι → Ω → α) :
    coInfoContent s X = (deltaOmega Ω).filter fun S ↦ ∀ i ∈ s, S ∈ varContent (X i) := rfl

/-- Membership characterization for `coInfoContent`. -/
@[simp, grind =] lemma mem_coInfoContent [DecidableEq Ω] {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {X : ι → Ω → α} {S : Finset Ω} :
    S ∈ coInfoContent s X ↔ S ∈ deltaOmega Ω ∧ ∀ i ∈ s, S ∈ varContent (X i) := by
  simp [coInfoContent_def]

end AtomsAndIdeals

section MeasureDefs

variable {Ω : Type*}

/-- The logarithmic weight term
$\log \sigma(T) = (\sum_{\omega \in T} w_\omega) \log(\sum_{\omega \in T} w_\omega)$
used in Definition 34 (`main.tex:630-645`). -/
@[expose] def subsetSelfLog (w : Ω → ℝ) (T : Finset Ω) : ℝ :=
  (∑ ω ∈ T, w ω) * Real.log (∑ ω ∈ T, w ω)

/-- Definitional unfolding of `subsetSelfLog`. -/
lemma subsetSelfLog_def (w : Ω → ℝ) (T : Finset Ω) :
    subsetSelfLog w T = (∑ ω ∈ T, w ω) * Real.log (∑ ω ∈ T, w ω) := rfl

/-- On the empty set, `subsetSelfLog w ∅ = 0`. -/
@[simp, grind =] lemma subsetSelfLog_empty (w : Ω → ℝ) : subsetSelfLog w ∅ = 0 := by
  simp [subsetSelfLog_def]

/-- The interior loss signed measure $\mu_w(S)$ of an atom $S \subseteq \Omega$, defined by
Möbius inversion over nonempty subsets of $S$. -/
@[expose] def interiorLoss (w : Ω → ℝ) (S : Finset Ω) : ℝ :=
  ∑ T ∈ S.powerset.filter Finset.Nonempty, ((-1 : ℝ) ^ (S.card - T.card)) * subsetSelfLog w T

/-- Definitional unfolding of `interiorLoss`. -/
lemma interiorLoss_def (w : Ω → ℝ) (S : Finset Ω) :
    interiorLoss w S =
      ∑ T ∈ S.powerset.filter Finset.Nonempty, ((-1 : ℝ) ^ (S.card - T.card)) * subsetSelfLog w T :=
  rfl

/-- Equivalent level-grouped formula
$\sum_{k=1}^{|S|} (-1)^{|S|-k} \sum_{|T|=k, T \subseteq S} \log \sigma(T)$
matching Eq. (29) in Definition 34 (`main.tex:630-645`). -/
theorem interiorLoss_eq_sum_card (w : Ω → ℝ) (S : Finset Ω) :
    interiorLoss w S =
      ∑ k ∈ Finset.Icc 1 S.card,
        ((-1 : ℝ) ^ (S.card - k)) *
          ∑ T ∈ S.powersetCard k, subsetSelfLog w T := by
  classical
  rw [interiorLoss_def]
  have hpart : (S.powerset.filter Finset.Nonempty) =
      (Finset.Icc 1 S.card).biUnion fun k ↦ S.powersetCard k := by
    ext T
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hTS, hne⟩
      exact ⟨T.card, ⟨Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr hne),
        card_le_card hTS⟩, hTS, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, hTS, rfl⟩
      have hne : T.card ≠ 0 := by omega
      exact ⟨hTS, card_ne_zero.mp hne⟩
  rw [hpart, sum_biUnion]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [(mem_powersetCard.mp hT).2]
  · intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTk hTl
    exact hkl ((mem_powersetCard.mp hTk).2.symm.trans (mem_powersetCard.mp hTl).2)

/-- The signed measure $\mu_w(W) = \sum_{S \in W} \mu_w(S)$ of a finite collection of atoms
`W : Finset (Finset Ω)`. -/
@[expose] def atomSetMeasure (w : Ω → ℝ) (W : Finset (Finset Ω)) : ℝ :=
  ∑ S ∈ W, interiorLoss w S

/-- Definitional unfolding of `atomSetMeasure`. -/
lemma atomSetMeasure_def (w : Ω → ℝ) (W : Finset (Finset Ω)) :
    atomSetMeasure w W = ∑ S ∈ W, interiorLoss w S := rfl

/-- Additivity of `atomSetMeasure` on disjoint collections of atoms. -/
theorem atomSetMeasure_union_of_disjoint [DecidableEq Ω] (w : Ω → ℝ) {A B : Finset (Finset Ω)}
    (hAB : Disjoint A B) :
    atomSetMeasure w (A ∪ B) = atomSetMeasure w A + atomSetMeasure w B := by
  simp [atomSetMeasure_def, sum_union hAB]

/-- Inclusion–exclusion identity for `atomSetMeasure` on two collections of atoms. -/
theorem atomSetMeasure_union_add_inter [DecidableEq Ω] (w : Ω → ℝ) (A B : Finset (Finset Ω)) :
    atomSetMeasure w (A ∪ B) + atomSetMeasure w (A ∩ B) =
      atomSetMeasure w A + atomSetMeasure w B := by
  simp [atomSetMeasure_def, sum_union_inter]

/-- Real-valued probability weight function `ω ↦ (p ω).toReal` of a `PMF Ω`. -/
@[expose] def pmfWeight (p : PMF Ω) (ω : Ω) : ℝ := (p ω).toReal

/-- Definitional unfolding of `pmfWeight`. -/
lemma pmfWeight_def (p : PMF Ω) (ω : Ω) : pmfWeight p ω = (p ω).toReal := rfl

/-- Every `pmfWeight p ω` is nonnegative. -/
lemma pmfWeight_nonneg (p : PMF Ω) (ω : Ω) : 0 ≤ pmfWeight p ω := ENNReal.toReal_nonneg

/-- Multivariate Shannon co-information $I_p((X_i)_{i \in s})$ of an indexed family of discrete
variables $X : \iota \to \Omega \to \alpha$ under $p : \mathrm{PMF}\,\Omega$, defined via
`InformationTheory.submodMultiMutualInfo` on subset joint entropies. -/
@[expose] def pmfCoInfoReal {ι α : Type*} [DecidableEq ι] [Fintype α]
    (p : PMF Ω) (s : Finset ι) (X : ι → Ω → α) : ℝ :=
  submodMultiMutualInfo
    (fun J : Finset ι ↦ pmfShannonEntropyReal (p.map fun ω (j : J) ↦ X j.1 ω))
    s (fun i ↦ {i})

/-- Definitional unfolding of `pmfCoInfoReal`. -/
lemma pmfCoInfoReal_def {ι α : Type*} [DecidableEq ι] [Fintype α]
    (p : PMF Ω) (s : Finset ι) (X : ι → Ω → α) :
    pmfCoInfoReal p s X =
      submodMultiMutualInfo
        (fun J : Finset ι ↦ pmfShannonEntropyReal (p.map fun ω (j : J) ↦ X j.1 ω))
        s (fun i ↦ {i}) := rfl

end MeasureDefs

end

end

end Papers.arxiv_2409_04845
