module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.QuasihomogeneousNonDegeneracy
public import Papers.arxiv_2405_17091.ChoiceGraphs
public import Papers.arxiv_2405_17091.ChoicePolynomials
public import Papers.arxiv_2405_17091.QuasihomogeneousBasics

import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Failing Sets and Admissible Collections for Choice Polynomials

Combinatorial theory of failing sets `(NC1)`, admissible collections, non-degenerate extensions
$f = f_\kappa + f_{\mathrm{add}}$, loop-with-branches admissible collections, concrete four- and
six-variable examples, and counterexamples to two literal formulations in Sections 4 and 5 of
`arXiv:2405.17091` (updated 2025-07-18), formalized under standard Lean axioms.

## Main declarations and source correspondence

- Failing sets `(NC1)` and choice-support characterization (Section 4, Definition and Proposition):
  `IsFailingSet`, `isFailingSet_iff_not_satisfiesC1At`,
  `forall_not_isFailingSet_iff_satisfiesC1`, `not_isFailingSet_empty`,
  `not_isFailingSet_singleton_choiceSupport`, `not_pair_subset_of_isFailingSet_choiceSupport`,
  `isFailingSet_choiceSupport_iff`.
- Four-variable examples (Section 4, Example `\label{ea_f}` and following Example):
  `exampleEaFMap`, `exampleEaF_failingSets`, `not_isNonDegenerateAtOrigin_exampleEaF`,
  `example700Poly`, `isWeightedHomogeneous_example700Poly`,
  `isNonDegenerateAtOrigin_example700Poly`.
- Admissible collections, Lemma `\label{R-f}`, Theorem `\label{kappa-J}`, and Erratum #2
  counterexample (Section 4): `IsAdmissibleCollection`, `IsLiteralPaperAdmissibleCollection`,
  `not_isFailingSet_union_of_isAdmissibleCollection`,
  `satisfiesC1_union_of_isAdmissibleCollection`, `exists_admissible_fAdd_isNonDegenerateAtOrigin`,
  `literalAdmissibleCollection_counterexample_lemma_Rf`,
  `literalAdmissibleCollection_counterexample_thm_kappaJ`.
- Loop-with-branches admissible collections, Theorem `\label{c}`, Corollary, Erratum #3
  counterexample, and six-variable Example (Section 5): `vertexAdmissibleAt`,
  `allVertexAdmissibleCollection`, `loopOnlyAdmissibleCollection`,
  `isAdmissibleCollection_allVertexAdmissibleCollection`,
  `isAdmissibleCollection_loopOnlyAdmissibleCollection_of_nonPeriodic_inDegree_le_one`,
  `not_isAdmissibleCollection_loopOnly_counterexample`,
  `exists_loopWithBranches_fAdd_isNonDegenerateAtOrigin`, `example790Map`, `example790Exponents`,
  `example790Weights`, `example790Admissible`, `example790Poly`,
  `isWeightedHomogeneous_example790Poly`, `exists_example790_nonDegenerate`,
  `isNonDegenerateAtOrigin_example790Poly`.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### 1. Section 4: Failing Sets `(NC1)` and Choice-Support Characterization -/

section FailingSetsGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subset $J \subseteq \iota$ is a failing set for $R \subseteq (\iota \to_0 \mathbb{N})$ if it
satisfies `(NC1)`: $R \cap \mathbb{N}^J = \emptyset$ and every $K \subseteq \iota \setminus J$
with $|K| = |J|$ admits $k \in K$ with $R_k \cap \mathbb{N}^J = \emptyset$. -/
def IsFailingSet (R : Set (ι →₀ ℕ)) (J : Finset ι) : Prop :=
  (R ∩ supportedIn J = ∅) ∧
    ∀ K : Finset ι, K ⊆ Finset.univ \ J → K.card = J.card →
      ∃ k ∈ K, shiftSupport R k ∩ supportedIn J = ∅

/-- Definitional expansion of `IsFailingSet`. -/
theorem isFailingSet_def (R : Set (ι →₀ ℕ)) (J : Finset ι) :
    IsFailingSet R J =
      ((R ∩ supportedIn J = ∅) ∧
        ∀ K : Finset ι, K ⊆ Finset.univ \ J → K.card = J.card →
          ∃ k ∈ K, shiftSupport R k ∩ supportedIn J = ∅) := by rfl

/-- Unfolding equivalence for `IsFailingSet`. -/
@[grind =] theorem isFailingSet_iff {R : Set (ι →₀ ℕ)} {J : Finset ι} :
    IsFailingSet R J ↔
      (R ∩ supportedIn J = ∅) ∧
        ∀ K : Finset ι, K ⊆ Finset.univ \ J → K.card = J.card →
          ∃ k ∈ K, shiftSupport R k ∩ supportedIn J = ∅ := by rfl

/-- `IsFailingSet R J` is equivalent to the negation of `SatisfiesC1At R J`. -/
theorem isFailingSet_iff_not_satisfiesC1At (R : Set (ι →₀ ℕ)) (J : Finset ι) :
    IsFailingSet R J ↔ ¬ SatisfiesC1At R J := by
  rw [isFailingSet_iff, satisfiesC1At_iff, not_or]
  refine and_congr ?_ ?_
  · rw [Set.eq_empty_iff_forall_notMem]; simp only [Set.mem_inter_iff, not_exists, not_and]
  · push Not
    refine ⟨fun h K hdisj hcard ↦ ?_, fun h K hsub hcard ↦ ?_⟩
    · obtain ⟨k, hkK, hk_emp⟩ := h K (fun k hk ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, Finset.disjoint_left.mp hdisj hk⟩) hcard
      exact ⟨k, hkK, fun α h1 h2 ↦ Set.eq_empty_iff_forall_notMem.mp hk_emp α ⟨h1, h2⟩⟩
    · obtain ⟨k, hkK, hk_none⟩ := h K
        (Finset.disjoint_left.mpr fun k hkK ↦ (Finset.mem_sdiff.mp (hsub hkK)).2) hcard
      exact ⟨k, hkK, Set.eq_empty_iff_forall_notMem.mpr fun α ⟨h1, h2⟩ ↦ hk_none α h1 h2⟩

/-- The empty subset $\emptyset \subseteq \iota$ is never a failing set. -/
theorem not_isFailingSet_empty (R : Set (ι →₀ ℕ)) : ¬ IsFailingSet R ∅ := fun h ↦
  let ⟨k, hk, _⟩ := (isFailingSet_iff.mp h).2 ∅ (Finset.empty_subset _) rfl
  Finset.notMem_empty k hk

/-- Every failing set is nonempty. -/
theorem IsFailingSet.nonempty {R : Set (ι →₀ ℕ)} {J : Finset ι} (hJ : IsFailingSet R J) :
    J.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun heq ↦ not_isFailingSet_empty R (heq ▸ hJ)

/-- There are no failing sets for $R$ if and only if $R$ satisfies combinatorial condition `(C1)`.
-/
theorem forall_not_isFailingSet_iff_satisfiesC1 (R : Set (ι →₀ ℕ)) :
    (∀ J : Finset ι, ¬ IsFailingSet R J) ↔ SatisfiesC1 R := by
  rw [satisfiesC1_iff]
  exact ⟨fun h J _ ↦ by_contra fun hn ↦ h J ((isFailingSet_iff_not_satisfiesC1At R J).mpr hn),
    fun h J hJ ↦ (isFailingSet_iff_not_satisfiesC1At R J).mp hJ (h J hJ.nonempty)⟩

/-- Monotonicity: enlarging an exponent set $R \subseteq R'$ reflects failing sets. -/
theorem isFailingSet_of_subset {R R' : Set (ι →₀ ℕ)} (hsub : R ⊆ R') {J : Finset ι}
    (hJ : IsFailingSet R' J) : IsFailingSet R J := by
  rw [isFailingSet_iff_not_satisfiesC1At] at hJ ⊢
  intro hC1; apply hJ; rw [satisfiesC1At_iff] at hC1 ⊢
  rcases hC1 with ⟨α, hαR, hαJ⟩ | ⟨K, hdisj, hcard, hK⟩
  · exact Or.inl ⟨α, hsub hαR, hαJ⟩
  · exact Or.inr ⟨K, hdisj, hcard, fun k hk ↦
      let ⟨α, h1, h2⟩ := hK k hk
      ⟨α, mem_shiftSupport_iff.mpr (hsub (mem_shiftSupport_iff.mp h1)), h2⟩⟩

/-- Over an algebraically closed field, existence of a failing set for `f.support` forces $f$ to
be degenerate at the origin. -/
theorem not_isNonDegenerateAtOrigin_of_isFailingSet {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial ι K} {J : Finset ι}
    (hJ : IsFailingSet (f.support : Set (ι →₀ ℕ)) J) : ¬ f.IsNonDegenerateAtOrigin := fun hnd ↦
  (forall_not_isFailingSet_iff_satisfiesC1 _).mpr (satisfiesC1_of_isNonDegenerateAtOrigin hnd) J hJ

end FailingSetsGeneral

section ChoiceSupportFailingSets

private lemma choiceExponent_mem_supportedIn_iff {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) (J : Finset ι) :
    choiceExponent κ a j ∈ supportedIn J ↔ j ∈ J ∧ κ j ∈ J := by
  classical
  rw [mem_supportedIn_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hj, hκj⟩ i hi ↦ ?_⟩
  · by_contra hj_not
    have h0 := h j hj_not; have h2 := two_le_choiceExponent_self ha j; omega
  · by_contra hκ_not
    have h0 := h (κ j) hκ_not; rw [choiceExponent_apply] at h0; simp at h0
  · rw [choiceExponent_apply]
    simp [show j ≠ i from fun heq ↦ hi (heq ▸ hj), show κ j ≠ i from fun heq ↦ hi (heq ▸ hκj)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 4 Proposition**: if $J$ is a failing set for $R = \mathrm{supp}(f_\kappa)$ (under
`ValidChoiceExponents κ a`), then $\{j, \kappa(j)\} \nsubseteq J$ for every $j \in \iota$; in
particular no fixed point $\kappa(j) = j$ lies in $J$. -/
theorem not_pair_subset_of_isFailingSet_choiceSupport {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {J : Finset ι}
    (hJ : IsFailingSet (choiceSupport κ a : Set (ι →₀ ℕ)) J) (j : ι) :
    ¬ ({j, κ j} : Finset ι) ⊆ J := fun hsub ↦ by
  have hmem : choiceExponent κ a j ∈ (choiceSupport κ a : Set (ι →₀ ℕ)) ∩ supportedIn J :=
    ⟨Finset.mem_coe.mpr ((mem_choiceSupport_iff κ a _).mpr ⟨j, rfl⟩),
      (choiceExponent_mem_supportedIn_iff ha j J).mpr ⟨hsub (by simp), hsub (by simp)⟩⟩
  rw [(isFailingSet_iff.mp hJ).1] at hmem; exact hmem

/-- No fixed point of $\kappa$ can belong to a failing set of `choiceSupport κ a`. -/
theorem notMem_of_fixed_of_isFailingSet_choiceSupport {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {J : Finset ι}
    (hJ : IsFailingSet (choiceSupport κ a : Set (ι →₀ ℕ)) J) {j : ι} (hfix : κ j = j) :
    j ∉ J := fun hj ↦
  not_pair_subset_of_isFailingSet_choiceSupport ha hJ j fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simpa [hfix] using hj

private lemma shiftSupport_choiceSupport_inter_nonempty_iff {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {J : Finset ι} {k : ι} (hk : k ∉ J) :
    (shiftSupport (choiceSupport κ a : Set (ι →₀ ℕ)) k ∩ supportedIn J).Nonempty ↔
      ∃ j ∈ J, κ j = k := by
  refine ⟨fun ⟨α, hα_shift, hαJ⟩ ↦ ?_, fun ⟨j, hjJ, hκj⟩ ↦ ?_⟩
  · obtain ⟨j, hj_eq⟩ := (mem_choiceSupport_iff κ a _).mp
      (Finset.mem_coe.mp (mem_shiftSupport_iff.mp hα_shift))
    have hjk : j ≠ k := by
      rintro rfl
      have hge := two_le_choiceExponent_self ha j
      have hev := DFunLike.congr_fun hj_eq j
      have hαk : α j = 0 := mem_supportedIn_iff.mp hαJ j hk
      simp [hαk] at hev; omega
    have hκj : κ j = k := by
      by_contra hκne
      have hev := DFunLike.congr_fun hj_eq k
      rw [choiceExponent_apply, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hκne h).elim, Finsupp.add_apply,
        mem_supportedIn_iff.mp hαJ k hk, Finsupp.single_eq_same] at hev; omega
    have hjJ : j ∈ J := by
      by_contra hj_not
      have hev := DFunLike.congr_fun hj_eq j
      rw [choiceExponent_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finsupp.add_apply,
        mem_supportedIn_iff.mp hαJ j hj_not, Finsupp.single_eq_of_ne hjk] at hev
      have h1 := ha.one_le j; omega
    exact ⟨j, hjJ, hκj⟩
  · refine ⟨Finsupp.single j (a j), ?_, mem_supportedIn_iff.mpr fun i hi ↦
      Finsupp.single_eq_of_ne fun heq ↦ hi (heq ▸ hjJ)⟩
    rw [mem_shiftSupport_iff, Finset.mem_coe, mem_choiceSupport_iff]
    exact ⟨j, by rw [choiceExponent_def, hκj]⟩

/-- Exact graph-theoretic characterization of failing sets for a choice support: under
`ValidChoiceExponents κ a`, a subset $J \subseteq \iota$ is a failing set for `choiceSupport κ a`
iff $\kappa(J)$ is disjoint from $J$ and $\kappa$ is not injective on $J$. -/
theorem isFailingSet_choiceSupport_iff {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (J : Finset ι) :
    IsFailingSet (choiceSupport κ a : Set (ι →₀ ℕ)) J ↔
      (∀ j ∈ J, κ j ∉ J) ∧ ¬ Set.InjOn κ (J : Set ι) := by
  rw [isFailingSet_iff]
  have h1 : ((choiceSupport κ a : Set (ι →₀ ℕ)) ∩ supportedIn J = ∅) ↔ ∀ j ∈ J, κ j ∉ J := by
    rw [Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h j hj hκj ↦ h (choiceExponent κ a j)
      ⟨Finset.mem_coe.mpr ((mem_choiceSupport_iff κ a _).mpr ⟨j, rfl⟩),
        (choiceExponent_mem_supportedIn_iff ha j J).mpr ⟨hj, hκj⟩⟩,
      fun h α ⟨hαR, hαJ⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff κ a α).mp (Finset.mem_coe.mp hαR)
    obtain ⟨hj, hκj⟩ := (choiceExponent_mem_supportedIn_iff ha j J).mp hαJ
    exact h j hj hκj
  rw [h1]
  refine and_congr_right fun hdisj ↦ ⟨fun hK hinj ↦ ?_, fun hnot K hKsub hKcard ↦ ?_⟩
  · have himg_sub : J.image κ ⊆ Finset.univ \ J := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdisj j hj⟩
    obtain ⟨k, hk, hemp⟩ := hK (J.image κ) himg_sub (Finset.card_image_of_injOn hinj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hne : (shiftSupport (choiceSupport κ a : Set (ι →₀ ℕ)) (κ j) ∩ supportedIn J).Nonempty :=
      (shiftSupport_choiceSupport_inter_nonempty_iff ha (hdisj j hj)).mpr ⟨j, hj, rfl⟩
    rw [hemp] at hne; exact Set.not_nonempty_empty hne
  · by_contra hall; push Not at hall
    have hK_sub_img : K ⊆ J.image κ := fun k hk ↦ by
      have hk_notJ : k ∉ J := (Finset.mem_sdiff.mp (hKsub hk)).2
      obtain ⟨j, hj, hκj⟩ :=
        (shiftSupport_choiceSupport_inter_nonempty_iff ha hk_notJ).mp (hall k hk)
      exact Finset.mem_image.mpr ⟨j, hj, hκj⟩
    have hcard_eq : (J.image κ).card = J.card :=
      le_antisymm Finset.card_image_le (hKcard ▸ Finset.card_le_card hK_sub_img)
    exact hnot (Finset.card_image_iff.mp hcard_eq)

/-- No singleton $\{j\}$ is a failing set for a choice support under `ValidChoiceExponents κ a`. -/
theorem not_isFailingSet_singleton_choiceSupport {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    ¬ IsFailingSet (choiceSupport κ a : Set (ι →₀ ℕ)) {j} := by
  rw [isFailingSet_choiceSupport_iff ha]; rintro ⟨_, hnot⟩; exact hnot (by simp)

end ChoiceSupportFailingSets

/-! ### 2. Section 4 Concrete Four-Variable Examples (`\label{ea_f}` and L700) -/

section Section4Examples

/-- The four-variable choice map $\kappa : \mathrm{Fin}\, 4 \to \mathrm{Fin}\, 4$ of Example
`\label{ea_f}` ($1 \mapsto 4,\; 2 \mapsto 3,\; 3 \mapsto 4,\; 4 \mapsto 4$ in 1-based indexing). -/
def exampleEaFMap : Fin 4 → Fin 4 := ![3, 2, 3, 3]
/-- Definitional expansion of `exampleEaFMap`. -/
theorem exampleEaFMap_def : exampleEaFMap = ![3, 2, 3, 3] := by rfl
/-- Evaluation of `exampleEaFMap` at `0`. -/
@[simp, grind =] theorem exampleEaFMap_zero : exampleEaFMap 0 = 3 := by rfl
/-- Evaluation of `exampleEaFMap` at `1`. -/
@[simp, grind =] theorem exampleEaFMap_one : exampleEaFMap 1 = 2 := by rfl
/-- Evaluation of `exampleEaFMap` at `2`. -/
@[simp, grind =] theorem exampleEaFMap_two : exampleEaFMap 2 = 3 := by rfl
/-- Evaluation of `exampleEaFMap` at `3`. -/
@[simp, grind =] theorem exampleEaFMap_three : exampleEaFMap 3 = 3 := by rfl

/-- **Example `\label{ea_f}`**: for any valid choice exponents $a$ (in particular $a_i \ge 2$),
the unique failing set of `choiceSupport exampleEaFMap a` is $\{0, 2\}$ ($\{1, 3\}$ in 1-based
indexing). -/
theorem exampleEaF_failingSets {a : Fin 4 → ℕ} (ha : ValidChoiceExponents exampleEaFMap a) :
    {J : Finset (Fin 4) | IsFailingSet (choiceSupport exampleEaFMap a : Set (Fin 4 →₀ ℕ)) J} =
      {({0, 2} : Finset (Fin 4))} := by
  ext J
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isFailingSet_choiceSupport_iff ha]
  constructor
  · rintro ⟨hdisj, hnot_inj⟩
    have h3 : (3 : Fin 4) ∉ J := fun h ↦ hdisj 3 h (by simp [h])
    obtain ⟨i, hi, j, hj, hκ, hij⟩ :
        ∃ i ∈ J, ∃ j ∈ J, exampleEaFMap i = exampleEaFMap j ∧ i ≠ j := by
      by_contra h; push Not at h; exact hnot_inj fun x hx y hy hxy ↦ h x hx y hy hxy
    have h02 : (0 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J := by
      fin_cases i <;> fin_cases j <;> simp at hκ hij <;>
        (try exact (h3 hi).elim) <;> (try exact (h3 hj).elim) <;> exact ⟨‹_›, ‹_›⟩
    have h1 : (1 : Fin 4) ∉ J := fun h1J ↦ hdisj 1 h1J (by simp [h02.2])
    ext x; fin_cases x <;> simp [h3, h1, h02.1, h02.2]
  · rintro rfl
    exact ⟨fun j hj ↦ by fin_cases j <;> simp at hj ⊢,
      fun hinj ↦ absurd (hinj (by simp) (by simp) (by decide : exampleEaFMap 0 = exampleEaFMap 2))
        (by decide)⟩

/-- Over any algebraically closed field $K$, `unitChoicePoly K exampleEaFMap a` is degenerate at
the origin for every valid exponent tuple $a$. -/
theorem not_isNonDegenerateAtOrigin_exampleEaF (K : Type*) [Field K] [IsAlgClosed K]
    {a : Fin 4 → ℕ} (ha : ValidChoiceExponents exampleEaFMap a) :
    ¬ (unitChoicePoly K exampleEaFMap a).IsNonDegenerateAtOrigin := by
  have hfail : IsFailingSet ((unitChoicePoly K exampleEaFMap a).support : Set (Fin 4 →₀ ℕ))
      ({0, 2} : Finset (Fin 4)) := by
    rw [support_unitChoicePoly ha]
    have hmem : ({0, 2} : Finset (Fin 4)) ∈
        {J : Finset (Fin 4) | IsFailingSet (choiceSupport exampleEaFMap a : Set (Fin 4 →₀ ℕ)) J} :=
      by rw [exampleEaF_failingSets ha]; rfl
    exact hmem
  exact not_isNonDegenerateAtOrigin_of_isFailingSet hfail

/-- The non-degenerate four-variable extension polynomial of the Example following Theorem
`\label{kappa-J}`: $f = x_4^7 + x_1^6 x_4 + x_3^3 x_4 + x_2^9 x_3 + x_1^3 x_3^2$ (0-indexed). -/
noncomputable def example700Poly (K : Type*) [CommSemiring K] : MvPolynomial (Fin 4) K :=
  unitChoicePoly K exampleEaFMap ![6, 9, 3, 6] + X 0 ^ 3 * X 2 ^ 2
/-- Definitional expansion of `example700Poly`. -/
theorem example700Poly_def (K : Type*) [CommSemiring K] :
    example700Poly K = unitChoicePoly K exampleEaFMap ![6, 9, 3, 6] + X 0 ^ 3 * X 2 ^ 2 := by rfl

/-- Explicit expanded form of `example700Poly`. -/
theorem example700Poly_eq (K : Type*) [CommSemiring K] :
    example700Poly K =
      X 0 ^ 6 * X 3 + X 1 ^ 9 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 7 + X 0 ^ 3 * X 2 ^ 2 := by
  rw [example700Poly_def, unitChoicePoly_eq_sum, Fin.sum_univ_four]
  simp only [exampleEaFMap_zero, exampleEaFMap_one, exampleEaFMap_two, exampleEaFMap_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `example700Poly K` is weighted homogeneous of degree $63$ for weights $(9, 5, 18, 9)$. -/
theorem isWeightedHomogeneous_example700Poly (K : Type*) [CommSemiring K] :
    (example700Poly K).IsWeightedHomogeneous ![9, 5, 18, 9] 63 := by
  let w : Fin 4 → ℕ := ![9, 5, 18, 9]
  have hadd : ((X 0 : MvPolynomial (Fin 4) K) ^ 3 * X 2 ^ 2).IsWeightedHomogeneous w 63 := by
    convert ((isWeightedHomogeneous_X K w 0).pow 3).mul ((isWeightedHomogeneous_X K w 2).pow 2)
      using 1; decide
  rw [example700Poly_eq, ← hkDegenerateWitnessPoly_def]
  exact (isWeightedHomogeneous_hkDegenerateWitnessPoly K).add hadd

/-- Over any characteristic-zero field $K$, `example700Poly K` is non-degenerate at the origin. -/
theorem isNonDegenerateAtOrigin_example700Poly (K : Type*) [Field K] [CharZero K] :
    (example700Poly K).IsNonDegenerateAtOrigin := by
  have hp0 : pderiv (0 : Fin 4) (example700Poly K) = 6 * X 0 ^ 5 * X 3 + 3 * X 0 ^ 2 * X 2 ^ 2 := by
    rw [example700Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp1 : pderiv (1 : Fin 4) (example700Poly K) = 9 * X 1 ^ 8 * X 2 := by
    rw [example700Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp2 : pderiv (2 : Fin 4) (example700Poly K) =
      X 1 ^ 9 + 3 * X 2 ^ 2 * X 3 + 2 * X 0 ^ 3 * X 2 := by
    rw [example700Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp3 : pderiv (3 : Fin 4) (example700Poly K) = X 0 ^ 6 + X 2 ^ 3 + 7 * X 3 ^ 6 := by
    rw [example700Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]
  rw [isNonDegenerateAtOrigin_iff]; intro x; refine ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩
  · have h0 : 6 * x 0 ^ 5 * x 3 + 3 * x 0 ^ 2 * x 2 ^ 2 = 0 := by simpa [hp0] using hx 0
    have h1 : 9 * x 1 ^ 8 * x 2 = 0 := by simpa [hp1] using hx 1
    have h2 : x 1 ^ 9 + 3 * x 2 ^ 2 * x 3 + 2 * x 0 ^ 3 * x 2 = 0 := by simpa [hp2] using hx 2
    have h3 : x 0 ^ 6 + x 2 ^ 3 + 7 * x 3 ^ 6 = 0 := by simpa [hp3] using hx 3
    have hx1 : x 1 = 0 := by
      by_contra hx1_ne
      have hx2 : x 2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 8 hx1_ne))
      rw [hx2] at h2; exact hx1_ne (eq_zero_of_pow_eq_zero (n := 9) (by linear_combination h2))
    rw [hx1] at h2
    have hx2 : x 2 = 0 := by
      by_contra hx2_ne
      have hlin : 3 * x 2 * x 3 + 2 * x 0 ^ 3 = 0 :=
        (mul_eq_zero.mp (by linear_combination h2 :
          x 2 * (3 * x 2 * x 3 + 2 * x 0 ^ 3) = 0)).resolve_left hx2_ne
      by_cases hx0 : x 0 = 0
      · rw [hx0] at hlin h3
        have hx3 : x 3 = 0 := (mul_eq_zero.mp (by linear_combination hlin :
          (3 * x 2) * x 3 = 0)).resolve_left (mul_ne_zero (by norm_num) hx2_ne)
        rw [hx3] at h3; exact hx2_ne (eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h3))
      · have hrel : 2 * x 0 ^ 3 * x 3 + x 2 ^ 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 :
            (3 * x 0 ^ 2) * (2 * x 0 ^ 3 * x 3 + x 2 ^ 2) = 0)).resolve_left
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
        have hx2_eq : x 2 = 3 * x 3 ^ 2 := sub_eq_zero.mp <|
          (mul_eq_zero.mp (by linear_combination hrel - x 3 * hlin :
            x 2 * (x 2 - 3 * x 3 ^ 2) = 0)).resolve_left hx2_ne
        have h217 : (217 : K) * x 3 ^ 6 = 0 := by
          have hcube : 2 * x 0 ^ 3 + 9 * x 3 ^ 3 = 0 := by
            rw [hx2_eq] at hlin; linear_combination hlin
          rw [hx2_eq] at h3; linear_combination 4 * h3 - (2 * x 0 ^ 3 - 9 * x 3 ^ 3) * hcube
        have hx3 : x 3 = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h217).resolve_left (by norm_num))
        rw [hx3] at hx2_eq; exact hx2_ne (by linear_combination hx2_eq)
    rw [hx2] at h0 h3
    have h0' : x 0 ^ 5 * x 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination h0 : (6 : K) * (x 0 ^ 5 * x 3) = 0)).resolve_left
        (by norm_num)
    have hx0_3 : x 0 = 0 ∧ x 3 = 0 := by
      rcases mul_eq_zero.mp h0' with hx0p | hx3
      · have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero hx0p
        rw [hx0] at h3
        exact ⟨hx0, eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp (by linear_combination h3 : (7 : K) * x 3 ^ 6 = 0)).resolve_left
            (by norm_num))⟩
      · rw [hx3] at h3; exact ⟨eq_zero_of_pow_eq_zero (n := 6) (by linear_combination h3), hx3⟩
    ext i; fin_cases i <;> simp [hx0_3.1, hx1, hx2, hx0_3.2]
  · subst hx0
    fin_cases i
    · change eval 0 (pderiv 0 (example700Poly K)) = 0; rw [hp0]; simp
    · change eval 0 (pderiv 1 (example700Poly K)) = 0; rw [hp1]; simp
    · change eval 0 (pderiv 2 (example700Poly K)) = 0; rw [hp2]; simp
    · change eval 0 (pderiv 3 (example700Poly K)) = 0; rw [hp3]; simp

end Section4Examples

/-! ### 3. Section 4: Admissible Collections, Lemma `\label{R-f}`, and Theorem `\label{kappa-J}` -/

section AdmissibleCollections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired definition of an admissible collection $A_R$ of failing sets for $R$ (matching the
proofs of Lemma `\label{R-f}` and Theorem `\label{c}`): every $J_k \in A_R$ is a failing set for
$R$, and every failing set $J$ for $R$ contains some $J_k \in A_R$ ($J_k \subseteq J$). -/
def IsAdmissibleCollection (R : Set (ι →₀ ℕ)) (A_R : Finset (Finset ι)) : Prop :=
  (∀ Jk ∈ A_R, IsFailingSet R Jk) ∧ ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, Jk ⊆ J
/-- Definitional expansion of `IsAdmissibleCollection`. -/
theorem isAdmissibleCollection_def (R : Set (ι →₀ ℕ)) (A_R : Finset (Finset ι)) :
    IsAdmissibleCollection R A_R =
      ((∀ Jk ∈ A_R, IsFailingSet R Jk) ∧
        ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, Jk ⊆ J) := by rfl
/-- Unfolding equivalence for `IsAdmissibleCollection`. -/
@[grind =] theorem isAdmissibleCollection_iff {R : Set (ι →₀ ℕ)} {A_R : Finset (Finset ι)} :
    IsAdmissibleCollection R A_R ↔
      (∀ Jk ∈ A_R, IsFailingSet R Jk) ∧
        ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, Jk ⊆ J := by rfl

/-- Literal definition from Section 4 of `arXiv:2405.17091` (requiring only that $J \setminus J_k$
not be failing, without $J_k \subseteq J$). Counterexamples below show that Lemma `\label{R-f}` and
Theorem `\label{kappa-J}` fail under this weaker condition. -/
def IsLiteralPaperAdmissibleCollection (R : Set (ι →₀ ℕ)) (A_R : Finset (Finset ι)) : Prop :=
  (∀ Jk ∈ A_R, IsFailingSet R Jk) ∧
    ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, ¬ IsFailingSet R (J \ Jk)
/-- Definitional expansion of `IsLiteralPaperAdmissibleCollection`. -/
theorem isLiteralPaperAdmissibleCollection_def (R : Set (ι →₀ ℕ)) (A_R : Finset (Finset ι)) :
    IsLiteralPaperAdmissibleCollection R A_R =
      ((∀ Jk ∈ A_R, IsFailingSet R Jk) ∧
        ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, ¬ IsFailingSet R (J \ Jk)) := by rfl
/-- Unfolding equivalence for `IsLiteralPaperAdmissibleCollection`. -/
@[grind =] theorem isLiteralPaperAdmissibleCollection_iff {R : Set (ι →₀ ℕ)}
    {A_R : Finset (Finset ι)} :
    IsLiteralPaperAdmissibleCollection R A_R ↔
      (∀ Jk ∈ A_R, IsFailingSet R Jk) ∧
        ∀ J : Finset ι, IsFailingSet R J → ∃ Jk ∈ A_R, ¬ IsFailingSet R (J \ Jk) := by rfl

/-- **Repaired Lemma `\label{R-f}`**: if $A_R$ is an admissible collection for $R$ and
$R \subseteq R'$ meets $\mathbb{N}^{J_k}$ for every $J_k \in A_R$, then $R'$ has no failing sets. -/
theorem not_isFailingSet_union_of_isAdmissibleCollection {R R' : Set (ι →₀ ℕ)}
    {A_R : Finset (Finset ι)} (hA : IsAdmissibleCollection R A_R) (hsub : R ⊆ R')
    (hmeet : ∀ Jk ∈ A_R, (R' ∩ supportedIn Jk).Nonempty) (J : Finset ι) :
    ¬ IsFailingSet R' J := fun hJ' ↦ by
  obtain ⟨Jk, hJk_mem, hJk_sub⟩ :=
    (isAdmissibleCollection_iff.mp hA).2 J (isFailingSet_of_subset hsub hJ')
  obtain ⟨α, hαR', hαJk⟩ := hmeet Jk hJk_mem
  have hmem : α ∈ R' ∩ supportedIn J := ⟨hαR', supportedIn_mono hJk_sub hαJk⟩
  rw [(isFailingSet_iff.mp hJ').1] at hmem; exact hmem

/-- Condition `(C1)` form of repaired Lemma `\label{R-f}`: any extension $R' \supseteq R$ meeting
$\mathbb{N}^{J_k}$ for every $J_k \in A_R$ satisfies `SatisfiesC1 R'`. -/
theorem satisfiesC1_union_of_isAdmissibleCollection {R R' : Set (ι →₀ ℕ)}
    {A_R : Finset (Finset ι)} (hA : IsAdmissibleCollection R A_R) (hsub : R ⊆ R')
    (hmeet : ∀ Jk ∈ A_R, (R' ∩ supportedIn Jk).Nonempty) : SatisfiesC1 R' :=
  (forall_not_isFailingSet_iff_satisfiesC1 R').mp
    (not_isFailingSet_union_of_isAdmissibleCollection hA hsub hmeet)

/-- Weighted-lattice union specialization of repaired Lemma `\label{R-f}` matching the statement
$R' = R \cup \bigcup_{J_k \in A_R} (\mathbb{N}^{J_k})_d$. -/
theorem satisfiesC1_union_weightedLattice_of_isAdmissibleCollection {v : ι → ℕ} {d : ℕ}
    {R : Set (ι →₀ ℕ)} {A_R : Finset (Finset ι)} (hA : IsAdmissibleCollection R A_R)
    (hnonempty : ∀ Jk ∈ A_R, (supportedIn Jk ∩ weightedLattice v d).Nonempty) :
    SatisfiesC1 (R ∪ ⋃ Jk ∈ A_R, supportedIn Jk ∩ weightedLattice v d) :=
  satisfiesC1_union_of_isAdmissibleCollection hA Set.subset_union_left fun Jk hJk ↦
    let ⟨α, h1, h2⟩ := hnonempty Jk hJk
    ⟨α, Or.inr (Set.mem_biUnion hJk ⟨h1, h2⟩), h1⟩

/-- **Repaired Theorem `\label{kappa-J}`**: given a valid weighted-homogeneous choice polynomial
$f_\kappa$ with $v_i < d$, an admissible collection $A_R$ for $R = \mathrm{supp}(f_\kappa)$, and
for each $J_k \in A_R$ a weight-$d$ multipower $b_{J_k}$ with exact support $J_k$, there exist
nonzero scalars $\varepsilon_{J_k} \in K^\times$ such that $f = f_\kappa + \sum_{J_k \in A_R}
\varepsilon_{J_k} x^{b_{J_k}}$ is weighted homogeneous of degree $d$ and non-degenerate at the
origin. -/
theorem exists_admissible_fAdd_isNonDegenerateAtOrigin {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {κ : ι → ι} {a v : ι → ℕ} {d : ℕ} (ha : ValidChoiceExponents κ a)
    (hv_lt : ∀ i, v i < d) (hf_wh : (unitChoicePoly K κ a).IsWeightedHomogeneous v d)
    {A_R : Finset (Finset ι)}
    (hA : IsAdmissibleCollection (choiceSupport κ a : Set (ι →₀ ℕ)) A_R)
    (b : ∀ Jk ∈ A_R, ι →₀ ℕ)
    (hb : ∀ Jk (hJk : Jk ∈ A_R),
      (∀ s, b Jk hJk s ≠ 0 ↔ s ∈ Jk) ∧ Finsupp.weight v (b Jk hJk) = d) :
    ∃ ε : A_R → K, (∀ Jk : A_R, ε Jk ≠ 0) ∧
      (unitChoicePoly K κ a + ∑ Jk : A_R, monomial (b Jk.1 Jk.2) (ε Jk)).IsWeightedHomogeneous v d ∧
      (unitChoicePoly K κ a +
        ∑ Jk : A_R, monomial (b Jk.1 Jk.2) (ε Jk)).IsNonDegenerateAtOrigin := by
  let bFun : A_R → (ι →₀ ℕ) := fun Jk ↦ b Jk.1 Jk.2
  have hb_supp : ∀ Jk : A_R, bFun Jk ∈ supportedIn Jk.1 := fun Jk ↦
    mem_supportedIn_iff.mpr fun s hs ↦ by_contra fun hne ↦ hs ((hb Jk.1 Jk.2).1 s |>.mp hne)
  have hb_inj : Function.Injective bFun := fun J₁ J₂ hEq ↦ Subtype.ext <| Finset.ext fun s ↦ by
    rw [← (hb J₁.1 J₁.2).1 s, ← (hb J₂.1 J₂.2).1 s]
    exact iff_of_eq (congrArg (fun α : ι →₀ ℕ ↦ α s ≠ 0) hEq)
  have hb_not_mem : ∀ Jk : A_R, bFun Jk ∉ choiceSupport κ a := fun Jk hmem ↦ by
    have hfail := (isAdmissibleCollection_iff.mp hA).1 Jk.1 Jk.2
    have hinter : bFun Jk ∈ (choiceSupport κ a : Set (ι →₀ ℕ)) ∩ supportedIn Jk.1 :=
      ⟨Finset.mem_coe.mpr hmem, hb_supp Jk⟩
    rw [(isFailingSet_iff.mp hfail).1] at hinter; exact hinter
  let B : Finset (ι →₀ ℕ) := Finset.univ.image bFun
  let R' : Finset (ι →₀ ℕ) := choiceSupport κ a ∪ B
  have hR'_wt : (R' : Set (ι →₀ ℕ)) ⊆ weightedLattice v d := fun α hα ↦ by
    rw [Finset.mem_coe, Finset.mem_union] at hα; rw [mem_weightedLattice_iff]
    rcases hα with hαc | hαB
    · have hsupp : α ∈ (unitChoicePoly K κ a).support := by rwa [support_unitChoicePoly ha]
      exact hf_wh (mem_support_iff.mp hsupp)
    · obtain ⟨Jk, -, rfl⟩ := Finset.mem_image.mp hαB; exact (hb Jk.1 Jk.2).2
  have hC1 : SatisfiesC1 (R' : Set (ι →₀ ℕ)) :=
    satisfiesC1_union_of_isAdmissibleCollection hA
      (Finset.coe_subset.mpr Finset.subset_union_left) fun Jk hJk ↦
      ⟨bFun ⟨Jk, hJk⟩, Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨Jk, hJk⟩, Finset.mem_univ _, rfl⟩)), hb_supp ⟨Jk, hJk⟩⟩
  obtain ⟨g, hg_wh, hg_supp, hg_nd⟩ := hk_thm_NDcy_fullSupport (K := K) hv_lt hR'_wt hC1
  let b₀ : ι → K := fun j ↦ g.coeff (choiceExponent κ a j)
  let c₀ : A_R → K := fun Jk ↦ g.coeff (bFun Jk)
  have hb₀_ne : ∀ j : ι, b₀ j ≠ 0 := fun j ↦ mem_support_iff.mp <| by
    rw [hg_supp]; exact Finset.mem_union_left _ ((mem_choiceSupport_iff κ a _).mpr ⟨j, rfl⟩)
  have hc₀_ne : ∀ Jk : A_R, c₀ Jk ≠ 0 := fun Jk ↦ mem_support_iff.mp <| by
    rw [hg_supp]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Jk, Finset.mem_univ _, rfl⟩)
  have hg_eq : g = choicePoly K κ a b₀ + ∑ Jk : A_R, monomial (bFun Jk) (c₀ Jk) := by
    ext α; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum]
    by_cases hαc : α ∈ choiceSupport κ a
    · obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff κ a α).mp hαc
      rw [coeff_choicePoly_choiceExponent ha, Finset.sum_eq_zero fun Jk _ ↦ by
        rw [coeff_monomial]
        have hne : bFun Jk ≠ choiceExponent κ a j := fun hEq ↦
          hb_not_mem Jk (hEq.symm ▸ (mem_choiceSupport_iff κ a _).mpr ⟨j, rfl⟩)
        exact ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim, add_zero]
    · rw [notMem_support_iff.mp fun hm ↦ hαc (support_choicePoly_subset κ a b₀ hm), zero_add]
      by_cases hαB : α ∈ B
      · obtain ⟨Jk, -, rfl⟩ := Finset.mem_image.mp hαB
        rw [Finset.sum_eq_single Jk
          (fun Jk' _ hne ↦ by
            rw [coeff_monomial, ite_eq_right_iff.mpr fun hEq ↦ (hne (hb_inj hEq)).elim])
          (fun h ↦ (h (Finset.mem_univ Jk)).elim), coeff_monomial,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · rw [notMem_support_iff.mp fun hm ↦ by
          rw [hg_supp, Finset.mem_union] at hm; exact hm.elim hαc hαB]
        exact (Finset.sum_eq_zero fun Jk _ ↦ by
          rw [coeff_monomial, ite_eq_right_iff.mpr fun hEq ↦
            (hαB (Finset.mem_image.mpr ⟨Jk, Finset.mem_univ _, hEq⟩)).elim]).symm
  obtain ⟨s, ε, hs_ne, -, hε_iff, hres⟩ :=
    exists_rescale_choicePoly_add_sum_monomial (K := K) κ ha hb₀_ne Finset.univ bFun c₀
  exact ⟨ε, fun Jk ↦ (hε_iff Jk (Finset.mem_univ Jk)).mpr (hc₀_ne Jk),
    by rw [← hres, ← hg_eq]; exact isWeightedHomogeneous_rescale s hg_wh,
    by rw [← hres, ← hg_eq]; exact (isNonDegenerateAtOrigin_rescale_iff hs_ne g).mpr hg_nd⟩

/-! #### Erratum #2 Counterexample: Failure of Lemma `\label{R-f}` and Theorem `\label{kappa-J}`
under the Literal `J \ J_k` Admissibility Condition -/

private def erratum2Map : Fin 4 → Fin 4 := fun _ ↦ 3
private def erratum2Exp : Fin 4 → ℕ := ![4, 4, 6, 3]
private def erratum2Weights : Fin 4 → ℕ := ![3, 3, 2, 4]
private noncomputable def erratum2Multipower : Fin 4 →₀ ℕ :=
  Finsupp.single 1 4 + Finsupp.single 2 2

private lemma validChoiceExponents_erratum2 : ValidChoiceExponents erratum2Map erratum2Exp :=
  validChoiceExponents_of_two_le fun i ↦ by fin_cases i <;> decide

private lemma erratum2_isFailingSet_iff (J : Finset (Fin 4)) :
    IsFailingSet (choiceSupport erratum2Map erratum2Exp : Set (Fin 4 →₀ ℕ)) J ↔
      (3 : Fin 4) ∉ J ∧ 2 ≤ J.card := by
  rw [isFailingSet_choiceSupport_iff validChoiceExponents_erratum2]
  constructor
  · rintro ⟨hdisj, hnot_inj⟩
    refine ⟨fun h ↦ hdisj 3 h h, ?_⟩
    by_contra hlt; exact hnot_inj fun x hx y hy _ ↦ Finset.card_le_one.mp (by omega) x hx y hy
  · rintro ⟨h3, hcard⟩
    refine ⟨fun _ _ ↦ h3, fun hinj ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    exact hxy (hinj hx hy rfl)

private lemma erratum2_literal_admissible :
    IsLiteralPaperAdmissibleCollection
      (choiceSupport erratum2Map erratum2Exp : Set (Fin 4 →₀ ℕ))
      {({1, 2} : Finset (Fin 4))} := by
  rw [isLiteralPaperAdmissibleCollection_iff]
  refine ⟨fun Jk hJk ↦ by rw [Finset.mem_singleton.mp hJk, erratum2_isFailingSet_iff]; decide,
    fun J hJ ↦ ⟨({1, 2} : Finset (Fin 4)), Finset.mem_singleton_self _, ?_⟩⟩
  rw [erratum2_isFailingSet_iff] at hJ ⊢; rintro ⟨_, h2⟩
  have hsub : J \ ({1, 2} : Finset (Fin 4)) ⊆ ({0} : Finset (Fin 4)) := fun x hx ↦ by
    obtain ⟨hxJ, hx12⟩ := Finset.mem_sdiff.mp hx
    fin_cases x
    · simp
    · exact (hx12 (by decide)).elim
    · exact (hx12 (by decide)).elim
    · exact (hJ.1 hxJ).elim
  have hle : (J \ ({1, 2} : Finset (Fin 4))).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by decide)
  omega

private lemma erratum2_isFailingSet_R' :
    IsFailingSet
      ((choiceSupport erratum2Map erratum2Exp : Set (Fin 4 →₀ ℕ)) ∪
        (supportedIn ({1, 2} : Finset (Fin 4)) ∩ weightedLattice erratum2Weights 16))
      ({0, 1} : Finset (Fin 4)) := by
  rw [isFailingSet_iff]
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hαR', hα01⟩ ↦ ?_, fun K hKsub hKcard ↦ ?_⟩
  · rcases hαR' with hαc | ⟨hα12, hαwt⟩
    · obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff erratum2Map erratum2Exp α).mp
        (Finset.mem_coe.mp hαc)
      exact absurd
        ((choiceExponent_mem_supportedIn_iff validChoiceExponents_erratum2 j _).mp hα01).2
        (by simp [erratum2Map])
    · have h0 : α 0 = 0 := mem_supportedIn_iff.mp hα12 0 (by decide)
      have h2 : α 2 = 0 := mem_supportedIn_iff.mp hα01 2 (by decide)
      have h3 : α 3 = 0 := mem_supportedIn_iff.mp hα01 3 (by decide)
      have hwt := mem_weightedLattice_iff.mp hαwt
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]
        at hwt
      simp [erratum2Weights, h0, h2, h3] at hwt; omega
  · have hKsub' : K ⊆ ({2, 3} : Finset (Fin 4)) := fun k hk ↦ by
      have hk_not : k ∉ ({0, 1} : Finset (Fin 4)) := (Finset.mem_sdiff.mp (hKsub hk)).2
      fin_cases k
      · exact (hk_not (by decide)).elim
      · exact (hk_not (by decide)).elim
      · decide
      · decide
    have hKeq : K = ({2, 3} : Finset (Fin 4)) :=
      Finset.eq_of_subset_of_card_le hKsub' (by rw [hKcard]; decide)
    refine ⟨2, by rw [hKeq]; decide, Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hαsh, hα01⟩ ↦ ?_⟩
    rcases mem_shiftSupport_iff.mp hαsh with hαc | ⟨hα12, hαwt⟩
    · obtain ⟨j, hj⟩ := (mem_choiceSupport_iff erratum2Map erratum2Exp _).mp (Finset.mem_coe.mp hαc)
      have hev := DFunLike.congr_fun hj 3
      rw [choiceExponent_apply, Finsupp.add_apply, mem_supportedIn_iff.mp hα01 3 (by decide),
        Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hev
      simp [erratum2Map] at hev
    · have h0 : α 0 = 0 := by simpa using mem_supportedIn_iff.mp hα12 0 (by decide)
      have h2 : α 2 = 0 := mem_supportedIn_iff.mp hα01 2 (by decide)
      have h3 : α 3 = 0 := mem_supportedIn_iff.mp hα01 3 (by decide)
      have hwt := mem_weightedLattice_iff.mp hαwt
      rw [map_add, Finsupp.weight_single, one_smul, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at hwt
      simp [erratum2Weights, h0, h2, h3] at hwt; omega

/-- **Erratum #2 Counterexample to literal Lemma `\label{R-f}`**: for the genuine weighted-
homogeneous choice polynomial $f_\kappa = x_0^4 x_3 + x_1^4 x_3 + x_2^6 x_3 + x_3^4$ of weight $16$
with $v = (3, 3, 2, 4)$, the singleton collection $A_R = \{\{1, 2\}\}$ satisfies
`IsLiteralPaperAdmissibleCollection` and $(\mathbb{N}^{\{1,2\}})_{16} \neq \emptyset$, yet
$\{0, 1\}$ remains a failing set for $R' = R \cup (\mathbb{N}^{\{1,2\}})_{16}$. -/
theorem literalAdmissibleCollection_counterexample_lemma_Rf :
    ∃ (κ : Fin 4 → Fin 4) (a v : Fin 4 → ℕ) (d : ℕ) (A_R : Finset (Finset (Fin 4)))
      (J : Finset (Fin 4)),
      ValidChoiceExponents κ a ∧ (∀ i, v i < d) ∧
      ((choiceSupport κ a : Set (Fin 4 →₀ ℕ)) ⊆ weightedLattice v d) ∧
      IsLiteralPaperAdmissibleCollection (choiceSupport κ a : Set (Fin 4 →₀ ℕ)) A_R ∧
      (∀ Jk ∈ A_R, (supportedIn Jk ∩ weightedLattice v d).Nonempty) ∧
      IsFailingSet
        ((choiceSupport κ a : Set (Fin 4 →₀ ℕ)) ∪
          ⋃ Jk ∈ A_R, supportedIn Jk ∩ weightedLattice v d) J := by
  refine ⟨erratum2Map, erratum2Exp, erratum2Weights, 16, {({1, 2} : Finset (Fin 4))},
    ({0, 1} : Finset (Fin 4)), validChoiceExponents_erratum2,
    fun i ↦ by fin_cases i <;> decide, ?_, erratum2_literal_admissible, ?_, ?_⟩
  · intro α hα
    obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff erratum2Map erratum2Exp α).mp (Finset.mem_coe.mp hα)
    rw [mem_weightedLattice_iff, choiceExponent_def, map_add, Finsupp.weight_single,
      Finsupp.weight_single]
    fin_cases j <;> decide
  · intro Jk hJk; rw [Finset.mem_singleton.mp hJk]
    refine ⟨erratum2Multipower, mem_supportedIn_iff.mpr fun i hi ↦ by
      fin_cases i <;> simp [erratum2Multipower] at hi ⊢, ?_⟩
    rw [mem_weightedLattice_iff, erratum2Multipower, map_add, Finsupp.weight_single,
      Finsupp.weight_single]; decide
  · simpa using erratum2_isFailingSet_R'

/-- **Erratum #2 Counterexample to literal Theorem `\label{kappa-J}`**: on the same choice
polynomial $f_\kappa = x_0^4 x_3 + x_1^4 x_3 + x_2^6 x_3 + x_3^4$ with literally admissible
collection $A_R = \{\{1, 2\}\}$ and strictly positive weight-$16$ multipower $x_1^4 x_2^2$, the
extension $f_\kappa + \varepsilon x_1^4 x_2^2$ is degenerate at the origin over any algebraically
closed field $K$ for EVERY $\varepsilon \in K$. -/
theorem literalAdmissibleCollection_counterexample_thm_kappaJ (K : Type*) [Field K]
    [IsAlgClosed K] :
    ∃ (κ : Fin 4 → Fin 4) (a v : Fin 4 → ℕ) (d : ℕ) (A_R : Finset (Finset (Fin 4)))
      (b : ∀ Jk ∈ A_R, Fin 4 →₀ ℕ),
      ValidChoiceExponents κ a ∧ (∀ i, v i < d) ∧
      (unitChoicePoly K κ a).IsWeightedHomogeneous v d ∧
      IsLiteralPaperAdmissibleCollection (choiceSupport κ a : Set (Fin 4 →₀ ℕ)) A_R ∧
      (∀ Jk (hJk : Jk ∈ A_R),
        (∀ s, b Jk hJk s ≠ 0 ↔ s ∈ Jk) ∧ Finsupp.weight v (b Jk hJk) = d) ∧
      ∀ ε : A_R → K,
        ¬ (unitChoicePoly K κ a +
          ∑ Jk : A_R, monomial (b Jk.1 Jk.2) (ε Jk)).IsNonDegenerateAtOrigin := by
  let A_R : Finset (Finset (Fin 4)) := {({1, 2} : Finset (Fin 4))}
  let b : ∀ Jk ∈ A_R, Fin 4 →₀ ℕ := fun _ _ ↦ erratum2Multipower
  refine ⟨erratum2Map, erratum2Exp, erratum2Weights, 16, A_R, b, validChoiceExponents_erratum2,
    fun i ↦ by fin_cases i <;> decide, ?_, erratum2_literal_admissible, ?_, ?_⟩
  · rw [unitChoicePoly_def, choicePoly_eq_sum_monomial]
    refine IsWeightedHomogeneous.sum _ _ _ fun j _ ↦
      isWeightedHomogeneous_monomial (R := K) erratum2Weights _ _ ?_
    rw [choiceExponent_def, map_add, Finsupp.weight_single, Finsupp.weight_single]
    fin_cases j <;> decide
  · intro Jk hJk
    have hEq : Jk = {1, 2} := Finset.mem_singleton.mp hJk
    refine ⟨fun s ↦ ?_, ?_⟩
    · change erratum2Multipower s ≠ 0 ↔ s ∈ Jk
      rw [hEq]; fin_cases s <;> simp [erratum2Multipower]
    · change Finsupp.weight erratum2Weights erratum2Multipower = 16
      rw [erratum2Multipower, map_add, Finsupp.weight_single, Finsupp.weight_single]; decide
  · intro ε
    have hsub : ((unitChoicePoly K erratum2Map erratum2Exp +
        ∑ Jk : A_R, monomial (b Jk.1 Jk.2) (ε Jk)).support : Set (Fin 4 →₀ ℕ)) ⊆
        (choiceSupport erratum2Map erratum2Exp : Set (Fin 4 →₀ ℕ)) ∪
          (supportedIn ({1, 2} : Finset (Fin 4)) ∩ weightedLattice erratum2Weights 16) := by
      intro α hα
      rcases Finset.mem_union.mp (support_add (Finset.mem_coe.mp hα)) with h1 | h2
      · rw [support_unitChoicePoly validChoiceExponents_erratum2] at h1
        exact Or.inl (Finset.mem_coe.mpr h1)
      · obtain ⟨Jk, -, hαJk⟩ := Finset.mem_biUnion.mp (support_sum h2)
        have hα_eq : α = erratum2Multipower :=
          Finset.mem_singleton.mp (support_monomial_subset hαJk)
        rw [hα_eq]
        refine Or.inr ⟨mem_supportedIn_iff.mpr fun i hi ↦ by
          fin_cases i <;> simp [erratum2Multipower] at hi ⊢, ?_⟩
        rw [mem_weightedLattice_iff, erratum2Multipower, map_add, Finsupp.weight_single,
          Finsupp.weight_single]; decide
    exact not_isNonDegenerateAtOrigin_of_isFailingSet
      (isFailingSet_of_subset hsub erratum2_isFailingSet_R')

end AdmissibleCollections

/-! ### 4. Section 5: Admissible Collections for Loops with Branches and Theorem `\label{c}` -/

section LoopWithBranchesAdmissible

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The family $A^m = \{J_l \subseteq S_m \mid |J_l| \ge 2\}$ of subsets of size at least $2$ among
the drawn incoming arrows `incomingArrows κ m` into vertex $m$. -/
def vertexAdmissibleAt (κ : ι → ι) (m : ι) : Finset (Finset ι) :=
  (incomingArrows κ m).powerset.filter fun J ↦ 2 ≤ J.card
/-- Definitional expansion of `vertexAdmissibleAt`. -/
theorem vertexAdmissibleAt_def (κ : ι → ι) (m : ι) :
    vertexAdmissibleAt κ m = (incomingArrows κ m).powerset.filter fun J ↦ 2 ≤ J.card := by rfl
/-- Membership characterization for `vertexAdmissibleAt`. -/
@[simp, grind =] theorem mem_vertexAdmissibleAt_iff (κ : ι → ι) (m : ι) (J : Finset ι) :
    J ∈ vertexAdmissibleAt κ m ↔ J ⊆ incomingArrows κ m ∧ 2 ≤ J.card := by simp [vertexAdmissibleAt]

/-- Full vertex union $\bigcup_{m \in \iota} A^m$ of incoming-arrow subsets of size $\ge 2$ over
all vertices of $\Gamma_\kappa$. -/
def allVertexAdmissibleCollection (κ : ι → ι) : Finset (Finset ι) :=
  Finset.univ.biUnion (vertexAdmissibleAt κ)
/-- Definitional expansion of `allVertexAdmissibleCollection`. -/
theorem allVertexAdmissibleCollection_def (κ : ι → ι) :
    allVertexAdmissibleCollection κ = Finset.univ.biUnion (vertexAdmissibleAt κ) := by rfl
/-- Membership characterization for `allVertexAdmissibleCollection`. -/
@[simp, grind =] theorem mem_allVertexAdmissibleCollection_iff (κ : ι → ι) (J : Finset ι) :
    J ∈ allVertexAdmissibleCollection κ ↔ ∃ m : ι, J ⊆ incomingArrows κ m ∧ 2 ≤ J.card := by
  simp [allVertexAdmissibleCollection]

/-- Loop-only union $\bigcup_{m \in \mathrm{periodicSet}\,\kappa} A^m$ from the literal statement
of Section 5 of `arXiv:2405.17091`. -/
noncomputable def loopOnlyAdmissibleCollection (κ : ι → ι) : Finset (Finset ι) :=
  (periodicSet κ).biUnion (vertexAdmissibleAt κ)
/-- Definitional expansion of `loopOnlyAdmissibleCollection`. -/
theorem loopOnlyAdmissibleCollection_def (κ : ι → ι) :
    loopOnlyAdmissibleCollection κ = (periodicSet κ).biUnion (vertexAdmissibleAt κ) := by rfl
/-- Membership characterization for `loopOnlyAdmissibleCollection`. -/
@[simp, grind =] theorem mem_loopOnlyAdmissibleCollection_iff (κ : ι → ι) (J : Finset ι) :
    J ∈ loopOnlyAdmissibleCollection κ ↔
      ∃ m : ι, IsPeriodic κ m ∧ J ⊆ incomingArrows κ m ∧ 2 ≤ J.card := by
  simp [loopOnlyAdmissibleCollection]

/-- **Repaired Theorem `\label{c}`**: for any choice map $\kappa : \iota \to \iota$ and valid choice
exponents $a$, the collection `allVertexAdmissibleCollection κ` ($\bigcup_{m \in \iota} A^m$) is an
admissible collection for `choiceSupport κ a`. -/
theorem isAdmissibleCollection_allVertexAdmissibleCollection {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) :
    IsAdmissibleCollection (choiceSupport κ a : Set (ι →₀ ℕ))
      (allVertexAdmissibleCollection κ) := by
  rw [isAdmissibleCollection_iff]
  refine ⟨fun Jl hJl ↦ ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨m, hsub, hcard⟩ := (mem_allVertexAdmissibleCollection_iff κ Jl).mp hJl
    rw [isFailingSet_choiceSupport_iff ha]
    refine ⟨fun j hj hκj ↦ ?_, fun hinj ↦ ?_⟩
    · have hm : j ≠ m ∧ κ j = m := (mem_incomingArrows_iff κ m j).mp (hsub hj)
      exact ((mem_incomingArrows_iff κ m m).mp (hsub (hm.2 ▸ hκj))).1 rfl
    · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Jl.card)
      exact hne (hinj hj₁ hj₂ (((mem_incomingArrows_iff κ m j₁).mp (hsub hj₁)).2.trans
        ((mem_incomingArrows_iff κ m j₂).mp (hsub hj₂)).2.symm))
  · obtain ⟨hdisj, hnot_inj⟩ := (isFailingSet_choiceSupport_iff ha J).mp hJ
    obtain ⟨j₁, hj₁, j₂, hj₂, hκ, hne⟩ : ∃ j₁ ∈ J, ∃ j₂ ∈ J, κ j₁ = κ j₂ ∧ j₁ ≠ j₂ := by
      by_contra h; push Not at h; exact hnot_inj fun x hx y hy hxy ↦ h x hx y hy hxy
    let m := κ j₁
    let Jl : Finset ι := J ∩ incomingArrows κ m
    have hj₁_ne : j₁ ≠ m := fun heq ↦ hdisj j₁ hj₁ (by dsimp only [m] at heq; rwa [← heq])
    have hj₂_ne : j₂ ≠ m := fun heq ↦ hdisj j₂ hj₂ (by dsimp only [m] at heq; rwa [← hκ, ← heq])
    have hj₁_mem : j₁ ∈ Jl := Finset.mem_inter.mpr
      ⟨hj₁, (mem_incomingArrows_iff κ m j₁).mpr ⟨hj₁_ne, rfl⟩⟩
    have hj₂_mem : j₂ ∈ Jl := Finset.mem_inter.mpr
      ⟨hj₂, (mem_incomingArrows_iff κ m j₂).mpr ⟨hj₂_ne, hκ.symm⟩⟩
    have hcard : 2 ≤ Jl.card :=
      Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨j₁, hj₁_mem, j₂, hj₂_mem, hne⟩)
    exact ⟨Jl, (mem_allVertexAdmissibleCollection_iff κ Jl).mpr
      ⟨m, Finset.inter_subset_right, hcard⟩, Finset.inter_subset_left⟩

/-- When no non-periodic branch vertex has in-degree $\ge 2$, the loop-only collection coincides
with `allVertexAdmissibleCollection κ`. -/
theorem loopOnlyAdmissibleCollection_eq_allVertex_of_nonPeriodic_inDegree_le_one {κ : ι → ι}
    (hbranch : ∀ m : ι, ¬ IsPeriodic κ m → (incomingArrows κ m).card ≤ 1) :
    loopOnlyAdmissibleCollection κ = allVertexAdmissibleCollection κ := by
  ext J
  rw [mem_loopOnlyAdmissibleCollection_iff, mem_allVertexAdmissibleCollection_iff]
  refine ⟨fun ⟨m, _, hsub, hcard⟩ ↦ ⟨m, hsub, hcard⟩, fun ⟨m, hsub, hcard⟩ ↦ ⟨m, ?_, hsub, hcard⟩⟩
  by_contra hnp; have hle := le_trans (Finset.card_le_card hsub) (hbranch m hnp); omega

/-- **Theorem `\label{c}` (loop-only form for unbranched trees)**: when every non-periodic vertex
has at most one incoming arrow, `loopOnlyAdmissibleCollection κ` ($\bigcup_{m \in \text{loop}} A^m$)
is an admissible collection for `choiceSupport κ a`. -/
theorem isAdmissibleCollection_loopOnlyAdmissibleCollection_of_nonPeriodic_inDegree_le_one
    {κ : ι → ι} {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    (hbranch : ∀ m : ι, ¬ IsPeriodic κ m → (incomingArrows κ m).card ≤ 1) :
    IsAdmissibleCollection (choiceSupport κ a : Set (ι →₀ ℕ))
      (loopOnlyAdmissibleCollection κ) := by
  rw [loopOnlyAdmissibleCollection_eq_allVertex_of_nonPeriodic_inDegree_le_one hbranch]
  exact isAdmissibleCollection_allVertexAdmissibleCollection ha

/-- **Erratum #3 Counterexample to literal Theorem `\label{c}`**: on the loop-with-branches graph
`![2, 2, 3, 3]` ($0 \to 2,\; 1 \to 2,\; 2 \to 3,\; 3 \to 3$) where two branches merge at the
non-loop vertex $2$, the loop-only collection `loopOnlyAdmissibleCollection κ` is empty, while
$\{0, 1\}$ is a failing set, so the loop-only collection is neither `IsAdmissibleCollection` nor
`IsLiteralPaperAdmissibleCollection`. -/
theorem not_isAdmissibleCollection_loopOnly_counterexample :
    ∃ (κ : Fin 4 → Fin 4) (a : Fin 4 → ℕ),
      IsLoopWithBranches κ ∧ ValidChoiceExponents κ a ∧
      periodicSet κ = {3} ∧ loopOnlyAdmissibleCollection κ = ∅ ∧
      IsFailingSet (choiceSupport κ a : Set (Fin 4 →₀ ℕ)) ({0, 1} : Finset (Fin 4)) ∧
      ¬ IsAdmissibleCollection (choiceSupport κ a : Set (Fin 4 →₀ ℕ))
          (loopOnlyAdmissibleCollection κ) ∧
      ¬ IsLiteralPaperAdmissibleCollection (choiceSupport κ a : Set (Fin 4 →₀ ℕ))
          (loopOnlyAdmissibleCollection κ) := by
  let κ : Fin 4 → Fin 4 := ![2, 2, 3, 3]
  let a : Fin 4 → ℕ := ![2, 2, 2, 2]
  have ha : ValidChoiceExponents κ a :=
    validChoiceExponents_of_two_le fun i ↦ by fin_cases i <;> decide
  have hloop : IsLoopWithBranches κ := (isLoopWithBranches_iff κ).mpr fun i j ↦
    (sameComponent_iff κ i j).mpr ⟨2, 2, by fin_cases i <;> fin_cases j <;> decide⟩
  have hper : periodicSet κ = {3} := by
    ext i; rw [mem_periodicSet_iff, Finset.mem_singleton, isPeriodic_iff]
    constructor
    · rintro ⟨k, hk0, hk⟩
      have hstep : ∀ (x : Fin 4) (n : ℕ), 2 ≤ n → κ^[n] x = 3 := fun x n hn ↦ by
        induction n with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => omega
          | succ r =>
            cases r with
            | zero => fin_cases x <;> decide
            | succ r' => rw [Function.iterate_succ_apply', ih (by omega)]; decide
      by_cases hk2 : 2 ≤ k
      · exact hk.symm.trans (hstep i k hk2)
      · have hk1 : k = 1 := by omega
        subst hk1; fin_cases i <;> simp [κ] at hk ⊢
    · rintro rfl; exact ⟨1, Nat.one_pos, rfl⟩
  have hemp : loopOnlyAdmissibleCollection κ = ∅ := by
    ext J
    rw [loopOnlyAdmissibleCollection_def, hper, Finset.singleton_biUnion,
      mem_vertexAdmissibleAt_iff]
    simp only [Finset.notMem_empty, iff_false, not_and, not_le]
    intro hsub
    have hinc : incomingArrows κ 3 = {2} := by
      ext x; rw [mem_incomingArrows_iff, Finset.mem_singleton]; fin_cases x <;> decide
    have hle : J.card ≤ 1 := by simpa [hinc] using Finset.card_le_card hsub
    omega
  have hfail : IsFailingSet (choiceSupport κ a : Set (Fin 4 →₀ ℕ)) ({0, 1} : Finset (Fin 4)) := by
    rw [isFailingSet_choiceSupport_iff ha]
    exact ⟨fun j hj ↦ by fin_cases j <;> simp [κ] at hj ⊢,
      fun hinj ↦ absurd (hinj (by simp) (by simp) (by decide : κ 0 = κ 1)) (by decide)⟩
  refine ⟨κ, a, hloop, ha, hper, hemp, hfail, ?_, ?_⟩
  · intro hA
    obtain ⟨Jk, hJk, _⟩ := (isAdmissibleCollection_iff.mp hA).2 {0, 1} hfail
    rw [hemp] at hJk; exact Finset.notMem_empty Jk hJk
  · intro hA
    obtain ⟨Jk, hJk, _⟩ := (isLiteralPaperAdmissibleCollection_iff.mp hA).2 {0, 1} hfail
    rw [hemp] at hJk; exact Finset.notMem_empty Jk hJk

/-- **Section 5 Corollary (general form)**: combining repaired Theorem `\label{c}` and Theorem
`\label{kappa-J}`, any valid weighted-homogeneous choice polynomial $f_\kappa$ with $v_i < d$ and
weight-$d$ exact-support multipowers on `allVertexAdmissibleCollection κ` admits nonzero scalars
making $f_\kappa + f_{\mathrm{add}}$ weighted homogeneous and non-degenerate at the origin. -/
theorem exists_loopWithBranches_fAdd_isNonDegenerateAtOrigin {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {κ : ι → ι} {a v : ι → ℕ} {d : ℕ} (ha : ValidChoiceExponents κ a)
    (hv_lt : ∀ i, v i < d) (hf_wh : (unitChoicePoly K κ a).IsWeightedHomogeneous v d)
    (b : ∀ Jk ∈ allVertexAdmissibleCollection κ, ι →₀ ℕ)
    (hb : ∀ Jk (hJk : Jk ∈ allVertexAdmissibleCollection κ),
      (∀ s, b Jk hJk s ≠ 0 ↔ s ∈ Jk) ∧ Finsupp.weight v (b Jk hJk) = d) :
    ∃ ε : allVertexAdmissibleCollection κ → K, (∀ Jk, ε Jk ≠ 0) ∧
      (unitChoicePoly K κ a + ∑ Jk : allVertexAdmissibleCollection κ,
        monomial (b Jk.1 Jk.2) (ε Jk)).IsWeightedHomogeneous v d ∧
      (unitChoicePoly K κ a + ∑ Jk : allVertexAdmissibleCollection κ,
        monomial (b Jk.1 Jk.2) (ε Jk)).IsNonDegenerateAtOrigin :=
  exists_admissible_fAdd_isNonDegenerateAtOrigin ha hv_lt hf_wh
    (isAdmissibleCollection_allVertexAdmissibleCollection ha) b hb

/-- **Section 5 Corollary (unbranched loop-only form)**: when non-periodic vertices have in-degree
$\le 1$, the same non-degenerate extension exists using `loopOnlyAdmissibleCollection κ`. -/
theorem exists_loopOnly_fAdd_isNonDegenerateAtOrigin {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {κ : ι → ι} {a v : ι → ℕ} {d : ℕ} (ha : ValidChoiceExponents κ a)
    (hbranch : ∀ m : ι, ¬ IsPeriodic κ m → (incomingArrows κ m).card ≤ 1)
    (hv_lt : ∀ i, v i < d) (hf_wh : (unitChoicePoly K κ a).IsWeightedHomogeneous v d)
    (b : ∀ Jk ∈ loopOnlyAdmissibleCollection κ, ι →₀ ℕ)
    (hb : ∀ Jk (hJk : Jk ∈ loopOnlyAdmissibleCollection κ),
      (∀ s, b Jk hJk s ≠ 0 ↔ s ∈ Jk) ∧ Finsupp.weight v (b Jk hJk) = d) :
    ∃ ε : loopOnlyAdmissibleCollection κ → K, (∀ Jk, ε Jk ≠ 0) ∧
      (unitChoicePoly K κ a + ∑ Jk : loopOnlyAdmissibleCollection κ,
        monomial (b Jk.1 Jk.2) (ε Jk)).IsWeightedHomogeneous v d ∧
      (unitChoicePoly K κ a + ∑ Jk : loopOnlyAdmissibleCollection κ,
        monomial (b Jk.1 Jk.2) (ε Jk)).IsNonDegenerateAtOrigin :=
  exists_admissible_fAdd_isNonDegenerateAtOrigin ha hv_lt hf_wh
    (isAdmissibleCollection_loopOnlyAdmissibleCollection_of_nonPeriodic_inDegree_le_one ha hbranch)
    b hb

end LoopWithBranchesAdmissible

/-! ### 5. Section 5 Six-Variable Example (L790--815) -/

section Section5Example

/-- The six-variable loop-with-branches choice map of Section 5 (`1→2→3→1`, `4→5→1`, `6→1` in
1-based indexing). -/
def example790Map : Fin 6 → Fin 6 := ![1, 2, 0, 4, 0, 0]
/-- Definitional expansion of `example790Map`. -/
theorem example790Map_def : example790Map = ![1, 2, 0, 4, 0, 0] := by rfl

/-- Exponent tuple `(3, 2, 4, 3, 2, 4)` of the six-variable polynomial $f_\kappa$ in Section 5. -/
def example790Exponents : Fin 6 → ℕ := ![3, 2, 4, 3, 2, 4]
/-- Definitional expansion of `example790Exponents`. -/
theorem example790Exponents_def : example790Exponents = ![3, 2, 4, 3, 2, 4] := by rfl

/-- Weight tuple `(1, 2, 1, 1, 2, 1)` of degree $d = 5$ for the six-variable Example. -/
def example790Weights : Fin 6 → ℕ := ![1, 2, 1, 1, 2, 1]
/-- Definitional expansion of `example790Weights`. -/
theorem example790Weights_def : example790Weights = ![1, 2, 1, 1, 2, 1] := by rfl

/-- The four-element admissible collection `{{2, 4}, {2, 5}, {4, 5}, {2, 4, 5}}` (`A^1` in 1-based
indexing) for `example790Map`. -/
def example790Admissible : Finset (Finset (Fin 6)) :=
  {({2, 4} : Finset (Fin 6)), ({2, 5} : Finset (Fin 6)),
    ({4, 5} : Finset (Fin 6)), ({2, 4, 5} : Finset (Fin 6))}
/-- Definitional expansion of `example790Admissible`. -/
theorem example790Admissible_def :
    example790Admissible =
      {({2, 4} : Finset (Fin 6)), ({2, 5} : Finset (Fin 6)),
        ({4, 5} : Finset (Fin 6)), ({2, 4, 5} : Finset (Fin 6))} := by rfl

/-- Explicit $\varepsilon = 1$ six-variable polynomial of Section 5:
$f = f_\kappa + x_2 x_4^2 + x_2^2 x_5^3 + x_4^2 x_5 + x_2^2 x_4 x_5$. -/
noncomputable def example790Poly (K : Type*) [CommSemiring K] : MvPolynomial (Fin 6) K :=
  unitChoicePoly K example790Map example790Exponents +
    X 2 * X 4 ^ 2 + X 2 ^ 2 * X 5 ^ 3 + X 4 ^ 2 * X 5 + X 2 ^ 2 * X 4 * X 5
/-- Definitional expansion of `example790Poly`. -/
theorem example790Poly_def (K : Type*) [CommSemiring K] :
    example790Poly K =
      unitChoicePoly K example790Map example790Exponents +
        X 2 * X 4 ^ 2 + X 2 ^ 2 * X 5 ^ 3 + X 4 ^ 2 * X 5 + X 2 ^ 2 * X 4 * X 5 := by rfl

/-- Expanded monomial form of `example790Poly`. -/
theorem example790Poly_eq (K : Type*) [CommSemiring K] :
    example790Poly K =
      X 0 ^ 3 * X 1 + X 1 ^ 2 * X 2 + X 2 ^ 4 * X 0 + X 3 ^ 3 * X 4 +
        X 4 ^ 2 * X 0 + X 5 ^ 4 * X 0 +
        X 2 * X 4 ^ 2 + X 2 ^ 2 * X 5 ^ 3 + X 4 ^ 2 * X 5 + X 2 ^ 2 * X 4 * X 5 := by
  rw [example790Poly_def, unitChoicePoly_eq_sum, Fin.sum_univ_six]
  simp only [example790Map_def, example790Exponents_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

private lemma validChoiceExponents_example790 :
    ValidChoiceExponents example790Map example790Exponents :=
  validChoiceExponents_of_two_le fun i ↦ by fin_cases i <;> decide

private lemma isWeightedHomogeneous_example790Base (K : Type*) [CommSemiring K] :
    (unitChoicePoly K example790Map example790Exponents).IsWeightedHomogeneous
      example790Weights 5 := by
  rw [unitChoicePoly_def, choicePoly_eq_sum_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ ↦
    isWeightedHomogeneous_monomial (R := K) example790Weights _ _ ?_
  rw [choiceExponent_def, map_add, Finsupp.weight_single, Finsupp.weight_single]
  fin_cases j <;> decide

/-- `example790Poly K` is weighted homogeneous of degree $5$ for weights `(1, 2, 1, 1, 2, 1)`. -/
theorem isWeightedHomogeneous_example790Poly (K : Type*) [CommSemiring K] :
    (example790Poly K).IsWeightedHomogeneous example790Weights 5 := by
  have hm1 : ((X 2 : MvPolynomial (Fin 6) K) * X 4 ^ 2).IsWeightedHomogeneous
      example790Weights 5 := by
    convert (isWeightedHomogeneous_X K example790Weights 2).mul
      ((isWeightedHomogeneous_X K example790Weights 4).pow 2) using 1; decide
  have hm2 : ((X 2 : MvPolynomial (Fin 6) K) ^ 2 * X 5 ^ 3).IsWeightedHomogeneous
      example790Weights 5 := by
    convert ((isWeightedHomogeneous_X K example790Weights 2).pow 2).mul
      ((isWeightedHomogeneous_X K example790Weights 5).pow 3) using 1; decide
  have hm3 : ((X 4 : MvPolynomial (Fin 6) K) ^ 2 * X 5).IsWeightedHomogeneous
      example790Weights 5 := by
    convert ((isWeightedHomogeneous_X K example790Weights 4).pow 2).mul
      (isWeightedHomogeneous_X K example790Weights 5) using 1; decide
  have hm4 : ((X 2 : MvPolynomial (Fin 6) K) ^ 2 * X 4 * X 5).IsWeightedHomogeneous
      example790Weights 5 := by
    convert (((isWeightedHomogeneous_X K example790Weights 2).pow 2).mul
      (isWeightedHomogeneous_X K example790Weights 4)).mul
      (isWeightedHomogeneous_X K example790Weights 5) using 1; decide
  rw [example790Poly_def]
  exact ((((isWeightedHomogeneous_example790Base K).add hm1).add hm2).add hm3).add hm4

private lemma incomingArrows_example790 (m : Fin 6) :
    incomingArrows example790Map m =
      match m with
      | 0 => {2, 4, 5}
      | 1 => {0}
      | 2 => {1}
      | 3 => ∅
      | 4 => {3}
      | 5 => ∅ := by
  ext x; rw [mem_incomingArrows_iff]; fin_cases m <;> fin_cases x <;> decide

/-- Both `allVertexAdmissibleCollection example790Map` and
`loopOnlyAdmissibleCollection example790Map` coincide with `example790Admissible`, and
`example790Map` is a loop-with-branches graph. -/
theorem example790_collections_eq :
    IsLoopWithBranches example790Map ∧
      allVertexAdmissibleCollection example790Map = example790Admissible ∧
      loopOnlyAdmissibleCollection example790Map = example790Admissible := by
  have hloop : IsLoopWithBranches example790Map := (isLoopWithBranches_iff _).mpr fun i j ↦ by
    rw [sameComponent_iff]
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨0, 0, by decide⟩ | exact ⟨1, 0, by decide⟩ | exact ⟨2, 0, by decide⟩
      | exact ⟨0, 1, by decide⟩ | exact ⟨1, 1, by decide⟩ | exact ⟨2, 1, by decide⟩
      | exact ⟨0, 2, by decide⟩ | exact ⟨1, 2, by decide⟩ | exact ⟨2, 2, by decide⟩
  have hbranch : ∀ m : Fin 6, ¬ IsPeriodic example790Map m →
      (incomingArrows example790Map m).card ≤ 1 := fun m hm ↦ by
    fin_cases m
    · exact absurd ((isPeriodic_iff _ _).mpr ⟨3, by decide, by decide⟩) hm
    · exact absurd ((isPeriodic_iff _ _).mpr ⟨3, by decide, by decide⟩) hm
    · exact absurd ((isPeriodic_iff _ _).mpr ⟨3, by decide, by decide⟩) hm
    · rw [incomingArrows_example790]; decide
    · rw [incomingArrows_example790]; decide
    · rw [incomingArrows_example790]; decide
  have hall : allVertexAdmissibleCollection example790Map = example790Admissible := by
    ext J; rw [mem_allVertexAdmissibleCollection_iff]
    constructor
    · rintro ⟨m, hsub, hcard⟩
      have hm0 : m = 0 := by
        fin_cases m
        · rfl
        · have : J.card ≤ 1 := by simpa [incomingArrows_example790] using Finset.card_le_card hsub
          omega
        · have : J.card ≤ 1 := by simpa [incomingArrows_example790] using Finset.card_le_card hsub
          omega
        · have : J.card ≤ 0 := by simpa [incomingArrows_example790] using Finset.card_le_card hsub
          omega
        · have : J.card ≤ 1 := by simpa [incomingArrows_example790] using Finset.card_le_card hsub
          omega
        · have : J.card ≤ 0 := by simpa [incomingArrows_example790] using Finset.card_le_card hsub
          omega
      subst hm0; rw [incomingArrows_example790] at hsub
      have hpow : ∀ S ∈ ({2, 4, 5} : Finset (Fin 6)).powerset, 2 ≤ S.card →
          S ∈ example790Admissible := by decide
      exact hpow J (Finset.mem_powerset.mpr hsub) hcard
    · intro hJ
      refine ⟨0, ?_, ?_⟩ <;>
        (simp only [example790Admissible_def, Finset.mem_insert, Finset.mem_singleton] at hJ;
         rcases hJ with rfl | rfl | rfl | rfl <;> simp [incomingArrows_example790])
  have hlo : loopOnlyAdmissibleCollection example790Map = example790Admissible := by
    rw [loopOnlyAdmissibleCollection_eq_allVertex_of_nonPeriodic_inDegree_le_one hbranch, hall]
  exact ⟨hloop, hall, hlo⟩

/-- Generic existence conclusion of Theorem `\label{kappa-J}` on the six-variable Example of
Section 5: there exist nonzero coefficients `ε₁, ε₂, ε₃, ε₄ ∈ Kˣ` making
$f_\kappa + \varepsilon_1 x_2 x_4^2 + \varepsilon_2 x_2^2 x_5^3 + \varepsilon_3 x_4^2 x_5 +
\varepsilon_4 x_2^2 x_4 x_5$ weighted homogeneous of degree $5$ and non-degenerate at the origin. -/
theorem exists_example790_nonDegenerate (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ ε₁ ε₂ ε₃ ε₄ : K, ε₁ ≠ 0 ∧ ε₂ ≠ 0 ∧ ε₃ ≠ 0 ∧ ε₄ ≠ 0 ∧
      (unitChoicePoly K example790Map example790Exponents +
        C ε₁ * X 2 * X 4 ^ 2 + C ε₂ * X 2 ^ 2 * X 5 ^ 3 +
        C ε₃ * X 4 ^ 2 * X 5 + C ε₄ * X 2 ^ 2 * X 4 * X 5).IsWeightedHomogeneous
          example790Weights 5 ∧
      (unitChoicePoly K example790Map example790Exponents +
        C ε₁ * X 2 * X 4 ^ 2 + C ε₂ * X 2 ^ 2 * X 5 ^ 3 +
        C ε₃ * X 4 ^ 2 * X 5 + C ε₄ * X 2 ^ 2 * X 4 * X 5).IsNonDegenerateAtOrigin := by
  let J₁ : Finset (Fin 6) := {2, 4}; let J₂ : Finset (Fin 6) := {2, 5}
  let J₃ : Finset (Fin 6) := {4, 5}; let J₄ : Finset (Fin 6) := {2, 4, 5}
  let m₁ : Fin 6 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 4 2
  let m₂ : Fin 6 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 5 3
  let m₃ : Fin 6 →₀ ℕ := Finsupp.single 4 2 + Finsupp.single 5 1
  let m₄ : Fin 6 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 4 1 + Finsupp.single 5 1
  let bFun : Finset (Fin 6) → Fin 6 →₀ ℕ := fun Jk ↦
    if Jk = J₁ then m₁ else if Jk = J₂ then m₂ else if Jk = J₃ then m₃ else m₄
  have h12 : J₂ ≠ J₁ := by decide
  have h13 : J₃ ≠ J₁ := by decide
  have h23 : J₃ ≠ J₂ := by decide
  have h14 : J₄ ≠ J₁ := by decide
  have h24 : J₄ ≠ J₂ := by decide
  have h34 : J₄ ≠ J₃ := by decide
  have hb1 : bFun J₁ = m₁ := by simp [bFun]
  have hb2 : bFun J₂ = m₂ := by simp [bFun, h12]
  have hb3 : bFun J₃ = m₃ := by simp [bFun, h13, h23]
  have hb4 : bFun J₄ = m₄ := by simp [bFun, h14, h24, h34]
  have hA : IsAdmissibleCollection
      (choiceSupport example790Map example790Exponents : Set (Fin 6 →₀ ℕ))
      example790Admissible := by
    rw [← example790_collections_eq.2.1]
    exact isAdmissibleCollection_allVertexAdmissibleCollection validChoiceExponents_example790
  have hb : ∀ Jk (hJk : Jk ∈ example790Admissible),
      (∀ s, bFun Jk s ≠ 0 ↔ s ∈ Jk) ∧ Finsupp.weight example790Weights (bFun Jk) = 5 := by
    intro Jk hJk
    simp only [example790Admissible_def, Finset.mem_insert, Finset.mem_singleton] at hJk
    rcases hJk with rfl | rfl | rfl | rfl
    · rw [show ({2, 4} : Finset (Fin 6)) = J₁ from rfl, hb1]
      exact ⟨fun s ↦ by fin_cases s <;> simp [m₁, J₁], by
        simp only [m₁, map_add, Finsupp.weight_single]; decide⟩
    · rw [show ({2, 5} : Finset (Fin 6)) = J₂ from rfl, hb2]
      exact ⟨fun s ↦ by fin_cases s <;> simp [m₂, J₂], by
        simp only [m₂, map_add, Finsupp.weight_single]; decide⟩
    · rw [show ({4, 5} : Finset (Fin 6)) = J₃ from rfl, hb3]
      exact ⟨fun s ↦ by fin_cases s <;> simp [m₃, J₃], by
        simp only [m₃, map_add, Finsupp.weight_single]; decide⟩
    · rw [show ({2, 4, 5} : Finset (Fin 6)) = J₄ from rfl, hb4]
      exact ⟨fun s ↦ by fin_cases s <;> simp [m₄, J₄], by
        simp only [m₄, map_add, Finsupp.weight_single]; decide⟩
  obtain ⟨ε, hε_ne, hwh, hnd⟩ :=
    exists_admissible_fAdd_isNonDegenerateAtOrigin (K := K) validChoiceExponents_example790
      (fun i ↦ by fin_cases i <;> decide) (isWeightedHomogeneous_example790Base K) hA
      (fun Jk _ ↦ bFun Jk) hb
  let s₁ : example790Admissible := ⟨J₁, by decide⟩
  let s₂ : example790Admissible := ⟨J₂, by decide⟩
  let s₃ : example790Admissible := ⟨J₃, by decide⟩
  let s₄ : example790Admissible := ⟨J₄, by decide⟩
  have huniv : (Finset.univ : Finset example790Admissible) = {s₁, s₂, s₃, s₄} := by
    ext ⟨Jk, hJk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hmem : Jk = J₁ ∨ Jk = J₂ ∨ Jk = J₃ ∨ Jk = J₄ := by
      simpa [example790Admissible_def, J₁, J₂, J₃, J₄] using hJk
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hs1 : s₁ ∉ ({s₂, s₃, s₄} : Finset example790Admissible) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, s₁, s₂, s₃, s₄]
    exact fun h ↦ by
      rcases h with h | h | h <;> first | exact h12 h.symm | exact h13 h.symm | exact h14 h.symm
  have hs2 : s₂ ∉ ({s₃, s₄} : Finset example790Admissible) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, s₂, s₃, s₄]
    exact fun h ↦ by rcases h with h | h <;> first | exact h23 h.symm | exact h24 h.symm
  have hs3 : s₃ ∉ ({s₄} : Finset example790Admissible) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff, s₃, s₄]; exact fun h ↦ h34 h.symm
  have hsum_eq : ∑ Jk : example790Admissible, monomial (bFun Jk.1) (ε Jk) =
      C (ε s₁) * X 2 * X 4 ^ 2 + C (ε s₂) * X 2 ^ 2 * X 5 ^ 3 +
        C (ε s₃) * X 4 ^ 2 * X 5 + C (ε s₄) * X 2 ^ 2 * X 4 * X 5 := by
    rw [huniv, Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_insert hs3,
      Finset.sum_singleton]
    change monomial (bFun J₁) (ε s₁) + (monomial (bFun J₂) (ε s₂) +
      (monomial (bFun J₃) (ε s₃) + monomial (bFun J₄) (ε s₄))) = _
    rw [hb1, hb2, hb3, hb4]
    have hm1 : monomial m₁ (ε s₁) = C (ε s₁) * X 2 * X 4 ^ 2 := by
      dsimp only [m₁]; rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one]
    have hm2 : monomial m₂ (ε s₂) = C (ε s₂) * X 2 ^ 2 * X 5 ^ 3 := by
      dsimp only [m₂]; rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]
    have hm3 : monomial m₃ (ε s₃) = C (ε s₃) * X 4 ^ 2 * X 5 := by
      dsimp only [m₃]; rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one]
    have hm4 : monomial m₄ (ε s₄) = C (ε s₄) * X 2 ^ 2 * X 4 * X 5 := by
      dsimp only [m₄]
      rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one, pow_one]
    rw [hm1, hm2, hm3, hm4]; ring
  refine ⟨ε s₁, ε s₂, ε s₃, ε s₄, hε_ne s₁, hε_ne s₂, hε_ne s₃, hε_ne s₄, ?_, ?_⟩
  · convert hwh using 1; rw [hsum_eq]; ring
  · convert hnd using 1; rw [hsum_eq]; ring

private lemma example790_no_nonzero_root_x4_ne_zero {K : Type*} [Field K] [CharZero K]
    {u0 u1 u4 s : K} (hu4 : u4 ≠ 0)
    (hp0 : 3 * u0 ^ 2 * u1 + 1 + u4 ^ 2 + s ^ 4 = 0)
    (hp1 : u0 ^ 3 + 2 * u1 = 0)
    (hp2 : u1 ^ 2 + 4 * u0 + u4 ^ 2 + 2 * s ^ 3 + 2 * u4 * s = 0)
    (hp4 : 2 * u4 * u0 + 2 * u4 + 2 * u4 * s + s = 0)
    (hp5 : 4 * s ^ 3 * u0 + 3 * s ^ 2 + u4 ^ 2 + u4 = 0) : False := by
  let w : K := u0 + 1 + s
  have hw_eq : 2 * u4 * w + s = 0 := by dsimp [w]; linear_combination hp4
  by_cases hw0 : w = 0
  · have hs0 : s = 0 := by rw [hw0] at hw_eq; linear_combination hw_eq
    have hu0 : u0 = -1 := by dsimp [w] at hw0; rw [hs0] at hw0; linear_combination hw0
    rw [hs0, hu0] at hp5 hp0; rw [hu0] at hp1
    have hu4_eq : u4 = -1 := eq_neg_of_add_eq_zero_left <|
      (mul_eq_zero.mp (by linear_combination hp5 : u4 * (u4 + 1) = 0)).resolve_left hu4
    rw [hu4_eq] at hp0
    have h7 : (7 : K) = 0 := by linear_combination 2 * hp0 - 3 * hp1
    norm_num at h7
  · have hs_ne : s ≠ 0 := fun hs0 ↦ by
      rw [hs0] at hw_eq
      exact hu4 ((mul_eq_zero.mp (by linear_combination hw_eq :
        (2 * w) * u4 = 0)).resolve_left (mul_ne_zero (by norm_num) hw0))
    have hu0_eq : u0 = w - 1 - s := by dsimp [w]; ring
    have h4' : 2 * w * u4 + s = 0 := by linear_combination hw_eq
    have h1' : 2 * u1 + u0 ^ 3 = 0 := by linear_combination hp1
    have hR5 : 16 * w ^ 3 * s ^ 2 - 16 * w ^ 2 * s ^ 3 - 16 * w ^ 2 * s ^ 2 +
        12 * w ^ 2 * s - 2 * w + s = 0 := (mul_eq_zero.mp (by
      have hcalc : 4 * w ^ 2 * (4 * s ^ 3 * u0 + 3 * s ^ 2 + u4 ^ 2 + u4) =
          s * (16 * w ^ 3 * s ^ 2 - 16 * w ^ 2 * s ^ 3 - 16 * w ^ 2 * s ^ 2 +
            12 * w ^ 2 * s - 2 * w + s) +
            (2 * w * u4 - s) * (2 * w * u4 + s) + 2 * w * (2 * w * u4 + s) := by
        rw [hu0_eq]; ring
      rw [hp5, h4'] at hcalc; linear_combination -hcalc :
      s * (16 * w ^ 3 * s ^ 2 - 16 * w ^ 2 * s ^ 3 - 16 * w ^ 2 * s ^ 2 +
        12 * w ^ 2 * s - 2 * w + s) = 0)).resolve_left hs_ne
    have hR0 : -12 * w ^ 2 * (w - 1 - s) ^ 5 + 8 * w ^ 2 * (1 + s ^ 4) + 2 * s ^ 2 = 0 := by
      have hcalc : 8 * w ^ 2 * (3 * u0 ^ 2 * u1 + 1 + u4 ^ 2 + s ^ 4) =
          -12 * w ^ 2 * (w - 1 - s) ^ 5 + 8 * w ^ 2 * (1 + s ^ 4) + 2 * s ^ 2 +
            12 * w ^ 2 * u0 ^ 2 * (2 * u1 + u0 ^ 3) +
            2 * (2 * w * u4 - s) * (2 * w * u4 + s) := by rw [hu0_eq]; ring
      rw [hp0, h1', h4'] at hcalc; linear_combination -hcalc
    have hR2 : w ^ 2 * (w - 1 - s) ^ 6 + 16 * w ^ 2 * (w - 1 - s) + s ^ 2 +
        8 * w ^ 2 * s ^ 3 - 4 * w * s ^ 2 = 0 := by
      have hcalc : 4 * w ^ 2 * (u1 ^ 2 + 4 * u0 + u4 ^ 2 + 2 * s ^ 3 + 2 * u4 * s) =
          w ^ 2 * (w - 1 - s) ^ 6 + 16 * w ^ 2 * (w - 1 - s) + s ^ 2 +
            8 * w ^ 2 * s ^ 3 - 4 * w * s ^ 2 +
            w ^ 2 * (2 * u1 - u0 ^ 3) * (2 * u1 + u0 ^ 3) +
            (2 * w * u4 - s) * (2 * w * u4 + s) + 4 * w * s * (2 * w * u4 + s) := by
        rw [hu0_eq]; ring
      rw [hp2, h1', h4'] at hcalc; linear_combination -hcalc
    let R5 : K := 16 * w ^ 3 * s ^ 2 - 16 * w ^ 2 * s ^ 3 - 16 * w ^ 2 * s ^ 2 +
      12 * w ^ 2 * s - 2 * w + s
    let R0w2 : K := 7 + 15 * s + 24 * s ^ 2 + 38 * s ^ 3 + 25 * s ^ 4 + 3 * s ^ 5 -
      15 * w - 72 * w * s - 74 * w * s ^ 2 - 52 * w * s ^ 3 - 15 * w * s ^ 4 +
      30 * w ^ 2 + 90 * w ^ 2 * s + 74 * w ^ 2 * s ^ 2 + 30 * w ^ 2 * s ^ 3 -
      30 * w ^ 3 - 60 * w ^ 3 * s - 30 * w ^ 3 * s ^ 2 +
      15 * w ^ 4 + 15 * w ^ 4 * s - 3 * w ^ 5
    let E0s2 : K := -8 - 15 * s - 6 * s ^ 2 + 14 * s ^ 3 + 6 * s ^ 4 - 2 * s ^ 5 +
      10 * w - 12 * w * s + 46 * w * s ^ 2 - 32 * w * s ^ 3 - 38 * w * s ^ 4 -
      16 * w ^ 2 * s ^ 2 + 40 * w ^ 2 * s ^ 3
    have hR0w2 : R0w2 = 0 := (mul_eq_zero.mp (by
      dsimp [R0w2]; linear_combination hR0 - (2 * s + 4 * w) * hR5 :
      (4 * w ^ 2) * R0w2 = 0)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
    have hE0s2 : E0s2 = 0 := (mul_eq_zero.mp (by
      dsimp [E0s2]
      linear_combination
        12 * hR2 + (w - 1 - s) * hR0 - (10 * s - 2 * s ^ 2 + 20 * w - 50 * w * s) * hR5 :
      (20 * w ^ 2) * E0s2 = 0)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
    let cR5 : K :=
      36205904896546777823970343794011726928738412924597375388
      + 119849489027270917642950797938437338965865471261845653064 * s
      + 70686119775201461502310358373663173221966734146462735213 * s ^ 2
      - 78749866318862541982849292438211228760946506642306119876 * s ^ 3
      - 190611153132595283153964545634743420506497955364138129034 * s ^ 4
      - 102363455013555269678454327864327769643662026537457220502 * s ^ 5
      + 30756472165568206393928793712076580895812236400614810482 * s ^ 6
      + 7131500847794957914626156385556640592492183754047812428 * s ^ 7
      - 47694089651819036018976334726127284256452532434033044768 * w
      - 58048204288614777584891038113431104673405246807276459781 * w * s
      - 138981599888189330545365433568126533313148512449426362786 * w * s ^ 2
      + 254870470953105900544640412313122365346597386046584430340 * w * s ^ 3
      + 397936435854386393830400573076762555029352806644987788170 * w * s ^ 4
      + 81076443805755656500228927460715809291759426887404477016 * w * s ^ 5
      - 19264245011273726036249220416249666156559301284995818820 * w * s ^ 6
      + 27416864643516759890078069637315540835013992348158166482 * w ^ 2
      + 64954582685826468447205907976376093454145274352075944143 * w ^ 2 * s
      - 9166942625368632664575898750289377118396239089632722956 * w ^ 2 * s ^ 2
      - 336008061581508327224936284289806043882742638490750959454 * w ^ 2 * s ^ 3
      - 156336251090866370267702579864109429211927889351384729100 * w ^ 2 * s ^ 4
      + 79282204685197298887743559318012966702450037397625890 * w ^ 2 * s ^ 5
      - 16773003980249996035786529012707697897857402223400607950 * w ^ 3
      - 20553638708920687022716306005277547454750057513397341852 * w ^ 3 * s
      + 66906135132487436336633574303632630994871017231999030450 * w ^ 3 * s ^ 2
      + 81005257779597260732144977756273114775959351978835351952 * w ^ 3 * s ^ 3
      - 15856440937039459777548711863602593340490007479525178 * w ^ 3 * s ^ 4
      + 4311077013013777679836326777100698625503346879212384780 * w ^ 4
      - 545444208888146566673317491427916833365894148496676120 * w ^ 4 * s
      - 16703364499207048468826370812730574895216269006918280736 * w ^ 4 * s ^ 2
    let cR0 : K :=
      13934299427901671541899148917828474416857380638728679280
      + 26437382542980341996851732232337918328693474915179421280 * s
      + 40722396606749235597810619173046626457166338435568487064 * s ^ 2
      - 9242890759604331894467428378591542973235385687922627840 * s ^ 3
      - 31111384014074556627658128858360415419806949248423228072 * s ^ 4
      - 8195098719012966682762732522751780146735770268728450432 * s ^ 5
      + 3134449449088160712018283659855309687385965145897443392 * s ^ 6
      + 84567684997543785480259796605880497815946706557467616 * s ^ 7
      + 17244308052055110719345307108402794502013387516849539120 * w * s
      - 26561516351116011946577173619437456378807034055384835520 * w * s ^ 2
      - 72248760991424092123907542699711480793337945310318532384 * w * s ^ 3
      + 97315133553924977676600943943769625983334282169998534912 * w * s ^ 4
      + 75689598841435023236477304028537681040502805072865221376 * w * s ^ 5
      - 84567684997543785480259796605880497815946706557467616 * w * s ^ 6
      + 22992410736073480959127076144537059336017850022466052160 * w ^ 2 * s ^ 2
      - 2909035780736781688924359954282223111284768791982272640 * w ^ 2 * s ^ 3
      - 89084610662437591833740644334563066107820101370230830592 * w ^ 2 * s ^ 4
    let cE0 : K :=
      6978783300248722768782652381192728587649199458553896820
      + 40700040576525425424834989683739167833464431879184382656 * s
      + 60439610154935886975094991264933999509143428053614445459 * s ^ 2
      + 90966370408911582539041150754133379698148594180119893414 * s ^ 3
      + 97460334486360781825753793594995567406620063816873776292 * s ^ 4
      + 47800691198281556811327637060185974539641461955040005104 * s ^ 5
      + 6139324818590485421191842032082932993950041730323114560 * s ^ 6
      + 126851527496315678220389694908820746723920059836201424 * s ^ 7
      - 26454808526141425136075174692940410529230692605573246472 * w
      - 105804509280151202396861224719464530049613622210392255327 * w * s
      - 186166993821867297060011490860646055196043227069848271464 * w * s ^ 2
      - 131983474018266285618200429729859667007537139248006618256 * w * s ^ 3
      - 82660778940363620492910427121294099618793632131194821712 * w * s ^ 4
      - 41420489033798055947111634421713115097481997508629002816 * w * s ^ 5
      - 3171288187407891955509742372720518668098001495905035600 * w * s ^ 6
      + 31108634609909245866771923757213086965789944746774250402 * w ^ 2
      + 144913878295323509562063878387927515567779506400930365733 * w ^ 2 * s
      + 108851695487346753863958370859963526927703606276487881180 * w ^ 2 * s ^ 2
      + 11762089571709456566879322460465028612677807933072315064 * w ^ 2 * s ^ 3
      + 30370217994655807680419409602659085515978300540890704560 * w ^ 2 * s ^ 4
      + 7642272240761332575389493319045456089261760484080226816 * w ^ 2 * s ^ 5
      - 20222045753123900921176421154669305564731244548804275918 * w ^ 3
      - 56461948955550742120004254294248972517017425641186182972 * w ^ 3 * s
      + 5042505230973256998537010030768682050157883567461080740 * w ^ 4
      + 8134274896501710847891142360983256316533125318614208908 * w ^ 4 * s
    have hcert : (41709829593321918643032823375257492216808068802669580400 : K) =
        cR5 * R5 + cR0 * R0w2 + cE0 * E0s2 := by dsimp [cR5, cR0, cE0, R5, R0w2, E0s2]; ring
    have hR5' : R5 = 0 := hR5
    rw [hR5', hR0w2, hE0s2] at hcert; simp only [mul_zero, add_zero] at hcert; norm_num at hcert

/-- Over any characteristic-zero field $K$, the explicit $\varepsilon = 1$ six-variable polynomial
`example790Poly K` of Section 5 is non-degenerate at the origin. -/
theorem isNonDegenerateAtOrigin_example790Poly (K : Type*) [Field K] [CharZero K] :
    (example790Poly K).IsNonDegenerateAtOrigin := by
  have hp0 : pderiv (0 : Fin 6) (example790Poly K) =
      3 * X 0 ^ 2 * X 1 + X 2 ^ 4 + X 4 ^ 2 + X 5 ^ 4 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp1 : pderiv (1 : Fin 6) (example790Poly K) = X 0 ^ 3 + 2 * X 1 * X 2 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp2 : pderiv (2 : Fin 6) (example790Poly K) =
      X 1 ^ 2 + 4 * X 2 ^ 3 * X 0 + X 4 ^ 2 + 2 * X 2 * X 5 ^ 3 + 2 * X 2 * X 4 * X 5 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp3 : pderiv (3 : Fin 6) (example790Poly K) = 3 * X 3 ^ 2 * X 4 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp4 : pderiv (4 : Fin 6) (example790Poly K) =
      X 3 ^ 3 + 2 * X 4 * X 0 + 2 * X 2 * X 4 + 2 * X 4 * X 5 + X 2 ^ 2 * X 5 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  have hp5 : pderiv (5 : Fin 6) (example790Poly K) =
      4 * X 5 ^ 3 * X 0 + 3 * X 2 ^ 2 * X 5 ^ 2 + X 4 ^ 2 + X 2 ^ 2 * X 4 := by
    rw [example790Poly_eq]; simp [Derivation.leibniz_pow, pderiv_X]; ring
  rw [isNonDegenerateAtOrigin_iff]; intro x; refine ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩
  · have h0 : 3 * x 0 ^ 2 * x 1 + x 2 ^ 4 + x 4 ^ 2 + x 5 ^ 4 = 0 := by simpa [hp0] using hx 0
    have h1 : x 0 ^ 3 + 2 * x 1 * x 2 = 0 := by simpa [hp1] using hx 1
    have h2 : x 1 ^ 2 + 4 * x 2 ^ 3 * x 0 + x 4 ^ 2 + 2 * x 2 * x 5 ^ 3 +
        2 * x 2 * x 4 * x 5 = 0 := by simpa [hp2] using hx 2
    have h3 : 3 * x 3 ^ 2 * x 4 = 0 := by simpa [hp3] using hx 3
    have h4 : x 3 ^ 3 + 2 * x 4 * x 0 + 2 * x 2 * x 4 + 2 * x 4 * x 5 +
        x 2 ^ 2 * x 5 = 0 := by simpa [hp4] using hx 4
    have h5 : 4 * x 5 ^ 3 * x 0 + 3 * x 2 ^ 2 * x 5 ^ 2 + x 4 ^ 2 + x 2 ^ 2 * x 4 = 0 := by
      simpa [hp5] using hx 5
    by_cases hx4 : x 4 = 0
    · rw [hx4] at h0 h2 h4 h5
      have hx5 : x 5 = 0 := by
        by_contra hx5_ne
        have hlin : 4 * x 5 * x 0 + 3 * x 2 ^ 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h5 :
            x 5 ^ 2 * (4 * x 5 * x 0 + 3 * x 2 ^ 2) = 0)).resolve_left (pow_ne_zero 2 hx5_ne)
        have hx0_ne : x 0 ≠ 0 := fun hx0 ↦ by
          rw [hx0] at hlin h0
          have hx2 : x 2 = 0 := eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp (by linear_combination hlin : (3 : K) * x 2 ^ 2 = 0)).resolve_left
              (by norm_num))
          rw [hx2] at h0; exact hx5_ne (eq_zero_of_pow_eq_zero (n := 4) (by linear_combination h0))
        have hx2_ne : x 2 ≠ 0 := fun hx2 ↦ by
          rw [hx2] at hlin
          exact hx0_ne ((mul_eq_zero.mp (by linear_combination hlin :
            (4 * x 5) * x 0 = 0)).resolve_left (mul_ne_zero (by norm_num) hx5_ne))
        let u : K := x 2 / x 0
        have hx2_eq : x 2 = u * x 0 := by dsimp [u]; field_simp [hx0_ne]
        have hx5_eq : x 5 = -(3 / 4 : K) * u ^ 2 * x 0 := by
          rw [hx2_eq] at hlin
          linear_combination (1 / 4 : K) * (mul_eq_zero.mp (by linear_combination hlin :
            x 0 * (4 * x 5 + 3 * u ^ 2 * x 0) = 0)).resolve_left hx0_ne
        have hx1_eq : 2 * u * x 1 = -x 0 ^ 2 := by
          rw [hx2_eq] at h1
          linear_combination (mul_eq_zero.mp (by linear_combination h1 :
            x 0 * (2 * u * x 1 + x 0 ^ 2) = 0)).resolve_left hx0_ne
        have hq1 : 81 * u ^ 9 + 256 * u ^ 5 - 384 = 0 :=
          (mul_eq_zero.mp (by
            have h0' := h0; rw [hx2_eq, hx5_eq] at h0'
            linear_combination 256 * u * h0' - 384 * x 0 ^ 2 * hx1_eq :
            x 0 ^ 4 * (81 * u ^ 9 + 256 * u ^ 5 - 384) = 0)).resolve_left (pow_ne_zero 4 hx0_ne)
        have hq2 : -27 * u ^ 9 + 128 * u ^ 5 + 8 = 0 :=
          (mul_eq_zero.mp (by
            have h2' := h2; rw [hx2_eq, hx5_eq] at h2'
            linear_combination 32 * u ^ 2 * h2' - 8 * (2 * u * x 1 - x 0 ^ 2) * hx1_eq :
            x 0 ^ 4 * (-27 * u ^ 9 + 128 * u ^ 5 + 8) = 0)).resolve_left (pow_ne_zero 4 hx0_ne)
        have hu5 : 16 * u ^ 5 = 9 := sub_eq_zero.mp <|
          (mul_eq_zero.mp (by linear_combination hq1 + 3 * hq2 :
            40 * (16 * u ^ 5 - 9) = 0)).resolve_left (by norm_num)
        have hu4 : 243 * u ^ 4 = 1280 := by
          have h27 : 27 * u ^ 9 = 80 := by linear_combination -hq2 + 8 * hu5
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by
            linear_combination 256 * h27 - 432 * u ^ 4 * hu5 :
            16 * (243 * u ^ 4 - 1280) = 0)).resolve_left (by norm_num))
        have hcon : (225174422307958244477 : K) * u ^ 20 = 0 := by
          linear_combination 1280 ^ 5 * congrArg (· ^ 4) hu5 - 9 ^ 4 * congrArg (· ^ 5) hu4
        exact pow_ne_zero 20 (div_ne_zero hx2_ne hx0_ne)
          ((mul_eq_zero.mp hcon).resolve_left (by norm_num))
      rw [hx5] at h0 h2 h4
      have hx3 : x 3 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h4)
      have hx2 : x 2 = 0 := by
        by_contra hx2_ne
        have h35 : 3 * x 0 ^ 5 = 2 * x 2 ^ 5 := by
          linear_combination 3 * x 0 ^ 2 * h1 - 2 * x 2 * h0
        have hx0_ne : x 0 ≠ 0 := fun hx0 ↦ by
          rw [hx0] at h35
          exact hx2_ne (eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp (by linear_combination -h35 : (2 : K) * x 2 ^ 5 = 0)).resolve_left
              (by norm_num)))
        have h16 : x 0 ^ 5 + 16 * x 2 ^ 5 = 0 :=
          (mul_eq_zero.mp (by
            linear_combination 4 * x 2 ^ 2 * h2 - (2 * x 1 * x 2 - x 0 ^ 3) * h1 :
            x 0 * (x 0 ^ 5 + 16 * x 2 ^ 5) = 0)).resolve_left hx0_ne
        have h50 : (50 : K) * x 2 ^ 5 = 0 := by linear_combination 3 * h16 - h35
        exact hx2_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h50).resolve_left (by norm_num)))
      rw [hx2] at h1 h2
      have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h1)
      have hx1 : x 1 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h2)
      ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5]
    · have hx3 : x 3 = 0 := eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp (by linear_combination h3 : (3 * x 4) * x 3 ^ 2 = 0)).resolve_left
          (mul_ne_zero (by norm_num) hx4))
      rw [hx3] at h4
      by_cases hx2 : x 2 = 0
      · rw [hx2] at h1 h4 h0
        have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h1)
        rw [hx0] at h4 h0
        have hx5 : x 5 = 0 :=
          (mul_eq_zero.mp (by linear_combination h4 : (2 * x 4) * x 5 = 0)).resolve_left
            (mul_ne_zero (by norm_num) hx4)
        rw [hx5] at h0
        exact (hx4 (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h0))).elim
      · exfalso
        let u0 : K := x 0 / x 2; let u1 : K := x 1 / x 2 ^ 2
        let u4 : K := x 4 / x 2 ^ 2; let s : K := x 5 / x 2
        have hx0_eq : x 0 = u0 * x 2 := by dsimp [u0]; field_simp [hx2]
        have hx1_eq : x 1 = u1 * x 2 ^ 2 := by dsimp [u1]; field_simp [hx2]
        have hx4_eq : x 4 = u4 * x 2 ^ 2 := by dsimp [u4]; field_simp [hx2]
        have hx5_eq : x 5 = s * x 2 := by dsimp [s]; field_simp [hx2]
        exact example790_no_nonzero_root_x4_ne_zero (div_ne_zero hx4 (pow_ne_zero 2 hx2))
          ((mul_eq_zero.mp (by rw [hx0_eq, hx1_eq, hx4_eq, hx5_eq] at h0; linear_combination h0 :
            x 2 ^ 4 * (3 * u0 ^ 2 * u1 + 1 + u4 ^ 2 + s ^ 4) = 0)).resolve_left (pow_ne_zero 4 hx2))
          ((mul_eq_zero.mp (by rw [hx0_eq, hx1_eq] at h1; linear_combination h1 :
            x 2 ^ 3 * (u0 ^ 3 + 2 * u1) = 0)).resolve_left (pow_ne_zero 3 hx2))
          ((mul_eq_zero.mp (by rw [hx0_eq, hx1_eq, hx4_eq, hx5_eq] at h2; linear_combination h2 :
            x 2 ^ 4 * (u1 ^ 2 + 4 * u0 + u4 ^ 2 + 2 * s ^ 3 + 2 * u4 * s) = 0)).resolve_left
            (pow_ne_zero 4 hx2))
          ((mul_eq_zero.mp (by rw [hx0_eq, hx4_eq, hx5_eq] at h4; linear_combination h4 :
            x 2 ^ 3 * (2 * u4 * u0 + 2 * u4 + 2 * u4 * s + s) = 0)).resolve_left
            (pow_ne_zero 3 hx2))
          ((mul_eq_zero.mp (by rw [hx0_eq, hx4_eq, hx5_eq] at h5; linear_combination h5 :
            x 2 ^ 4 * (4 * s ^ 3 * u0 + 3 * s ^ 2 + u4 ^ 2 + u4) = 0)).resolve_left
            (pow_ne_zero 4 hx2))
  · subst hx0
    fin_cases i
    · change eval 0 (pderiv 0 (example790Poly K)) = 0; rw [hp0]; simp
    · change eval 0 (pderiv 1 (example790Poly K)) = 0; rw [hp1]; simp
    · change eval 0 (pderiv 2 (example790Poly K)) = 0; rw [hp2]; simp
    · change eval 0 (pderiv 3 (example790Poly K)) = 0; rw [hp3]; simp
    · change eval 0 (pderiv 4 (example790Poly K)) = 0; rw [hp4]; simp
    · change eval 0 (pderiv 5 (example790Poly K)) = 0; rw [hp5]; simp

end Section5Example

end Papers.arxiv_2405_17091
