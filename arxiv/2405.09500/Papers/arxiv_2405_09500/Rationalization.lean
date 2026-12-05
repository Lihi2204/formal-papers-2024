module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Larry G. Epstein and Kaushil Patel,
   "Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved",
   arXiv:2405.09500 (v1), https://arxiv.org/abs/2405.09500. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.Capacity.Ambiguity
public import PaperLib.Probability.Decision.Capacity.Basic
public import PaperLib.Probability.Decision.Capacity.Core

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rationalization of Aggregate Choices and Parametric Credal Specifications

This module formalizes Sections 2.1, 2.2, and the general lower-probability and point-identification
results of Section 2.3 of Larry G. Epstein and Kaushil Patel, *"Identifying Heterogeneous Decision
Rules From Choices When Menus Are Unobserved"* (`arXiv:2405.09500v1`):

1. **Choice sets and induced choice distributions** (Section 2.1):
   - `choiceSet`: the set $C_d = \{d(A) : A \in \mathcal{A}\}$ of alternatives
     chosen by a decision rule $d$ across relevant menus $\mathcal{A}$.
   - `extendProbDist`: zero-extension of a probability distribution on $C_d$ to $X$.
   - `inducedChoiceDist`, `inducedChoiceSubDist`: the distribution
     $\rho_d(a) = \pi_d(\{A \in \mathcal{A} : d(A) = a\})$ induced by a menu distribution $\pi_d$.
2. **Rationalization and parametric ambiguity models** (Section 2.2):
   - `Rationalizes`: rationalization of empirical frequencies $\lambda \in \Delta(X)$
     by a distribution $Q \in \Delta(\mathcal{D})$ given credal sets
     $\mathcal{R}_d \subseteq \Delta(C_d)$.
   - `strictVariationNbhdSet` and `mulIntervalBeliefSet`: the
     strict total-variation neighborhood and multiplicative interval belief specifications,
     alongside
     `ProbabilityTheory.ignoranceSet`, `ProbabilityTheory.contaminationSet`,
     `ProbabilityTheory.variationNbhdSet`, and `ProbabilityTheory.intervalBeliefSet`.
   - Monotonicity of identified sets with respect to credal set inclusion, confidence parameters,
     and shrinking choice sets; full characterization of rationalizable $\lambda$ under complete
     ignorance (`exists_rationalizes_ignorance_iff`); and the necessary mixture
     representation under $\varepsilon$-contamination
     (`exists_rationalizes_contamination_only_if`, together with
     `not_exists_rationalizes_contamination_converse`).
3. **Disjoint choice sets and non-convex necessary bounds** (Section 2.3):
   - Point identification $Q(d) = \lambda(C_d)$ when $\{C_d\}_{d \in \mathcal{D}}$ are pairwise
     disjoint (`eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint`,
     `existsUnique_rationalizes_ignorance_of_pairwiseDisjoint`).
   - `lowerProbCapacity`, `lowerProbCapacity_core_iff`, and
     `sum_mul_extend_lowerProbCapacity_le_of_rationalizes`: lower-probability
     capacities and the general necessary domination bound without convexity.

## Main declarations

- `choiceSet`, `choiceSet_nonempty`, `extendProbDist`,
  `inducedChoiceDist`, `inducedChoiceSubDist`.
- `Rationalizes`, `strictVariationNbhdSet`,
  `mulIntervalBeliefSet`, `rationalizes_mono_of_subset`,
  `exists_rationalizes_ignorance_iff`,
  `exists_rationalizes_contamination_only_if`,
  `not_exists_rationalizes_contamination_converse`.
- `eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint`,
  `unique_rationalizes_of_pairwiseDisjoint`,
  `existsUnique_rationalizes_ignorance_of_pairwiseDisjoint`,
  `lowerProbCapacity`, `lowerProbCapacity_core_iff`,
  `sum_mul_extend_lowerProbCapacity_le_of_rationalizes`,
  `rationalization_nonvacuous_witness`.

## Source correspondence

- Section 2.1: `choiceSet`,
  `inducedChoiceDist`, `inducedChoiceSubDist`.
- Section 2.2 (`\label{Rat}`, interval beliefs, comparative
  statics, and rationalizable $\lambda$): `Rationalizes`,
  `strictVariationNbhdSet`, `mulIntervalBeliefSet`,
  `rationalizes_mono_of_subset`, `contaminationSet_mono_of_le`,
  `variationNbhdSet_mono_of_le`,
  `rationalizes_mono_of_choiceSet_subset`,
  `exists_rationalizes_ignorance_iff`,
  `exists_rationalizes_contamination_only_if`.
- Section 2.3, Footnote 10 and lower-probability discussion (lines 681–745):
  `eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint`,
  `existsUnique_rationalizes_ignorance_of_pairwiseDisjoint`,
  `lowerProbCapacity`, `lowerProbCapacity_core_iff`,
  `sum_mul_extend_lowerProbCapacity_le_of_rationalizes`.

## Formalization Notes

- Equation `\eqref{R-nbhd}` (Section 2.2, lines 469–473) defines the variation neighborhood with a
  strict total-variation inequality $\delta_d(p_d, P_d) < \varepsilon$, whereas the core of the
  variation-neighborhood capacity in Theorem `\ref{thm-main}` is closed ($\le \varepsilon$). Here
  `strictVariationNbhdSet` records the literal strict inequality while
  `ProbabilityTheory.variationNbhdSet` records the closed neighborhood; see
  `Papers/arxiv_2405_09500/ErrataWitnesses.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_09500

/-! ### 1. Choice sets, probability extensions, and induced distributions -/

section ChoiceSetsAndDistributions

variable {X : Type*} [DecidableEq X]

/-- The set $C_d = \{d(A) : A \in \mathcal{A}\}$ of alternatives that decision rule `d` can choose
across the menu collection `𝒜`. -/
def choiceSet (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) : Finset X :=
  Finset.univ.image d

/-- Definitional formula for `choiceSet`. -/
theorem choiceSet_def (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) :
    choiceSet 𝒜 d = Finset.univ.image d :=
  rfl

/-- Membership characterization for `choiceSet`. -/
@[simp, grind =]
theorem mem_choiceSet_iff (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (a : X) :
    a ∈ choiceSet 𝒜 d ↔ ∃ A : ↥𝒜, d A = a :=
  Finset.mem_image.trans ⟨fun ⟨A, _, hA⟩ ↦ ⟨A, hA⟩, fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_univ A, hA⟩⟩

/-- When the menu collection `𝒜` is nonempty, `choiceSet 𝒜 d` is nonempty. -/
theorem choiceSet_nonempty {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty) (d : ↥𝒜 → X) :
    (choiceSet 𝒜 d).Nonempty := by
  obtain ⟨A, hA⟩ := h𝒜
  exact ⟨d ⟨A, hA⟩, (mem_choiceSet_iff 𝒜 d _).mpr ⟨⟨A, hA⟩, rfl⟩⟩

/-- Extension of a function `p : ↥C → ℝ` on a finite subset `C : Finset X` to all of `X` by
assigning `0` outside `C`. -/
def extendProbDist (C : Finset X) (p : ↥C → ℝ) (a : X) : ℝ :=
  if ha : a ∈ C then p ⟨a, ha⟩ else 0

/-- Definitional formula for `extendProbDist`. -/
theorem extendProbDist_def (C : Finset X) (p : ↥C → ℝ) :
    extendProbDist C p = fun a ↦ if ha : a ∈ C then p ⟨a, ha⟩ else 0 :=
  rfl

/-- Pointwise evaluation of `extendProbDist` on elements of `C`. -/
@[simp, grind =]
theorem extendProbDist_of_mem {C : Finset X} (p : ↥C → ℝ) {a : X} (ha : a ∈ C) :
    extendProbDist C p a = p ⟨a, ha⟩ :=
  dite_eq_left ha

/-- Pointwise evaluation of `extendProbDist` outside `C`. -/
@[simp, grind =]
theorem extendProbDist_of_notMem {C : Finset X} (p : ↥C → ℝ) {a : X} (ha : a ∉ C) :
    extendProbDist C p a = 0 :=
  dite_eq_right ha

/-- Summing `extendProbDist C p` over a subset `K : Finset X` equals summing `p` over `K ∩ C`. -/
theorem sum_extendProbDist_inter_eq (C K : Finset X) (p : ↥C → ℝ) :
    ∑ a ∈ K, extendProbDist C p a = ∑ c ∈ (K ∩ C).subtype (fun x ↦ x ∈ C), p c := by
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₂ := C))]
  have hzero : ∑ a ∈ K \ (K ∩ C), extendProbDist C p a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ extendProbDist_of_notMem p ?_
    rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at ha
    exact ha.2 ha.1
  rw [hzero, zero_add]
  let emb : ↥C ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((K ∩ C).subtype (fun x ↦ x ∈ C)).map emb = K ∩ C := by
    ext x
    simp [emb]
  conv_lhs => rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ ↦ extendProbDist_of_mem p c.2

/-- Summing `extendProbDist C p` over `C` recovers the total mass `∑ c, p c`. -/
theorem sum_extendProbDist_eq (C : Finset X) (p : ↥C → ℝ) :
    ∑ a ∈ C, extendProbDist C p a = ∑ c : ↥C, p c := by
  have h := sum_extendProbDist_inter_eq C C p
  have hsub : (C ∩ C).subtype (fun x ↦ x ∈ C) = Finset.univ := by
    ext c
    simp
  rwa [hsub] at h

/-- Summing `extendProbDist C p` over all of `X` recovers `∑ c, p c`. -/
theorem sum_extendProbDist_univ_eq [Fintype X] (C : Finset X) (p : ↥C → ℝ) :
    ∑ a : X, extendProbDist C p a = ∑ c : ↥C, p c := by
  have h := sum_extendProbDist_inter_eq C Finset.univ p
  have hsub : (Finset.univ ∩ C).subtype (fun x ↦ x ∈ C) = Finset.univ := by
    ext c
    simp
  rwa [hsub] at h

/-- Summing `extendProbDist C₁ p` over a disjoint subset `C₂` yields `0`. -/
theorem sum_extendProbDist_disjoint_eq_zero {C₁ C₂ : Finset X} (hdisj : Disjoint C₁ C₂)
    (p : ↥C₁ → ℝ) :
    ∑ a ∈ C₂, extendProbDist C₁ p a = 0 :=
  Finset.sum_eq_zero fun _ ha ↦ extendProbDist_of_notMem p (Finset.disjoint_right.mp hdisj ha)

/-- Zero-extension of a probability distribution on `C` yields a probability distribution on `X`. -/
theorem isProbDist_extendProbDist [Fintype X] {C : Finset X} {p : ↥C → ℝ} (hp : IsProbDist p) :
    IsProbDist (extendProbDist C p) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · by_cases ha : a ∈ C
    · rw [extendProbDist_of_mem p ha]
      exact hp.nonneg ⟨a, ha⟩
    · rw [extendProbDist_of_notMem p ha]
  · rw [sum_extendProbDist_univ_eq, hp.sum_eq_one]

/-- Zero-extension `extendProbDist C p` belongs to the core of `ν.extend hC` if and only if `p`
belongs to `capacityCore ν`. -/
theorem mem_capacityCore_extend_extendProbDist_iff [Fintype X] {C : Finset X} (hC : C.Nonempty)
    (ν : FiniteCapacity ↥C) (p : ↥C → ℝ) :
    extendProbDist C p ∈ capacityCore (ν.extend hC) ↔ p ∈ capacityCore ν := by
  rw [mem_capacityCore_extend_iff hC ν (extendProbDist C p)]
  have hout : ∀ x ∉ C, extendProbDist C p x = 0 := fun x hx ↦ extendProbDist_of_notMem p hx
  have hrest : (fun c : ↥C ↦ extendProbDist C p c.1) = p := by
    ext c
    exact extendProbDist_of_mem p c.2
  rw [hrest]
  exact and_iff_right hout

/-- The distribution $\rho_d(a) = \pi_d(\{A \in \mathcal{A} : d(A) = a\})$ on $X$ induced by a
distribution `π` over menus in `𝒜`. -/
def inducedChoiceDist (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ) (a : X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : ↥𝒜 ↦ d A = a), π A

/-- Definitional formula for `inducedChoiceDist`. -/
theorem inducedChoiceDist_def (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ) :
    inducedChoiceDist 𝒜 d π = fun a ↦ ∑ A ∈ Finset.univ.filter (fun A : ↥𝒜 ↦ d A = a), π A :=
  rfl

/-- Pointwise evaluation of `inducedChoiceDist`. -/
@[simp, grind =]
theorem inducedChoiceDist_apply (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ) (a : X) :
    inducedChoiceDist 𝒜 d π a = ∑ A ∈ Finset.univ.filter (fun A : ↥𝒜 ↦ d A = a), π A :=
  rfl

/-- `inducedChoiceDist 𝒜 d π` vanishes outside `choiceSet 𝒜 d`. -/
theorem inducedChoiceDist_eq_zero_of_notMem_choiceSet (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X)
    (π : ↥𝒜 → ℝ) {a : X} (ha : a ∉ choiceSet 𝒜 d) :
    inducedChoiceDist 𝒜 d π a = 0 := by
  rw [inducedChoiceDist_apply]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  exfalso
  exact ha ((mem_choiceSet_iff 𝒜 d a).mpr ⟨A, (Finset.mem_filter.mp hA).2⟩)

/-- Summing `inducedChoiceDist 𝒜 d π` over a subset `K : Finset X` equals summing `π` over menus
`A ∈ 𝒜` with `d A ∈ K`. -/
theorem sum_inducedChoiceDist_eq (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ)
    (K : Finset X) :
    ∑ a ∈ K, inducedChoiceDist 𝒜 d π a = ∑ A ∈ Finset.univ.filter (fun A : ↥𝒜 ↦ d A ∈ K), π A := by
  simp only [inducedChoiceDist_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : d A ∈ K <;> simp [hA]

/-- If `π` is a probability distribution over menus `↥𝒜`, then `inducedChoiceDist 𝒜 d π` is a
probability distribution over `X`. -/
theorem isProbDist_inducedChoiceDist [Fintype X] (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X)
    {π : ↥𝒜 → ℝ} (hπ : IsProbDist π) :
    IsProbDist (inducedChoiceDist 𝒜 d π) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ Finset.sum_nonneg fun A _ ↦ hπ.nonneg A, ?_⟩
  rw [sum_inducedChoiceDist_eq]
  simpa using hπ.sum_eq_one

/-- Restriction of the induced choice distribution `inducedChoiceDist 𝒜 d π` to the choice set
`choiceSet 𝒜 d`. -/
def inducedChoiceSubDist (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ)
    (c : ↥(choiceSet 𝒜 d)) : ℝ :=
  inducedChoiceDist 𝒜 d π c.1

/-- Definitional formula for `inducedChoiceSubDist`. -/
theorem inducedChoiceSubDist_def (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ) :
    inducedChoiceSubDist 𝒜 d π = fun c : ↥(choiceSet 𝒜 d) ↦ inducedChoiceDist 𝒜 d π c.1 :=
  rfl

/-- Pointwise evaluation of `inducedChoiceSubDist`. -/
@[simp, grind =]
theorem inducedChoiceSubDist_apply (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) (π : ↥𝒜 → ℝ)
    (c : ↥(choiceSet 𝒜 d)) :
    inducedChoiceSubDist 𝒜 d π c = inducedChoiceDist 𝒜 d π c.1 :=
  rfl

/-- Zero-extending `inducedChoiceSubDist 𝒜 d π` from `choiceSet 𝒜 d` to `X` recovers
`inducedChoiceDist 𝒜 d π`. -/
theorem extendProbDist_inducedChoiceSubDist_eq (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X)
    (π : ↥𝒜 → ℝ) :
    extendProbDist (choiceSet 𝒜 d) (inducedChoiceSubDist 𝒜 d π) = inducedChoiceDist 𝒜 d π := by
  ext a
  by_cases ha : a ∈ choiceSet 𝒜 d
  · rw [extendProbDist_of_mem _ ha, inducedChoiceSubDist_apply]
  · rw [extendProbDist_of_notMem _ ha, inducedChoiceDist_eq_zero_of_notMem_choiceSet 𝒜 d π ha]

/-- When `π` is a probability distribution on `↥𝒜`, `inducedChoiceSubDist 𝒜 d π` is a probability
distribution on `↥(choiceSet 𝒜 d)`. -/
theorem isProbDist_inducedChoiceSubDist (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X)
    {π : ↥𝒜 → ℝ} (hπ : IsProbDist π) :
    IsProbDist (inducedChoiceSubDist 𝒜 d π) := by
  refine isProbDist_iff.mpr ⟨fun c ↦ ?_, ?_⟩
  · rw [inducedChoiceSubDist_apply, inducedChoiceDist_apply]
    exact Finset.sum_nonneg fun A _ ↦ hπ.nonneg A
  · rw [← sum_extendProbDist_eq (choiceSet 𝒜 d) (inducedChoiceSubDist 𝒜 d π)]
    have hcongr :
        ∑ a ∈ choiceSet 𝒜 d, extendProbDist (choiceSet 𝒜 d) (inducedChoiceSubDist 𝒜 d π) a =
          ∑ a ∈ choiceSet 𝒜 d, inducedChoiceDist 𝒜 d π a := by
      rw [extendProbDist_inducedChoiceSubDist_eq]
    rw [hcongr, sum_inducedChoiceDist_eq]
    have hfilt :
        Finset.univ.filter (fun A : ↥𝒜 ↦ d A ∈ choiceSet 𝒜 d) = Finset.univ := by
      ext A
      simp
    rw [hfilt, hπ.sum_eq_one]

end ChoiceSetsAndDistributions

/-! ### 2. Rationalization and parametric credal specifications -/

section RationalizationDefs

variable {X D : Type*} [Fintype D] [DecidableEq X]

/-- A distribution `Q : D → ℝ` over decision rules rationalizes the empirical choice distribution
`emp : X → ℝ` given credal sets `R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)` if `Q` is a
probability distribution and there exist `ρ i ∈ R i` for all `i : D` such that
`emp a = ∑ i, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a` for every `a : X`. -/
def Rationalizes (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)) (emp : X → ℝ) (Q : D → ℝ) : Prop :=
  IsProbDist Q ∧
    ∃ ρ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ,
      (∀ i, ρ i ∈ R i) ∧
      ∀ a : X, emp a = ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a

/-- Definitional unfolding of `Rationalizes`. -/
theorem Rationalizes_def (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)) (emp : X → ℝ) (Q : D → ℝ) :
    Rationalizes 𝒜 d R emp Q =
      (IsProbDist Q ∧
        ∃ ρ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ,
          (∀ i, ρ i ∈ R i) ∧
          ∀ a : X, emp a = ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a) :=
  rfl

/-- Characterization of `Rationalizes`. -/
@[simp, grind =]
theorem rationalizes_iff (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)) (emp : X → ℝ) (Q : D → ℝ) :
    Rationalizes 𝒜 d R emp Q ↔
      IsProbDist Q ∧
        ∃ ρ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ,
          (∀ i, ρ i ∈ R i) ∧
          ∀ a : X, emp a = ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a :=
  Iff.rfl

/-- Any rationalizing distribution `Q` is a probability distribution on `D`. -/
theorem Rationalizes.isProbDist_prior {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)} {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜 d R emp Q) :
    IsProbDist Q :=
  h.1

/-- Any empirical distribution `emp` rationalized given `R` is supported on
`⋃ i, choiceSet 𝒜 (d i)`. -/
theorem Rationalizes.support_subset_iUnion_choiceSet {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)} {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜 d R emp Q) {a : X} (ha : emp a ≠ 0) :
    ∃ i : D, a ∈ choiceSet 𝒜 (d i) := by
  obtain ⟨_, ρ, _, hlam⟩ := h
  by_contra! hnot
  apply ha
  rw [hlam a]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [extendProbDist_of_notMem (ρ i) (hnot i), mul_zero]

/-- Enlarging credal sets `R₁ i ⊆ R₂ i` enlarges the identified set of rationalizing
distributions `Q`. -/
theorem rationalizes_mono_of_subset {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    {R₁ R₂ : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)} (hsub : ∀ i, R₁ i ⊆ R₂ i)
    {emp : X → ℝ} {Q : D → ℝ} (h : Rationalizes 𝒜 d R₁ emp Q) :
    Rationalizes 𝒜 d R₂ emp Q := by
  obtain ⟨hQ, ρ, hρ, hlam⟩ := h
  exact ⟨hQ, ρ, fun i ↦ hsub i (hρ i), hlam⟩

/-- Shrinking each choice set $C_{d i}$ (under complete ignorance, or equivalently when the smaller
choice set embeds into the larger one) shrinks the identified set of rationalizing distributions. -/
theorem rationalizes_mono_of_choiceSet_subset {𝒜₁ 𝒜₂ : Finset (Finset X)}
    {d₁ : D → ↥𝒜₁ → X} {d₂ : D → ↥𝒜₂ → X}
    (hsub : ∀ i, choiceSet 𝒜₁ (d₁ i) ⊆ choiceSet 𝒜₂ (d₂ i))
    {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜₁ d₁ (fun i ↦ ignoranceSet ↥(choiceSet 𝒜₁ (d₁ i))) emp Q) :
    Rationalizes 𝒜₂ d₂ (fun i ↦ ignoranceSet ↥(choiceSet 𝒜₂ (d₂ i))) emp Q := by
  obtain ⟨hQ, ρ₁, hρ₁, hlam⟩ := h
  let ρ₂ : ∀ i : D, ↥(choiceSet 𝒜₂ (d₂ i)) → ℝ := fun i c ↦
    extendProbDist (choiceSet 𝒜₁ (d₁ i)) (ρ₁ i) c.1
  refine ⟨hQ, ρ₂, fun i ↦ mem_ignoranceSet_iff.mpr ?_, fun a ↦ ?_⟩
  · have hprob₁ := mem_ignoranceSet_iff.mp (hρ₁ i)
    refine isProbDist_iff.mpr ⟨fun c ↦ ?_, ?_⟩
    · dsimp only [ρ₂]
      by_cases hc : c.1 ∈ choiceSet 𝒜₁ (d₁ i)
      · rw [extendProbDist_of_mem _ hc]
        exact hprob₁.nonneg ⟨c.1, hc⟩
      · rw [extendProbDist_of_notMem _ hc]
    · rw [← sum_extendProbDist_eq (choiceSet 𝒜₂ (d₂ i)) (ρ₂ i)]
      have hcongr :
          ∑ a ∈ choiceSet 𝒜₂ (d₂ i), extendProbDist (choiceSet 𝒜₂ (d₂ i)) (ρ₂ i) a =
            ∑ a ∈ choiceSet 𝒜₂ (d₂ i), extendProbDist (choiceSet 𝒜₁ (d₁ i)) (ρ₁ i) a :=
        Finset.sum_congr rfl fun a ha ↦ extendProbDist_of_mem (ρ₂ i) ha
      rw [hcongr, ← Finset.sum_sdiff (hsub i)]
      have hzero :
          ∑ a ∈ choiceSet 𝒜₂ (d₂ i) \ choiceSet 𝒜₁ (d₁ i),
            extendProbDist (choiceSet 𝒜₁ (d₁ i)) (ρ₁ i) a = 0 :=
        Finset.sum_eq_zero fun _ ha ↦ extendProbDist_of_notMem _ (Finset.mem_sdiff.mp ha).2
      rw [hzero, zero_add, sum_extendProbDist_eq, hprob₁.sum_eq_one]
  · rw [hlam a]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
    by_cases ha₁ : a ∈ choiceSet 𝒜₁ (d₁ i)
    · have ha₂ : a ∈ choiceSet 𝒜₂ (d₂ i) := hsub i ha₁
      rw [extendProbDist_of_mem _ ha₁, extendProbDist_of_mem _ ha₂]
      exact (extendProbDist_of_mem (ρ₁ i) ha₁).symm
    · rw [extendProbDist_of_notMem _ ha₁]
      by_cases ha₂ : a ∈ choiceSet 𝒜₂ (d₂ i)
      · rw [extendProbDist_of_mem _ ha₂]
        exact (extendProbDist_of_notMem (ρ₁ i) ha₁).symm
      · rw [extendProbDist_of_notMem _ ha₂]

end RationalizationDefs

section CredalSpecifications

/-- The strict total-variation neighborhood credal set `{p | IsProbDist p ∧ finsetTvDist p p₀ < ε}`
as written in Equation `\eqref{R-nbhd}` of Section 2.2. -/
def strictVariationNbhdSet {Y : Type*} [Fintype Y] (p₀ : Y → ℝ) (ε : ℝ) : Set (Y → ℝ) :=
  {p | IsProbDist p ∧ finsetTvDist p p₀ < ε}

/-- Definitional formula for `strictVariationNbhdSet`. -/
theorem strictVariationNbhdSet_def {Y : Type*} [Fintype Y] (p₀ : Y → ℝ) (ε : ℝ) :
    strictVariationNbhdSet p₀ ε = {p | IsProbDist p ∧ finsetTvDist p p₀ < ε} :=
  rfl

/-- Membership characterization for `strictVariationNbhdSet`. -/
@[simp, grind =]
theorem mem_strictVariationNbhdSet_iff {Y : Type*} [Fintype Y] {p₀ : Y → ℝ} {ε : ℝ}
    {p : Y → ℝ} :
    p ∈ strictVariationNbhdSet p₀ ε ↔ IsProbDist p ∧ finsetTvDist p p₀ < ε :=
  Iff.rfl

/-- Every strict total-variation neighborhood is contained in the closed total-variation
neighborhood `ProbabilityTheory.variationNbhdSet`. -/
theorem strictVariationNbhdSet_subset_variationNbhdSet {Y : Type*} [Fintype Y]
    (p₀ : Y → ℝ) (ε : ℝ) :
    strictVariationNbhdSet p₀ ε ⊆ variationNbhdSet p₀ ε :=
  fun _ ⟨hp, hlt⟩ ↦ mem_variationNbhdSet_iff.mpr ⟨hp, hlt.le⟩

/-- The multiplicative interval belief credal set `{p | IsProbDist p ∧ a * P₀ ≤ p ≤ b * P₀}`
from Section 2.2. -/
def mulIntervalBeliefSet {Y : Type*} [Fintype Y] (P₀ : Y → ℝ) (a b : ℝ) : Set (Y → ℝ) :=
  intervalBeliefSet (fun x ↦ a * P₀ x) (fun x ↦ b * P₀ x)

/-- Definitional formula for `mulIntervalBeliefSet`. -/
theorem mulIntervalBeliefSet_def {Y : Type*} [Fintype Y] (P₀ : Y → ℝ) (a b : ℝ) :
    mulIntervalBeliefSet P₀ a b = intervalBeliefSet (fun x ↦ a * P₀ x) (fun x ↦ b * P₀ x) :=
  rfl

/-- Membership characterization for `mulIntervalBeliefSet`. -/
@[simp, grind =]
theorem mem_mulIntervalBeliefSet_iff {Y : Type*} [Fintype Y] {P₀ : Y → ℝ} {a b : ℝ}
    {p : Y → ℝ} :
    p ∈ mulIntervalBeliefSet P₀ a b ↔
      IsProbDist p ∧ ∀ x, a * P₀ x ≤ p x ∧ p x ≤ b * P₀ x := by
  rw [mulIntervalBeliefSet_def, mem_intervalBeliefSet_iff]

/-- When `P₀` is a probability distribution and `0 ≤ a ≤ 1 ≤ b`, `P₀ ∈ mulIntervalBeliefSet P₀ a b`
and hence the multiplicative interval belief set is nonempty. -/
theorem mulIntervalBeliefSet_nonempty {Y : Type*} [Fintype Y] {P₀ : Y → ℝ} (hP₀ : IsProbDist P₀)
    {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    (mulIntervalBeliefSet P₀ a b).Nonempty := by
  refine ⟨P₀, mem_mulIntervalBeliefSet_iff.mpr ⟨hP₀, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (hP₀.nonneg x)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (hP₀.nonneg x)

/-- Under $\varepsilon$-contamination, the credal set grows monotonically with
$\varepsilon \in [0, 1]$. -/
theorem contaminationSet_mono_of_le {Y : Type*} [Fintype Y] {p₀ : Y → ℝ} (hp₀ : IsProbDist p₀)
    {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h1 : ε₂ ≤ 1) :
    contaminationSet p₀ ε₁ ⊆ contaminationSet p₀ ε₂ := by
  rcases eq_or_lt_of_le (h0.trans h12) with rfl | hε₂
  · have hε₁ : ε₁ = 0 := le_antisymm h12 h0
    subst hε₁
    exact Set.Subset.rfl
  · intro p hp
    rw [mem_contaminationSet_iff] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    let w : ℝ := ε₁ / ε₂
    have hw0 : 0 ≤ w := div_nonneg h0 hε₂.le
    have hw1 : w ≤ 1 := (div_le_one hε₂).mpr h12
    let q' : Y → ℝ := fun x ↦ (1 - w) * p₀ x + w * q x
    have hq' : IsProbDist q' := isProbDist_iff.mpr ⟨fun x ↦
      add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (hp₀.nonneg x)) (mul_nonneg hw0 (hq.nonneg x)),
      by
        simp only [q', Finset.sum_add_distrib, ← Finset.mul_sum, hp₀.sum_eq_one, hq.sum_eq_one,
          mul_one, sub_add_cancel]⟩
    refine ⟨q', hq', ?_⟩
    ext x
    have hne : ε₂ ≠ 0 := hε₂.ne'
    dsimp only [q', w]
    field_simp
    ring

/-- Under closed total-variation neighborhoods, the credal set grows monotonically with the
radius $\varepsilon$. -/
theorem variationNbhdSet_mono_of_le {Y : Type*} [Fintype Y] (p₀ : Y → ℝ) {ε₁ ε₂ : ℝ}
    (h12 : ε₁ ≤ ε₂) :
    variationNbhdSet p₀ ε₁ ⊆ variationNbhdSet p₀ ε₂ := by
  intro _ h
  rw [mem_variationNbhdSet_iff] at h ⊢
  exact ⟨h.1, h.2.trans h12⟩

/-- Under strict total-variation neighborhoods, the credal set grows monotonically with the
radius $\varepsilon$. -/
theorem strictVariationNbhdSet_mono_of_le {Y : Type*} [Fintype Y] (p₀ : Y → ℝ) {ε₁ ε₂ : ℝ}
    (h12 : ε₁ ≤ ε₂) :
    strictVariationNbhdSet p₀ ε₁ ⊆ strictVariationNbhdSet p₀ ε₂ :=
  fun _ ⟨hp, htv⟩ ↦ ⟨hp, lt_of_lt_of_le htv h12⟩

/-- Reducing the contamination parameter $\varepsilon$ shrinks the identified set of rationalizing
distributions `Q`. -/
theorem rationalizes_contamination_mono {X D : Type*} [Fintype D] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    {ρ₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ} (hρ₀ : ∀ i, IsProbDist (ρ₀ i))
    {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h1 : ε₂ ≤ 1)
    {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) ε₁) emp Q) :
    Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) ε₂) emp Q :=
  rationalizes_mono_of_subset (fun i ↦ contaminationSet_mono_of_le (hρ₀ i) h0 h12 h1) h

/-- Reducing the variation-neighborhood radius $\varepsilon$ shrinks the identified set of
rationalizing distributions `Q`. -/
theorem rationalizes_variationNbhd_mono {X D : Type*} [Fintype D] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    (P₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ) {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂)
    {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) ε₁) emp Q) :
    Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) ε₂) emp Q :=
  rationalizes_mono_of_subset (fun i ↦ variationNbhdSet_mono_of_le (P₀ i) h12) h

end CredalSpecifications

section RationalizationMain

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]

/-- Any empirical distribution `emp` rationalized by `Q` given valid credal sets `R i ⊆ Δ(C_{d i})`
is itself a probability distribution on `X`. -/
theorem Rationalizes.isProbDist_data {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X}
    {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)}
    (hR : ∀ i, ∀ p ∈ R i, IsProbDist p) {emp : X → ℝ} {Q : D → ℝ}
    (h : Rationalizes 𝒜 d R emp Q) :
    IsProbDist emp := by
  obtain ⟨hQ, ρ, hρ, hlam⟩ := h
  have hext : ∀ i, IsProbDist (extendProbDist (choiceSet 𝒜 (d i)) (ρ i)) :=
    fun i ↦ isProbDist_extendProbDist (hR i (ρ i) (hρ i))
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · rw [hlam a]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ.nonneg i) ((hext i).nonneg a)
  · simp_rw [hlam]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i ↦ (hext i).sum_eq_one, mul_one, hQ.sum_eq_one]

/-- Under complete ignorance about menus (assuming `𝒜` is nonempty), an empirical distribution
`emp : X → ℝ` can be rationalized by some `Q` if and only if `emp` is a probability distribution
whose support is contained in `⋃ i : D, choiceSet 𝒜 (d i)`. -/
theorem exists_rationalizes_ignorance_iff {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) (emp : X → ℝ) :
    (∃ Q : D → ℝ, Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q) ↔
      IsProbDist emp ∧ ∀ a : X, emp a ≠ 0 → ∃ i : D, a ∈ choiceSet 𝒜 (d i) := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨hQ.isProbDist_data (fun _ _ hp ↦ mem_ignoranceSet_iff.mp hp),
    fun a ha ↦ hQ.support_subset_iUnion_choiceSet ha⟩, ?_⟩
  rintro ⟨hemp, hsupp⟩
  classical
  obtain ⟨a₀⟩ := hemp.nonempty
  let S : Finset X := Finset.univ.filter (fun a : X ↦ emp a ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : ∀ a : X, emp a = 0 := fun a ↦ by
      by_contra ha
      have hm : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      rw [hS] at hm
      exact Finset.notMem_empty a hm
    have hsum : ∑ a : X, emp a = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
    linarith [hemp.sum_eq_one]
  obtain ⟨a₁, ha₁⟩ := hS_ne
  obtain ⟨i₀, _⟩ := hsupp a₁ (Finset.mem_filter.mp ha₁).2
  let pick : X → D := fun a ↦ if ha : emp a ≠ 0 then (hsupp a ha).choose else i₀
  have hpick_mem : ∀ a : X, emp a ≠ 0 → a ∈ choiceSet 𝒜 (d (pick a)) := by
    intro a ha
    dsimp only [pick]
    rw [dite_eq_left ha]
    exact (hsupp a ha).choose_spec
  let Q : D → ℝ := fun i ↦ ∑ a ∈ S.filter (fun a ↦ pick a = i), emp a
  have hQ_nonneg : ∀ i : D, 0 ≤ Q i := fun i ↦ Finset.sum_nonneg fun a _ ↦ hemp.nonneg a
  have hQ_sum : ∑ i : D, Q i = 1 := by
    dsimp only [Q]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hcongr : ∑ a ∈ S, ∑ i : D, (if pick a = i then emp a else 0) = ∑ a ∈ S, emp a :=
      Finset.sum_congr rfl fun a _ ↦ by simp
    rw [hcongr]
    have hsdiff : ∑ a ∈ Finset.univ \ S, emp a + ∑ a ∈ S, emp a = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S), hemp.sum_eq_one]
    have hzero : ∑ a ∈ Finset.univ \ S, emp a = 0 := Finset.sum_eq_zero fun a ha ↦ by
      by_contra hne
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
    linarith
  have hQ : IsProbDist Q := isProbDist_iff.mpr ⟨hQ_nonneg, hQ_sum⟩
  let defaultDist : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦
    if c.1 = (choiceSet_nonempty h𝒜 (d i)).choose then 1 else 0
  have hdefault_prob : ∀ i : D, IsProbDist (defaultDist i) := by
    intro i
    dsimp only [defaultDist]
    refine isProbDist_iff.mpr ⟨fun c ↦ by split_ifs <;> norm_num, ?_⟩
    let c₀ : ↥(choiceSet 𝒜 (d i)) :=
      ⟨(choiceSet_nonempty h𝒜 (d i)).choose, (choiceSet_nonempty h𝒜 (d i)).choose_spec⟩
    have hcongr :
        (∑ c : ↥(choiceSet 𝒜 (d i)), if c.1 = c₀.1 then (1 : ℝ) else 0) =
          ∑ c : ↥(choiceSet 𝒜 (d i)), if c = c₀ then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun c _ ↦ by simp only [Subtype.ext_iff]
    rw [hcongr, Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ c₀)
  let ρ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦
    if hQi : Q i = 0 then defaultDist i c
    else if pick c.1 = i then emp c.1 / Q i else 0
  have hρ_prob : ∀ i : D, IsProbDist (ρ i) := by
    intro i
    by_cases hQi : Q i = 0
    · have hcongr : ρ i = defaultDist i := funext fun c ↦ dite_eq_left hQi
      rw [hcongr]
      exact hdefault_prob i
    · refine isProbDist_iff.mpr ⟨fun c ↦ ?_, ?_⟩
      · dsimp only [ρ]
        rw [dite_eq_right hQi]
        split_ifs
        · exact div_nonneg (hemp.nonneg c.1) (hQ.nonneg i)
        · exact le_rfl
      · have hcongr : ∑ c : ↥(choiceSet 𝒜 (d i)), ρ i c =
            (∑ c : ↥(choiceSet 𝒜 (d i)), if pick c.1 = i then emp c.1 else 0) / Q i := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [ρ]
          rw [dite_eq_right hQi]
          split_ifs <;> ring
        rw [hcongr]
        have hnum : (∑ c : ↥(choiceSet 𝒜 (d i)), if pick c.1 = i then emp c.1 else 0) = Q i := by
          dsimp only [Q]
          rw [Finset.sum_coe_sort (choiceSet 𝒜 (d i)) (fun a ↦ if pick a = i then emp a else 0)]
          simp only [← Finset.sum_filter]
          symm
          refine Finset.sum_subset (fun a ha ↦ ?_) (fun a ha hnot ↦ ?_)
          · rw [Finset.mem_filter] at ha ⊢
            exact ⟨ha.2 ▸ hpick_mem a (Finset.mem_filter.mp ha.1).2, ha.2⟩
          · rw [Finset.mem_filter] at ha hnot
            by_contra ha_nz
            exact hnot ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_nz⟩, ha.2⟩
        rw [hnum, div_self hQi]
  refine ⟨Q, hQ, ρ, fun i ↦ mem_ignoranceSet_iff.mpr (hρ_prob i), fun a ↦ ?_⟩
  by_cases ha : emp a = 0
  · rw [ha]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hmem : a ∈ choiceSet 𝒜 (d i)
    · rw [extendProbDist_of_mem (ρ i) hmem]
      dsimp only [ρ]
      split_ifs with hQi hpi
      · rw [hQi, zero_mul]
      · simp [ha]
      · rw [mul_zero]
    · rw [extendProbDist_of_notMem (ρ i) hmem, mul_zero]
  · have ha_mem : a ∈ choiceSet 𝒜 (d (pick a)) := hpick_mem a ha
    have hQi_pos : Q (pick a) ≠ 0 := by
      have hle : emp a ≤ Q (pick a) := by
        dsimp only [Q]
        exact Finset.single_le_sum (fun b _ ↦ hemp.nonneg b)
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩)
      have hpos : 0 < emp a := lt_of_le_of_ne (hemp.nonneg a) (Ne.symm ha)
      linarith
    have hterm : ∀ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a =
        if i = pick a then emp a else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        rw [extendProbDist_of_mem (ρ (pick a)) ha_mem]
        dsimp only [ρ]
        rw [dite_eq_right hQi_pos, ite_eq_left rfl, mul_div_cancel₀ _ hQi_pos]
      · by_cases hmem : a ∈ choiceSet 𝒜 (d i)
        · rw [extendProbDist_of_mem (ρ i) hmem]
          dsimp only [ρ]
          split_ifs with hQi hpi
          · rw [hQi, zero_mul]
          · exact absurd hpi.symm hi
          · rw [mul_zero]
        · rw [extendProbDist_of_notMem (ρ i) hmem, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    exact (ite_eq_left (Finset.mem_univ (pick a))).symm

/-- Under $\varepsilon$-contamination (`0 ≤ ε ≤ 1`), if `emp` is rationalized by some `Q`,
then `emp` is a probability distribution expressible as `(1 - ε) * lamHat + ε * lamTilde` where
`lamHat` is rationalized under complete confidence (`ε = 0`) and `lamTilde` is rationalized under
complete ignorance (`ε = 1`). -/
theorem exists_rationalizes_contamination_only_if {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) {ρ₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ} (hρ₀ : ∀ i, IsProbDist (ρ₀ i))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {emp : X → ℝ}
    (h : ∃ Q : D → ℝ, Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) ε) emp Q) :
    ∃ Q : D → ℝ, IsProbDist Q ∧
      ∃ lamHat lamTilde : X → ℝ,
        Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) 0) lamHat Q ∧
        Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) lamTilde Q ∧
        IsProbDist emp ∧ IsProbDist lamHat ∧ IsProbDist lamTilde ∧
        (∀ a : X, lamTilde a ≠ 0 → ∃ i : D, a ∈ choiceSet 𝒜 (d i)) ∧
        (∀ a : X, lamHat a = ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a) ∧
        (∀ a : X, emp a = (1 - ε) * lamHat a + ε * lamTilde a) := by
  obtain ⟨Q, hQ, ρ, hρ, hlam⟩ := h
  choose q hq hρ_eq using fun i ↦ (mem_contaminationSet_iff.mp (hρ i))
  let lamHat : X → ℝ := fun a ↦ ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a
  let lamTilde : X → ℝ := fun a ↦ ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (q i) a
  have hRatHat : Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) 0) lamHat Q :=
    ⟨hQ, ρ₀, fun i ↦ mem_contaminationSet_iff.mpr ⟨ρ₀ i, hρ₀ i, funext fun _ ↦ by ring⟩,
      fun _ ↦ rfl⟩
  have hRatTilde : Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) lamTilde Q :=
    ⟨hQ, q, fun i ↦ mem_ignoranceSet_iff.mpr (hq i), fun _ ↦ rfl⟩
  have hlamHat : IsProbDist lamHat := by
    refine hRatHat.isProbDist_data fun i p hp ↦ ?_
    obtain ⟨q₀, _, rfl⟩ := mem_contaminationSet_iff.mp hp
    have heq : (fun x ↦ (1 - (0 : ℝ)) * ρ₀ i x + 0 * q₀ x) = ρ₀ i := funext fun _ ↦ by ring
    rw [heq]
    exact hρ₀ i
  obtain ⟨hlamTilde, hsupp⟩ :=
    (exists_rationalizes_ignorance_iff h𝒜 d lamTilde).mp ⟨Q, hRatTilde⟩
  have hmix_eq : ∀ a : X, emp a = (1 - ε) * lamHat a + ε * lamTilde a := by
    intro a
    rw [hlam a]
    dsimp only [lamHat, lamTilde]
    have hpoint : ∀ i : D,
        extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a =
          (1 - ε) * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a +
            ε * extendProbDist (choiceSet 𝒜 (d i)) (q i) a := by
      intro i
      by_cases ha : a ∈ choiceSet 𝒜 (d i)
      · rw [extendProbDist_of_mem _ ha, extendProbDist_of_mem _ ha, extendProbDist_of_mem _ ha,
          hρ_eq i]
      · rw [extendProbDist_of_notMem _ ha, extendProbDist_of_notMem _ ha,
          extendProbDist_of_notMem _ ha, mul_zero, mul_zero, add_zero]
    calc
      ∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a
        = ∑ i : D, ((1 - ε) * (Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a) +
            ε * (Q i * extendProbDist (choiceSet 𝒜 (d i)) (q i) a)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hpoint i]
            ring
      _ = (1 - ε) * (∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a) +
            ε * (∑ i : D, Q i * extendProbDist (choiceSet 𝒜 (d i)) (q i) a) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hemp : IsProbDist emp := isProbDist_iff.mpr ⟨fun a ↦ by
    rw [hmix_eq a]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (hlamHat.nonneg a))
      (mul_nonneg hε0 (hlamTilde.nonneg a)), by
    simp_rw [hmix_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hlamHat.sum_eq_one, hlamTilde.sum_eq_one]
    ring⟩
  exact ⟨Q, hQ, lamHat, lamTilde, hRatHat, hRatTilde, hemp, hlamHat, hlamTilde, hsupp,
    fun _ ↦ rfl, hmix_eq⟩

/-- Converse counterexample for $\varepsilon$-contamination rationalizable data: when `|D| ≥ 2`,
a mixture `(1 - ε) * lamHat + ε * lamTilde` with `lamHat ∈ ch({ρ₀ d})` and `lamTilde ∈ Δ(⋃ d, C_d)`
need not be rationalizable under $\varepsilon$-contamination if the two mixture components use
distinct weights over `D`. -/
theorem not_exists_rationalizes_contamination_converse :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (_ : 𝒜.Nonempty) (d : Fin 2 → ↥𝒜 → Fin 3)
      (ρ₀ : ∀ i : Fin 2, ↥(choiceSet 𝒜 (d i)) → ℝ) (_ : ∀ i, IsProbDist (ρ₀ i))
      (emp lamTilde : Fin 3 → ℝ) (QHat : Fin 2 → ℝ),
      IsProbDist QHat ∧ IsProbDist lamTilde ∧
      (∀ a : Fin 3, lamTilde a ≠ 0 → ∃ i : Fin 2, a ∈ choiceSet 𝒜 (d i)) ∧
      (∀ a : Fin 3,
        emp a = (1 - (1 / 2 : ℝ)) *
            (∑ i : Fin 2, QHat i * extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a) +
          (1 / 2 : ℝ) * lamTilde a) ∧
      ¬ ∃ Q : Fin 2 → ℝ,
          Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) (1 / 2)) emp Q := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}
  have h𝒜 : 𝒜.Nonempty := ⟨{0}, by decide⟩
  let d : Fin 2 → ↥𝒜 → Fin 3 := fun i A ↦
    if i = 0 then (if A.1 = {2} then 0 else if A.1 = {0} then 0 else 1)
    else 2
  have hC0 : choiceSet 𝒜 (d 0) = {0, 1} := by
    ext x
    rw [mem_choiceSet_iff]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      revert x
      decide
    rcases hx with rfl | rfl | rfl
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{0}, by decide⟩, by simp [d]⟩⟩
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{1}, by decide⟩, by simp [d]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, by decide⟩
      rintro ⟨⟨A, hA⟩, hval⟩
      have hcases : A = {0} ∨ A = {1} ∨ A = {2} := by
        revert A hA
        decide
      rcases hcases with rfl | rfl | rfl <;> simp [d] at hval
  have hC1 : choiceSet 𝒜 (d 1) = {2} := by
    ext x
    rw [mem_choiceSet_iff]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      revert x
      decide
    rcases hx with rfl | rfl | rfl
    · simp only [Finset.mem_singleton]
      exact ⟨fun ⟨_, hval⟩ ↦ by simp [d] at hval, by decide⟩
    · simp only [Finset.mem_singleton]
      exact ⟨fun ⟨_, hval⟩ ↦ by simp [d] at hval, by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{2}, by decide⟩, by simp [d]⟩⟩
  let ρ₀ : ∀ i : Fin 2, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦
    if i = 0 then (if c.1 = 0 then 1 else 0) else 1
  have hρ₀ : ∀ i : Fin 2, IsProbDist (ρ₀ i) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by
      revert i
      decide
    rcases hi with rfl | rfl
    · refine isProbDist_iff.mpr ⟨fun c ↦ by simp only [ρ₀]; split_ifs <;> norm_num, ?_⟩
      rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 0)) (ρ₀ 0)]
      conv_lhs => arg 1; rw [hC0]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr h01), Finset.sum_singleton]
      have hm0 : (0 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
      have hm1 : (1 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
      rw [extendProbDist_of_mem _ hm0, extendProbDist_of_mem _ hm1]
      simp [ρ₀]
    · refine isProbDist_iff.mpr ⟨fun c ↦ by simp [ρ₀], ?_⟩
      rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 1)) (ρ₀ 1)]
      conv_lhs => arg 1; rw [hC1]
      rw [Finset.sum_singleton]
      have hm2 : (2 : Fin 3) ∈ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
      rw [extendProbDist_of_mem _ hm2]
      simp [ρ₀]
  let emp : Fin 3 → ℝ := fun a ↦ if a = 0 then 0 else 1 / 2
  let lamTilde : Fin 3 → ℝ := fun a ↦ if a = 1 then 1 else 0
  let QHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hQHat : IsProbDist QHat := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [QHat],
    by rw [Fin.sum_univ_two]; norm_num [QHat]⟩
  have hlamTilde : IsProbDist lamTilde := isProbDist_iff.mpr
    ⟨fun a ↦ by fin_cases a <;> norm_num [lamTilde],
      by rw [Fin.sum_univ_three]; norm_num [lamTilde]⟩
  refine ⟨𝒜, h𝒜, d, ρ₀, hρ₀, emp, lamTilde, QHat, hQHat, hlamTilde, ?_, ?_, ?_⟩
  · intro a ha
    fin_cases a
    · simp [lamTilde] at ha
    · exact ⟨0, hC0 ▸ by decide⟩
    · simp [lamTilde] at ha
  · intro a
    have hm0 : (0 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
    have hm1 : (1 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
    have hm2 : (2 : Fin 3) ∈ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
    have hn01 : (0 : Fin 3) ∉ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
    have hn11 : (1 : Fin 3) ∉ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
    have hn20 : (2 : Fin 3) ∉ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
    rw [Fin.sum_univ_two]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
      revert a
      decide
    rcases ha with rfl | rfl | rfl
    · rw [extendProbDist_of_mem _ hm0, extendProbDist_of_notMem _ hn01]
      simp [emp, QHat, ρ₀, lamTilde]
    · rw [extendProbDist_of_mem _ hm1, extendProbDist_of_notMem _ hn11]
      simp [emp, QHat, ρ₀, lamTilde]
    · rw [extendProbDist_of_notMem _ hn20, extendProbDist_of_mem _ hm2]
      simp [emp, QHat, ρ₀, lamTilde]
      norm_num
  · rintro ⟨Q, hQ, ρ, hρ, hlam⟩
    obtain ⟨q₀, hq₀, hρeq⟩ := mem_contaminationSet_iff.mp (hρ 0)
    have h0 := hlam 0
    have h1 := hlam 1
    have hm0 : (0 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
    have hm1 : (1 : Fin 3) ∈ choiceSet 𝒜 (d 0) := hC0 ▸ by decide
    have hn01 : (0 : Fin 3) ∉ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
    have hn11 : (1 : Fin 3) ∉ choiceSet 𝒜 (d 1) := hC1 ▸ by decide
    rw [Fin.sum_univ_two, extendProbDist_of_mem _ hm0, extendProbDist_of_notMem _ hn01] at h0
    rw [Fin.sum_univ_two, extendProbDist_of_mem _ hm1, extendProbDist_of_notMem _ hn11] at h1
    have hq0_nonneg : 0 ≤ q₀ ⟨0, hm0⟩ := hq₀.nonneg ⟨0, hm0⟩
    have hq1_le : q₀ ⟨1, hm1⟩ ≤ 1 := hq₀.le_one ⟨1, hm1⟩
    have hQ0_nonneg : 0 ≤ Q 0 := hQ.nonneg 0
    simp only [emp, ↓reduceIte, mul_zero, add_zero] at h0 h1
    rw [hρeq] at h0 h1
    dsimp only [ρ₀] at h0 h1
    simp only [↓reduceIte, mul_one] at h0 h1
    have hρ0_ge : (1 / 2 : ℝ) ≤ (1 - 1 / 2) * 1 + 1 / 2 * q₀ ⟨0, hm0⟩ := by linarith
    have hQ0_zero : Q 0 = 0 := by nlinarith
    rw [hQ0_zero, zero_mul] at h1
    norm_num at h1

end RationalizationMain

/-! ### 3. Disjoint choice sets and non-convex lower-probability bounds -/

section DisjointPointId

variable {X D : Type*} [Fintype D] [DecidableEq X]

/-- Point identification under disjoint choice sets (Footnote 10): if `{choiceSet 𝒜 (d i)}` are
pairwise disjoint and `Q` rationalizes `emp` given `{R i}` (with `R i ⊆ Δ(C_{d i})`), then
`Q i = ∑ a ∈ choiceSet 𝒜 (d i), emp a` for every `i : D`. -/
theorem eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint {𝒜 : Finset (Finset X)}
    {d : D → ↥𝒜 → X} {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)}
    (hR : ∀ i, ∀ p ∈ R i, IsProbDist p)
    (hdisj : Pairwise fun i j ↦ Disjoint (choiceSet 𝒜 (d i)) (choiceSet 𝒜 (d j)))
    {emp : X → ℝ} {Q : D → ℝ} (h : Rationalizes 𝒜 d R emp Q) (i : D) :
    Q i = ∑ a ∈ choiceSet 𝒜 (d i), emp a := by
  classical
  obtain ⟨_, ρ, hρ, hlam⟩ := h
  simp_rw [hlam]
  rw [Finset.sum_comm]
  have hterm : ∀ j : D,
      (∑ a ∈ choiceSet 𝒜 (d i), Q j * extendProbDist (choiceSet 𝒜 (d j)) (ρ j) a) =
        if j = i then Q i else 0 := by
    intro j
    rw [← Finset.mul_sum]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, sum_extendProbDist_eq, (hR j (ρ j) (hρ j)).sum_eq_one, mul_one]
    · rw [ite_eq_right hji, sum_extendProbDist_disjoint_eq_zero (hdisj hji) (ρ j), mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  exact (ite_eq_left (Finset.mem_univ i)).symm

/-- Uniqueness of the rationalizing distribution `Q` when `{choiceSet 𝒜 (d i)}` are pairwise
disjoint. -/
theorem unique_rationalizes_of_pairwiseDisjoint {𝒜 : Finset (Finset X)}
    {d : D → ↥𝒜 → X} {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)}
    (hR : ∀ i, ∀ p ∈ R i, IsProbDist p)
    (hdisj : Pairwise fun i j ↦ Disjoint (choiceSet 𝒜 (d i)) (choiceSet 𝒜 (d j)))
    {emp : X → ℝ} {Q₁ Q₂ : D → ℝ}
    (h₁ : Rationalizes 𝒜 d R emp Q₁) (h₂ : Rationalizes 𝒜 d R emp Q₂) :
    Q₁ = Q₂ := by
  ext i
  exact (eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint hR hdisj h₁ i).trans
    (eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint hR hdisj h₂ i).symm

end DisjointPointId

section LowerProbAndBounds

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]

/-- Existence and uniqueness of the rationalizing distribution under complete ignorance when
`{choiceSet 𝒜 (d i)}` are pairwise disjoint and cover the support of `emp`. -/
theorem existsUnique_rationalizes_ignorance_of_pairwiseDisjoint {𝒜 : Finset (Finset X)}
    (h𝒜 : 𝒜.Nonempty) (d : D → ↥𝒜 → X)
    (hdisj : Pairwise fun i j ↦ Disjoint (choiceSet 𝒜 (d i)) (choiceSet 𝒜 (d j)))
    {emp : X → ℝ} (hemp : IsProbDist emp)
    (hsupp : ∀ a : X, emp a ≠ 0 → ∃ i : D, a ∈ choiceSet 𝒜 (d i)) :
    ∃! Q : D → ℝ,
      Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q ∧
      ∀ i : D, Q i = ∑ a ∈ choiceSet 𝒜 (d i), emp a := by
  obtain ⟨Q, hQ⟩ := (exists_rationalizes_ignorance_iff h𝒜 d emp).mpr ⟨hemp, hsupp⟩
  have hformula : ∀ i : D, Q i = ∑ a ∈ choiceSet 𝒜 (d i), emp a :=
    eq_sum_choiceSet_of_rationalizes_of_pairwiseDisjoint
      (fun _ _ hp ↦ mem_ignoranceSet_iff.mp hp) hdisj hQ
  refine ⟨Q, ⟨hQ, hformula⟩, fun Q' ⟨hQ', _⟩ ↦ ?_⟩
  exact unique_rationalizes_of_pairwiseDisjoint
    (fun _ _ hp ↦ mem_ignoranceSet_iff.mp hp) hdisj hQ' hQ

/-- The lower-probability finite capacity associated with a nonempty set `R` of probability
distributions on `C`, defined by `K ↦ sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x}`. -/
noncomputable def lowerProbCapacity {C : Type*} [Fintype C] {R : Set (C → ℝ)}
    (hne : R.Nonempty) (hR : ∀ p ∈ R, IsProbDist p) : FiniteCapacity C where
  toFun K := sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x}
  map_empty' := by
    obtain ⟨p₀, hp₀⟩ := hne
    have hset : {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ (∅ : Finset C), p x} = {0} := by
      ext r
      simp only [Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨p₀, hp₀, hr⟩⟩
    rw [hset, csInf_singleton]
  map_univ' := by
    obtain ⟨p₀, hp₀⟩ := hne
    have hset : {r : ℝ | ∃ p ∈ R, r = ∑ x : C, p x} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp, hr⟩ ↦ hr.trans (hR p hp).sum_eq_one,
        fun hr ↦ ⟨p₀, hp₀, hr.trans (hR p₀ hp₀).sum_eq_one.symm⟩⟩
    rw [hset, csInf_singleton]
  mono' A B hAB := by
    obtain ⟨p₀, hp₀⟩ := hne
    have hbdd : BddBelow {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ A, p x} :=
      ⟨0, fun r ⟨p, hp, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun x _ ↦ (hR p hp).nonneg x⟩
    refine le_csInf ⟨∑ x ∈ B, p₀ x, p₀, hp₀, rfl⟩ fun r ⟨p, hp, hr⟩ ↦ ?_
    calc
      sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ A, p x}
        ≤ ∑ x ∈ A, p x := csInf_le hbdd ⟨p, hp, rfl⟩
      _ ≤ ∑ x ∈ B, p x := Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ (hR p hp).nonneg x
      _ = r := hr.symm

/-- Definitional formula for `lowerProbCapacity`. -/
theorem lowerProbCapacity_def {C : Type*} [Fintype C] {R : Set (C → ℝ)}
    (hne : R.Nonempty) (hR : ∀ p ∈ R, IsProbDist p) :
    ⇑(lowerProbCapacity hne hR) = fun K ↦ sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x} :=
  rfl

/-- Pointwise evaluation of `lowerProbCapacity`. -/
@[simp, grind =]
theorem lowerProbCapacity_apply {C : Type*} [Fintype C] {R : Set (C → ℝ)}
    (hne : R.Nonempty) (hR : ∀ p ∈ R, IsProbDist p) (K : Finset C) :
    lowerProbCapacity hne hR K = sInf {r : ℝ | ∃ p ∈ R, r = ∑ x ∈ K, p x} :=
  rfl

/-- Every credal set `R` of probability distributions is contained in the core of its
lower-probability capacity `lowerProbCapacity hne hR`. -/
theorem subset_capacityCore_lowerProbCapacity {C : Type*} [Fintype C] {R : Set (C → ℝ)}
    (hne : R.Nonempty) (hR : ∀ p ∈ R, IsProbDist p) :
    R ⊆ capacityCore (lowerProbCapacity hne hR) :=
  subset_capacityCore_of_forall_sInf_eq (lowerProbCapacity hne hR) R hR
    (fun K ↦ lowerProbCapacity_apply hne hR K)

/-- A nonempty set `R` of probability distributions on `C` is the core of some convex capacity on
`C` if and only if its lower-probability capacity `lowerProbCapacity hne hR` is convex and has `R`
as its core (Section 2.3). -/
theorem lowerProbCapacity_core_iff {C : Type*} [Fintype C] [DecidableEq C] {R : Set (C → ℝ)}
    (hne : R.Nonempty) (hR : ∀ p ∈ R, IsProbDist p) :
    (∃ ν : FiniteCapacity C, IsConvexCapacity ν ∧ R = capacityCore ν) ↔
      IsConvexCapacity (lowerProbCapacity hne hR) ∧ R = capacityCore (lowerProbCapacity hne hR) :=
  exists_isConvexCapacity_capacityCore_eq_iff R (lowerProbCapacity hne hR)
    (fun K ↦ lowerProbCapacity_apply hne hR K)

/-- General necessary domination condition without convexity (Section 2.3): if `Q` rationalizes
`emp` given nonempty credal sets `{R i}` (not necessarily cores of convex capacities), then for
every `K : Finset X`, `∑ i, Q i * (lowerProbCapacity (hne i) (hR i)).extend (hC i) K` is at
most `∑ a ∈ K, emp a`. -/
theorem sum_mul_extend_lowerProbCapacity_le_of_rationalizes {𝒜 : Finset (Finset X)}
    (h𝒜 : 𝒜.Nonempty) {d : D → ↥𝒜 → X} {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)}
    (hne : ∀ i, (R i).Nonempty) (hR : ∀ i, ∀ p ∈ R i, IsProbDist p)
    {emp : X → ℝ} {Q : D → ℝ} (h : Rationalizes 𝒜 d R emp Q) (K : Finset X) :
    ∑ i : D, Q i *
        (lowerProbCapacity (hne i) (hR i)).extend (choiceSet_nonempty h𝒜 (d i)) K ≤
      ∑ a ∈ K, emp a := by
  obtain ⟨hQ, ρ, hρ, hlam⟩ := h
  let νExt : D → FiniteCapacity X := fun i ↦
    (lowerProbCapacity (hne i) (hR i)).extend (choiceSet_nonempty h𝒜 (d i))
  let ρExt : D → X → ℝ := fun i ↦ extendProbDist (choiceSet 𝒜 (d i)) (ρ i)
  have hmem : ∀ i : D, ρExt i ∈ capacityCore (νExt i) := fun i ↦
    (mem_capacityCore_extend_extendProbDist_iff (choiceSet_nonempty h𝒜 (d i))
      (lowerProbCapacity (hne i) (hR i)) (ρ i)).mpr
      (subset_capacityCore_lowerProbCapacity (hne i) (hR i) (hρ i))
  have hmix := finsetMix_mem_capacityCore_finsetMix hQ νExt hmem
  have hlam_eq : emp = fun a ↦ ∑ i : D, Q i * ρExt i a := funext hlam
  have hdom := (mem_capacityCore_iff.mp hmix).2 K
  rw [FiniteCapacity.finsetMix_apply, ← hlam_eq] at hdom
  exact hdom

end LowerProbAndBounds

/-! ### 4. Non-vacuity witness on `Fin 3` -/

section Witness

/-- Concrete non-vacuous witness on `Fin 3` with three distinct decision rules and nested menus,
instantiating `choiceSet`, `inducedChoiceDist`, `Rationalizes`, and `lowerProbCapacity`. -/
theorem rationalization_nonvacuous_witness :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (_ : 𝒜.Nonempty) (d : Fin 3 → ↥𝒜 → Fin 3)
      (emp : Fin 3 → ℝ) (Q : Fin 3 → ℝ),
      Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q ∧
      IsProbDist emp ∧ IsProbDist Q := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {0, 1}, {0, 1, 2}}
  have h𝒜 : 𝒜.Nonempty := ⟨{0}, by decide⟩
  let d : Fin 3 → ↥𝒜 → Fin 3 := fun i A ↦
    if i = 0 then 0
    else if i = 1 then (if A.1 = {0} then 0 else 1)
    else (if A.1 = {0} then 0 else if A.1 = {0, 1} then 1 else 2)
  let Q : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hQ : IsProbDist Q := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [Fin.sum_univ_three]
    norm_num [Q]⟩
  let π : Fin 3 → ↥𝒜 → ℝ := fun _ A ↦ if A.1 = {0} then 1 else 0
  have hπ : ∀ i : Fin 3, IsProbDist (π i) := by
    intro i
    refine isProbDist_iff.mpr ⟨fun A ↦ by dsimp only [π]; split_ifs <;> norm_num, ?_⟩
    have hsub : (Finset.univ : Finset ↥𝒜) =
        {⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 1, 2}, by decide⟩} := by
      decide
    rw [hsub]
    have hn1 : (⟨{0}, by decide⟩ : ↥𝒜) ∉
        ({⟨{0, 1}, by decide⟩, ⟨{0, 1, 2}, by decide⟩} : Finset ↥𝒜) := by decide
    have hn2 : (⟨{0, 1}, by decide⟩ : ↥𝒜) ∉ ({⟨{0, 1, 2}, by decide⟩} : Finset ↥𝒜) := by decide
    have h01 : ({0, 1} : Finset (Fin 3)) ≠ {0} := by decide
    have h012 : ({0, 1, 2} : Finset (Fin 3)) ≠ {0} := by decide
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    dsimp only [π]
    rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_right h012]
    norm_num
  let ρ : ∀ i : Fin 3, ↥(choiceSet 𝒜 (d i)) → ℝ :=
    fun i ↦ inducedChoiceSubDist 𝒜 (d i) (π i)
  let emp : Fin 3 → ℝ := fun a ↦ ∑ i : Fin 3, Q i * extendProbDist (choiceSet 𝒜 (d i)) (ρ i) a
  have hRat : Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q :=
    ⟨hQ, ρ, fun i ↦ mem_ignoranceSet_iff.mpr (isProbDist_inducedChoiceSubDist 𝒜 (d i) (hπ i)),
      fun _ ↦ rfl⟩
  exact ⟨𝒜, h𝒜, d, emp, Q, hRat,
    hRat.isProbDist_data (fun _ _ hp ↦ mem_ignoranceSet_iff.mp hp), hQ⟩

end Witness

end Papers.arxiv_2405_09500
