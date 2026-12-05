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

public import Papers.arxiv_2405_09500.Rationalization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Rationalizability via Convex Capacities

This module formalizes Section 2.3's main characterization theorem (`\ref{thm-main}`), its
mixture-linearity remark, its four parametric specializations, menu-rationalizability
(`\eqref{Rat-menu}`), and pushforward compatibility from the Appendix of Larry G. Epstein and
Kaushil Patel, *"Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved"*
(`arXiv:2405.09500v1`):

1. **Main characterization theorem and mixture-linearity remark**:
   - `rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix`:
     linear-inequality characterization assuming mixture-linearity of the extended capacities'
     cores without requiring convexity.
   - `rationalizes_iff_forall_sum_mul_le` and
     `rationalizes_iff_forall_sum_mul_subtype_le`: Theorem `\ref{thm-main}`,
     characterizing when $Q \in \Delta(\mathcal{D})$ rationalizes $\lambda$ given
     $\mathcal{R}_d = \mathrm{core}(\nu_d)$ for convex capacities $\nu_d$.
2. **Parametric specializations of Theorem `\ref{thm-main}`**:
   - Complete ignorance (`rationalizes_ignorance_iff_forall_filter_le`,
     `\eqref{dominate0}`),
   - $\varepsilon$-contamination (`rationalizes_contamination_iff`),
   - Closed total-variation neighborhoods (`rationalizes_variationNbhd_iff`),
   - General and multiplicative interval beliefs
     (`rationalizes_intervalBelief_iff`,
     `rationalizes_mulIntervalBelief_iff`).
3. **Menu-rationalizability and pushforward compatibility**:
   - `MenuRationalizes`: explicit menu-distribution rationalization
     (`\eqref{Rat-menu}`).
   - `menuRationalizes_iff_rationalizes_image` and
     `menuRationalizes_ignorance_iff_rationalizes_ignorance`: equivalence with
     choice-set rationalization.
   - `inducedChoiceSubDist_mem_capacityCore_iff` and
     `menuRationalizes_capacityCore_iff`: pushforward compatibility of convex
     capacities on $\mathcal{A}$ and the resulting linear-inequality characterization.
4. **Non-vacuous witness**:
   - `mainTheorem_nonvacuous_witness`: explicit `Fin 3` witness instantiating
     `Rationalizes`, `MenuRationalizes`, and the linear-inequality characterizations.

## Main declarations

- `rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix`
- `rationalizes_iff_forall_sum_mul_le`
- `rationalizes_iff_forall_sum_mul_subtype_le`
- `rationalizes_ignorance_iff_forall_filter_le`
- `rationalizes_contamination_iff`
- `rationalizes_variationNbhd_iff`
- `rationalizes_intervalBelief_iff`
- `rationalizes_mulIntervalBelief_iff`
- `MenuRationalizes`
- `menuRationalizes_iff_rationalizes_image`
- `menuRationalizes_ignorance_iff_rationalizes_ignorance`
- `inducedChoiceSubDist_mem_capacityCore_iff`
- `menuRationalizes_capacityCore_iff`
- `mainTheorem_nonvacuous_witness`

## Source correspondence

- Section 2.3 (`\ref{thm-main}`, `\eqref{dominate}`, Remark on mixture-linearity,
  `\eqref{dominate0}`):
  `rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix`,
  `rationalizes_iff_forall_sum_mul_le`,
  `rationalizes_iff_forall_sum_mul_subtype_le`,
  `rationalizes_ignorance_iff_forall_filter_le`,
  `rationalizes_contamination_iff`,
  `rationalizes_variationNbhd_iff`,
  `rationalizes_intervalBelief_iff`,
  `rationalizes_mulIntervalBelief_iff`.
- Section 2.3 (`\eqref{Rat-menu}`, lines 749–820) and Appendix (pushforward compatibility, lines
  1304–1325): `MenuRationalizes`,
  `menuRationalizes_iff_rationalizes_image`,
  `menuRationalizes_ignorance_iff_rationalizes_ignorance`,
  `inducedChoiceSubDist_mem_capacityCore_iff`,
  `menuRationalizes_capacityCore_iff`.

## Formalization Notes

- In `\eqref{R-nbhd}` (Section 2.2), the variation neighborhood is written with a strict total
  variation bound `< ε`, whereas Theorem `\ref{thm-main}` states the characterization for the closed
  core `variationNbhdSet`. `rationalizes_variationNbhd_iff` formalizes the closed
  neighborhood characterization; see `Papers/arxiv_2405_09500/ErrataWitnesses.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_09500

/-! ### 1. Main characterization theorem and mixture-linearity remark -/

section MainCharacterization

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]

/-- Mixture-linearity remark for Theorem `\ref{thm-main}`: if each credal set `R i` equals the
core of a finite capacity `ν i` on `choiceSet 𝒜 (d i)` and the extended capacities satisfy core
mixture-linearity at `Q`, then `Q` rationalizes `emp` given `R` if and only if `Q` is a probability
distribution and `∑ i, Q i * (ν i).extend (choiceSet_nonempty h𝒜 (d i)) K ≤ ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix
    {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty) (d : D → ↥𝒜 → X)
    (ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)))
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ))
    (hcore : ∀ i, R i = capacityCore (ν i))
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ)
    (hmix : ∀ hQ : IsProbDist Q,
      capacityCore
          (FiniteCapacity.finsetMix hQ
            (fun i ↦ (ν i).extend (choiceSet_nonempty h𝒜 (d i)))) =
        {p | ∃ ρ : D → X → ℝ,
          (∀ i, ρ i ∈ capacityCore ((ν i).extend (choiceSet_nonempty h𝒜 (d i)))) ∧
            p = fun a ↦ ∑ i, Q i * ρ i a}) :
    Rationalizes 𝒜 d R emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i * (ν i).extend (choiceSet_nonempty h𝒜 (d i)) K ≤ ∑ a ∈ K, emp a := by
  let νExt : D → FiniteCapacity X :=
    fun i ↦ (ν i).extend (choiceSet_nonempty h𝒜 (d i))
  refine ⟨fun h ↦ ?_, fun ⟨hQ, hdom⟩ ↦ ?_⟩
  · obtain ⟨hQ, ρ, hρ, hlam⟩ := h
    refine ⟨hQ, fun K ↦ ?_⟩
    let ρExt : D → X → ℝ := fun i ↦ extendProbDist (choiceSet 𝒜 (d i)) (ρ i)
    have hmem : ∀ i : D, ρExt i ∈ capacityCore (νExt i) := by
      intro i
      rw [mem_capacityCore_extend_extendProbDist_iff (choiceSet_nonempty h𝒜 (d i)) (ν i) (ρ i),
        ← hcore i]
      exact hρ i
    have hmix_mem := finsetMix_mem_capacityCore_finsetMix hQ νExt hmem
    have hlam_eq : emp = fun a ↦ ∑ i : D, Q i * ρExt i a := funext hlam
    have hle := (mem_capacityCore_iff.mp hmix_mem).2 K
    rw [FiniteCapacity.finsetMix_apply, ← hlam_eq] at hle
    exact hle
  · have hmem_mix : emp ∈ capacityCore (FiniteCapacity.finsetMix hQ νExt) := by
      rw [mem_capacityCore_iff]
      refine ⟨hemp, fun K ↦ ?_⟩
      rw [FiniteCapacity.finsetMix_apply]
      exact hdom K
    rw [hmix hQ] at hmem_mix
    obtain ⟨ρExt, hρExt, hemp_eq⟩ := hmem_mix
    have hsub : ∀ i : D,
        (∀ a ∉ choiceSet 𝒜 (d i), ρExt i a = 0) ∧
          (fun c : ↥(choiceSet 𝒜 (d i)) ↦ ρExt i c.1) ∈ capacityCore (ν i) :=
      fun i ↦ (mem_capacityCore_extend_iff (choiceSet_nonempty h𝒜 (d i)) (ν i) (ρExt i)).mp
        (hρExt i)
    let ρ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦ ρExt i c.1
    refine ⟨hQ, ρ, fun i ↦ ?_, fun a ↦ ?_⟩
    · rw [hcore i]
      exact (hsub i).2
    · rw [congrFun hemp_eq a]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
      by_cases ha : a ∈ choiceSet 𝒜 (d i)
      · exact (extendProbDist_of_mem (ρ i) ha).symm
      · rw [extendProbDist_of_notMem (ρ i) ha, (hsub i).1 a ha]

/-- Theorem `\ref{thm-main}` (`\eqref{dominate}`): if each credal set `R i` equals the core of a
convex capacity `ν i` on `choiceSet 𝒜 (d i)`, then `Q` rationalizes `emp` given `R` if and only if
`Q` is a probability distribution and
`∑ i, Q i * (ν i).extend (choiceSet_nonempty h𝒜 (d i)) K ≤ ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem rationalizes_iff_forall_sum_mul_le {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) (ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)))
    (hν : ∀ i, IsConvexCapacity (ν i))
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ))
    (hcore : ∀ i, R i = capacityCore (ν i))
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d R emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i * (ν i).extend (choiceSet_nonempty h𝒜 (d i)) K ≤ ∑ a ∈ K, emp a :=
  rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix h𝒜 d ν R hcore hemp Q
    fun hQ ↦ IsConvexCapacity.capacityCore_finsetMix_eq hQ
      fun i ↦ isConvexCapacity_extend (choiceSet_nonempty h𝒜 (d i)) (hν i)

/-- Explicit intersection form of Theorem `\ref{thm-main}`, writing `(ν i).extend ... K` as
`ν i ((K ∩ choiceSet 𝒜 (d i)).subtype (fun x ↦ x ∈ choiceSet 𝒜 (d i)))`. -/
theorem rationalizes_iff_forall_sum_mul_subtype_le {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) (ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)))
    (hν : ∀ i, IsConvexCapacity (ν i))
    (R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ))
    (hcore : ∀ i, R i = capacityCore (ν i))
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d R emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i * ν i ((K ∩ choiceSet 𝒜 (d i)).subtype (fun x ↦ x ∈ choiceSet 𝒜 (d i))) ≤
            ∑ a ∈ K, emp a := by
  rw [rationalizes_iff_forall_sum_mul_le h𝒜 d ν hν R hcore hemp Q]
  simp only [FiniteCapacity.extend_apply]

end MainCharacterization

/-! ### 2. Parametric specializations of Theorem `\ref{thm-main}` -/

section ParametricSpecializations

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]

private lemma rationalizes_iff_forall_sum_mul_of_capacityCore_congr
    {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty) (d : D → ↥𝒜 → X)
    (ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)))
    (hν : ∀ i, IsConvexCapacity (ν i))
    {R : ∀ i : D, Set (↥(choiceSet 𝒜 (d i)) → ℝ)}
    (hcore : ∀ i, R i = capacityCore (ν i))
    {f : D → Finset X → ℝ}
    (hf : ∀ (K : Finset X) (i : D),
      ν i ((K ∩ choiceSet 𝒜 (d i)).subtype (fun x ↦ x ∈ choiceSet 𝒜 (d i))) = f i K)
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d R emp Q ↔
      IsProbDist Q ∧ ∀ K : Finset X, ∑ i : D, Q i * f i K ≤ ∑ a ∈ K, emp a := by
  rw [rationalizes_iff_forall_sum_mul_subtype_le h𝒜 d ν hν R hcore hemp Q]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
  have hcongr :
      (∑ i : D, Q i * ν i ((K ∩ choiceSet 𝒜 (d i)).subtype (fun x ↦ x ∈ choiceSet 𝒜 (d i)))) =
        ∑ i : D, Q i * f i K :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) (hf K i)
  rw [hcongr]

/-- Complete-ignorance specialization (`\eqref{dominate0}`) of Theorem `\ref{thm-main}`: under
complete ignorance within each choice set `choiceSet 𝒜 (d i)`, `Q` rationalizes `emp` if and only
if `Q` is a probability distribution and `∑ i ∈ Finset.univ.filter (fun i ↦ choiceSet 𝒜 (d i) ⊆ K),
Q i ≤ ∑ a ∈ K, emp a` for every `K : Finset X`. -/
theorem rationalizes_ignorance_iff_forall_filter_le {𝒜 : Finset (Finset X)}
    (h𝒜 : 𝒜.Nonempty) (d : D → ↥𝒜 → X) {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i ∈ Finset.univ.filter (fun i ↦ choiceSet 𝒜 (d i) ⊆ K), Q i ≤ ∑ a ∈ K, emp a := by
  let ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)) := fun i ↦
    @ignoranceCapacity ↥(choiceSet 𝒜 (d i)) _ _ (choiceSet_nonempty h𝒜 (d i)).coe_sort
  have hν : ∀ i, IsConvexCapacity (ν i) := fun i ↦
    @isConvexCapacity_ignoranceCapacity ↥(choiceSet 𝒜 (d i)) _ _
      (choiceSet_nonempty h𝒜 (d i)).coe_sort
  have hcore : ∀ i, ignoranceSet ↥(choiceSet 𝒜 (d i)) = capacityCore (ν i) := fun i ↦
    (@capacityCore_ignoranceCapacity ↥(choiceSet 𝒜 (d i)) _ _
      (choiceSet_nonempty h𝒜 (d i)).coe_sort).symm
  have hf : ∀ (K : Finset X) (i : D),
      ν i ((K ∩ choiceSet 𝒜 (d i)).subtype (fun x ↦ x ∈ choiceSet 𝒜 (d i))) =
        if choiceSet 𝒜 (d i) ⊆ K then 1 else 0 := fun K i ↦ by
    dsimp only [ν]
    rw [ignoranceCapacity_apply]
    simp only [subtype_inter_eq_univ_iff]
  rw [rationalizes_iff_forall_sum_mul_of_capacityCore_congr h𝒜 d ν hν hcore hf hemp Q]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
  rw [Finset.sum_filter]
  have hcongr :
      (∑ i : D, Q i * (if choiceSet 𝒜 (d i) ⊆ K then (1 : ℝ) else 0)) =
        ∑ i : D, if choiceSet 𝒜 (d i) ⊆ K then Q i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hcongr]

/-- $\varepsilon$-contamination specialization of Theorem `\ref{thm-main}`: when each credal set is
`contaminationSet (ρ₀ i) ε` (`0 ≤ ε ≤ 1`), `Q` rationalizes `emp` if and only if `Q` is a
probability distribution and
`∑ i, Q i * ((1 - ε) * ∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a +
  ε * (if choiceSet 𝒜 (d i) ⊆ K then 1 else 0)) ≤ ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem rationalizes_contamination_iff {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) {ρ₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ}
    (hρ₀ : ∀ i, IsProbDist (ρ₀ i)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d (fun i ↦ contaminationSet (ρ₀ i) ε) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i *
              ((1 - ε) * (∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (ρ₀ i) a) +
                ε * (if choiceSet 𝒜 (d i) ⊆ K then 1 else 0)) ≤
            ∑ a ∈ K, emp a := by
  refine rationalizes_iff_forall_sum_mul_of_capacityCore_congr h𝒜 d
    (fun i ↦ contaminationCapacity (hρ₀ i) hε0 hε1)
    (fun i ↦ isConvexCapacity_contaminationCapacity (hρ₀ i) hε0 hε1)
    (fun i ↦ (capacityCore_contaminationCapacity (hρ₀ i) hε0 hε1).symm)
    (fun K i ↦ ?_) hemp Q
  rw [contaminationCapacity_apply, sum_extendProbDist_inter_eq]
  simp only [subtype_inter_eq_univ_iff]

/-- Closed total-variation neighborhood specialization of Theorem `\ref{thm-main}`: when each
credal set is `variationNbhdSet (P₀ i) ε` (`0 ≤ ε`), `Q` rationalizes `emp` if and only if `Q` is
a probability distribution and
`∑ i, Q i * (if choiceSet 𝒜 (d i) ⊆ K then 1
  else max ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a) - ε) 0) ≤ ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem rationalizes_variationNbhd_iff {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) {P₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ}
    (hP₀ : ∀ i, IsProbDist (P₀ i)) {ε : ℝ} (hε : 0 ≤ ε)
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) ε) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i *
              (if choiceSet 𝒜 (d i) ⊆ K then 1
                else max ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a) - ε) 0) ≤
            ∑ a ∈ K, emp a := by
  refine rationalizes_iff_forall_sum_mul_of_capacityCore_congr h𝒜 d
    (fun i ↦ variationNbhdCapacity (hP₀ i) hε)
    (fun i ↦ isConvexCapacity_variationNbhdCapacity (hP₀ i) hε)
    (fun i ↦ (capacityCore_variationNbhdCapacity (hP₀ i) hε).symm)
    (fun K i ↦ ?_) hemp Q
  rw [variationNbhdCapacity_apply, sum_extendProbDist_inter_eq]
  simp only [subtype_inter_eq_univ_iff]

/-- Interval-belief specialization of Theorem `\ref{thm-main}`: when each credal set is
`intervalBeliefSet (l i) (u i)` with `0 ≤ l i ≤ u i` and `∑ c, l i c ≤ 1 ≤ ∑ c, u i c`, `Q`
rationalizes `emp` if and only if `Q` is a probability distribution and
`∑ i, Q i * max (∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (l i) a)
  ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (u i) a) - ((∑ c, u i c) - 1)) ≤
  ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem rationalizes_intervalBelief_iff {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) {l u : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ}
    (hl : ∀ i c, 0 ≤ l i c) (hlu : ∀ i c, l i c ≤ u i c)
    (hl1 : ∀ i, ∑ c, l i c ≤ 1) (hu1 : ∀ i, 1 ≤ ∑ c, u i c)
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d (fun i ↦ intervalBeliefSet (l i) (u i)) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i *
              max (∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (l i) a)
                ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (u i) a) -
                  ((∑ c, u i c) - 1)) ≤
            ∑ a ∈ K, emp a := by
  refine rationalizes_iff_forall_sum_mul_of_capacityCore_congr h𝒜 d
    (fun i ↦ intervalBeliefCapacity (hl i) (hlu i) (hl1 i) (hu1 i))
    (fun i ↦ isConvexCapacity_intervalBeliefCapacity (hl i) (hlu i) (hl1 i) (hu1 i))
    (fun i ↦ (capacityCore_intervalBeliefCapacity (hl i) (hlu i) (hl1 i) (hu1 i)).symm)
    (fun K i ↦ ?_) hemp Q
  rw [intervalBeliefCapacity_apply_eq_sub_compl, sum_extendProbDist_inter_eq,
    sum_extendProbDist_inter_eq]

/-- Multiplicative interval-belief specialization (`a * P₀ ≤ p ≤ b * P₀` with `0 ≤ a ≤ 1 ≤ b`)
of Theorem `\ref{thm-main}`. -/
theorem rationalizes_mulIntervalBelief_iff {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) {P₀ : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ}
    (hP₀ : ∀ i, IsProbDist (P₀ i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    Rationalizes 𝒜 d (fun i ↦ mulIntervalBeliefSet (P₀ i) a b) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i *
              max (a * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x))
                (b * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x) - (b - 1)) ≤
            ∑ x ∈ K, emp x := by
  let l : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦ a * P₀ i c
  let u : ∀ i : D, ↥(choiceSet 𝒜 (d i)) → ℝ := fun i c ↦ b * P₀ i c
  have hl : ∀ i c, 0 ≤ l i c := fun i c ↦ mul_nonneg ha0 ((hP₀ i).nonneg c)
  have hlu : ∀ i c, l i c ≤ u i c :=
    fun i c ↦ mul_le_mul_of_nonneg_right (ha1.trans hb1) ((hP₀ i).nonneg c)
  have hl1 : ∀ i, ∑ c, l i c ≤ 1 := by
    intro i
    dsimp only [l]
    rw [← Finset.mul_sum, (hP₀ i).sum_eq_one, mul_one]
    exact ha1
  have hu1 : ∀ i, 1 ≤ ∑ c, u i c := by
    intro i
    dsimp only [u]
    rw [← Finset.mul_sum, (hP₀ i).sum_eq_one, mul_one]
    exact hb1
  have hmul :
      (fun i : D ↦ mulIntervalBeliefSet (P₀ i) a b) = fun i : D ↦ intervalBeliefSet (l i) (u i) :=
    rfl
  rw [hmul, rationalizes_intervalBelief_iff h𝒜 d hl hlu hl1 hu1 hemp Q]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
  have hcongr :
      (∑ i : D, Q i *
          max (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (l i) x)
            ((∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (u i) x) - ((∑ c, u i c) - 1))) =
        ∑ i : D, Q i *
          max (a * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x))
            (b * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x) - (b - 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
    have hl_sum :
        (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (l i) x) =
          a * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ choiceSet 𝒜 (d i)
      · rw [extendProbDist_of_mem _ hx, extendProbDist_of_mem _ hx]
      · rw [extendProbDist_of_notMem _ hx, extendProbDist_of_notMem _ hx, mul_zero]
    have hu_sum :
        (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (u i) x) =
          b * (∑ x ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ choiceSet 𝒜 (d i)
      · rw [extendProbDist_of_mem _ hx, extendProbDist_of_mem _ hx]
      · rw [extendProbDist_of_notMem _ hx, extendProbDist_of_notMem _ hx, mul_zero]
    have hu_tot : (∑ c, u i c) = b := by
      dsimp only [u]
      rw [← Finset.mul_sum, (hP₀ i).sum_eq_one, mul_one]
    rw [hl_sum, hu_sum, hu_tot]
  rw [hcongr]

end ParametricSpecializations

/-! ### 3. Menu-rationalizability and pushforward compatibility -/

section MenuRationalizability

variable {X D : Type*} [Fintype D] [DecidableEq X]

/-- Menu-rationalizability (`\eqref{Rat-menu}`): a distribution `Q : D → ℝ` menu-rationalizes
`emp : X → ℝ` given sets of menu distributions `Pi : D → Set (↥𝒜 → ℝ)` if `Q` is a probability
distribution and there exist `π i ∈ Pi i` for all `i : D` such that
`emp a = ∑ i, Q i * inducedChoiceDist 𝒜 (d i) (π i) a` for every `a : X`. -/
def MenuRationalizes (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (Pi : D → Set (↥𝒜 → ℝ)) (emp : X → ℝ) (Q : D → ℝ) : Prop :=
  IsProbDist Q ∧
    ∃ π : D → ↥𝒜 → ℝ,
      (∀ i, π i ∈ Pi i) ∧
      ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) (π i) a

/-- Definitional unfolding of `MenuRationalizes`. -/
theorem MenuRationalizes_def (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (Pi : D → Set (↥𝒜 → ℝ)) (emp : X → ℝ) (Q : D → ℝ) :
    MenuRationalizes 𝒜 d Pi emp Q =
      (IsProbDist Q ∧
        ∃ π : D → ↥𝒜 → ℝ,
          (∀ i, π i ∈ Pi i) ∧
          ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) (π i) a) :=
  rfl

/-- Characterization of `MenuRationalizes`. -/
@[simp, grind =]
theorem menuRationalizes_iff (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (Pi : D → Set (↥𝒜 → ℝ)) (emp : X → ℝ) (Q : D → ℝ) :
    MenuRationalizes 𝒜 d Pi emp Q ↔
      IsProbDist Q ∧
        ∃ π : D → ↥𝒜 → ℝ,
          (∀ i, π i ∈ Pi i) ∧
          ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) (π i) a :=
  Iff.rfl

/-- `MenuRationalizes 𝒜 d Pi emp Q` is equivalent to `Rationalizes 𝒜 d R emp Q` where each
`R i` is the image of `Pi i` under `inducedChoiceSubDist 𝒜 (d i)`. -/
theorem menuRationalizes_iff_rationalizes_image (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X)
    (Pi : D → Set (↥𝒜 → ℝ)) (emp : X → ℝ) (Q : D → ℝ) :
    MenuRationalizes 𝒜 d Pi emp Q ↔
      Rationalizes 𝒜 d (fun i ↦ {ρ | ∃ π ∈ Pi i, ρ = inducedChoiceSubDist 𝒜 (d i) π}) emp Q := by
  rw [menuRationalizes_iff, rationalizes_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨π, hπ, hlam⟩
    refine ⟨fun i ↦ inducedChoiceSubDist 𝒜 (d i) (π i), fun i ↦ ⟨π i, hπ i, rfl⟩, fun a ↦ ?_⟩
    rw [hlam a]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
    rw [extendProbDist_inducedChoiceSubDist_eq]
  · rintro ⟨ρ, hρ, hlam⟩
    choose π hπ hρeq using hρ
    refine ⟨π, hπ, fun a ↦ ?_⟩
    rw [hlam a]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
    rw [hρeq i, extendProbDist_inducedChoiceSubDist_eq]

private lemma image_inducedChoiceSubDist_ignoranceSet (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) :
    {ρ : ↥(choiceSet 𝒜 d) → ℝ | ∃ π ∈ ignoranceSet ↥𝒜, ρ = inducedChoiceSubDist 𝒜 d π} =
      ignoranceSet ↥(choiceSet 𝒜 d) := by
  classical
  ext ρ
  rw [Set.mem_ofPred_eq, mem_ignoranceSet_iff]
  refine ⟨?_, fun hρ ↦ ?_⟩
  · rintro ⟨π, hπ, rfl⟩
    exact isProbDist_inducedChoiceSubDist 𝒜 d (mem_ignoranceSet_iff.mp hπ)
  · choose A_of hA_of using fun c : ↥(choiceSet 𝒜 d) ↦ (mem_choiceSet_iff 𝒜 d c.1).mp c.2
    have hA_inj : Function.Injective A_of := by
      intro c₁ c₂ hEq
      ext
      rw [← hA_of c₁, hEq, hA_of c₂]
    let π : ↥𝒜 → ℝ := fun A ↦
      if h : ∃ c : ↥(choiceSet 𝒜 d), A_of c = A then ρ h.choose else 0
    have hπ_prob : IsProbDist π := by
      refine isProbDist_iff.mpr ⟨fun A ↦ ?_, ?_⟩
      · dsimp only [π]
        split_ifs with h
        · exact hρ.nonneg h.choose
        · exact le_rfl
      · let emb : ↥(choiceSet 𝒜 d) ↪ ↥𝒜 := ⟨A_of, hA_inj⟩
        have hpart :
            (Finset.univ : Finset ↥𝒜) =
              (Finset.univ : Finset ↥(choiceSet 𝒜 d)).map emb ∪
                ((Finset.univ : Finset ↥𝒜) \ (Finset.univ : Finset ↥(choiceSet 𝒜 d)).map emb) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
        have hdisj :
            Disjoint ((Finset.univ : Finset ↥(choiceSet 𝒜 d)).map emb)
              ((Finset.univ : Finset ↥𝒜) \ (Finset.univ : Finset ↥(choiceSet 𝒜 d)).map emb) :=
          Finset.disjoint_sdiff
        rw [hpart, Finset.sum_union hdisj]
        have hzero :
            ∑ A ∈ (Finset.univ : Finset ↥𝒜) \
                (Finset.univ : Finset ↥(choiceSet 𝒜 d)).map emb,
              π A = 0 := by
          refine Finset.sum_eq_zero fun A hA ↦ ?_
          have hnot : ¬ ∃ c : ↥(choiceSet 𝒜 d), A_of c = A := by
            rintro ⟨c, hc⟩
            exact (Finset.mem_sdiff.mp hA).2
              (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc⟩)
          exact dite_eq_right hnot
        rw [hzero, add_zero, Finset.sum_map]
        have hcongr : ∑ c : ↥(choiceSet 𝒜 d), π (emb c) = ∑ c : ↥(choiceSet 𝒜 d), ρ c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hex : ∃ c' : ↥(choiceSet 𝒜 d), A_of c' = emb c := ⟨c, rfl⟩
          dsimp only [π]
          rw [dite_eq_left hex]
          exact congrArg ρ (hA_inj hex.choose_spec)
        rw [hcongr, hρ.sum_eq_one]
    refine ⟨π, mem_ignoranceSet_iff.mpr hπ_prob, ?_⟩
    ext c
    rw [inducedChoiceSubDist_apply, inducedChoiceDist_apply]
    have hmem_filt :
        A_of c ∈ Finset.univ.filter (fun A : ↥𝒜 ↦ d A = c.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_of c⟩
    rw [← Finset.add_sum_erase _ _ hmem_filt]
    have hval : π (A_of c) = ρ c := by
      have hex : ∃ c' : ↥(choiceSet 𝒜 d), A_of c' = A_of c := ⟨c, rfl⟩
      dsimp only [π]
      rw [dite_eq_left hex]
      exact congrArg ρ (hA_inj hex.choose_spec)
    have hrest :
        ∑ A ∈ (Finset.univ.filter (fun A : ↥𝒜 ↦ d A = c.1)).erase (A_of c), π A = 0 := by
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hne : A ≠ A_of c := (Finset.mem_erase.mp hA).1
      have hdA : d A = c.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hA).2).2
      have hnot : ¬ ∃ c' : ↥(choiceSet 𝒜 d), A_of c' = A := by
        rintro ⟨c', hc'⟩
        have hcc' : c' = c := Subtype.ext (by rw [← hA_of c', hc', hdA])
        subst hcc'
        exact hne hc'.symm
      exact dite_eq_right hnot
    rw [hval, hrest, add_zero]

/-- Under complete ignorance over menus (`Pi i = ignoranceSet ↥𝒜`), `MenuRationalizes` and
`Rationalizes` coincide (Section 2.3, lines 817–820). -/
theorem menuRationalizes_ignorance_iff_rationalizes_ignorance
    (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X) (emp : X → ℝ) (Q : D → ℝ) :
    MenuRationalizes 𝒜 d (fun _ ↦ ignoranceSet ↥𝒜) emp Q ↔
      Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q := by
  rw [menuRationalizes_iff_rationalizes_image]
  simp_rw [image_inducedChoiceSubDist_ignoranceSet]

/-- Pushforward compatibility of convex capacities from menus `↥𝒜` to choice sets `↥(choiceSet 𝒜 d)`
(Appendix, lines 1304–1325, and Section 2.3, lines 775–778): if `ψ` is a convex capacity on `↥𝒜`,
then the pushforward of `ψ` to `↥(choiceSet 𝒜 d)` along `A ↦ ⟨d A, _⟩` is convex and its core is
the set of `inducedChoiceSubDist 𝒜 d π` for `π ∈ capacityCore ψ`. -/
theorem inducedChoiceSubDist_mem_capacityCore_iff (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X)
    {ψ : FiniteCapacity ↥𝒜} (hψ : IsConvexCapacity ψ) (ρ : ↥(choiceSet 𝒜 d) → ℝ) :
    (∃ π ∈ capacityCore ψ, ρ = inducedChoiceSubDist 𝒜 d π) ↔
      ρ ∈ capacityCore
        (ψ.map (fun A : ↥𝒜 ↦ (⟨d A, (mem_choiceSet_iff 𝒜 d (d A)).mpr ⟨A, rfl⟩⟩ :
          ↥(choiceSet 𝒜 d)))) := by
  classical
  let dSub : ↥𝒜 → ↥(choiceSet 𝒜 d) :=
    fun A ↦ ⟨d A, (mem_choiceSet_iff 𝒜 d (d A)).mpr ⟨A, rfl⟩⟩
  rw [IsConvexCapacity.capacityCore_map_eq dSub hψ]
  simp only [Set.mem_ofPred_eq]
  have hfilt : ∀ c : ↥(choiceSet 𝒜 d),
      Finset.univ.filter (fun A : ↥𝒜 ↦ d A = c.1) =
        Finset.univ.filter (fun A : ↥𝒜 ↦ dSub A = c) := by
    intro c
    ext A
    simp [dSub, Subtype.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨π, hπ, fun c ↦ ?_⟩
    rw [inducedChoiceSubDist_apply, inducedChoiceDist_apply, hfilt c]
  · rintro ⟨π, hπ, hρ⟩
    refine ⟨π, hπ, ?_⟩
    ext c
    rw [hρ c, inducedChoiceSubDist_apply, inducedChoiceDist_apply, hfilt c]

/-- Characterization of menu-rationalizability when each menu credal set `Pi i = capacityCore (ψ i)`
for a convex capacity `ψ i` on `↥𝒜` (Section 2.3, lines 775–778): `Q` menu-rationalizes `emp` if
and only if `Q` is a probability distribution and
`∑ i, Q i * ψ i (Finset.univ.filter (fun A : ↥𝒜 ↦ d i A ∈ K)) ≤ ∑ a ∈ K, emp a`
for every `K : Finset X`. -/
theorem menuRationalizes_capacityCore_iff [Fintype X] {𝒜 : Finset (Finset X)} (h𝒜 : 𝒜.Nonempty)
    (d : D → ↥𝒜 → X) (ψ : D → FiniteCapacity ↥𝒜) (hψ : ∀ i, IsConvexCapacity (ψ i))
    {emp : X → ℝ} (hemp : IsProbDist emp) (Q : D → ℝ) :
    MenuRationalizes 𝒜 d (fun i ↦ capacityCore (ψ i)) emp Q ↔
      IsProbDist Q ∧
        ∀ K : Finset X,
          ∑ i : D, Q i * ψ i (Finset.univ.filter (fun A : ↥𝒜 ↦ d i A ∈ K)) ≤ ∑ a ∈ K, emp a := by
  classical
  let dSub : ∀ i : D, ↥𝒜 → ↥(choiceSet 𝒜 (d i)) :=
    fun i A ↦ ⟨d i A, (mem_choiceSet_iff 𝒜 (d i) (d i A)).mpr ⟨A, rfl⟩⟩
  let ν : ∀ i : D, FiniteCapacity ↥(choiceSet 𝒜 (d i)) :=
    fun i ↦ (ψ i).map (dSub i)
  have hν : ∀ i, IsConvexCapacity (ν i) :=
    fun i ↦ isConvexCapacity_map (dSub i) (hψ i)
  have himage :
      (fun i : D ↦
          {ρ : ↥(choiceSet 𝒜 (d i)) → ℝ |
            ∃ π ∈ capacityCore (ψ i), ρ = inducedChoiceSubDist 𝒜 (d i) π}) =
        fun i : D ↦ capacityCore (ν i) := by
    funext i
    ext ρ
    rw [Set.mem_ofPred_eq]
    exact inducedChoiceSubDist_mem_capacityCore_iff 𝒜 (d i) (hψ i) ρ
  rw [menuRationalizes_iff_rationalizes_image, himage,
    rationalizes_iff_forall_sum_mul_le h𝒜 d ν hν _ (fun _ ↦ rfl) hemp Q]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
  have hcongr :
      (∑ i : D, Q i * (ν i).extend (choiceSet_nonempty h𝒜 (d i)) K) =
        ∑ i : D, Q i * ψ i (Finset.univ.filter (fun A : ↥𝒜 ↦ d i A ∈ K)) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (Q i * ·) ?_
    dsimp only [ν]
    rw [FiniteCapacity.extend_apply, FiniteCapacity.map_apply]
    refine congrArg (ψ i) ?_
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_subtype, Finset.mem_inter,
      dSub]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, (mem_choiceSet_iff 𝒜 (d i) (d i A)).mpr ⟨A, rfl⟩⟩⟩
  rw [hcongr]

end MenuRationalizability

/-! ### 4. Non-vacuity witness on `Fin 3` -/

section Witness

/-- Concrete non-vacuous witness on `Fin 3` verifying `rationalizes_contamination_iff`,
`rationalizes_variationNbhd_iff`, and `menuRationalizes_capacityCore_iff` simultaneously on a
non-trivial choice model. -/
theorem mainTheorem_nonvacuous_witness :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (_ : 𝒜.Nonempty) (d : Fin 2 → ↥𝒜 → Fin 3)
      (P₀ : ∀ i : Fin 2, ↥(choiceSet 𝒜 (d i)) → ℝ) (_ : ∀ i, IsProbDist (P₀ i))
      (emp : Fin 3 → ℝ) (_ : IsProbDist emp) (Q : Fin 2 → ℝ),
      Rationalizes 𝒜 d (fun i ↦ contaminationSet (P₀ i) (1 / 2)) emp Q ∧
      Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) (1 / 2)) emp Q ∧
      MenuRationalizes 𝒜 d (fun _ ↦ ignoranceSet ↥𝒜) emp Q ∧
      (∀ K : Finset (Fin 3),
        ∑ i : Fin 2, Q i *
            ((1 - (1 / 2 : ℝ)) * (∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a) +
              (1 / 2 : ℝ) * (if choiceSet 𝒜 (d i) ⊆ K then 1 else 0)) ≤
          ∑ a ∈ K, emp a) ∧
      (∀ K : Finset (Fin 3),
        ∑ i : Fin 2, Q i *
            (if choiceSet 𝒜 (d i) ⊆ K then 1
              else max ((∑ a ∈ K, extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a) - 1 / 2) 0) ≤
          ∑ a ∈ K, emp a) := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  have h𝒜 : 𝒜.Nonempty := ⟨{0, 1}, by decide⟩
  let d : Fin 2 → ↥𝒜 → Fin 3 := fun i A ↦
    if i = 0 then (if A.1 = {0, 1} then 0 else 1)
    else (if A.1 = {0, 1} then 1 else 2)
  have hne_sets : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have hC0 : choiceSet 𝒜 (d 0) = {0, 1} := by
    ext x
    rw [mem_choiceSet_iff]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      revert x
      decide
    rcases hx with rfl | rfl | rfl
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{0, 1}, by decide⟩, by simp [d]⟩⟩
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{1, 2}, by decide⟩, ?_⟩⟩
      dsimp only [d]
      rw [ite_eq_left rfl, ite_eq_right hne_sets]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, by decide⟩
      rintro ⟨⟨A, hA⟩, hval⟩
      have hcases : A = {0, 1} ∨ A = {1, 2} := by
        revert A hA
        decide
      rcases hcases with rfl | rfl
      · simp [d] at hval
      · dsimp only [d] at hval
        rw [ite_eq_left rfl, ite_eq_right hne_sets] at hval
        simp at hval
  have hC1 : choiceSet 𝒜 (d 1) = {1, 2} := by
    ext x
    rw [mem_choiceSet_iff]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
      revert x
      decide
    rcases hx with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, by decide⟩
      rintro ⟨⟨A, hA⟩, hval⟩
      have hcases : A = {0, 1} ∨ A = {1, 2} := by
        revert A hA
        decide
      rcases hcases with rfl | rfl
      · simp [d] at hval
      · dsimp only [d] at hval
        rw [ite_eq_right one_ne_zero, ite_eq_right hne_sets] at hval
        simp at hval
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{0, 1}, by decide⟩, by simp [d]⟩⟩
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨⟨{1, 2}, by decide⟩, ?_⟩⟩
      dsimp only [d]
      rw [ite_eq_right one_ne_zero, ite_eq_right hne_sets]
  let P₀ : ∀ i : Fin 2, ↥(choiceSet 𝒜 (d i)) → ℝ := fun _ _ ↦ 1 / 2
  have hP₀ : ∀ i : Fin 2, IsProbDist (P₀ i) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by
      revert i
      decide
    rcases hi with rfl | rfl
    · refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [P₀], ?_⟩
      rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 0)) (P₀ 0)]
      conv_lhs => arg 1; rw [hC0]
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr (by decide)), Finset.sum_singleton,
        extendProbDist_of_mem _ (hC0 ▸ by decide), extendProbDist_of_mem _ (hC0 ▸ by decide)]
      norm_num [P₀]
    · refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [P₀], ?_⟩
      rw [← sum_extendProbDist_eq (choiceSet 𝒜 (d 1)) (P₀ 1)]
      conv_lhs => arg 1; rw [hC1]
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr (by decide)), Finset.sum_singleton,
        extendProbDist_of_mem _ (hC1 ▸ by decide), extendProbDist_of_mem _ (hC1 ▸ by decide)]
      norm_num [P₀]
  let Q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hQ : IsProbDist Q := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [Q], by
    rw [Fin.sum_univ_two]
    norm_num [Q]⟩
  let emp : Fin 3 → ℝ := fun a ↦ ∑ i : Fin 2, Q i * extendProbDist (choiceSet 𝒜 (d i)) (P₀ i) a
  have hRatCont : Rationalizes 𝒜 d (fun i ↦ contaminationSet (P₀ i) (1 / 2)) emp Q :=
    ⟨hQ, P₀, fun i ↦ mem_contaminationSet_iff.mpr ⟨P₀ i, hP₀ i, funext fun _ ↦ by ring⟩,
      fun _ ↦ rfl⟩
  have hRatVar : Rationalizes 𝒜 d (fun i ↦ variationNbhdSet (P₀ i) (1 / 2)) emp Q :=
    ⟨hQ, P₀, fun i ↦ mem_variationNbhdSet_iff.mpr ⟨hP₀ i, by rw [finsetTvDist_self]; norm_num⟩,
      fun _ ↦ rfl⟩
  have hemp : IsProbDist emp :=
    hRatVar.isProbDist_data fun i _ hp ↦ (mem_variationNbhdSet_iff.mp hp).1
  have hRatIgn : Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q :=
    rationalizes_mono_of_subset
      (fun i _ hp ↦ mem_ignoranceSet_iff.mpr (mem_variationNbhdSet_iff.mp hp).1) hRatVar
  have hMenuIgn : MenuRationalizes 𝒜 d (fun _ ↦ ignoranceSet ↥𝒜) emp Q :=
    (menuRationalizes_ignorance_iff_rationalizes_ignorance 𝒜 d emp Q).mpr hRatIgn
  have hIneqCont :=
    ((rationalizes_contamination_iff h𝒜 d hP₀ (by norm_num) (by norm_num) hemp Q).mp hRatCont).2
  have hIneqVar :=
    ((rationalizes_variationNbhd_iff h𝒜 d hP₀ (by norm_num) hemp Q).mp hRatVar).2
  exact ⟨𝒜, h𝒜, d, P₀, hP₀, emp, hemp, Q, hRatCont, hRatVar, hMenuIgn, hIneqCont, hIneqVar⟩

end Witness

end Papers.arxiv_2405_09500
