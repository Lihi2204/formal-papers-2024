module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.SetAlgebra.Compactness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Compactness.Compact

/-!
# General Submodular Set Functions: Compactness Reductions and Counterexamples

This module formalizes Section 5 (`\label{sec:main}`) of *Monotonic Decompositions of Submodular
Set Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, under standard
Lean axioms:

1. **Section 5.1 (`\label{sec:finite}`, From infinite to finite domain)**:
   - **Theorem 5.1 (`\label{thm:p1p2}`)**: Tychonoff compactness equivalence
     `isPropDecomposableOn_iff_exists_bound` for finitary closed set-function properties `P₁, P₂`
     on a set algebra `(J, ℬ)` via bounded finite-partition quotient cylinders `S / 𝒬`.
   - **Corollary 5.2 (`\label{cor:constant}`)**: uniform `c`-bounded quotient decompositions
     into an infinite-alternating function minus a nonnegative charge transfer to `(J, ℬ)` with
     preserved norm bounds (`exists_infAlternating_sub_nonnegCharge_of_partitionQuotient` and
     `exists_infAlternating_sub_nonnegCharge_of_exists_const`).
2. **Section 5.2 (`\label{sec:sum}`, Monotonic sum-decompositions)**:
   - **Lemma 5.3 (`\label{lem:modular1}`)**: `isModularPair_of_isSumDecompOn`, inheritance of
     modular pairs by both components of a monotonic sum-decomposition.
   - **Lemma 5.4 (`\label{lem:modular2}`)**: `sum_singleton_marginals_of_isModularPair`, additive
     marginal expansion on any interval `[X, Y]` where `φ` is pairwise modular.
   - **Theorem 5.5 (`\label{thm:finite_decomposition}`, `\label{eq:sum}`, `\label{cl:sub}`,
     `\label{cl:n}`)**: explicit family `sumCounterexample n` on `Fin (2 * n)` with
     `φ₁ Set.univ ≥ n` for every monotonic sum-decomposition, refuting `c`-bounded monotonic
     sum-decompositions over finite domains.
   - **Corollary 5.8 (`\label{cor:sum}`)**: `intEvenSumCounterexample` on `ℤ`, a bounded submodular
     set function vanishing at `∅` admitting no monotonic sum-decomposition.
   - **Remark 5.9**: symmetrized family `symSumCounterexample n` satisfying `φ₁ Set.univ ≥ n`.
3. **Section 5.3 (`\label{sec:difference}`, Monotonic diff-decompositions)**:
   - **Theorem 5.10 (`\label{thm:finite_decomposition_diff}`, `\label{eq:diff}`, `\label{cl:nn}`)**:
     explicit family `diffCounterexample n` on `Fin n` with `φ₂ Set.univ ≥ n` for every monotonic
     diff-decomposition, refuting `c`-bounded monotonic diff-decompositions over finite domains.
   - **Corollary 5.12 (`\label{cor:diff}`)**: `intDiffCounterexample` on `ℤ`, a bounded submodular
     set function vanishing at `∅` admitting no monotonic diff-decomposition.
   - **Remark 5.13**: shifted symmetrized family `symDiffCounterexample n` satisfying
     `φ₁ Set.univ ≥ n` and `φ₂ Set.univ ≥ n` for `n ≥ 2`.

## Main declarations

- `Papers.«arxiv-2406.04728».isPropDecomposableOn_iff_exists_bound`,
  `Papers.«arxiv-2406.04728».exists_infAlternating_sub_nonnegCharge_of_partitionQuotient`,
  `Papers.«arxiv-2406.04728».exists_infAlternating_sub_nonnegCharge_of_exists_const`.
- `Papers.«arxiv-2406.04728».isModularPair_of_isSumDecompOn`,
  `Papers.«arxiv-2406.04728».sum_singleton_marginals_of_isModularPair`,
  `Papers.«arxiv-2406.04728».sumCounterexample`,
  `Papers.«arxiv-2406.04728».le_fst_univ_of_isSumDecompOn_sumCounterexample`,
  `Papers.«arxiv-2406.04728».exists_finite_submodular_no_cBoundedSumDecomp`,
  `Papers.«arxiv-2406.04728».intEvenSumCounterexample`,
  `Papers.«arxiv-2406.04728».not_exists_isSumDecompOn_intEvenSumCounterexample`,
  `Papers.«arxiv-2406.04728».exists_bounded_submodular_no_sumDecomp`,
  `Papers.«arxiv-2406.04728».symSumCounterexample`,
  `Papers.«arxiv-2406.04728».le_fst_univ_of_isSumDecompOn_symSumCounterexample`.
- `Papers.«arxiv-2406.04728».diffCounterexample`,
  `Papers.«arxiv-2406.04728».le_snd_univ_of_isDiffDecompOn_diffCounterexample`,
  `Papers.«arxiv-2406.04728».exists_finite_submodular_no_cBoundedDiffDecomp`,
  `Papers.«arxiv-2406.04728».intDiffCounterexample`,
  `Papers.«arxiv-2406.04728».not_exists_isDiffDecompOn_intDiffCounterexample`,
  `Papers.«arxiv-2406.04728».exists_bounded_submodular_no_diffDecomp`,
  `Papers.«arxiv-2406.04728».symDiffCounterexample`,
  `Papers.«arxiv-2406.04728».le_univ_of_isDiffDecompOn_symDiffCounterexample`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:main}`, Sections 5.1–5.3, Theorem 5.1 `\label{thm:p1p2}`,
Corollary 5.2 `\label{cor:constant}`, Lemma 5.3 `\label{lem:modular1}`, Lemma 5.4
`\label{lem:modular2}`, Theorem 5.5 `\label{thm:finite_decomposition}`, Corollary 5.8
`\label{cor:sum}`, Remark 5.9, Theorem 5.10 `\label{thm:finite_decomposition_diff}`, Corollary 5.12
`\label{cor:diff}`, and Remark 5.13) of `decomposition.tex`
(`arXiv:2406.04728`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset

universe u

/-! ### 1. Section 5.1: From Infinite to Finite Domain -/

section InfiniteToFinite

/-- For finitary product-closed set-function properties `P₁, P₂` on a set algebra `(J, ℬ)`, `ψ` is
`(P₁, P₂)`-decomposable on `ℬ` if and only if there is a pointwise bound `r : Set J → ℝ` such that
every finite measurable partition quotient `partitionQuotient Q ψ` admits a `(P₁, P₂)`
decomposition `ψ₁ + ψ₂` satisfying `|ψ₁ A| ≤ r (partitionLift Q A)`. -/
theorem isPropDecomposableOn_iff_exists_bound
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsClosedSetFnProperty P₁) (hP₂ : IsClosedSetFnProperty P₂)
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) (ψ : Set J → ℝ) :
    IsPropDecomposableOn P₁ P₂ ℬ ψ ↔
      ∃ r : Set J → ℝ, ∀ Q : Finpartition (Set.univ : Set J), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, P₁ Set.univ ψ₁ ∧ P₂ Set.univ ψ₂ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = ψ₁ A + ψ₂ A) ∧
          ∀ A : Set Q.parts, |ψ₁ A| ≤ r (partitionLift Q A) := by
  classical
  rw [isPropDecomposableOn_iff]
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩
    refine ⟨fun X ↦ |ψ₁ X|, fun Q hQ ↦ ⟨partitionQuotient Q ψ₁, partitionQuotient Q ψ₂,
      hP₁.isFinitarySetFnProperty.partitionQuotient hℬ h₁ hQ,
      hP₂.isFinitarySetFnProperty.partitionQuotient hℬ h₂ hQ,
      fun A ↦ hsum _ (partitionLift_mem hℬ hQ A), fun _ ↦ le_rfl⟩⟩
  · rintro ⟨r, hr⟩
    have hr_nn : ∀ X ∈ ℬ, 0 ≤ r X := fun X hX ↦ by
      obtain ⟨Q, hQ, ⟨A, rfl⟩, _⟩ := exists_isAlgebraPartition_pair hℬ hX hX
      obtain ⟨ψ₁, _, _, _, _, hb⟩ := hr Q hQ
      exact (abs_nonneg (ψ₁ A)).trans (hb A)
    let b : Set J → ℝ := fun X ↦ if X ∈ ℬ then r X else 0
    have hb_nn : ∀ X : Set J, 0 ≤ b X := fun X ↦ by
      dsimp [b]; split_ifs with hX <;> [exact hr_nn X hX; exact le_rfl]
    let K : Set (Set J → ℝ) := Set.pi Set.univ fun X ↦ Set.Icc (-b X) (b X)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
    let ι := {Q : Finpartition (Set.univ : Set J) // IsAlgebraPartition ℬ Q}
    have : Nonempty ι := ⟨⟨⊤, isAlgebraPartition_top_univ hℬ⟩⟩
    let S_quot : ι → Set (Set J → ℝ) := fun q ↦
      K ∩ {f : Set J → ℝ | P₁ Set.univ (partitionQuotient q.1 f) ∧
        P₂ Set.univ (partitionQuotient q.1 (ψ - f))}
    have hS_closed : ∀ q : ι, IsClosed (S_quot q) := fun q ↦ by
      have hsub_cont : Continuous (fun f : Set J → ℝ ↦ ψ - f) :=
        continuous_pi fun X ↦ continuous_const.sub (continuous_apply X)
      exact hK_closed.inter ((hP₁.isClosed hℬ q.1 q.2).inter
        ((hP₂.isClosed hℬ q.1 q.2).preimage hsub_cont))
    have hS_comp : ∀ q : ι, IsCompact (S_quot q) := fun q ↦
      hK_comp.inter_right ((hP₁.isClosed hℬ q.1 q.2).inter
        ((hP₂.isClosed hℬ q.1 q.2).preimage (continuous_pi fun X ↦
          continuous_const.sub (continuous_apply X))))
    have hS_ne : ∀ q : ι, (S_quot q).Nonempty := fun q ↦ by
      obtain ⟨g₁, g₂, h₁q, h₂q, hsumq, hbq⟩ := hr q.1 q.2
      let f : Set J → ℝ := fun X ↦
        if hX : ∃ A : Set q.1.parts, partitionLift q.1 A = X then g₁ hX.choose else 0
      have hf_lift : ∀ A : Set q.1.parts, f (partitionLift q.1 A) = g₁ A := fun A ↦ by
        have hex : ∃ B : Set q.1.parts, partitionLift q.1 B = partitionLift q.1 A := ⟨A, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        exact congrArg g₁ (partitionLift_injective q.1 hex.choose_spec)
      have hq₁ : partitionQuotient q.1 f = g₁ := funext hf_lift
      have hq₂ : partitionQuotient q.1 (ψ - f) = g₂ := funext fun A ↦ by
        have hsumA : ψ (partitionLift q.1 A) = g₁ A + g₂ A := hsumq A
        simp only [partitionQuotient_apply, Pi.sub_apply, hf_lift]
        linarith
      refine ⟨f, fun X _ ↦ ?_, hq₁ ▸ h₁q, hq₂ ▸ h₂q⟩
      simp only [f]; split_ifs with hX
      · have hmem : X ∈ ℬ := hX.choose_spec ▸ partitionLift_mem hℬ q.2 hX.choose
        have hb_eq : b X = r (partitionLift q.1 hX.choose) :=
          (by simp [b, hmem] : b X = r X).trans (congrArg r hX.choose_spec.symm)
        rw [hb_eq]; exact abs_le.mp (hbq hX.choose)
      · exact ⟨neg_nonpos.mpr (hb_nn X), hb_nn X⟩
    have hS_mono : ∀ {q₁ q₂ : ι}, q₁.1 ≤ q₂.1 → S_quot q₁ ⊆ S_quot q₂ :=
      fun hle _ ⟨hfK, h₁, h₂⟩ ↦
        ⟨hfK, hP₁.isFinitarySetFnProperty.partitionQuotient_of_le hle h₁,
          hP₂.isFinitarySetFnProperty.partitionQuotient_of_le hle h₂⟩
    have hS_dir : Directed (· ⊇ ·) S_quot := fun q₁ q₂ ↦
      ⟨⟨q₁.1 ⊓ q₂.1, q₁.2.inf hℬ q₂.2⟩, hS_mono inf_le_left, hS_mono inf_le_right⟩
    obtain ⟨ψ₁, hψ₁_mem⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S_quot hS_dir hS_ne
        hS_comp hS_closed
    rw [Set.mem_iInter] at hψ₁_mem
    exact ⟨ψ₁, ψ - ψ₁,
      (hP₁.isFinitarySetFnProperty.forall_partitionQuotient_iff hℬ ψ₁).mpr
        fun Q hQ ↦ (hψ₁_mem ⟨Q, hQ⟩).2.1,
      (hP₂.isFinitarySetFnProperty.forall_partitionQuotient_iff hℬ (ψ - ψ₁)).mpr
        fun Q hQ ↦ (hψ₁_mem ⟨Q, hQ⟩).2.2,
      fun _ _ ↦ by simp⟩

/-- Two-constant compactness transfer for decompositions `ψ = φ - μ` into an infinite-alternating
set function and a nonnegative charge on a set algebra `(J, ℬ)`. -/
theorem exists_infAlternating_sub_nonnegCharge_of_partitionQuotient_two_bounds
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {ψ : Set J → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hquot : ∀ Q : Finpartition (Set.univ : Set J), IsAlgebraPartition ℬ Q →
      ∃ φ μ : Set Q.parts → ℝ, IsInfAlternatingOn Set.univ φ ∧
        IsNonnegChargeOn Set.univ μ ∧
        (∀ A : Set Q.parts, partitionQuotient Q ψ A = φ A - μ A) ∧
        supNormOn Set.univ φ ≤ c₁ * supNormOn Set.univ (partitionQuotient Q ψ) ∧
        supNormOn Set.univ μ ≤ c₂ * supNormOn Set.univ (partitionQuotient Q ψ)) :
    ∃ φ μ : Set J → ℝ, IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
      (∀ X ∈ ℬ, ψ X = φ X - μ X) ∧ IsBoundedOn ℬ φ ∧ IsBoundedOn ℬ μ ∧
      supNormOn ℬ φ ≤ c₁ * supNormOn ℬ ψ ∧ supNormOn ℬ μ ≤ c₂ * supNormOn ℬ ψ := by
  have hM₁ : 0 ≤ c₁ * supNormOn ℬ ψ := mul_nonneg hc₁ (supNormOn_nonneg ℬ ψ)
  have hM₂ : 0 ≤ c₂ * supNormOn ℬ ψ := mul_nonneg hc₂ (supNormOn_nonneg ℬ ψ)
  obtain ⟨φ, ν, hφ, ⟨hνc, hνle⟩, hsum, hbφ, hbν, hnφ, hnν⟩ :=
    (exists_propDecomp_supNormOn_le_iff_forall_partitionQuotient
      isClosedSetFnProperty_isInfAlternatingOn isClosedSetFnProperty_isNonposChargeOn
      hℬ ψ hM₁ hM₂).mpr fun Q hQ ↦ by
        obtain ⟨φq, μq, hφq, hμq, hdec, hn₁, hn₂⟩ := hquot Q hQ
        have hq_le : supNormOn Set.univ (partitionQuotient Q ψ) ≤ supNormOn ℬ ψ :=
          supNormOn_partitionQuotient_le hℬ hQ hbdd
        refine ⟨φq, -μq, hφq, ⟨hμq.isChargeOn.neg, fun A hA ↦ neg_nonpos.mpr (hμq.nonneg hA)⟩,
          fun A ↦ by rw [hdec A]; simp [sub_eq_add_neg],
          hn₁.trans (mul_le_mul_of_nonneg_left hq_le hc₁), ?_⟩
        rw [supNormOn_neg]
        exact hn₂.trans (mul_le_mul_of_nonneg_left hq_le hc₂)
  exact ⟨φ, -ν, hφ, ⟨hνc.neg, fun X hX ↦ neg_nonneg.mpr (hνle X hX)⟩,
    fun X hX ↦ by rw [hsum X hX]; simp, hbφ, hbν.neg, hnφ, by rwa [supNormOn_neg]⟩

/-- If `ψ` is bounded on a set algebra `(J, ℬ)` and `0 ≤ c` is a constant such that every finite
measurable partition quotient `partitionQuotient Q ψ` decomposes as `φ - μ` with `φ`
infinite-alternating, `μ` a nonnegative charge, and both sup-norms at most
`c * supNormOn Set.univ (partitionQuotient Q ψ)`, then `ψ` decomposes as `φ - μ` on `ℬ` with both
sup-norms at most `c * supNormOn ℬ ψ`. -/
theorem exists_infAlternating_sub_nonnegCharge_of_partitionQuotient
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {ψ : Set J → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) {c : ℝ} (hc : 0 ≤ c)
    (hquot : ∀ Q : Finpartition (Set.univ : Set J), IsAlgebraPartition ℬ Q →
      ∃ φ μ : Set Q.parts → ℝ, IsInfAlternatingOn Set.univ φ ∧
        IsNonnegChargeOn Set.univ μ ∧
        (∀ A : Set Q.parts, partitionQuotient Q ψ A = φ A - μ A) ∧
        supNormOn Set.univ φ ≤ c * supNormOn Set.univ (partitionQuotient Q ψ) ∧
        supNormOn Set.univ μ ≤ c * supNormOn Set.univ (partitionQuotient Q ψ)) :
    ∃ φ μ : Set J → ℝ, IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
      (∀ X ∈ ℬ, ψ X = φ X - μ X) ∧ IsBoundedOn ℬ φ ∧ IsBoundedOn ℬ μ ∧
      supNormOn ℬ φ ≤ c * supNormOn ℬ ψ ∧ supNormOn ℬ μ ≤ c * supNormOn ℬ ψ :=
  exists_infAlternating_sub_nonnegCharge_of_partitionQuotient_two_bounds hℬ hbdd hc hc hquot

/-- Existential-constant formulation: if there exists `c ≥ 1` uniformly bounding
infinite-alternating minus nonnegative-charge decompositions across all finite measurable partition
quotients of a bounded set function `ψ` on `(J, ℬ)`, then `ψ` decomposes on `ℬ` as the difference
of an infinite-alternating function and a nonnegative charge. -/
theorem exists_infAlternating_sub_nonnegCharge_of_exists_const
    {J : Type u} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {ψ : Set J → ℝ}
    (hbdd : IsBoundedOn ℬ ψ)
    (h : ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : Finpartition (Set.univ : Set J), IsAlgebraPartition ℬ Q →
      ∃ φ μ : Set Q.parts → ℝ, IsInfAlternatingOn Set.univ φ ∧
        IsNonnegChargeOn Set.univ μ ∧
        (∀ A : Set Q.parts, partitionQuotient Q ψ A = φ A - μ A) ∧
        max (supNormOn Set.univ φ) (supNormOn Set.univ μ) ≤
          c * supNormOn Set.univ (partitionQuotient Q ψ)) :
    ∃ φ μ : Set J → ℝ, IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
      ∀ X ∈ ℬ, ψ X = φ X - μ X := by
  obtain ⟨c, hc1, hquot⟩ := h
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨φ, μ, hφ, hμ, hdec, _, _, _, _⟩ :=
    exists_infAlternating_sub_nonnegCharge_of_partitionQuotient hℬ hbdd hc0 fun Q hQ ↦ by
      obtain ⟨φq, μq, hφq, hμq, hdecq, hmax⟩ := hquot Q hQ
      exact ⟨φq, μq, hφq, hμq, hdecq, (le_max_left _ _).trans hmax,
        (le_max_right _ _).trans hmax⟩
  exact ⟨φ, μ, hφ, hμ, hdec⟩

end InfiniteToFinite

/-! ### 2. Section 5.2: Monotonic Sum-Decompositions -/

section SumDecompositions

/-- If `φ` is modular on a measurable pair `A, B ∈ ℬ` in a set algebra `ℬ` and `φ = φ₁ + φ₂` is a
monotonic sum-decomposition on `ℬ`, then both `φ₁` and `φ₂` are modular on `(A, B)`. -/
theorem isModularPair_of_isSumDecompOn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ φ₁ φ₂ : Set J → ℝ} (hdec : IsSumDecompOn ℬ φ φ₁ φ₂)
    {A B : Set J} (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hmod : IsModularPair φ A B) :
    IsModularPair φ₁ A B ∧ IsModularPair φ₂ A B :=
  IsModularPair.of_add_of_isSubmodularOn hdec.isSubmodularOn_fst hdec.isSubmodularOn_snd
    (fun _ hX ↦ hdec.apply hX) hA hB (hℬ.union_mem hA hB) (hℬ.inter_mem hA hB) hmod

/-- Specialization of `isModularPair_of_isSumDecompOn` to the full power-set algebra `Set.univ`. -/
theorem isModularPair_of_isSumDecompOn_univ {J : Type*} {φ φ₁ φ₂ : Set J → ℝ}
    (hdec : IsSumDecompOn Set.univ φ φ₁ φ₂) {A B : Set J} (hmod : IsModularPair φ A B) :
    IsModularPair φ₁ A B ∧ IsModularPair φ₂ A B :=
  isModularPair_of_isSumDecompOn isSetAlgebra_univ hdec (Set.mem_univ A) (Set.mem_univ B) hmod

/-- On a finite ground set `J`, if `φ` is modular on every pair `A, B` with `X ⊆ A ⊆ Y` and
`X ⊆ B ⊆ Y`, then for every `T` with `X ⊆ T ⊆ Y`, `φ T` equals `φ X` plus the sum of marginal
increments `φ (insert t X) - φ X` over `t ∈ T \ X`. -/
theorem sum_singleton_marginals_of_isModularPair {J : Type*} [Finite J] {φ : Set J → ℝ}
    {X Y : Set J}
    (hmod : ∀ ⦃A B : Set J⦄, X ⊆ A → A ⊆ Y → X ⊆ B → B ⊆ Y → IsModularPair φ A B)
    {T : Set J} (hXT : X ⊆ T) (hTY : T ⊆ Y) :
    φ T = φ X + ∑ t ∈ (Set.toFinite (T \ X)).toFinset, (φ (insert t X) - φ X) := by
  classical
  have main : ∀ k : ℕ, ∀ T' : Set J, (Set.toFinite (T' \ X)).toFinset.card = k →
      X ⊆ T' → T' ⊆ Y →
      φ T' = φ X + ∑ t ∈ (Set.toFinite (T' \ X)).toFinset, (φ (insert t X) - φ X) := by
    intro k
    induction k with
    | zero =>
      intro T' hk hXT' _
      have hemp : (Set.toFinite (T' \ X)).toFinset = ∅ := Finset.card_eq_zero.mp hk
      have hsd : T' \ X = ∅ := by
        simpa using congrArg (fun S : Finset J ↦ (S : Set J)) hemp
      have hTX : T' = X := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hsd) hXT'
      rw [hemp, hTX]
      simp
    | succ m ih =>
      intro T' hk hXT' hT'Y
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Set.toFinite (T' \ X)).toFinset.card)
      have hx_mem : x ∈ T' \ X := (Set.Finite.mem_toFinset _).mp hx
      have hxT' : x ∈ T' := hx_mem.1
      have hxX : x ∉ X := hx_mem.2
      have hA_lo : X ⊆ insert x X := Set.subset_insert x X
      have hA_hi : insert x X ⊆ Y := (Set.insert_subset_iff.mpr ⟨hxT', hXT'⟩).trans hT'Y
      have hB_lo : X ⊆ T' \ {x} := fun z hz ↦ ⟨hXT' hz, fun hzx ↦ hxX (hzx ▸ hz)⟩
      have hB_hi : T' \ {x} ⊆ Y := Set.sdiff_subset.trans hT'Y
      have hpair : φ ((insert x X) ∪ (T' \ {x})) + φ ((insert x X) ∩ (T' \ {x})) =
          φ (insert x X) + φ (T' \ {x}) := hmod hA_lo hA_hi hB_lo hB_hi
      have hunion : (insert x X) ∪ (T' \ {x}) = T' := by
        ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (· ▸ hxT') (hXT' ·)) And.left,
          fun hz ↦ if hzx : z = x then Or.inl (Or.inl hzx) else Or.inr ⟨hz, hzx⟩⟩
      have hinter : (insert x X) ∩ (T' \ {x}) = X := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, _, hzx⟩ ↦ h1.resolve_left hzx,
          fun hz ↦ ⟨Or.inr hz, hXT' hz, fun hzx ↦ hxX (hzx ▸ hz)⟩⟩
      rw [hunion, hinter] at hpair
      have hfin_eq : (Set.toFinite ((T' \ {x}) \ X)).toFinset =
          (Set.toFinite (T' \ X)).toFinset.erase x := by
        ext z; simp [and_left_comm, and_comm]
      have hcard' : (Set.toFinite ((T' \ {x}) \ X)).toFinset.card = m := by
        rw [hfin_eq, Finset.card_erase_of_mem hx, hk]; omega
      have hih := ih (T' \ {x}) hcard' hB_lo hB_hi
      have hsum_split : ∑ t ∈ (Set.toFinite (T' \ X)).toFinset, (φ (insert t X) - φ X) =
          (φ (insert x X) - φ X) +
            ∑ t ∈ (Set.toFinite ((T' \ {x}) \ X)).toFinset, (φ (insert t X) - φ X) := by
        rw [hfin_eq, ← Finset.add_sum_erase _ _ hx]
      rw [hsum_split]
      linarith
  exact main _ T rfl hXT hTY

private lemma isSubmodularOn_subset_or_superset {α : Type*} (A : Set α) :
    IsSubmodularOn Set.univ
      (fun X : Set α ↦ by classical exact if X ⊆ A ∨ A ⊆ X then (0 : ℝ) else 1) := by
  classical
  rw [isSubmodularOn_iff]
  intro X _ Y _
  by_cases hX : X ⊆ A ∨ A ⊆ X <;> by_cases hY : Y ⊆ A ∨ A ⊆ Y
  · rcases hX with hX1 | hX2 <;> rcases hY with hY1 | hY2
    · simp [hX1, hY1, Set.union_subset hX1 hY1, Set.inter_subset_left.trans hX1]
    · simp [hX1, hY2, Set.inter_subset_left.trans hX1, hY2.trans Set.subset_union_right]
    · simp [hX2, hY1, Set.inter_subset_right.trans hY1, hX2.trans Set.subset_union_left]
    · simp [hX2, hY2, hX2.trans Set.subset_union_left, Set.subset_inter hX2 hY2]
  · rcases hX with hX1 | hX2
    · simp only [Or.inl hX1, hY, Set.inter_subset_left.trans hX1, true_or, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    · simp only [Or.inr hX2, hY, hX2.trans Set.subset_union_left, or_true, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
  · rcases hY with hY1 | hY2
    · simp only [hX, Or.inl hY1, Set.inter_subset_right.trans hY1, true_or, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    · simp only [hX, Or.inr hY2, hY2.trans Set.subset_union_right, or_true, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
  · simp only [hX, hY, ↓reduceIte]
    split_ifs <;> norm_num

private lemma isSubmodularOn_univ_compl {α : Type*} {φ : Set α → ℝ}
    (hφ : IsSubmodularOn Set.univ φ) : IsSubmodularOn Set.univ (fun X ↦ φ Xᶜ) := by
  rw [isSubmodularOn_iff]
  intro X _ Y _
  have hs := hφ (Set.mem_univ Xᶜ) (Set.mem_univ Yᶜ)
  rw [← Set.compl_inter, ← Set.compl_union] at hs
  linarith

/-- Explicit finite submodular counterexample family on `Fin (2 * n)`: `0` when `X` is contained in
or contains the first half `{i | i.1 < n}`, and `1` otherwise. -/
noncomputable def sumCounterexample (n : ℕ) (X : Set (Fin (2 * n))) : ℝ :=
  by classical exact
    if X ⊆ {i : Fin (2 * n) | i.1 < n} ∨ {i : Fin (2 * n) | i.1 < n} ⊆ X then 0 else 1

/-- Definitional unfolding of `sumCounterexample`. -/
theorem sumCounterexample_def (n : ℕ) (X : Set (Fin (2 * n))) :
    sumCounterexample n X =
      (by classical exact
        if X ⊆ {i : Fin (2 * n) | i.1 < n} ∨ {i : Fin (2 * n) | i.1 < n} ⊆ X then 0 else 1) := by
  rfl

@[simp, grind =]
theorem sumCounterexample_eq_zero_iff (n : ℕ) (X : Set (Fin (2 * n))) :
    sumCounterexample n X = 0 ↔
      X ⊆ {i : Fin (2 * n) | i.1 < n} ∨ {i : Fin (2 * n) | i.1 < n} ⊆ X := by
  classical
  rw [sumCounterexample_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem sumCounterexample_eq_one_iff (n : ℕ) (X : Set (Fin (2 * n))) :
    sumCounterexample n X = 1 ↔
      ¬ X ⊆ {i : Fin (2 * n) | i.1 < n} ∧ ¬ {i : Fin (2 * n) | i.1 < n} ⊆ X := by
  classical
  rw [sumCounterexample_def, ← not_or]
  split_ifs with h <;> simp [h]

@[simp]
theorem sumCounterexample_empty (n : ℕ) : sumCounterexample n ∅ = 0 :=
  (sumCounterexample_eq_zero_iff n ∅).mpr (Or.inl (Set.empty_subset _))

@[simp]
theorem sumCounterexample_univ (n : ℕ) : sumCounterexample n Set.univ = 0 :=
  (sumCounterexample_eq_zero_iff n Set.univ).mpr (Or.inr (Set.subset_univ _))

/-- `sumCounterexample n` is submodular on `Set.univ` for every `n : ℕ`. -/
theorem isSubmodularOn_sumCounterexample (n : ℕ) :
    IsSubmodularOn Set.univ (sumCounterexample n) :=
  isSubmodularOn_subset_or_superset {i : Fin (2 * n) | i.1 < n}

/-- For `1 ≤ n`, `sumCounterexample n` has sup-norm `1` on `Set.univ`. -/
theorem supNormOn_sumCounterexample {n : ℕ} (hn : 1 ≤ n) :
    supNormOn Set.univ (sumCounterexample n) = 1 := by
  apply le_antisymm
  · refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    classical rw [sumCounterexample_def]; split_ifs <;> norm_num
  · let b₀ : Fin (2 * n) := ⟨n, by omega⟩
    let a₀ : Fin (2 * n) := ⟨0, by omega⟩
    have hv : sumCounterexample n {b₀} = 1 := by
      rw [sumCounterexample_eq_one_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hlt : b₀.1 < n := h rfl
        dsimp [b₀] at hlt; omega
      · have ha : a₀ = b₀ := h hn
        have hval := congrArg Fin.val ha
        dsimp [a₀, b₀] at hval; omega
    simpa [hv] using abs_le_supNormOn (isBoundedOn_univ_of_finite (sumCounterexample n))
      (Set.mem_univ ({b₀} : Set (Fin (2 * n))))

/-- Every monotonic sum-decomposition `sumCounterexample n = φ₁ + φ₂` satisfies
`(n : ℝ) ≤ φ₁ Set.univ`. -/
theorem le_fst_univ_of_isSumDecompOn_sumCounterexample {n : ℕ}
    {φ₁ φ₂ : Set (Fin (2 * n)) → ℝ}
    (hdec : IsSumDecompOn Set.univ (sumCounterexample n) φ₁ φ₂) :
    (n : ℝ) ≤ φ₁ Set.univ := by
  classical
  let A : Set (Fin (2 * n)) := {j : Fin (2 * n) | j.1 < n}
  let a : Fin n → Fin (2 * n) := fun i ↦ ⟨i.1, by omega⟩
  let b : Fin n → Fin (2 * n) := fun i ↦ ⟨n + i.1, by omega⟩
  have hmod_lo : ∀ ⦃U V : Set (Fin (2 * n))⦄, ∅ ⊆ U → U ⊆ A → ∅ ⊆ V → V ⊆ A →
      IsModularPair φ₁ U V := fun U V _ hUA _ hVA ↦ by
    refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
    rw [isModularPair_iff,
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inl (Set.union_subset hUA hVA)),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inl (Set.inter_subset_left.trans hUA)),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inl hUA),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inl hVA)]
  have hmod_hi : ∀ ⦃U V : Set (Fin (2 * n))⦄, A ⊆ U → U ⊆ Set.univ → A ⊆ V → V ⊆ Set.univ →
      IsModularPair φ₁ U V := fun U V hAU _ hAV _ ↦ by
    refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
    rw [isModularPair_iff,
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inr (hAU.trans Set.subset_union_left)),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inr (Set.subset_inter hAU hAV)),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inr hAU),
      (sumCounterexample_eq_zero_iff n _).mpr (Or.inr hAV)]
  have hA_exp := sum_singleton_marginals_of_isModularPair hmod_lo (Set.empty_subset A)
    (Subset.refl A)
  have huniv_exp := sum_singleton_marginals_of_isModularPair hmod_hi (Set.subset_univ A)
    Subset.rfl
  have hA_fin : (Set.toFinite (A \ ∅)).toFinset = Finset.univ.image a := by
    ext j; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_empty_iff_false,
      not_false_eq_true, and_true, Finset.mem_image, Finset.mem_univ, true_and, A, a,
      Set.mem_ofPred_eq]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  have hAc_fin : (Set.toFinite (Set.univ \ A)).toFinset = Finset.univ.image b := by
    ext j; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_univ, true_and,
      Finset.mem_image, Finset.mem_univ, A, b, Set.mem_ofPred_eq, not_lt]
    refine ⟨fun hj ↦ ⟨⟨j.1 - n, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
    rintro ⟨i, rfl⟩; dsimp; omega
  have ha_inj : Set.InjOn a ↑(Finset.univ : Finset (Fin n)) := fun i₁ _ i₂ _ h ↦
    Fin.ext (by simpa [a] using congrArg Fin.val h)
  have hb_inj : Set.InjOn b ↑(Finset.univ : Finset (Fin n)) := fun i₁ _ i₂ _ h ↦ by
    have hv := congrArg Fin.val h; dsimp [b] at hv; exact Fin.ext (by omega)
  have hφ₁A : φ₁ A = ∑ i : Fin n, φ₁ {a i} := by
    rw [hA_fin, Finset.sum_image ha_inj] at hA_exp
    simpa [hdec.fst_empty] using hA_exp
  have hφ₁U : φ₁ Set.univ = φ₁ A + ∑ i : Fin n, (φ₁ (insert (b i) A) - φ₁ A) := by
    rw [hAc_fin, Finset.sum_image hb_inj] at huniv_exp
    exact huniv_exp
  have hstep : ∀ i : Fin n, 1 - φ₁ {a i} ≤ φ₁ (insert (b i) A) - φ₁ A := fun i ↦ by
    have haiA : a i ∈ A := i.2
    have hbiA : b i ∉ A := by simp [A, b]
    have hab_ne : a i ≠ b i := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hpair_erase : φ₁ A = φ₁ (A \ {a i}) + φ₁ {a i} := by
      have hm := @hmod_lo (A \ {a i}) {a i} (Set.empty_subset _) Set.sdiff_subset
        (Set.empty_subset _) (Set.singleton_subset_iff.mpr haiA)
      rw [isModularPair_iff, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr haiA),
        Set.sdiff_inter_self, hdec.fst_empty, add_zero] at hm
      exact hm
    have hI : (A \ {a i}) ∩ {b i} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp
        (Set.disjoint_singleton_right.mpr fun h ↦ hbiA h.1)
    have hmod_cross : IsModularPair φ₁ (A \ {a i}) {b i} := by
      refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
      have h1 : sumCounterexample n ((A \ {a i}) ∪ {b i}) = 1 := by
        rw [sumCounterexample_eq_one_iff]
        refine ⟨fun h ↦ hbiA (h (Or.inr rfl)), fun h ↦ ?_⟩
        rcases h haiA with ⟨_, hne⟩ | heq
        · exact hne rfl
        · exact hab_ne heq
      have h3 : sumCounterexample n (A \ {a i}) = 0 :=
        (sumCounterexample_eq_zero_iff n _).mpr (Or.inl Set.sdiff_subset)
      have h4 : sumCounterexample n {b i} = 1 := by
        rw [sumCounterexample_eq_one_iff]
        exact ⟨fun h ↦ hbiA (h rfl), fun h ↦ hab_ne (h haiA)⟩
      rw [isModularPair_iff, h1, hI, sumCounterexample_empty, h3, h4]
      ring
    rw [isModularPair_iff, hI, hdec.fst_empty, add_zero] at hmod_cross
    have hmono : φ₁ ((A \ {a i}) ∪ {b i}) ≤ φ₁ (insert (b i) A) :=
      hdec.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) fun x hx ↦
        hx.elim (fun hx' ↦ Set.mem_insert_of_mem _ hx'.1)
          (fun hx' ↦ hx'.symm ▸ Set.mem_insert _ _)
    have hbi_ge : 1 ≤ φ₁ {b i} := by
      have hle := hdec.le_fst (Set.mem_univ ∅) (Set.mem_univ {b i})
      have hv : sumCounterexample n {b i} = 1 :=
        (sumCounterexample_eq_one_iff n _).mpr ⟨fun h ↦ hbiA (h rfl), fun h ↦ hab_ne (h haiA)⟩
      linarith
    linarith
  have hsum_le : ∑ i : Fin n, (1 - φ₁ {a i}) ≤ ∑ i : Fin n, (φ₁ (insert (b i) A) - φ₁ A) :=
    Finset.sum_le_sum fun i _ ↦ hstep i
  have hlhs : ∑ i : Fin n, (1 - φ₁ {a i}) = (n : ℝ) - φ₁ A := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hφ₁A]
  linarith

/-- Lower bound `(n : ℝ) ≤ sumDecompMin Set.univ (sumCounterexample n)` for the optimal sum
decomposition norm of `sumCounterexample n`. -/
theorem le_sumDecompMin_sumCounterexample (n : ℕ) :
    (n : ℝ) ≤ sumDecompMin Set.univ (sumCounterexample n) :=
  le_sumDecompMin_of_forall
    (exists_isSumDecompOn_of_finite (isSubmodularOn_sumCounterexample n)
      (sumCounterexample_empty n))
    fun _ _ hdec ↦ le_fst_univ_of_isSumDecompOn_sumCounterexample hdec

/-- When `1 ≤ n` and `c < (n : ℝ)`, `sumCounterexample n` admits no `c`-bounded monotonic
sum-decomposition. -/
theorem not_exists_isCBoundedSumDecompOn_sumCounterexample {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hcn : c < (n : ℝ)) :
    ¬ ∃ φ₁ φ₂ : Set (Fin (2 * n)) → ℝ,
      IsCBoundedSumDecompOn Set.univ c (sumCounterexample n) φ₁ φ₂ := by
  rintro ⟨φ₁, φ₂, hcbd⟩
  obtain ⟨hdec, hb₁, _, hn₁, _⟩ := (isCBoundedSumDecompOn_iff ..).mp hcbd
  have hge : (n : ℝ) ≤ φ₁ Set.univ := le_fst_univ_of_isSumDecompOn_sumCounterexample hdec
  have habs : φ₁ Set.univ ≤ supNormOn Set.univ φ₁ :=
    (le_abs_self _).trans (abs_le_supNormOn hb₁ (Set.mem_univ Set.univ))
  rw [supNormOn_sumCounterexample hn, mul_one] at hn₁
  linarith

/-- For every `c ≥ 0`, there exist a finite type `J` in `Type u` and a submodular set function
`φ : Set J → ℝ` with `φ ∅ = 0` and `supNormOn Set.univ φ = 1` that admits no `c`-bounded monotonic
sum-decomposition. -/
theorem exists_finite_submodular_no_cBoundedSumDecomp {c : ℝ} (hc : 0 ≤ c) :
    ∃ (J : Type u) (_ : Fintype J) (φ : Set J → ℝ),
      φ ∅ = 0 ∧ IsSubmodularOn Set.univ φ ∧ supNormOn Set.univ φ = 1 ∧
        ¬ ∃ φ₁ φ₂ : Set J → ℝ, IsCBoundedSumDecompOn Set.univ c φ φ₁ φ₂ := by
  have hc_fl : 0 ≤ Int.floor c := Int.floor_nonneg.mpr hc
  let n : ℕ := (Int.floor c).toNat + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hcn : c < (n : ℝ) := by
    have hcast : ((Int.floor c).toNat : ℤ) = Int.floor c := Int.toNat_of_nonneg hc_fl
    have hlt : c < (Int.floor c : ℝ) + 1 := Int.lt_floor_add_one c
    have hn_eq : (n : ℝ) = (Int.floor c : ℝ) + 1 := by
      dsimp [n]; exact_mod_cast congrArg (· + 1) hcast
    linarith
  let J := ULift.{u} (Fin (2 * n))
  let φ : Set J → ℝ := fun X ↦ sumCounterexample n (Equiv.ulift '' X)
  have hiso : AreSetFnIso Set.univ φ Set.univ (sumCounterexample n) :=
    ⟨Equiv.ulift, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  refine ⟨J, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · change sumCounterexample n (Equiv.ulift '' (∅ : Set J)) = 0
    simp
  · exact (hiso.isSubmodularOn_iff isSetAlgebra_univ).mpr (isSubmodularOn_sumCounterexample n)
  · rw [hiso.supNormOn_eq, supNormOn_sumCounterexample hn]
  · rw [hiso.exists_isCBoundedSumDecompOn_iff isSetAlgebra_univ c]
    exact not_exists_isCBoundedSumDecompOn_sumCounterexample hn hcn

/-- Bounded submodular set function on `ℤ` equal to `0` on subsets contained in or containing the
even integers `{z : ℤ | Even z}`, and `1` otherwise. -/
noncomputable def intEvenSumCounterexample (X : Set ℤ) : ℝ :=
  by classical exact
    if X ⊆ {z : ℤ | Even z} ∨ {z : ℤ | Even z} ⊆ X then 0 else 1

/-- Definitional unfolding of `intEvenSumCounterexample`. -/
theorem intEvenSumCounterexample_def (X : Set ℤ) :
    intEvenSumCounterexample X =
      (by classical exact if X ⊆ {z : ℤ | Even z} ∨ {z : ℤ | Even z} ⊆ X then 0 else 1) := by
  rfl

@[simp, grind =]
theorem intEvenSumCounterexample_eq_zero_iff (X : Set ℤ) :
    intEvenSumCounterexample X = 0 ↔ X ⊆ {z : ℤ | Even z} ∨ {z : ℤ | Even z} ⊆ X := by
  classical rw [intEvenSumCounterexample_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem intEvenSumCounterexample_eq_one_iff (X : Set ℤ) :
    intEvenSumCounterexample X = 1 ↔ ¬ X ⊆ {z : ℤ | Even z} ∧ ¬ {z : ℤ | Even z} ⊆ X := by
  classical rw [intEvenSumCounterexample_def, ← not_or]; split_ifs with h <;> simp [h]

@[simp]
theorem intEvenSumCounterexample_empty : intEvenSumCounterexample ∅ = 0 :=
  (intEvenSumCounterexample_eq_zero_iff ∅).mpr (Or.inl (Set.empty_subset _))

/-- `intEvenSumCounterexample` is bounded on `Set.univ`. -/
theorem isBoundedOn_intEvenSumCounterexample :
    IsBoundedOn Set.univ intEvenSumCounterexample := by
  refine ⟨1, fun X _ ↦ ?_⟩
  classical rw [intEvenSumCounterexample_def]; split_ifs <;> norm_num

/-- `intEvenSumCounterexample` has sup-norm `1` on `Set.univ`. -/
theorem supNormOn_intEvenSumCounterexample :
    supNormOn Set.univ intEvenSumCounterexample = 1 := by
  apply le_antisymm
  · refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    classical rw [intEvenSumCounterexample_def]; split_ifs <;> norm_num
  · have hv : intEvenSumCounterexample {1} = 1 := by
      rw [intEvenSumCounterexample_eq_one_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hev : Even (1 : ℤ) := h rfl
        rw [Int.even_iff] at hev; omega
      · have h0 : (0 : ℤ) = 1 := h ⟨0, rfl⟩
        omega
    simpa [hv] using abs_le_supNormOn isBoundedOn_intEvenSumCounterexample (Set.mem_univ {1})

/-- `intEvenSumCounterexample` is submodular on `Set.univ`. -/
theorem isSubmodularOn_intEvenSumCounterexample :
    IsSubmodularOn Set.univ intEvenSumCounterexample :=
  isSubmodularOn_subset_or_superset {z : ℤ | Even z}

private def intModTwoNClass {n : ℕ} (hn : 1 ≤ n) (z : ℤ) : Fin (2 * n) :=
  let k : ℕ := ((z / 2) % (n : ℤ)).toNat
  have hk : k < n := by
    have hnn : 0 ≤ (z / 2) % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (z / 2) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    dsimp [k]; omega
  if z % 2 = 0 then ⟨k, by omega⟩ else ⟨n + k, by omega⟩

private lemma intModTwoNClass_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (intModTwoNClass hn) := fun i ↦ by
  by_cases hi : i.1 < n
  · refine ⟨2 * (i.1 : ℤ), ?_⟩
    have hdiv : (2 * (i.1 : ℤ)) / 2 = (i.1 : ℤ) := by omega
    have hrem : (2 * (i.1 : ℤ)) % 2 = 0 := by omega
    have hmod : (i.1 : ℤ) % (n : ℤ) = (i.1 : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    simp [intModTwoNClass, hrem, hdiv, hmod]
  · let j : ℕ := i.1 - n
    have hj : j < n := by omega
    refine ⟨2 * (j : ℤ) + 1, ?_⟩
    have hdiv : (2 * (j : ℤ) + 1) / 2 = (j : ℤ) := by omega
    have hrem : (2 * (j : ℤ) + 1) % 2 ≠ 0 := by omega
    have hmod : (j : ℤ) % (n : ℤ) = (j : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    ext
    simp only [intModTwoNClass, hrem, ↓reduceIte, hdiv, hmod, Int.toNat_natCast]
    omega

private lemma intModTwoNClass_lt_iff_even {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    (intModTwoNClass hn z).1 < n ↔ Even z := by
  rw [Int.even_iff]
  dsimp [intModTwoNClass]
  have hlt : (((z / 2) % (n : ℤ)).toNat) < n := by
    have hnn : 0 ≤ (z / 2) % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have hm : (z / 2) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  split_ifs with hz
  · simp [hz, hlt]
  · simp [hz]

/-- For every `n ≥ 1`, there exists a finite partition `Q` of `ℤ` into `2 * n` residue classes such
that `partitionQuotient Q intEvenSumCounterexample` is isomorphic to `sumCounterexample n`. -/
theorem exists_partition_areSetFnIso_sumCounterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : Finpartition (Set.univ : Set ℤ),
      AreSetFnIso Set.univ (sumCounterexample n)
        Set.univ (partitionQuotient Q intEvenSumCounterexample) := by
  classical
  let cls : ℤ → Fin (2 * n) := intModTwoNClass hn
  let F : Fin (2 * n) → Set ℤ := fun i ↦ cls ⁻¹' {i}
  have hdisj : ((Finset.univ : Finset (Fin (2 * n))) : Set (Fin (2 * n))).PairwiseDisjoint F :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ hij (hzi.symm.trans hzj)
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin (2 * n))), F i) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_biUnion (Finset.mem_univ (cls z)) rfl
  let Q : Finpartition (Set.univ : Set ℤ) := Finpartition.ofIndexed Finset.univ F hdisj hcov
  have hne : ∀ i : Fin (2 * n), F i ≠ ∅ := fun i ↦ by
    obtain ⟨z, hz⟩ := intModTwoNClass_surjective hn i
    exact Set.nonempty_iff_ne_empty.mp ⟨z, hz⟩
  have hmem : ∀ i : Fin (2 * n), F i ∈ Q.parts := fun i ↦
    (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mpr
      ⟨hne i, i, Finset.mem_univ i, rfl⟩
  let toQ : Fin (2 * n) → Q.parts := fun i ↦ ⟨F i, hmem i⟩
  have hbij : Function.Bijective toQ := by
    refine ⟨fun i j hij ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨z, hz⟩ := intModTwoNClass_surjective hn i
      have heq : F i = F j := congrArg Subtype.val hij
      have hzj : z ∈ F j := heq ▸ hz
      exact hz.symm.trans hzj
    · obtain ⟨_, i, _, hi⟩ := (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mp p.2
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin (2 * n) ≃ Q.parts := Equiv.ofBijective toQ hbij
  refine ⟨Q, e, fun _ ↦ Iff.rfl, fun B _ ↦ ?_⟩
  have hlift : partitionLift Q (e '' B) = cls ⁻¹' B := by
    ext z
    simp only [partitionLift_def, Set.mem_iUnion, Set.mem_image, exists_prop,
      exists_exists_and_eq_and, Set.mem_preimage]
    exact ⟨fun ⟨i, hiB, hzi⟩ ↦ by change cls z = i at hzi; exact hzi ▸ hiB,
      fun hzB ↦ ⟨cls z, hzB, rfl⟩⟩
  have hsub1 : cls ⁻¹' B ⊆ {z : ℤ | Even z} ↔ B ⊆ {i : Fin (2 * n) | i.1 < n} := by
    refine ⟨fun h i hiB ↦ ?_, fun h z hzB ↦ (intModTwoNClass_lt_iff_even hn z).mp (h hzB)⟩
    obtain ⟨z, rfl⟩ := intModTwoNClass_surjective hn i
    exact (intModTwoNClass_lt_iff_even hn z).mpr (h hiB)
  have hsub2 : {z : ℤ | Even z} ⊆ cls ⁻¹' B ↔ {i : Fin (2 * n) | i.1 < n} ⊆ B := by
    refine ⟨fun h i hi ↦ ?_, fun h z hz ↦ h ((intModTwoNClass_lt_iff_even hn z).mpr hz)⟩
    obtain ⟨z, rfl⟩ := intModTwoNClass_surjective hn i
    exact h ((intModTwoNClass_lt_iff_even hn z).mp hi)
  rw [partitionQuotient_apply, hlift]
  by_cases hcond : B ⊆ {i : Fin (2 * n) | i.1 < n} ∨ {i : Fin (2 * n) | i.1 < n} ⊆ B
  · rw [(intEvenSumCounterexample_eq_zero_iff _).mpr (by rwa [hsub1, hsub2]),
      (sumCounterexample_eq_zero_iff n B).mpr hcond]
  · push Not at hcond
    rw [(intEvenSumCounterexample_eq_one_iff _).mpr (by rwa [hsub1, hsub2]),
      (sumCounterexample_eq_one_iff n B).mpr hcond]

/-- `intEvenSumCounterexample` does not admit any monotonic sum-decomposition on `Set.univ`. -/
theorem not_exists_isSumDecompOn_intEvenSumCounterexample :
    ¬ ∃ φ₁ φ₂ : Set ℤ → ℝ, IsSumDecompOn Set.univ intEvenSumCounterexample φ₁ φ₂ := by
  rintro ⟨φ₁, φ₂, hdec⟩
  have hprop : IsPropDecomposableOn
      (fun ℬ φ ↦ IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0)
      (fun ℬ φ ↦ IsSubmodularOn ℬ φ ∧ AntitoneOn φ ℬ ∧ φ ∅ = 0)
      Set.univ intEvenSumCounterexample :=
    (isPropDecomposableOn_iff ..).mpr
      ⟨φ₁, φ₂, ⟨hdec.isSubmodularOn_fst, hdec.monotoneOn_fst, hdec.fst_empty⟩,
        ⟨hdec.isSubmodularOn_snd, hdec.antitoneOn_snd, hdec.snd_empty⟩,
        fun X hX ↦ hdec.apply hX⟩
  obtain ⟨r, hr⟩ := (isPropDecomposableOn_iff_exists_bound
    isClosedSetFnProperty_monotone_submodular_zero
    isClosedSetFnProperty_antitone_submodular_zero
    isSetAlgebra_univ intEvenSumCounterexample).mp hprop
  have hr_fl : 0 ≤ Int.floor (max (r Set.univ) 0) :=
    Int.floor_nonneg.mpr (le_max_right (r Set.univ) 0)
  let n : ℕ := (Int.floor (max (r Set.univ) 0)).toNat + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hrn : r Set.univ < (n : ℝ) := by
    have hcast : ((Int.floor (max (r Set.univ) 0)).toNat : ℤ) =
        Int.floor (max (r Set.univ) 0) := Int.toNat_of_nonneg hr_fl
    have hlt : max (r Set.univ) 0 < (Int.floor (max (r Set.univ) 0) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hn_eq : (n : ℝ) = (Int.floor (max (r Set.univ) 0) : ℝ) + 1 := by
      dsimp [n]; exact_mod_cast congrArg (· + 1) hcast
    linarith [le_max_left (r Set.univ) 0]
  obtain ⟨Q, hiso⟩ := exists_partition_areSetFnIso_sumCounterexample hn
  obtain ⟨ψ₁, ψ₂, ⟨hs₁, hm₁, h0₁⟩, ⟨hs₂, ha₂, h0₂⟩, hsum, hb⟩ :=
    hr Q (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨e, _, hφ⟩ := (areSetFnIso_iff ..).mp hiso
  have hdec_fin : IsSumDecompOn Set.univ (sumCounterexample n)
      (fun X ↦ ψ₁ (e '' X)) (fun X ↦ ψ₂ (e '' X)) := by
    have hiso₁ : AreSetFnIso Set.univ (fun X ↦ ψ₁ (e '' X)) Set.univ ψ₁ :=
      ⟨e, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
    have hiso₂ : AreSetFnIso Set.univ (fun X ↦ ψ₂ (e '' X)) Set.univ ψ₂ :=
      ⟨e, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
    refine ⟨(hiso₁.isSubmodularOn_iff isSetAlgebra_univ).mpr hs₁,
      (hiso₂.isSubmodularOn_iff isSetAlgebra_univ).mpr hs₂,
      hiso₁.monotoneOn_iff.mpr hm₁, hiso₂.antitoneOn_iff.mpr ha₂,
      by simp [h0₁], by simp [h0₂], fun X _ ↦ ?_⟩
    rw [← hφ X (Set.mem_univ X), hsum (e '' X)]
  have hge : (n : ℝ) ≤ ψ₁ (e '' Set.univ) :=
    le_fst_univ_of_isSumDecompOn_sumCounterexample hdec_fin
  have himg_univ : e '' (Set.univ : Set (Fin (2 * n))) = Set.univ := by simp
  rw [himg_univ] at hge
  have hle : ψ₁ Set.univ ≤ r Set.univ := by
    have hb_univ := hb Set.univ
    rw [partitionLift_univ] at hb_univ
    exact (le_abs_self _).trans hb_univ
  linarith

/-- There exists a bounded submodular set function in `Type u` vanishing at `∅` that admits no
monotonic sum-decomposition. -/
theorem exists_bounded_submodular_no_sumDecomp :
    ∃ (J : Type u) (ψ : Set J → ℝ), ψ ∅ = 0 ∧ IsBoundedOn Set.univ ψ ∧
      IsSubmodularOn Set.univ ψ ∧ ¬ ∃ φ₁ φ₂ : Set J → ℝ, IsSumDecompOn Set.univ ψ φ₁ φ₂ := by
  let J := ULift.{u} ℤ
  let ψ : Set J → ℝ := fun X ↦ intEvenSumCounterexample (Equiv.ulift '' X)
  have hiso : AreSetFnIso Set.univ ψ Set.univ intEvenSumCounterexample :=
    ⟨Equiv.ulift, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  refine ⟨J, ψ, by change intEvenSumCounterexample (Equiv.ulift '' (∅ : Set J)) = 0; simp,
    hiso.isBoundedOn_iff.mpr isBoundedOn_intEvenSumCounterexample,
    (hiso.isSubmodularOn_iff isSetAlgebra_univ).mpr isSubmodularOn_intEvenSumCounterexample, ?_⟩
  rw [hiso.exists_isSumDecompOn_iff isSetAlgebra_univ]
  exact not_exists_isSumDecompOn_intEvenSumCounterexample

/-- Symmetrized finite submodular counterexample family `φ(X) + φ(J \ X)` on `Fin (2 * n)`. -/
noncomputable def symSumCounterexample (n : ℕ) (X : Set (Fin (2 * n))) : ℝ :=
  sumCounterexample n X + sumCounterexample n Xᶜ

/-- Definitional unfolding of `symSumCounterexample`. -/
theorem symSumCounterexample_def (n : ℕ) :
    symSumCounterexample n = fun X ↦ sumCounterexample n X + sumCounterexample n Xᶜ := by
  rfl

@[simp, grind =]
theorem symSumCounterexample_apply (n : ℕ) (X : Set (Fin (2 * n))) :
    symSumCounterexample n X = sumCounterexample n X + sumCounterexample n Xᶜ := by
  rfl

/-- `symSumCounterexample n` is symmetric under complementation. -/
theorem symSumCounterexample_compl (n : ℕ) (X : Set (Fin (2 * n))) :
    symSumCounterexample n Xᶜ = symSumCounterexample n X := by
  simp [add_comm]

theorem symSumCounterexample_empty (n : ℕ) : symSumCounterexample n ∅ = 0 := by
  simp

/-- `symSumCounterexample n` is submodular on `Set.univ`. -/
theorem isSubmodularOn_symSumCounterexample (n : ℕ) :
    IsSubmodularOn Set.univ (symSumCounterexample n) :=
  (isSubmodularOn_sumCounterexample n).add
    (isSubmodularOn_univ_compl (isSubmodularOn_sumCounterexample n))

/-- For every `n ≥ 1`, any monotonic sum-decomposition `symSumCounterexample n = φ₁ + φ₂`
satisfies `(n : ℝ) ≤ φ₁ Set.univ`. -/
theorem le_fst_univ_of_isSumDecompOn_symSumCounterexample {n : ℕ} (hn : 1 ≤ n)
    {φ₁ φ₂ : Set (Fin (2 * n)) → ℝ}
    (hdec : IsSumDecompOn Set.univ (symSumCounterexample n) φ₁ φ₂) :
    (n : ℝ) ≤ φ₁ Set.univ := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · let a₀ : Fin (2 * 1) := ⟨0, by omega⟩
    let b₀ : Fin (2 * 1) := ⟨1, by omega⟩
    have h1 : sumCounterexample 1 ({a₀} : Set (Fin (2 * 1))) = 0 :=
      (sumCounterexample_eq_zero_iff 1 _).mpr
        (Or.inl (Set.singleton_subset_iff.mpr (by dsimp [a₀]; omega)))
    have h2 : sumCounterexample 1 ({a₀} : Set (Fin (2 * 1)))ᶜ = 1 := by
      rw [sumCounterexample_eq_one_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ h (show a₀.1 < 1 by dsimp [a₀]; omega) rfl⟩
      have hb : b₀.1 < 1 := h fun hba : b₀ = a₀ ↦ by
        have hv := congrArg Fin.val hba; dsimp [a₀, b₀] at hv; omega
      dsimp [b₀] at hb; omega
    have hle1 : symSumCounterexample 1 {a₀} ≤ φ₁ {a₀} :=
      hdec.le_fst (Set.mem_univ ∅) (Set.mem_univ ({a₀} : Set (Fin (2 * 1))))
    have hle2 : φ₁ {a₀} ≤ φ₁ Set.univ :=
      hdec.monotoneOn_fst (Set.mem_univ ({a₀} : Set (Fin (2 * 1)))) (Set.mem_univ Set.univ)
        (Set.subset_univ _)
    simp only [symSumCounterexample_apply, h1, h2, zero_add] at hle1
    push_cast
    linarith
  · let A : Set (Fin (2 * n)) := {j : Fin (2 * n) | j.1 < n}
    let a₀ : Fin (2 * n) := ⟨0, by omega⟩
    let b₀ : Fin (2 * n) := ⟨n, by omega⟩
    have ha₀A : a₀ ∈ A := hn
    have hb₀A : b₀ ∉ A := by simp [A, b₀]
    have hval_lo : ∀ ⦃T : Set (Fin (2 * n))⦄, {a₀} ⊆ T → T ⊆ A →
        symSumCounterexample n T = 1 := fun T hlo hhi ↦ by
      have h1 : sumCounterexample n T = 0 := (sumCounterexample_eq_zero_iff n T).mpr (Or.inl hhi)
      have h2 : sumCounterexample n Tᶜ = 1 := by
        rw [sumCounterexample_eq_one_iff]
        refine ⟨fun h ↦ hb₀A (h fun hbT ↦ hb₀A (hhi hbT)),
          fun h ↦ h ha₀A (hlo rfl)⟩
      simp [h1, h2]
    have hval_hi : ∀ ⦃T : Set (Fin (2 * n))⦄, A ⊆ T → T ⊆ Set.univ \ {b₀} →
        symSumCounterexample n T = 1 := fun T hlo hhi ↦ by
      have h1 : sumCounterexample n T = 0 := (sumCounterexample_eq_zero_iff n T).mpr (Or.inr hlo)
      have h2 : sumCounterexample n Tᶜ = 1 := by
        rw [sumCounterexample_eq_one_iff]
        refine ⟨fun h ↦ hb₀A (h fun hbT ↦ (hhi hbT).2 rfl),
          fun h ↦ h ha₀A (hlo ha₀A)⟩
      simp [h1, h2]
    have hmod_lo : ∀ ⦃U V : Set (Fin (2 * n))⦄, {a₀} ⊆ U → U ⊆ A → {a₀} ⊆ V → V ⊆ A →
        IsModularPair φ₁ U V := fun U V hU1 hU2 hV1 hV2 ↦ by
      refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
      rw [isModularPair_iff,
        hval_lo (hU1.trans Set.subset_union_left) (Set.union_subset hU2 hV2),
        hval_lo (Set.subset_inter hU1 hV1) (Set.inter_subset_left.trans hU2),
        hval_lo hU1 hU2, hval_lo hV1 hV2]
    have hmod_hi : ∀ ⦃U V : Set (Fin (2 * n))⦄,
        A ⊆ U → U ⊆ Set.univ \ {b₀} → A ⊆ V → V ⊆ Set.univ \ {b₀} →
        IsModularPair φ₁ U V := fun U V hU1 hU2 hV1 hV2 ↦ by
      refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
      rw [isModularPair_iff,
        hval_hi (hU1.trans Set.subset_union_left) (Set.union_subset hU2 hV2),
        hval_hi (Set.subset_inter hU1 hV1) (Set.inter_subset_left.trans hU2),
        hval_hi hU1 hU2, hval_hi hV1 hV2]
    let a' : Fin (n - 1) → Fin (2 * n) := fun k ↦ ⟨k.1 + 1, by omega⟩
    let b' : Fin (n - 1) → Fin (2 * n) := fun k ↦ ⟨n + (k.1 + 1), by omega⟩
    have hA_sub_Ub : A ⊆ Set.univ \ {b₀} := fun x hx ↦
      ⟨Set.mem_univ x, fun hxb ↦ hb₀A (hxb ▸ hx)⟩
    have hA_exp := sum_singleton_marginals_of_isModularPair hmod_lo
      (Set.singleton_subset_iff.mpr ha₀A) Subset.rfl
    have hU_exp := sum_singleton_marginals_of_isModularPair hmod_hi
      hA_sub_Ub Subset.rfl
    have hA_fin : (Set.toFinite (A \ {a₀})).toFinset = Finset.univ.image a' := by
      ext j; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_image, Finset.mem_univ, true_and, A, a₀, a', Set.mem_ofPred_eq]
      refine ⟨fun ⟨hj, hne⟩ ↦ ?_, ?_⟩
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)
        exact ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, rfl⟩
        exact ⟨by dsimp; omega, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hB_fin : (Set.toFinite ((Set.univ \ {b₀}) \ A)).toFinset = Finset.univ.image b' := by
      ext j; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_univ, true_and,
        Set.mem_singleton_iff, Finset.mem_image, Finset.mem_univ, A, b₀, b',
        Set.mem_ofPred_eq, not_lt]
      refine ⟨fun ⟨hne, hj⟩ ↦ ?_, ?_⟩
      · have hjgt : n < j.1 := Nat.lt_of_le_of_ne hj fun heq ↦ hne (Fin.ext heq.symm)
        exact ⟨⟨j.1 - n - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, rfl⟩
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
    have ha'_inj : Set.InjOn a' ↑(Finset.univ : Finset (Fin (n - 1))) := fun k₁ _ k₂ _ h ↦ by
      have := congrArg Fin.val h; dsimp [a'] at this; exact Fin.ext (by omega)
    have hb'_inj : Set.InjOn b' ↑(Finset.univ : Finset (Fin (n - 1))) := fun k₁ _ k₂ _ h ↦ by
      have := congrArg Fin.val h; dsimp [b'] at this; exact Fin.ext (by omega)
    rw [hA_fin, Finset.sum_image ha'_inj] at hA_exp
    rw [hB_fin, Finset.sum_image hb'_inj] at hU_exp
    have hstep : ∀ k : Fin (n - 1),
        1 - (φ₁ (insert (a' k) {a₀}) - φ₁ {a₀}) ≤ φ₁ (insert (b' k) A) - φ₁ A := fun k ↦ by
      have hakA : a' k ∈ A := by dsimp [A, a']; omega
      have hbkA : b' k ∉ A := by dsimp [A, b']; omega
      have hak0 : a' k ≠ a₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [a', a₀] at this; omega
      have hbk0 : b' k ≠ b₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [b', b₀] at this; omega
      have hpair_erase : φ₁ A + φ₁ {a₀} = φ₁ (A \ {a' k}) + φ₁ (insert (a' k) {a₀}) := by
        have hm := @hmod_lo (A \ {a' k}) (insert (a' k) {a₀})
          (Set.singleton_subset_iff.mpr ⟨ha₀A, hak0.symm⟩) Set.sdiff_subset
          (Set.subset_insert _ _) (Set.insert_subset_iff.mpr ⟨hakA,
            Set.singleton_subset_iff.mpr ha₀A⟩)
        have hu : (A \ {a' k}) ∪ insert (a' k) {a₀} = A := by
          ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]
          exact ⟨fun h ↦ h.elim And.left fun h1 ↦ h1.elim (· ▸ hakA) (· ▸ ha₀A),
            fun hx ↦ if hxk : x = a' k then Or.inr (Or.inl hxk) else Or.inl ⟨hx, hxk⟩⟩
        have hi : (A \ {a' k}) ∩ insert (a' k) {a₀} = {a₀} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]
          exact ⟨fun ⟨⟨_, hne⟩, h1⟩ ↦ h1.resolve_left hne,
            fun hx ↦ hx.symm ▸ ⟨⟨ha₀A, hak0.symm⟩, Or.inr rfl⟩⟩
        rwa [isModularPair_iff, hu, hi] at hm
      have hI : (A \ {a' k}) ∩ {b' k} = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_singleton_right.mpr fun h ↦ hbkA h.1)
      have hmod_cross : IsModularPair φ₁ (A \ {a' k}) {b' k} := by
        refine (isModularPair_of_isSumDecompOn_univ hdec ?_).1
        have hU_val : symSumCounterexample n (A \ {a' k}) = 1 :=
          hval_lo (Set.singleton_subset_iff.mpr ⟨ha₀A, hak0.symm⟩) Set.sdiff_subset
        have hV_val : symSumCounterexample n {b' k} = 1 := by
          have hv1 : sumCounterexample n {b' k} = 1 :=
            (sumCounterexample_eq_one_iff n _).mpr ⟨fun h ↦ hbkA (h rfl),
              fun h ↦ hbkA (h ha₀A ▸ ha₀A)⟩
          have hv2 : sumCounterexample n ({b' k} : Set (Fin (2 * n)))ᶜ = 0 :=
            (sumCounterexample_eq_zero_iff n _).mpr
              (Or.inr fun x hx hx_eq ↦ hbkA (hx_eq ▸ hx))
          simp [hv1, hv2]
        have hUV_val : symSumCounterexample n ((A \ {a' k}) ∪ {b' k}) = 2 := by
          have hu1 : sumCounterexample n ((A \ {a' k}) ∪ {b' k}) = 1 := by
            rw [sumCounterexample_eq_one_iff]
            refine ⟨fun h ↦ hbkA (h (Or.inr rfl)), fun h ↦ ?_⟩
            rcases h hakA with ⟨_, hne⟩ | hkb
            · exact hne rfl
            · exact hbkA (hkb ▸ hakA)
          have hu2 : sumCounterexample n ((A \ {a' k}) ∪ {b' k})ᶜ = 1 := by
            rw [sumCounterexample_eq_one_iff]
            refine ⟨fun h ↦ hb₀A (h ?_), fun h ↦ (h ha₀A) (Or.inl ⟨ha₀A, hak0.symm⟩)⟩
            rintro (⟨hbA, _⟩ | hbb)
            · exact hb₀A hbA
            · exact hbk0.symm hbb
          simp only [symSumCounterexample_apply, hu1, hu2]
          norm_num
        rw [isModularPair_iff, hUV_val, hI, symSumCounterexample_empty, hU_val, hV_val]
        norm_num
      rw [isModularPair_iff, hI, hdec.fst_empty, add_zero] at hmod_cross
      have hmono : φ₁ ((A \ {a' k}) ∪ {b' k}) ≤ φ₁ (insert (b' k) A) :=
        hdec.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) fun x hx ↦
          hx.elim (fun hx' ↦ Set.mem_insert_of_mem _ hx'.1)
            (fun hx' ↦ hx'.symm ▸ Set.mem_insert _ _)
      have hbk_ge : 1 ≤ φ₁ {b' k} := by
        have hle := hdec.le_fst (Set.mem_univ ∅) (Set.mem_univ {b' k})
        have hv1 : sumCounterexample n {b' k} = 1 :=
          (sumCounterexample_eq_one_iff n _).mpr ⟨fun h ↦ hbkA (h rfl),
            fun h ↦ hbkA (h ha₀A ▸ ha₀A)⟩
        have hv2 : sumCounterexample n ({b' k} : Set (Fin (2 * n)))ᶜ = 0 :=
          (sumCounterexample_eq_zero_iff n _).mpr
            (Or.inr fun x hx hx_eq ↦ hbkA (hx_eq ▸ hx))
        simp only [symSumCounterexample_apply, hv1, hv2, add_zero] at hle
        exact hle
      linarith
    have hsum_le : ∑ k : Fin (n - 1), (1 - (φ₁ (insert (a' k) {a₀}) - φ₁ {a₀})) ≤
        ∑ k : Fin (n - 1), (φ₁ (insert (b' k) A) - φ₁ A) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    have hlhs : ∑ k : Fin (n - 1), (1 - (φ₁ (insert (a' k) {a₀}) - φ₁ {a₀})) =
        ((n - 1 : ℕ) : ℝ) - (φ₁ A - φ₁ {a₀}) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      linarith
    have ha₀_ge : 1 ≤ φ₁ {a₀} := by
      have hle := hdec.le_fst (Set.mem_univ ∅) (Set.mem_univ {a₀})
      rw [hval_lo Subset.rfl (Set.singleton_subset_iff.mpr ha₀A)] at hle
      exact hle
    have htop_mono : φ₁ (Set.univ \ {b₀}) ≤ φ₁ Set.univ :=
      hdec.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) (Set.subset_univ _)
    have hnat : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    linarith

end SumDecompositions

/-! ### 3. Section 5.3: Monotonic Diff-Decompositions -/

section DiffDecompositions

private lemma isSubmodularOn_ite_eq_univ {α : Type*} :
    IsSubmodularOn Set.univ
      (fun X : Set α ↦ by classical exact if X = Set.univ then (-1 : ℝ) else 0) := by
  classical
  rw [isSubmodularOn_iff]
  intro X _ Y _
  by_cases hX : X = Set.univ <;> by_cases hY : Y = Set.univ
  · simp [hX, hY]
  · simp [hX, hY]
  · simp [hX, hY]
  · have hXYi : X ∩ Y ≠ Set.univ := fun h ↦ hX (Set.eq_univ_of_univ_subset
      (h ▸ Set.inter_subset_left))
    simp only [hXYi, hX, hY, ↓reduceIte, add_zero]
    split_ifs <;> norm_num

/-- Explicit finite submodular diff-counterexample family on `Fin n`: `-1` at `Set.univ` and `0`
elsewhere. -/
noncomputable def diffCounterexample (n : ℕ) (X : Set (Fin n)) : ℝ :=
  by classical exact if X = Set.univ then -1 else 0

/-- Definitional unfolding of `diffCounterexample`. -/
theorem diffCounterexample_def (n : ℕ) (X : Set (Fin n)) :
    diffCounterexample n X = (by classical exact if X = Set.univ then -1 else 0) := by
  rfl

@[simp, grind =]
theorem diffCounterexample_eq_neg_one_iff (n : ℕ) (X : Set (Fin n)) :
    diffCounterexample n X = -1 ↔ X = Set.univ := by
  classical rw [diffCounterexample_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem diffCounterexample_eq_zero_iff (n : ℕ) (X : Set (Fin n)) :
    diffCounterexample n X = 0 ↔ X ≠ Set.univ := by
  classical rw [diffCounterexample_def]; split_ifs with h <;> simp [h]

@[simp]
theorem diffCounterexample_univ (n : ℕ) : diffCounterexample n Set.univ = -1 :=
  (diffCounterexample_eq_neg_one_iff n Set.univ).mpr rfl

/-- For `1 ≤ n`, `diffCounterexample n` vanishes at `∅`. -/
theorem diffCounterexample_empty {n : ℕ} (hn : 1 ≤ n) : diffCounterexample n ∅ = 0 := by
  rw [diffCounterexample_eq_zero_iff]
  intro h
  have : (⟨0, hn⟩ : Fin n) ∈ (∅ : Set (Fin n)) := h.symm ▸ Set.mem_univ _
  exact this

/-- `diffCounterexample n` is submodular on `Set.univ` for every `n : ℕ`. -/
theorem isSubmodularOn_diffCounterexample (n : ℕ) :
    IsSubmodularOn Set.univ (diffCounterexample n) :=
  isSubmodularOn_ite_eq_univ

/-- `diffCounterexample n` has sup-norm `1` on `Set.univ`. -/
theorem supNormOn_diffCounterexample (n : ℕ) :
    supNormOn Set.univ (diffCounterexample n) = 1 := by
  apply le_antisymm
  · refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    classical rw [diffCounterexample_def]; split_ifs <;> norm_num
  · have hv := abs_le_supNormOn (isBoundedOn_univ_of_finite (diffCounterexample n))
      (Set.mem_univ (Set.univ : Set (Fin n)))
    simpa [diffCounterexample_univ] using hv

/-- Every monotonic diff-decomposition `diffCounterexample n = φ₁ - φ₂` satisfies
`(n : ℝ) ≤ φ₂ Set.univ`. -/
theorem le_snd_univ_of_isDiffDecompOn_diffCounterexample {n : ℕ}
    {φ₁ φ₂ : Set (Fin n) → ℝ}
    (hdec : IsDiffDecompOn Set.univ (diffCounterexample n) φ₁ φ₂) :
    (n : ℝ) ≤ φ₂ Set.univ := by
  classical
  have hstep : ∀ (a : Fin n) (A : Set (Fin n)), a ∉ A →
      1 ≤ φ₂ (insert a A) - φ₂ A := fun a A haA ↦ by
    have hs := hdec.isSubmodularOn_snd (Set.mem_univ (insert a A))
      (Set.mem_univ (Set.univ \ {a}))
    have hu : (insert a A) ∪ (Set.univ \ {a}) = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ if hxa : x = a then Or.inl (Or.inl hxa) else Or.inr hxa⟩
    have hi : (insert a A) ∩ (Set.univ \ {a}) = A := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h1, hne⟩ ↦ h1.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun hxa ↦ haA (hxa ▸ hx)⟩⟩
    rw [hu, hi] at hs
    have hdU := hdec.apply (Set.mem_univ (Set.univ : Set (Fin n)))
    have hdUa := hdec.apply (Set.mem_univ (Set.univ \ {a}))
    have hm1 : φ₁ (Set.univ \ {a}) ≤ φ₁ Set.univ :=
      hdec.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) (Set.subset_univ _)
    have hne_univ : (Set.univ \ {a} : Set (Fin n)) ≠ Set.univ := fun h ↦ by
      have ha : a ∈ (Set.univ \ {a} : Set (Fin n)) := h.symm ▸ Set.mem_univ a
      exact ha.2 rfl
    rw [diffCounterexample_univ] at hdU
    rw [(diffCounterexample_eq_zero_iff n _).mpr hne_univ] at hdUa
    linarith
  have hind : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ φ₂ (S : Set (Fin n)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [hdec.snd_empty]
    | insert a S haS ih =>
      have hs := hstep a (S : Set (Fin n)) haS
      rw [Finset.coe_insert, Finset.card_insert_of_notMem haS]
      push_cast
      linarith
  simpa using hind Finset.univ

/-- For `1 ≤ n`, `(n : ℝ) - 1 ≤ diffDecompMin Set.univ (diffCounterexample n)`. -/
theorem le_diffDecompMin_diffCounterexample {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) - 1 ≤ diffDecompMin Set.univ (diffCounterexample n) :=
  le_diffDecompMin_of_forall
    (exists_isDiffDecompOn_of_finite Set.univ (diffCounterexample_empty hn))
    fun φ₁ φ₂ hdec ↦ by
      have h2 := le_snd_univ_of_isDiffDecompOn_diffCounterexample hdec
      have hd := hdec.apply (Set.mem_univ (Set.univ : Set (Fin n)))
      rw [diffCounterexample_univ] at hd
      linarith

/-- When `c < (n : ℝ)`, `diffCounterexample n` admits no `c`-bounded monotonic
diff-decomposition. -/
theorem not_exists_isCBoundedDiffDecompOn_diffCounterexample {c : ℝ} {n : ℕ} (hcn : c < (n : ℝ)) :
    ¬ ∃ φ₁ φ₂ : Set (Fin n) → ℝ,
      IsCBoundedDiffDecompOn Set.univ c (diffCounterexample n) φ₁ φ₂ := by
  rintro ⟨φ₁, φ₂, hcbd⟩
  obtain ⟨hdec, _, hb₂, _, hn₂⟩ := (isCBoundedDiffDecompOn_iff ..).mp hcbd
  have hge : (n : ℝ) ≤ φ₂ Set.univ := le_snd_univ_of_isDiffDecompOn_diffCounterexample hdec
  have habs : φ₂ Set.univ ≤ supNormOn Set.univ φ₂ :=
    (le_abs_self _).trans (abs_le_supNormOn hb₂ (Set.mem_univ Set.univ))
  rw [supNormOn_diffCounterexample n, mul_one] at hn₂
  linarith

/-- For every `c ≥ 0`, there exist a finite type `J` in `Type u` and a submodular set function
`φ : Set J → ℝ` with `φ ∅ = 0` and `supNormOn Set.univ φ = 1` that admits no `c`-bounded monotonic
diff-decomposition. -/
theorem exists_finite_submodular_no_cBoundedDiffDecomp {c : ℝ} (hc : 0 ≤ c) :
    ∃ (J : Type u) (_ : Fintype J) (φ : Set J → ℝ),
      φ ∅ = 0 ∧ IsSubmodularOn Set.univ φ ∧ supNormOn Set.univ φ = 1 ∧
        ¬ ∃ φ₁ φ₂ : Set J → ℝ, IsCBoundedDiffDecompOn Set.univ c φ φ₁ φ₂ := by
  have hc_fl : 0 ≤ Int.floor c := Int.floor_nonneg.mpr hc
  let n : ℕ := (Int.floor c).toNat + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hcn : c < (n : ℝ) := by
    have hcast : ((Int.floor c).toNat : ℤ) = Int.floor c := Int.toNat_of_nonneg hc_fl
    have hlt : c < (Int.floor c : ℝ) + 1 := Int.lt_floor_add_one c
    have hn_eq : (n : ℝ) = (Int.floor c : ℝ) + 1 := by
      dsimp [n]; exact_mod_cast congrArg (· + 1) hcast
    linarith
  let J := ULift.{u} (Fin n)
  let φ : Set J → ℝ := fun X ↦ diffCounterexample n (Equiv.ulift '' X)
  have hiso : AreSetFnIso Set.univ φ Set.univ (diffCounterexample n) :=
    ⟨Equiv.ulift, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  refine ⟨J, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · change diffCounterexample n (Equiv.ulift '' (∅ : Set J)) = 0
    simpa using diffCounterexample_empty hn
  · exact (hiso.isSubmodularOn_iff isSetAlgebra_univ).mpr (isSubmodularOn_diffCounterexample n)
  · rw [hiso.supNormOn_eq, supNormOn_diffCounterexample n]
  · rw [hiso.exists_isCBoundedDiffDecompOn_iff isSetAlgebra_univ c]
    exact not_exists_isCBoundedDiffDecompOn_diffCounterexample hcn

/-- Bounded submodular set function on `ℤ` equal to `-1` at `Set.univ` and `0` elsewhere. -/
noncomputable def intDiffCounterexample (X : Set ℤ) : ℝ :=
  by classical exact if X = Set.univ then -1 else 0

/-- Definitional unfolding of `intDiffCounterexample`. -/
theorem intDiffCounterexample_def (X : Set ℤ) :
    intDiffCounterexample X = (by classical exact if X = Set.univ then -1 else 0) := by
  rfl

@[simp, grind =]
theorem intDiffCounterexample_eq_neg_one_iff (X : Set ℤ) :
    intDiffCounterexample X = -1 ↔ X = Set.univ := by
  classical rw [intDiffCounterexample_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem intDiffCounterexample_eq_zero_iff (X : Set ℤ) :
    intDiffCounterexample X = 0 ↔ X ≠ Set.univ := by
  classical rw [intDiffCounterexample_def]; split_ifs with h <;> simp [h]

@[simp]
theorem intDiffCounterexample_empty : intDiffCounterexample ∅ = 0 := by
  rw [intDiffCounterexample_eq_zero_iff]
  intro h
  have : (0 : ℤ) ∈ (∅ : Set ℤ) := h.symm ▸ Set.mem_univ 0
  exact this

/-- `intDiffCounterexample` is bounded on `Set.univ`. -/
theorem isBoundedOn_intDiffCounterexample : IsBoundedOn Set.univ intDiffCounterexample := by
  refine ⟨1, fun X _ ↦ ?_⟩
  classical rw [intDiffCounterexample_def]; split_ifs <;> norm_num

/-- `intDiffCounterexample` has sup-norm `1` on `Set.univ`. -/
theorem supNormOn_intDiffCounterexample : supNormOn Set.univ intDiffCounterexample = 1 := by
  apply le_antisymm
  · refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    classical rw [intDiffCounterexample_def]; split_ifs <;> norm_num
  · have hv := abs_le_supNormOn isBoundedOn_intDiffCounterexample
      (Set.mem_univ (Set.univ : Set ℤ))
    have huniv : intDiffCounterexample Set.univ = -1 :=
      (intDiffCounterexample_eq_neg_one_iff Set.univ).mpr rfl
    simpa [huniv] using hv

/-- `intDiffCounterexample` is submodular on `Set.univ`. -/
theorem isSubmodularOn_intDiffCounterexample :
    IsSubmodularOn Set.univ intDiffCounterexample :=
  isSubmodularOn_ite_eq_univ

/-- For every `n ≥ 1`, there exists a finite partition `Q` of `ℤ` into `n` residue classes such
that `partitionQuotient Q intDiffCounterexample` is isomorphic to `diffCounterexample n`. -/
theorem exists_partition_areSetFnIso_diffCounterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : Finpartition (Set.univ : Set ℤ),
      AreSetFnIso Set.univ (diffCounterexample n)
        Set.univ (partitionQuotient Q intDiffCounterexample) := by
  classical
  let cls : ℤ → Fin n := fun z ↦
    ⟨(z % (n : ℤ)).toNat, by
      have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega⟩
  have hsurj : Function.Surjective cls := fun i ↦
    ⟨(i.1 : ℤ), Fin.ext (by
      dsimp [cls]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast])⟩
  let F : Fin n → Set ℤ := fun i ↦ cls ⁻¹' {i}
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ hij (hzi.symm.trans hzj)
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin n)), F i) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_biUnion (Finset.mem_univ (cls z)) rfl
  let Q : Finpartition (Set.univ : Set ℤ) := Finpartition.ofIndexed Finset.univ F hdisj hcov
  have hne : ∀ i : Fin n, F i ≠ ∅ := fun i ↦ by
    obtain ⟨z, hz⟩ := hsurj i
    exact Set.nonempty_iff_ne_empty.mp ⟨z, hz⟩
  have hmem : ∀ i : Fin n, F i ∈ Q.parts := fun i ↦
    (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mpr
      ⟨hne i, i, Finset.mem_univ i, rfl⟩
  let toQ : Fin n → Q.parts := fun i ↦ ⟨F i, hmem i⟩
  have hbij : Function.Bijective toQ := by
    refine ⟨fun i j hij ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hsurj i
      have heq : F i = F j := congrArg Subtype.val hij
      have hzj : z ∈ F j := heq ▸ hz
      exact hz.symm.trans hzj
    · obtain ⟨_, i, _, hi⟩ := (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mp p.2
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin n ≃ Q.parts := Equiv.ofBijective toQ hbij
  refine ⟨Q, e, fun _ ↦ Iff.rfl, fun B _ ↦ ?_⟩
  have hcond : partitionLift Q (e '' B) = Set.univ ↔ B = Set.univ := by
    have hu : (Set.univ : Set ℤ) = partitionLift Q Set.univ := (partitionLift_univ Q).symm
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hinj := (partitionLift_inj Q).mp (h.trans hu)
    have hpre := congrArg (Set.preimage e) hinj
    simpa [Set.preimage_image_eq B e.injective] using hpre
  rw [partitionQuotient_apply]
  by_cases hB : B = Set.univ
  · rw [(intDiffCounterexample_eq_neg_one_iff _).mpr (hcond.mpr hB), hB, diffCounterexample_univ]
  · rw [(intDiffCounterexample_eq_zero_iff _).mpr (mt hcond.mp hB),
      (diffCounterexample_eq_zero_iff n B).mpr hB]

/-- `intDiffCounterexample` does not admit any monotonic diff-decomposition on `Set.univ`. -/
theorem not_exists_isDiffDecompOn_intDiffCounterexample :
    ¬ ∃ φ₁ φ₂ : Set ℤ → ℝ, IsDiffDecompOn Set.univ intDiffCounterexample φ₁ φ₂ := by
  rintro ⟨φ₁, φ₂, hdec⟩
  have hprop : IsPropDecomposableOn
      (fun ℬ φ ↦ IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0)
      (fun ℬ φ ↦ IsSubmodularOn ℬ (-φ) ∧ MonotoneOn (-φ) ℬ ∧ (-φ) ∅ = 0)
      Set.univ intDiffCounterexample :=
    (isPropDecomposableOn_iff ..).mpr
      ⟨φ₁, -φ₂, ⟨hdec.isSubmodularOn_fst, hdec.monotoneOn_fst, hdec.fst_empty⟩,
        ⟨by simpa using hdec.isSubmodularOn_snd, by simpa using hdec.monotoneOn_snd,
          by simp [hdec.snd_empty]⟩,
        fun X hX ↦ by simp [hdec.apply hX, sub_eq_add_neg]⟩
  obtain ⟨r, hr⟩ := (isPropDecomposableOn_iff_exists_bound
    isClosedSetFnProperty_monotone_submodular_zero
    isClosedSetFnProperty_monotone_submodular_zero.neg
    isSetAlgebra_univ intDiffCounterexample).mp hprop
  have hr_fl : 0 ≤ Int.floor (max (r Set.univ) 0) :=
    Int.floor_nonneg.mpr (le_max_right (r Set.univ) 0)
  let n : ℕ := (Int.floor (max (r Set.univ) 0)).toNat + 2
  have hn : 1 ≤ n := by omega
  have hrn : r Set.univ < (n : ℝ) - 1 := by
    have hcast : ((Int.floor (max (r Set.univ) 0)).toNat : ℤ) =
        Int.floor (max (r Set.univ) 0) := Int.toNat_of_nonneg hr_fl
    have hlt : max (r Set.univ) 0 < (Int.floor (max (r Set.univ) 0) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hn_eq : (n : ℝ) = (Int.floor (max (r Set.univ) 0) : ℝ) + 2 := by
      dsimp [n]; exact_mod_cast congrArg (· + 2) hcast
    linarith [le_max_left (r Set.univ) 0]
  obtain ⟨Q, hiso⟩ := exists_partition_areSetFnIso_diffCounterexample hn
  obtain ⟨ψ₁, g₂, ⟨hs₁, hm₁, h0₁⟩, ⟨hs₂, hm₂, h0₂⟩, hsum, hb⟩ :=
    hr Q (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨e, _, hφ⟩ := (areSetFnIso_iff ..).mp hiso
  have hdec_fin : IsDiffDecompOn Set.univ (diffCounterexample n)
      (fun X ↦ ψ₁ (e '' X)) (fun X ↦ -g₂ (e '' X)) := by
    have hiso₁ : AreSetFnIso Set.univ (fun X ↦ ψ₁ (e '' X)) Set.univ ψ₁ :=
      ⟨e, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
    have hiso₂ : AreSetFnIso Set.univ (fun X ↦ -g₂ (e '' X)) Set.univ (-g₂) :=
      ⟨e, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
    refine ⟨(hiso₁.isSubmodularOn_iff isSetAlgebra_univ).mpr hs₁,
      (hiso₂.isSubmodularOn_iff isSetAlgebra_univ).mpr hs₂,
      hiso₁.monotoneOn_iff.mpr hm₁, hiso₂.monotoneOn_iff.mpr hm₂,
      by simp [h0₁], by simpa using h0₂, fun X _ ↦ ?_⟩
    rw [← hφ X (Set.mem_univ X), hsum (e '' X)]
    ring
  have hge₂ : (n : ℝ) ≤ -g₂ (e '' Set.univ) :=
    le_snd_univ_of_isDiffDecompOn_diffCounterexample hdec_fin
  have hd_univ := hdec_fin.apply (Set.mem_univ (Set.univ : Set (Fin n)))
  rw [diffCounterexample_univ] at hd_univ
  have himg_univ : e '' (Set.univ : Set (Fin n)) = Set.univ := by simp
  rw [himg_univ] at hge₂ hd_univ
  have hle₁ : ψ₁ Set.univ ≤ r Set.univ := by
    have hb_univ := hb Set.univ
    rw [partitionLift_univ] at hb_univ
    exact (le_abs_self _).trans hb_univ
  linarith

/-- There exists a bounded submodular set function in `Type u` vanishing at `∅` that admits no
monotonic diff-decomposition. -/
theorem exists_bounded_submodular_no_diffDecomp :
    ∃ (J : Type u) (ψ : Set J → ℝ), ψ ∅ = 0 ∧ IsBoundedOn Set.univ ψ ∧
      IsSubmodularOn Set.univ ψ ∧ ¬ ∃ φ₁ φ₂ : Set J → ℝ, IsDiffDecompOn Set.univ ψ φ₁ φ₂ := by
  let J := ULift.{u} ℤ
  let ψ : Set J → ℝ := fun X ↦ intDiffCounterexample (Equiv.ulift '' X)
  have hiso : AreSetFnIso Set.univ ψ Set.univ intDiffCounterexample :=
    ⟨Equiv.ulift, fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  refine ⟨J, ψ, by change intDiffCounterexample (Equiv.ulift '' (∅ : Set J)) = 0; simp,
    hiso.isBoundedOn_iff.mpr isBoundedOn_intDiffCounterexample,
    (hiso.isSubmodularOn_iff isSetAlgebra_univ).mpr isSubmodularOn_intDiffCounterexample, ?_⟩
  rw [hiso.exists_isDiffDecompOn_iff isSetAlgebra_univ]
  exact not_exists_isDiffDecompOn_intDiffCounterexample

/-- Shifted symmetrized finite submodular diff-counterexample family
`φ(X) + φ(J \ X) + 1` on `Fin n`. -/
noncomputable def symDiffCounterexample (n : ℕ) (X : Set (Fin n)) : ℝ :=
  diffCounterexample n X + diffCounterexample n Xᶜ + 1

/-- Definitional unfolding of `symDiffCounterexample`. -/
theorem symDiffCounterexample_def (n : ℕ) :
    symDiffCounterexample n = fun X ↦ diffCounterexample n X + diffCounterexample n Xᶜ + 1 := by
  rfl

@[simp, grind =]
theorem symDiffCounterexample_apply (n : ℕ) (X : Set (Fin n)) :
    symDiffCounterexample n X = diffCounterexample n X + diffCounterexample n Xᶜ + 1 := by
  rfl

/-- `symDiffCounterexample n` is symmetric under complementation. -/
theorem symDiffCounterexample_compl (n : ℕ) (X : Set (Fin n)) :
    symDiffCounterexample n Xᶜ = symDiffCounterexample n X := by
  simp [add_comm (diffCounterexample n X)]

/-- For `1 ≤ n`, `symDiffCounterexample n` vanishes at `∅`. -/
theorem symDiffCounterexample_empty {n : ℕ} (hn : 1 ≤ n) : symDiffCounterexample n ∅ = 0 := by
  rw [symDiffCounterexample_apply, diffCounterexample_empty hn, Set.compl_empty,
    diffCounterexample_univ]
  ring

/-- For `1 ≤ n`, `symDiffCounterexample n` vanishes at `Set.univ`. -/
theorem symDiffCounterexample_univ {n : ℕ} (hn : 1 ≤ n) : symDiffCounterexample n Set.univ = 0 := by
  rw [← Set.compl_empty, symDiffCounterexample_compl, symDiffCounterexample_empty hn]

/-- `symDiffCounterexample n` is submodular on `Set.univ`. -/
theorem isSubmodularOn_symDiffCounterexample (n : ℕ) :
    IsSubmodularOn Set.univ (symDiffCounterexample n) :=
  ((isSubmodularOn_diffCounterexample n).add
    (isSubmodularOn_univ_compl (isSubmodularOn_diffCounterexample n))).add_const 1

/-- For `2 ≤ n`, `symDiffCounterexample n` equals `1` on every proper nonempty subset and has
sup-norm `1`. -/
theorem supNormOn_symDiffCounterexample {n : ℕ} (hn : 2 ≤ n) :
    supNormOn Set.univ (symDiffCounterexample n) = 1 := by
  have h1 : 1 ≤ n := by omega
  apply le_antisymm
  · refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    by_cases hXe : X = ∅
    · rw [hXe, symDiffCounterexample_empty h1]; norm_num
    · by_cases hXu : X = Set.univ
      · rw [hXu, symDiffCounterexample_univ h1]; norm_num
      · have hXc : Xᶜ ≠ Set.univ := fun hc ↦ hXe (Set.compl_univ_iff.mp hc)
        rw [symDiffCounterexample_apply, (diffCounterexample_eq_zero_iff n X).mpr hXu,
          (diffCounterexample_eq_zero_iff n Xᶜ).mpr hXc]
        norm_num
  · let a₀ : Fin n := ⟨0, by omega⟩
    let a₁ : Fin n := ⟨1, by omega⟩
    have hne_u : ({a₀} : Set (Fin n)) ≠ Set.univ := fun hu ↦ by
      have : a₁ ∈ ({a₀} : Set (Fin n)) := hu.symm ▸ Set.mem_univ a₁
      have hv := congrArg Fin.val this
      dsimp [a₀, a₁] at hv; omega
    have hne_c : ({a₀} : Set (Fin n))ᶜ ≠ Set.univ := fun hc ↦
      Set.singleton_ne_empty a₀ (Set.compl_univ_iff.mp hc)
    have hv : symDiffCounterexample n {a₀} = 1 := by
      rw [symDiffCounterexample_apply, (diffCounterexample_eq_zero_iff n _).mpr hne_u,
        (diffCounterexample_eq_zero_iff n _).mpr hne_c]
      norm_num
    have habs := abs_le_supNormOn (isBoundedOn_univ_of_finite (symDiffCounterexample n))
      (Set.mem_univ ({a₀} : Set (Fin n)))
    rwa [hv, abs_one] at habs

/-- For `2 ≤ n`, every monotonic diff-decomposition `symDiffCounterexample n = φ₁ - φ₂` satisfies
`(n : ℝ) ≤ φ₁ Set.univ` and `(n : ℝ) ≤ φ₂ Set.univ`. -/
theorem le_univ_of_isDiffDecompOn_symDiffCounterexample {n : ℕ} (hn : 2 ≤ n)
    {φ₁ φ₂ : Set (Fin n) → ℝ}
    (hdec : IsDiffDecompOn Set.univ (symDiffCounterexample n) φ₁ φ₂) :
    (n : ℝ) ≤ φ₁ Set.univ ∧ (n : ℝ) ≤ φ₂ Set.univ := by
  classical
  have h1 : 1 ≤ n := by omega
  have hstep : ∀ (a : Fin n) (A : Set (Fin n)), a ∉ A →
      1 ≤ φ₂ (insert a A) - φ₂ A := fun a A haA ↦ by
    have hs := hdec.isSubmodularOn_snd (Set.mem_univ (insert a A))
      (Set.mem_univ (Set.univ \ {a}))
    have hu : (insert a A) ∪ (Set.univ \ {a}) = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ if hxa : x = a then Or.inl (Or.inl hxa) else Or.inr hxa⟩
    have hi : (insert a A) ∩ (Set.univ \ {a}) = A := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun hxa ↦ haA (hxa ▸ hx)⟩⟩
    rw [hu, hi] at hs
    have hdU := hdec.apply (Set.mem_univ (Set.univ : Set (Fin n)))
    have hdUa := hdec.apply (Set.mem_univ (Set.univ \ {a}))
    have hm1 : φ₁ (Set.univ \ {a}) ≤ φ₁ Set.univ :=
      hdec.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) (Set.subset_univ _)
    have hUa_ne_u : (Set.univ \ {a} : Set (Fin n)) ≠ Set.univ := fun h ↦ by
      have ha : a ∈ (Set.univ \ {a} : Set (Fin n)) := h.symm ▸ Set.mem_univ a
      exact ha.2 rfl
    have hUa_compl_ne_u : (Set.univ \ {a} : Set (Fin n))ᶜ ≠ Set.univ := fun hc ↦ by
      let b : Fin n := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hba : b ≠ a := by
        dsimp [b]; split_ifs with ha0 <;> intro h <;>
          (have hv := congrArg Fin.val h; dsimp at hv; omega)
      have hb_mem : b ∈ (Set.univ \ {a} : Set (Fin n)) := ⟨Set.mem_univ b, hba⟩
      exact (hc.symm ▸ Set.mem_univ b) hb_mem
    have hvUa : symDiffCounterexample n (Set.univ \ {a}) = 1 := by
      rw [symDiffCounterexample_apply, (diffCounterexample_eq_zero_iff n _).mpr hUa_ne_u,
        (diffCounterexample_eq_zero_iff n _).mpr hUa_compl_ne_u]
      norm_num
    rw [symDiffCounterexample_univ h1] at hdU
    rw [hvUa] at hdUa
    linarith
  have hind : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ φ₂ (S : Set (Fin n)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [hdec.snd_empty]
    | insert a S haS ih =>
      have hs := hstep a (S : Set (Fin n)) haS
      rw [Finset.coe_insert, Finset.card_insert_of_notMem haS]
      push_cast
      linarith
  have h2 : (n : ℝ) ≤ φ₂ Set.univ := by simpa using hind Finset.univ
  have hdU := hdec.apply (Set.mem_univ (Set.univ : Set (Fin n)))
  rw [symDiffCounterexample_univ h1] at hdU
  exact ⟨by linarith, h2⟩

/-- Counterexample to Remark 5.13 (`decomposition.tex:852–854`) at the `n = 1` boundary:
`symDiffCounterexample 1` vanishes identically on `Set (Fin 1)`, so its sup-norm is `0` (not `1`)
and the trivial monotonic diff-decomposition `(0, 0)` has `φ₁ Set.univ = 0 < 1`. -/
theorem symDiffCounterexample_one_counterexample :
    (∀ X : Set (Fin 1), symDiffCounterexample 1 X = 0) ∧
      supNormOn Set.univ (symDiffCounterexample 1) = 0 ∧
      IsDiffDecompOn Set.univ (symDiffCounterexample 1) 0 0 ∧
      (0 : Set (Fin 1) → ℝ) Set.univ < (1 : ℝ) := by
  have hzero : ∀ X : Set (Fin 1), symDiffCounterexample 1 X = 0 := fun X ↦ by
    by_cases h0 : (0 : Fin 1) ∈ X
    · have hXu : X = Set.univ := Set.eq_univ_of_forall fun x ↦ by fin_cases x; exact h0
      rw [hXu, symDiffCounterexample_univ le_rfl]
    · have hXe : X = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by fin_cases x; exact h0 hx
      rw [hXe, symDiffCounterexample_empty le_rfl]
  have hfn : symDiffCounterexample 1 = 0 := funext hzero
  refine ⟨hzero, by rw [hfn, supNormOn_zero], ?_, by simp⟩
  exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, monotoneOn_const, monotoneOn_const, rfl,
    rfl, fun X _ ↦ by rw [hzero X]; simp⟩

end DiffDecompositions

end Papers.arxiv_2406_04728

end
