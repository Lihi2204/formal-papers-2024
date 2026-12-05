module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09175.RationalLocalDegree

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Computability.AutomaticSequence

/-!
# Property B Conjecture and Algebraicity of Automatic `(Γ, π)`-Expansions

This module states the general place-completion Property B conjecture and proves that every
element of `K_v` admitting a `p`-automatic `(Γ, π)`-expansion with algebraic base `π` and
algebraic digit set `Γ` is algebraic over `K`, following Sections 1 and 3 of `arXiv:2404.09175v1`
("Expansions in completions of global function fields").

## Main declarations

* `Place.PropertyBConjecture`, `Place.propertyBConjecture_def`, and
  `Place.propertyBConjecture_iff`: statement that `(Γ, π)` has Property B in base `p` if and only
  if `π` and every element of `Γ` are algebraic over `F`, for all `π` of positive order and all
  complete residue systems `Γ` modulo `π`.
* `Place.isAlgebraicOver_of_isAutomatic_expansionSeqFrom` and
  `Place.isAlgebraicOver_of_isAutomatic_expansionSeq`: `p`-automatic `(Γ, π)`-expansions with
  algebraic `(Γ, π)` represent elements algebraic over `F`.

## Source correspondence

* `Place.PropertyBConjecture`: `arXiv:2404.09175v1`, Section 1, Conjecture 1.2
  (`\label{Property B}`).
* `Place.isAlgebraicOver_of_isAutomatic_expansionSeqFrom` and
  `Place.isAlgebraicOver_of_isAutomatic_expansionSeq`: `arXiv:2404.09175v1`, Section 3, Lemma 3.2
  (`\label{atm to alg}`).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

private lemma eq_zero_of_forall_mem_filtration_alg {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  obtain ⟨N, hN⟩ := exists_nat_gt (P.completionPlace.ord z / P.completionPlace.ord π)
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hlt : P.completionPlace.ord z < (N : ℤ) * P.completionPlace.ord π := by
    have := (Int.ediv_lt_iff_lt_mul hπ).mp hN; linarith
  omega

namespace Place

/-- At a place `P` of `F / k`, `(Γ, π)` satisfies Property B in base `p` if and only if `π`
and every element of `Γ` are algebraic over `F`, for every `π ∈ P.Completion` of positive
order and every complete residue system `Γ` modulo `π`. -/
def PropertyBConjecture {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (p : ℕ) [NeZero p] : Prop :=
  ∀ (Γ : Set P.Completion) (π : P.Completion),
    0 < P.completionPlace.ord π → IsCompleteResidueSystem P Γ π →
      (HasPropertyB P p Γ π ↔ IsAlgebraicOver P π ∧ ∀ γ ∈ Γ, IsAlgebraicOver P γ)

/-- Definitional unfolding of `Place.PropertyBConjecture`. -/
theorem propertyBConjecture_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (p : ℕ) [NeZero p] :
    PropertyBConjecture P p ↔
      ∀ (Γ : Set P.Completion) (π : P.Completion),
        0 < P.completionPlace.ord π → IsCompleteResidueSystem P Γ π →
          (HasPropertyB P p Γ π ↔ IsAlgebraicOver P π ∧ ∀ γ ∈ Γ, IsAlgebraicOver P γ) :=
  Iff.rfl

/-- Characterization of `Place.PropertyBConjecture`. -/
@[simp, grind =]
theorem propertyBConjecture_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {p : ℕ} [NeZero p] :
    PropertyBConjecture P p ↔
      ∀ (Γ : Set P.Completion) (π : P.Completion),
        0 < P.completionPlace.ord π → IsCompleteResidueSystem P Γ π →
          (HasPropertyB P p Γ π ↔ IsAlgebraicOver P π ∧ ∀ γ ∈ Γ, IsAlgebraicOver P γ) :=
  Iff.rfl

section AutomaticToAlgebraic

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] (P : Place k F)

/-- Assume `π` and all elements of `Γ` are algebraic over `F`. If `x = ∑_{n ≥ m} a_n π^n` is an
expansion of `x` with respect to `(Γ, π)` whose coefficient sequence `{a_n}_{n ≥ m}` is
`p`-automatic, then `x` is algebraic over `F`. -/
theorem isAlgebraicOver_of_isAutomatic_expansionSeqFrom {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF : IsFunctionField k F) {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hπ_alg : IsAlgebraicOver P π) (hΓ_alg : ∀ γ ∈ Γ, IsAlgebraicOver P γ)
    {x : P.Completion} {m : ℤ} {a : ℕ → P.Completion}
    (ha : IsExpansionFrom P Γ π m x a) (ha_aut : TauCeti.IsAutomatic p a) :
    IsAlgebraicOver P x := by
  classical
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hΓ_fin : Γ.Finite := hΓ.finite hF hπ
  have : Fintype Γ := hΓ_fin.fintype
  have ha_mem : ∀ n : ℕ, a n ∈ Γ :=
    ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha).1
  let ind : Γ → ℕ → k := fun γ n ↦ if a n = γ.1 then 1 else 0
  have hind_aut : ∀ γ : Γ, TauCeti.IsAutomatic p (ind γ) := fun γ ↦
    ha_aut.map fun y ↦ if y = γ.1 then (1 : k) else 0
  let f_ps : Γ → PowerSeries k := fun γ ↦ PowerSeries.mk (ind γ)
  have hf_alg : ∀ γ : Γ, IsAlgebraic k[X] (f_ps γ) := fun γ ↦ by
    rw [PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p]
    simpa [f_ps] using hind_aut γ
  let y : P.Completion := π ^ (-m) * x
  have hy_eq : y = ∑ γ : Γ, γ.1 * powerSeriesPiEmbedding P hπ (f_ps γ) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg hπ fun N ↦ ?_)
    have hyN : y - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      have hxN := ha.sub_sum_mem hπ hΓ.subset_integers N
      have hπm := P.completionPlace.mem_filtration_ord (π ^ (-m))
      rw [P.completionPlace.ord_zpow] at hπm
      have hmul := P.completionPlace.mul_mem_filtration hπm hxN
      rw [show (-m) * P.completionPlace.ord π + (m + (N : ℤ)) * P.completionPlace.ord π =
        (N : ℤ) * P.completionPlace.ord π by ring] at hmul
      convert hmul using 1; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc, mul_comm (π ^ (-m)) (a n), mul_assoc (a n), ← zpow_add₀ hπ0]
      congr 2; ring
    have hsum_id : ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
        ∑ γ : Γ, γ.1 *
          (∑ n ∈ Finset.range N, algebraMap k P.Completion (ind γ n) * π ^ n) := by
      have hterm : ∀ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
          ∑ γ : Γ, γ.1 * (algebraMap k P.Completion (ind γ n) * π ^ n) := by
        intro n _
        have huniv : ∑ γ : Γ, γ.1 * algebraMap k P.Completion (ind γ n) = a n := by
          rw [Finset.sum_eq_single ⟨a n, ha_mem n⟩]
          · simp [ind]
          · intro γ _ hne
            have hne' : a n ≠ γ.1 := fun h ↦ hne (Subtype.ext h.symm)
            simp [ind, hne']
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        conv_lhs => rw [← huniv, Finset.sum_mul, zpow_natCast]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]
    have htail : (∑ γ : Γ, γ.1 *
        (∑ n ∈ Finset.range N, algebraMap k P.Completion (ind γ n) * π ^ n)) -
        ∑ γ : Γ, γ.1 * powerSeriesPiEmbedding P hπ (f_ps γ) ∈
          P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun γ _ ↦ ?_
      rw [← mul_sub, ← neg_sub (powerSeriesPiEmbedding P hπ (f_ps γ)), mul_neg]
      refine (P.completionPlace.filtration _).neg_mem ?_
      have hspec : powerSeriesPiEmbedding P hπ (f_ps γ) -
          ∑ n ∈ Finset.range N, algebraMap k P.Completion (ind γ n) * π ^ n ∈
            P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
        let p_trunc : k[X] :=
          ∑ n ∈ Finset.range N, Polynomial.C (ind γ n) * Polynomial.X ^ n
        let tail_γ : PowerSeries k := PowerSeries.mk fun r ↦ ind γ (N + r)
        have hf_split : f_ps γ = (p_trunc : PowerSeries k) + PowerSeries.X ^ N * tail_γ := by
          ext d
          rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul']
          dsimp only [f_ps, p_trunc, tail_γ]
          have hcoeff_sum :
              (∑ n ∈ Finset.range N, Polynomial.C (ind γ n) * Polynomial.X ^ n).coeff d =
                ∑ n ∈ Finset.range N, (Polynomial.C (ind γ n) * Polynomial.X ^ n).coeff d := by
            induction Finset.range N using Finset.induction_on with
            | empty => simp
            | @insert u s hu ih =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu, Polynomial.coeff_add, ih]
          rw [PowerSeries.coeff_mk, hcoeff_sum]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          split_ifs with hNd
          · have hlt : ¬ d < N := not_lt.mpr hNd
            rw [Finset.sum_eq_zero fun n hn ↦
                ite_eq_right (by have := Finset.mem_range.mp hn; omega),
              zero_add, PowerSeries.coeff_mk, Nat.add_sub_cancel' hNd]
          · have hlt : d < N := not_le.mp hNd
            rw [Finset.sum_eq_single d (fun n _ hnd ↦ ite_eq_right hnd.symm)
              (fun hdmem ↦ (hdmem (Finset.mem_range.mpr hlt)).elim), ite_eq_left rfl, add_zero]
        have hp_eval : powerSeriesPiEmbedding P hπ (p_trunc : PowerSeries k) =
            ∑ n ∈ Finset.range N, algebraMap k P.Completion (ind γ n) * π ^ n := by
          rw [powerSeriesPiEmbedding_coe_polynomial, Polynomial.aeval_def]
          dsimp only [p_trunc]
          induction Finset.range N using Finset.induction_on with
          | empty => simp
          | @insert m s hm ih =>
            rw [Finset.sum_insert hm, Finset.sum_insert hm, Polynomial.eval₂_add, ih,
              Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        rw [hf_split, map_add, map_mul, map_pow, powerSeriesPiEmbedding_X, hp_eval,
          add_sub_cancel_left, mul_comm]
        have hpow_f : π ^ N ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
          rw [← zpow_natCast]
          simpa [P.completionPlace.ord_zpow] using
            P.completionPlace.mem_filtration_ord (π ^ (N : ℤ))
        have hmul_f := P.completionPlace.mul_mem_filtration hpow_f
          (P.completionPlace.mem_filtration_zero_iff.mpr
            (powerSeriesPiEmbedding_mem_integers P hπ tail_γ))
        rw [add_zero] at hmul_f
        rwa [mul_comm (P.completionPlace.ord π) (N : ℤ)]
      have hmul := P.completionPlace.mul_mem_filtration
        (P.completionPlace.mem_filtration_zero_iff.mpr (hΓ.subset_integers γ.2)) hspec
      rwa [zero_add] at hmul
    have hcomb : y - ∑ γ : Γ, γ.1 * powerSeriesPiEmbedding P hπ (f_ps γ) =
        (y - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ)) +
          ((∑ γ : Γ, γ.1 *
            (∑ n ∈ Finset.range N, algebraMap k P.Completion (ind γ n) * π ^ n)) -
            ∑ γ : Γ, γ.1 * powerSeriesPiEmbedding P hπ (f_ps γ)) := by
      rw [← hsum_id]; ring
    rw [hcomb]; exact (P.completionPlace.filtration _).add_mem hyN htail
  have hy_alg : IsAlgebraicOver P y := by
    rw [hy_eq]
    refine Finset.induction_on Finset.univ (isAlgebraicOver_zero P) fun γ _ hγ ih ↦ ?_
    rw [Finset.sum_insert hγ]
    exact ((hΓ_alg γ.1 γ.2).mul
      (isAlgebraicOver_powerSeriesPiEmbedding_of_isAlgebraic P hπ hπ_alg (hf_alg γ))).add ih
  have hx_eq : x = π ^ m * y := by
    dsimp only [y]; rw [← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
  rw [hx_eq]; exact (hπ_alg.zpow m).mul hy_alg

/-- Assume `π` and all elements of `Γ` are algebraic over `F`. If `x ∈ P.Completion` has a
`p`-automatic canonical `(Γ, π)`-expansion, then `x` is algebraic over `F`. -/
theorem isAlgebraicOver_of_isAutomatic_expansionSeq {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF : IsFunctionField k F) {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hπ_alg : IsAlgebraicOver P π) (hΓ_alg : ∀ γ ∈ Γ, IsAlgebraicOver P γ)
    {x : P.Completion} (ha_aut : TauCeti.IsAutomatic p (expansionSeq P Γ π x)) :
    IsAlgebraicOver P x :=
  isAlgebraicOver_of_isAutomatic_expansionSeqFrom P hF hπ hΓ hπ_alg hΓ_alg
    (isExpansionFrom_expansionSeq hπ hΓ x) ha_aut

end AutomaticToAlgebraic

end Place

end Papers.arxiv_2404_09175
