module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2410_00221.StateProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Distinct-Index Sums and Small-Support Compression for Identity States

This module formalizes distinct-index summation formulas and small-support draw lifting for
evaluating identity-state dissimilarities, multiplicity matrices, and probabilities across
arbitrary object counts $I \ge M_0$ in Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg,
*Combinatorics of a dissimilarity measure for pairs of draws from discrete probability vectors on
finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.distinctTupleSum`, `Papers.arxiv_2410_00221.distinctSum1`
  through `Papers.arxiv_2410_00221.distinctSum6`,
  `Papers.arxiv_2410_00221.tupleMonomial`,
  `Papers.arxiv_2410_00221.eval_identityStateProb_compressed`: distinct-index summation
  helpers and evaluation formulas for `initialEmbeddingSum` and `identityStateProb` on
  column-compressed pairs of draws.
* `Papers.arxiv_2410_00221.liftDraw`, `Papers.arxiv_2410_00221.liftDrawPair`,
  `Papers.arxiv_2410_00221.dissimilarity_liftDraw`,
  `Papers.arxiv_2410_00221.toMultiplicityMatrix_liftDraw_entry`,
  `Papers.arxiv_2410_00221.statePrefactorNum`,
  `Papers.arxiv_2410_00221.statePrefactorDen`,
  `Papers.arxiv_2410_00221.eval_identityStateProb_liftDraw`,
  `Papers.arxiv_2410_00221.eval_identityStateProb_liftDraw_symm`: lifting small-support
  ordered draws on `Fin M₀` to `UnorderedDraw I K` for all $I \ge M_0$.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section 3.4 (eqs. (9)–(10) and distinct-index sums $\sum_{i_1 \ne \dots \ne i_N}^I$,
    lines 413–431)
  * Tables `\label{tab:3prob-combs-k2}` and `\label{tab:4prob-combs-k3}` (stabilized state
    representatives and probability formulas for $I \ge 2K$, lines 265–327)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2410_00221

/-! ### 1. Distinct-Index Sums and Compressed Probability Evaluation -/

section DistinctSums

/-- Sum over all injective $N$-tuples $\iota : \mathrm{Fin}\,N \hookrightarrow \mathrm{Fin}\,I$. -/
noncomputable def distinctTupleSum {I N : ℕ} (f : (Fin N → Fin I) → ℝ) : ℝ :=
  ∑ ι : Fin N ↪ Fin I, f ι

/-- Sum over all single indices $i_1 \in \mathrm{Fin}\,I$. -/
noncomputable def distinctSum1 {I : ℕ} (f : Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, f i₁

/-- Sum over all ordered pairs $(i_1, i_2) \in (\mathrm{Fin}\,I)^2$ with $i_1 \ne i_2$. -/
noncomputable def distinctSum2 {I : ℕ} (f : Fin I → Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), f i₁ i₂

/-- Sum over all pairwise distinct triples $(i_1, i_2, i_3) \in (\mathrm{Fin}\,I)^3$. -/
noncomputable def distinctSum3 {I : ℕ} (f : Fin I → Fin I → Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂), f i₁ i₂ i₃

/-- Sum over all pairwise distinct $4$-tuples $(i_1, i_2, i_3, i_4) \in (\mathrm{Fin}\,I)^4$. -/
noncomputable def distinctSum4 {I : ℕ} (f : Fin I → Fin I → Fin I → Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
      ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃), f i₁ i₂ i₃ i₄

/-- Unfolding lemma for `distinctSum4`. -/
theorem distinctSum4_def {I : ℕ} (f : Fin I → Fin I → Fin I → Fin I → ℝ) :
    distinctSum4 f =
      ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
          ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
            f i₁ i₂ i₃ i₄ :=
  rfl

/-- Sum over all pairwise distinct $5$-tuples
$(i_1, i_2, i_3, i_4, i_5) \in (\mathrm{Fin}\,I)^5$. -/
noncomputable def distinctSum5 {I : ℕ}
    (f : Fin I → Fin I → Fin I → Fin I → Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
      ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
        ∑ i₅ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄),
          f i₁ i₂ i₃ i₄ i₅

/-- Unfolding lemma for `distinctSum5`. -/
theorem distinctSum5_def {I : ℕ}
    (f : Fin I → Fin I → Fin I → Fin I → Fin I → ℝ) :
    distinctSum5 f =
      ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
          ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
            ∑ i₅ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄),
              f i₁ i₂ i₃ i₄ i₅ :=
  rfl

/-- Sum over all pairwise distinct $6$-tuples
$(i_1, i_2, i_3, i_4, i_5, i_6) \in (\mathrm{Fin}\,I)^6$. -/
noncomputable def distinctSum6 {I : ℕ}
    (f : Fin I → Fin I → Fin I → Fin I → Fin I → Fin I → ℝ) : ℝ :=
  ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
      ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
        ∑ i₅ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄),
          ∑ i₆ ∈ Finset.univ.filter
            (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄ ∧ x ≠ i₅),
            f i₁ i₂ i₃ i₄ i₅ i₆

private def embInZeroEquiv {I : ℕ} (S : Finset (Fin I)) :
    { ι : Fin 0 → Fin I // Function.Injective ι ∧ ∀ j : Fin 0, ι j ∈ S } ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Matrix.vecEmpty, fun j => j.elim0, fun j => j.elim0⟩
  left_inv _ := Subtype.ext (funext fun j => j.elim0)
  right_inv _ := rfl

private def embInSuccEquiv {I N : ℕ} (S : Finset (Fin I)) :
    { ι : Fin (N + 1) → Fin I // Function.Injective ι ∧ ∀ j : Fin (N + 1), ι j ∈ S } ≃
      Σ x : S, { ι : Fin N → Fin I //
        Function.Injective ι ∧ ∀ j : Fin N, ι j ∈ S.filter (· ≠ x.1) } where
  toFun ι :=
    ⟨⟨ι.1 0, ι.2.2 0⟩,
      ⟨ι.1 ∘ Fin.succ,
       fun _ _ h => Fin.succ_injective _ (ι.2.1 h),
       fun j => Finset.mem_filter.mpr
         ⟨ι.2.2 j.succ, fun h => absurd (ι.2.1 h) (Fin.succ_ne_zero j)⟩⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1,
      ⟨by
        intro j₁ j₂ h
        refine Fin.cases (fun j₂ => ?_) (fun k₁ j₂ => ?_) j₁ j₂ h
        · refine Fin.cases (fun _ => rfl) (fun k₂ h => ?_) j₂
          exact absurd h.symm (Finset.mem_filter.mp (p.2.2.2 k₂)).2
        · refine Fin.cases (fun h => ?_) (fun k₂ h => ?_) j₂
          · exact absurd h (Finset.mem_filter.mp (p.2.2.2 k₁)).2
          · exact congrArg Fin.succ (p.2.2.1 h),
       Fin.cases p.1.2 fun j => (Finset.mem_filter.mp (p.2.2.2 j)).1⟩⟩
  left_inv _ := Subtype.ext (funext (Fin.cases rfl fun _ => rfl))
  right_inv | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl

private lemma sum_embIn_zero {I : ℕ} (S : Finset (Fin I)) (F : (Fin 0 → Fin I) → ℝ) :
    (∑ ι : { ι : Fin 0 → Fin I //
        Function.Injective ι ∧ ∀ j : Fin 0, ι j ∈ S }, F ι.1) = F Matrix.vecEmpty := by
  rw [Fintype.sum_equiv (embInZeroEquiv S) (fun ι => F ι.1) (fun _ => F Matrix.vecEmpty)
    (fun ι => congrArg F (funext fun j => j.elim0))]
  simp

private lemma sum_embIn_succ {I N : ℕ} (S : Finset (Fin I)) (F : (Fin (N + 1) → Fin I) → ℝ) :
    (∑ ι : { ι : Fin (N + 1) → Fin I //
        Function.Injective ι ∧ ∀ j : Fin (N + 1), ι j ∈ S }, F ι.1) =
      ∑ x ∈ S, ∑ ι : { ι : Fin N → Fin I //
        Function.Injective ι ∧ ∀ j : Fin N, ι j ∈ S.filter (· ≠ x) },
          F (Fin.cons x ι.1) := by
  rw [Fintype.sum_equiv (embInSuccEquiv S) (fun ι => F ι.1)
    (fun p => F (Fin.cons p.1.1 p.2.1)) (fun _ =>
      congrArg F (funext (Fin.cases rfl fun _ => rfl)).symm),
    Fintype.sum_sigma]
  exact Finset.sum_coe_sort S fun x =>
    ∑ ι : { ι : Fin N → Fin I //
      Function.Injective ι ∧ ∀ j : Fin N, ι j ∈ S.filter (· ≠ x) }, F (Fin.cons x ι.1)

private lemma distinctTupleSum_eq_embIn {I N : ℕ} (f : (Fin N → Fin I) → ℝ) :
    distinctTupleSum f =
      ∑ ι : { ι : Fin N → Fin I //
        Function.Injective ι ∧ ∀ j : Fin N, ι j ∈ (Finset.univ : Finset (Fin I)) }, f ι.1 :=
  Fintype.sum_equiv
    { toFun := fun ι => ⟨ι.1, ι.2, fun _ => Finset.mem_univ _⟩
      invFun := fun ι => ⟨ι.1, ι.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    _ _ fun _ => rfl

/-- Evaluation of `distinctTupleSum` for $N = 1$ as `distinctSum1`. -/
theorem distinctTupleSum_fin1 {I : ℕ} (f : (Fin 1 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum1 fun i₁ => f ![i₁] := by
  rw [distinctTupleSum_eq_embIn, sum_embIn_succ]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [sum_embIn_zero _ (fun v => f (Fin.cons i₁ v))]
  rfl

/-- Evaluation of `distinctTupleSum` for $N = 2$ as `distinctSum2`. -/
theorem distinctTupleSum_fin2 {I : ℕ} (f : (Fin 2 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum2 fun i₁ i₂ => f ![i₁, i₂] := by
  rw [distinctTupleSum_eq_embIn, sum_embIn_succ]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [sum_embIn_succ _ (fun v => f (Fin.cons i₁ v))]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [sum_embIn_zero _ (fun v => f (Fin.cons i₁ (Fin.cons i₂ v)))]
  rfl

private lemma sum_embIn_filter {I N : ℕ} {S : Finset (Fin I)}
    (S' : Fin I → Finset (Fin I)) (hS : ∀ x, S.filter (· ≠ x) = S' x)
    (F : (Fin (N + 1) → Fin I) → ℝ) :
    (∑ ι : { ι : Fin (N + 1) → Fin I //
        Function.Injective ι ∧ ∀ j : Fin (N + 1), ι j ∈ S }, F ι.1) =
      ∑ x ∈ S, ∑ ι : { ι : Fin N → Fin I //
        Function.Injective ι ∧ ∀ j : Fin N, ι j ∈ S' x },
          F (Fin.cons x ι.1) := by
  rw [sum_embIn_succ]
  exact Finset.sum_congr rfl fun x _ => by rw [hS x]

private lemma distinctTupleSum_step3 {I N : ℕ} (f : (Fin (N + 3) → Fin I) → ℝ) :
    distinctTupleSum f =
      ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
          ∑ ι : { ι : Fin N → Fin I // Function.Injective ι ∧ ∀ j : Fin N,
            ι j ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃) },
            f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ ι.1))) := by
  rw [distinctTupleSum_eq_embIn, sum_embIn_succ]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [sum_embIn_filter
    (fun i₂ => Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂))
    (fun _ => by ext y; simp)
    (fun v => f (Fin.cons i₁ v))]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [sum_embIn_filter
    (fun i₃ => Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃))
    (fun _ => by ext y; simp [and_assoc])
    (fun v => f (Fin.cons i₁ (Fin.cons i₂ v)))]

private lemma distinctTupleSum_step5 {I N : ℕ} (f : (Fin (N + 5) → Fin I) → ℝ) :
    distinctTupleSum f =
      ∑ i₁ : Fin I, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
          ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
            ∑ i₅ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄),
              ∑ ι : { ι : Fin N → Fin I // Function.Injective ι ∧ ∀ j : Fin N,
                ι j ∈ Finset.univ.filter
                  (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄ ∧ x ≠ i₅) },
                f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ (Fin.cons i₅ ι.1))))) := by
  rw [distinctTupleSum_step3]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => ?_
  rw [sum_embIn_filter
    (fun i₄ => Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄))
    (fun _ => by ext y; simp [and_assoc])
    (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ v))))]
  refine Finset.sum_congr rfl fun i₄ _ => ?_
  rw [sum_embIn_filter
    (fun i₅ => Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄ ∧ x ≠ i₅))
    (fun _ => by ext y; simp [and_assoc])
    (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ v)))))]

/-- Evaluation of `distinctTupleSum` for $N = 3$ as `distinctSum3`. -/
theorem distinctTupleSum_fin3 {I : ℕ} (f : (Fin 3 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum3 fun i₁ i₂ i₃ => f ![i₁, i₂, i₃] := by
  rw [distinctTupleSum_step3]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ =>
      sum_embIn_zero _ (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ v))))

/-- Evaluation of `distinctTupleSum` for $N = 4$ as `distinctSum4`. -/
theorem distinctTupleSum_fin4 {I : ℕ} (f : (Fin 4 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum4 fun i₁ i₂ i₃ i₄ => f ![i₁, i₂, i₃, i₄] := by
  rw [distinctTupleSum_step3]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => ?_
  rw [sum_embIn_filter
    (fun i₄ => Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄))
    (fun _ => by ext y; simp [and_assoc])
    (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ v))))]
  exact Finset.sum_congr rfl fun i₄ _ =>
    sum_embIn_zero _ (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ v)))))

/-- Evaluation of `distinctTupleSum` for $N = 5$ as `distinctSum5`. -/
theorem distinctTupleSum_fin5 {I : ℕ} (f : (Fin 5 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum5 fun i₁ i₂ i₃ i₄ i₅ => f ![i₁, i₂, i₃, i₄, i₅] := by
  rw [distinctTupleSum_step5]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
      Finset.sum_congr rfl fun i₅ _ =>
        sum_embIn_zero _ (fun v =>
          f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ (Fin.cons i₅ v))))))

/-- Evaluation of `distinctTupleSum` for $N = 6$ as `distinctSum6`. -/
theorem distinctTupleSum_fin6 {I : ℕ} (f : (Fin 6 → Fin I) → ℝ) :
    distinctTupleSum f = distinctSum6 fun i₁ i₂ i₃ i₄ i₅ i₆ => f ![i₁, i₂, i₃, i₄, i₅, i₆] := by
  rw [distinctTupleSum_step5]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
      Finset.sum_congr rfl fun i₅ _ => ?_
  rw [sum_embIn_filter
    (fun i₆ => Finset.univ.filter
      (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄ ∧ x ≠ i₅ ∧ x ≠ i₆))
    (fun _ => by ext y; simp [and_assoc])
    (fun v => f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ (Fin.cons i₅ v))))))]
  exact Finset.sum_congr rfl fun i₆ _ =>
    sum_embIn_zero _ (fun v =>
      f (Fin.cons i₁ (Fin.cons i₂ (Fin.cons i₃ (Fin.cons i₄ (Fin.cons i₅ (Fin.cons i₆ v)))))))

/-- Monomial $\prod_{j < N} p(\iota(j))^{a_j} q(\iota(j))^{b_j}$ evaluated along an
index tuple $\iota : \mathrm{Fin}\,N \to \mathrm{Fin}\,I$. -/
noncomputable def tupleMonomial {I N : ℕ} (p q : Fin I → ℝ) (a b : Fin N → ℕ)
    (ι : Fin N → Fin I) : ℝ :=
  ∏ j : Fin N, p (ι j) ^ a j * q (ι j) ^ b j

/-- Unfolding lemma for `tupleMonomial`. -/
theorem tupleMonomial_apply {I N : ℕ} (p q : Fin I → ℝ) (a b : Fin N → ℕ)
    (ι : Fin N → Fin I) :
    tupleMonomial p q a b ι = ∏ j : Fin N, p (ι j) ^ a j * q (ι j) ^ b j :=
  rfl

/-- Express `initialEmbeddingSum p q g₁ g₂` as a `distinctTupleSum` of paired monomials. -/
theorem initialEmbeddingSum_eq_distinctTupleSum {I K : ℕ} (p q : Fin I → ℝ)
    (g₁ g₂ : CountVector I K) :
    let N := nonzeroColCount (g₁, g₂)
    let a : Fin N → ℕ :=
      fun j => g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    let b : Fin N → ℕ :=
      fun j => g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    initialEmbeddingSum p q g₁ g₂ =
      distinctTupleSum fun ι : Fin N → Fin I =>
        tupleMonomial p q a b ι + tupleMonomial p q b a ι :=
  rfl

/-- Reindexing `distinctTupleSum` by a permutation $\pi \in S_N$ leaves the sum unchanged. -/
theorem distinctTupleSum_perm {I N : ℕ} (π : Equiv.Perm (Fin N))
    (f : (Fin N → Fin I) → ℝ) :
    distinctTupleSum (fun ι => f (ι ∘ π)) = distinctTupleSum f :=
  Fintype.sum_equiv (Equiv.embeddingCongr π.symm (Equiv.refl (Fin I)))
    (fun ι : Fin N ↪ Fin I => f (ι ∘ π)) (fun ι : Fin N ↪ Fin I => f ι) fun _ => by
      congr 1

private lemma tupleMonomial_comp_perm {I N : ℕ} (p q : Fin I → ℝ) (a b c d : Fin N → ℕ)
    (π : Equiv.Perm (Fin N)) (h₁ : ∀ j, c j = a (π j)) (h₂ : ∀ j, d j = b (π j))
    (ι : Fin N → Fin I) :
    tupleMonomial p q c d ι = tupleMonomial p q a b (ι ∘ π.symm) := by
  simp only [tupleMonomial, h₁, h₂]
  exact Fintype.prod_equiv π
    (fun j => p (ι j) ^ a (π j) * q (ι j) ^ b (π j))
    (fun k => p (ι (π.symm k)) ^ a k * q (ι (π.symm k)) ^ b k) fun j => by simp

/-- When a permutation $\pi \in S_N$ swaps the initial $N$ columns of $\mathbf{g}_1$ and
$\mathbf{g}_2$, `initialEmbeddingSum p q g₁ g₂` simplifies to twice a single `distinctTupleSum`.
-/
theorem initialEmbeddingSum_eq_two_mul_of_perm {I K : ℕ} (p q : Fin I → ℝ)
    (g₁ g₂ : CountVector I K)
    (π : Equiv.Perm (Fin (nonzeroColCount (g₁, g₂))))
    (h₁ : ∀ j : Fin (nonzeroColCount (g₁, g₂)),
      g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ =
        g₁.count ⟨(π j).val, Nat.lt_of_lt_of_le (π j).isLt (nonzeroColCount_le _)⟩)
    (h₂ : ∀ j : Fin (nonzeroColCount (g₁, g₂)),
      g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ =
        g₂.count ⟨(π j).val, Nat.lt_of_lt_of_le (π j).isLt (nonzeroColCount_le _)⟩) :
    let N := nonzeroColCount (g₁, g₂)
    let a : Fin N → ℕ :=
      fun j => g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    let b : Fin N → ℕ :=
      fun j => g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    initialEmbeddingSum p q g₁ g₂ = 2 * distinctTupleSum (tupleMonomial p q a b) := by
  intro N a b
  rw [initialEmbeddingSum_eq_distinctTupleSum]
  simp_rw [distinctTupleSum, Finset.sum_add_distrib]
  have hswap :
      (∑ ι : Fin N ↪ Fin I, tupleMonomial p q b a ι) =
        ∑ ι : Fin N ↪ Fin I, tupleMonomial p q a b ι := by
    calc
      (∑ ι : Fin N ↪ Fin I, tupleMonomial p q b a ι)
        = ∑ ι : Fin N ↪ Fin I, tupleMonomial p q a b (ι ∘ π.symm) :=
            Finset.sum_congr rfl fun ι _ => tupleMonomial_comp_perm p q a b b a π h₁ h₂ ι
      _ = ∑ ι : Fin N ↪ Fin I, tupleMonomial p q a b ι :=
            distinctTupleSum_perm π.symm (tupleMonomial p q a b)
  rw [hswap, two_mul]

/-- General evaluation formula for `identityStateProb` on a column-compressed pair of
unordered draws $(G_1, G_2)$ whose nonzero columns occupy the initial $N$ coordinates. -/
theorem eval_identityStateProb_compressed {I K : ℕ} (p q : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    let N := nonzeroColCount (g₁, g₂)
    let a : Fin N → ℕ :=
      fun j => g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    let b : Fin N → ℕ :=
      fun j => g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      (1 / ((1 + if (toMultiplicityMatrix (g₁, g₂)).transpose = toMultiplicityMatrix (g₁, g₂)
          then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        distinctTupleSum fun ι : Fin N → Fin I =>
          tupleMonomial p q a b ι + tupleMonomial p q b a ι :=
  identityStateProb_eq p q G₁ G₂ hfirst

end DistinctSums

/-! ### 2. Lifting Small-Support Draws to Arbitrary $I \ge M_0$ -/

section SmallSupportLift

/-- Lift an ordered draw on `Fin M₀` to an unordered draw on `Fin I` when $M_0 \le I$. -/
def liftDraw {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K) : UnorderedDraw I K :=
  toUnorderedDraw ⟨fun k => Fin.castLE hI (X k)⟩

/-- Lift a pair of ordered draws on `Fin M₀` to a pair of unordered draws on `Fin I`. -/
def liftDrawPair {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (P : OrderedDraw M₀ K × OrderedDraw M₀ K) : UnorderedDraw I K × UnorderedDraw I K :=
  (liftDraw hI P.1, liftDraw hI P.2)

/-- Unfolding lemma for `liftDrawPair`. -/
theorem liftDrawPair_apply {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (P : OrderedDraw M₀ K × OrderedDraw M₀ K) :
    liftDrawPair hI P = (liftDraw hI P.1, liftDraw hI P.2) :=
  rfl

private lemma countVec_liftDraw_lt {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K)
    {i : Fin I} (hi : i.val < M₀) :
    (countVec (liftDraw hI X)).count i = (orderedDrawCount X).count ⟨i.val, hi⟩ := by
  rw [liftDraw, countVec_toUnorderedDraw, orderedDrawCount_apply, orderedDrawCount_apply,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun k => by simp [Fin.ext_iff])

private lemma countVec_liftDraw_ge {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K)
    {i : Fin I} (hi : ¬ i.val < M₀) :
    (countVec (liftDraw hI X)).count i = 0 := by
  rw [liftDraw, countVec_toUnorderedDraw, orderedDrawCount_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro k _ hk
  have hlt : (X k).val < M₀ := (X k).isLt
  have heq : (X k).val = i.val := congrArg Fin.val hk
  omega

/-- Dissimilarity is preserved under lifting ordered draws from `Fin M₀` to `Fin I`. -/
theorem dissimilarity_liftDraw {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (X₁ X₂ : OrderedDraw M₀ K) :
    dissimilarity (liftDraw hI X₁) (liftDraw hI X₂) =
      dissimilarity (toUnorderedDraw X₁) (toUnorderedDraw X₂) := by
  simp only [liftDraw, dissimilarity_toUnorderedDraw, dissimilarityOrd_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.ext_iff]

private def finSplitEquiv {M₀ I : ℕ} (hI : M₀ ≤ I) :
    Fin M₀ ⊕ Fin (I - M₀) ≃ Fin I :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))

private lemma finSplitEquiv_inl_val {M₀ I : ℕ} (hI : M₀ ≤ I) (j : Fin M₀) :
    (finSplitEquiv hI (Sum.inl j)).val = j.val := by
  simp [finSplitEquiv]

private lemma finSplitEquiv_inr_val {M₀ I : ℕ} (hI : M₀ ≤ I) (j : Fin (I - M₀)) :
    (finSplitEquiv hI (Sum.inr j)).val = M₀ + j.val := by
  simp [finSplitEquiv]

private lemma countVec_liftDraw_inl {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K)
    (j : Fin M₀) :
    (countVec (liftDraw hI X)).count (finSplitEquiv hI (Sum.inl j)) =
      (orderedDrawCount X).count j :=
  countVec_liftDraw_lt hI X (by rw [finSplitEquiv_inl_val]; exact j.isLt)

private lemma countVec_liftDraw_inr {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K)
    (j : Fin (I - M₀)) :
    (countVec (liftDraw hI X)).count (finSplitEquiv hI (Sum.inr j)) = 0 :=
  countVec_liftDraw_ge hI X (by rw [finSplitEquiv_inr_val]; omega)

private lemma multinomial_liftDraw {M₀ I K : ℕ} (hI : M₀ ≤ I) (X : OrderedDraw M₀ K) :
    Nat.multinomial Finset.univ (countVec (liftDraw hI X)).count =
      Nat.multinomial Finset.univ (orderedDrawCount X).count := by
  have h1 := Nat.multinomial_spec Finset.univ (countVec (liftDraw hI X)).count
  have h2 := Nat.multinomial_spec Finset.univ (orderedDrawCount X).count
  have hprod :
      (∏ i : Fin I, ((countVec (liftDraw hI X)).count i)!) =
        ∏ j : Fin M₀, ((orderedDrawCount X).count j)! := by
    rw [← Fintype.prod_equiv (finSplitEquiv hI)
      (fun s => ((countVec (liftDraw hI X)).count (finSplitEquiv hI s))!)
      (fun i => ((countVec (liftDraw hI X)).count i)!) (fun _ => rfl),
      Fintype.prod_sum_type]
    have hleft :
        (∏ j : Fin M₀, ((countVec (liftDraw hI X)).count (finSplitEquiv hI (Sum.inl j)))!) =
          ∏ j : Fin M₀, ((orderedDrawCount X).count j)! :=
      Finset.prod_congr rfl fun j _ => by rw [countVec_liftDraw_inl]
    have hright :
        (∏ j : Fin (I - M₀),
          ((countVec (liftDraw hI X)).count (finSplitEquiv hI (Sum.inr j)))!) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [countVec_liftDraw_inr, Nat.factorial_zero]
    rw [hleft, hright, mul_one]
  have hsum :
      (∑ i : Fin I, (countVec (liftDraw hI X)).count i) =
        ∑ j : Fin M₀, (orderedDrawCount X).count j := by
    rw [(countVec (liftDraw hI X)).sum_eq, (orderedDrawCount X).sum_eq]
  rw [hprod, hsum, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ => Nat.factorial_pos _) h1

/-- Multiplicity matrix entries of a lifted pair `(liftDraw hI X₁, liftDraw hI X₂)`: every entry
other than `(0, 0)` agrees with the `Fin M₀` multiplicity matrix, while `(0, 0)` adds `I - M₀`.
-/
theorem toMultiplicityMatrix_liftDraw_entry {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (X₁ X₂ : OrderedDraw M₀ K) (a b : Fin (K + 1)) :
    (toMultiplicityMatrix (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂))).entry a b =
      (toMultiplicityMatrix (orderedDrawCount X₁, orderedDrawCount X₂)).entry a b +
        if a = 0 ∧ b = 0 then I - M₀ else 0 := by
  classical
  let g₁ := countVec (liftDraw hI X₁)
  let g₂ := countVec (liftDraw hI X₂)
  let e := finSplitEquiv hI
  let P : Fin I → Prop := fun i => g₁.count i = a.val ∧ g₂.count i = b.val
  let eDom : { i : Fin I // P i } ≃ { x : Fin M₀ ⊕ Fin (I - M₀) // P (e x) } :=
    { toFun := fun ⟨i, hi⟩ => ⟨e.symm i, by simpa [P] using hi⟩
      invFun := fun ⟨x, hx⟩ => ⟨e x, hx⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (e.symm_apply_apply _) }
  let eSub : { x : Fin M₀ ⊕ Fin (I - M₀) // P (e x) } ≃
      { j : Fin M₀ // P (e (Sum.inl j)) } ⊕ { j : Fin (I - M₀) // P (e (Sum.inr j)) } :=
    { toFun := fun
        | ⟨Sum.inl j, hj⟩ => Sum.inl ⟨j, hj⟩
        | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, hj⟩
      invFun := fun
        | Sum.inl ⟨j, hj⟩ => ⟨Sum.inl j, hj⟩
        | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun
        | Sum.inl ⟨_, _⟩ => rfl
        | Sum.inr ⟨_, _⟩ => rfl }
  rw [toMultiplicityMatrix_entry, ← Fintype.card_subtype, Fintype.card_congr eDom,
    Fintype.card_congr eSub, Fintype.card_sum]
  congr 1
  · rw [toMultiplicityMatrix_entry, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
      simp only [P, g₁, g₂, e, countVec_liftDraw_inl])
  · have hiff : ∀ j : Fin (I - M₀), P (e (Sum.inr j)) ↔ (a = 0 ∧ b = 0) := fun j => by
      simp only [P, g₁, g₂, e, countVec_liftDraw_inr, Fin.ext_iff, Fin.val_zero]
      tauto
    split_ifs with hab
    · exact (Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun j => ⟨j, (hiff j).mpr hab⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans (Fintype.card_fin (I - M₀))
    · have hemp : IsEmpty { j : Fin (I - M₀) // P (e (Sum.inr j)) } :=
        ⟨fun ⟨j, hj⟩ => hab ((hiff j).mp hj)⟩
      exact Fintype.card_eq_zero

private lemma toMultiplicityMatrix_liftDraw_transpose_eq {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (X₁ X₂ : OrderedDraw M₀ K) :
    (toMultiplicityMatrix (countVec (liftDraw hI X₁),
      countVec (liftDraw hI X₂))).transpose =
      toMultiplicityMatrix (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂)) ↔
    (toMultiplicityMatrix (orderedDrawCount X₁, orderedDrawCount X₂)).transpose =
      toMultiplicityMatrix (orderedDrawCount X₁, orderedDrawCount X₂) := by
  rw [MultiplicityMatrix.ext_iff, MultiplicityMatrix.ext_iff, funext_iff, funext_iff]
  refine forall_congr' fun a => ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun b => ?_
  rw [MultiplicityMatrix.transpose_entry, MultiplicityMatrix.transpose_entry,
    toMultiplicityMatrix_liftDraw_entry, toMultiplicityMatrix_liftDraw_entry]
  have hcomm : (b = 0 ∧ a = 0) ↔ (a = 0 ∧ b = 0) := and_comm
  by_cases hab : a = 0 ∧ b = 0
  · rw [ite_eq_left (hcomm.mpr hab), ite_eq_left hab]; omega
  · rw [ite_eq_right (fun h => hab (hcomm.mp h)), ite_eq_right hab]; simp

private lemma nonzeroColStabCard_eq_of_eq {I₁ I₂ K N : ℕ}
    (p₁ : CountVector I₁ K × CountVector I₁ K) (p₂ : CountVector I₂ K × CountVector I₂ K)
    (h₁ : nonzeroColCount p₁ = N) (h₂ : nonzeroColCount p₂ = N)
    (hcol : ∀ (hL₁ : N ≤ I₁) (hL₂ : N ≤ I₂) (j : Fin N),
      (p₁.1.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL₁⟩,
       p₁.2.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL₁⟩) =
      (p₂.1.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL₂⟩,
       p₂.2.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL₂⟩)) :
    nonzeroColStabCard p₁.1 p₁.2 = nonzeroColStabCard p₂.1 p₂.2 := by
  simp only [nonzeroColStabCard_def]
  generalize nonzeroColCount_le p₁ = hL₁
  generalize nonzeroColCount_le p₂ = hL₂
  revert hL₁ hL₂
  rw [h₁, h₂]
  intro hL₁ hL₂
  have hfn : initialCols p₁ N hL₁ = initialCols p₂ N hL₂ :=
    funext fun j => hcol hL₁ hL₂ j
  rw [hfn]

private lemma nonzeroCol_liftDraw_props {M₀ I K N : ℕ} (hI : M₀ ≤ I) (hN : N ≤ M₀)
    (X₁ X₂ : OrderedDraw M₀ K)
    (hfirst₀ : ∀ j : Fin M₀,
      (orderedDrawCount X₁).count j ≠ 0 ∨ (orderedDrawCount X₂).count j ≠ 0 ↔ j.val < N) :
    nonzeroColCount (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂)) = N ∧
    (∀ i : Fin I,
      (countVec (liftDraw hI X₁)).count i ≠ 0 ∨ (countVec (liftDraw hI X₂)).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂))) ∧
    nonzeroColStabCard (countVec (liftDraw hI X₁)) (countVec (liftDraw hI X₂)) =
      nonzeroColStabCard (orderedDrawCount X₁) (orderedDrawCount X₂) := by
  let g₁ := countVec (liftDraw hI X₁)
  let g₂ := countVec (liftDraw hI X₂)
  let g₁₀ := orderedDrawCount X₁
  let g₂₀ := orderedDrawCount X₂
  have hltN : ∀ i : Fin I, g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 ↔ i.val < N := fun i => by
    by_cases hi : i.val < M₀
    · rw [countVec_liftDraw_lt hI X₁ hi, countVec_liftDraw_lt hI X₂ hi]
      exact hfirst₀ ⟨i.val, hi⟩
    · rw [countVec_liftDraw_ge hI X₁ hi, countVec_liftDraw_ge hI X₂ hi]
      omega
  have hNI : N ≤ I := hN.trans hI
  have hcount : nonzeroColCount (g₁, g₂) = N := by
    rw [nonzeroColCount_def, ← Fintype.card_subtype, ← Fintype.card_fin N]
    exact Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => ⟨i.val, (hltN i).mp hi⟩
        invFun := fun j => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hNI⟩, (hltN _).mpr j.isLt⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ => Fin.ext rfl }
  have hfirst : ∀ i : Fin I, g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 ↔ i.val < nonzeroColCount (g₁, g₂) :=
    fun i => (hltN i).trans (by rw [hcount])
  have hcount₀ : nonzeroColCount (g₁₀, g₂₀) = N := by
    rw [nonzeroColCount_def, ← Fintype.card_subtype, ← Fintype.card_fin N]
    exact Fintype.card_congr
      { toFun := fun ⟨j, hj⟩ => ⟨j.val, (hfirst₀ j).mp hj⟩
        invFun := fun j => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩, (hfirst₀ _).mpr j.isLt⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ => Fin.ext rfl }
  refine ⟨hcount, hfirst, nonzeroColStabCard_eq_of_eq (g₁, g₂) (g₁₀, g₂₀) hcount hcount₀
    fun hL₁ hL₂ j => ?_⟩
  have hjM : j.val < M₀ := Nat.lt_of_lt_of_le j.isLt hN
  rw [countVec_liftDraw_lt hI X₁ hjM, countVec_liftDraw_lt hI X₂ hjM]

/-- Numerator of the state prefactor for a column-compressed pair $(X_1, X_2)$ on `Fin M₀`. -/
def statePrefactorNum {M₀ K : ℕ} (X₁ X₂ : OrderedDraw M₀ K) : ℕ :=
  Nat.multinomial Finset.univ (orderedDrawCount X₁).count *
    Nat.multinomial Finset.univ (orderedDrawCount X₂).count

/-- Denominator of the state prefactor for a column-compressed pair $(X_1, X_2)$ on `Fin M₀`. -/
def statePrefactorDen {M₀ K : ℕ} (X₁ X₂ : OrderedDraw M₀ K) : ℕ :=
  let g₁ := orderedDrawCount X₁
  let g₂ := orderedDrawCount X₂
  (1 + if (toMultiplicityMatrix (g₁, g₂)).transpose = toMultiplicityMatrix (g₁, g₂)
    then 1 else 0) * nonzeroColStabCard g₁ g₂

/-- Evaluate `identityStateProb` on a lifted pair `(liftDraw hI X₁, liftDraw hI X₂)` in terms of
`statePrefactorNum`, `statePrefactorDen`, and `distinctTupleSum`. -/
theorem eval_identityStateProb_liftDraw {M₀ I K N : ℕ} (hI : M₀ ≤ I) (hN : N ≤ M₀)
    (p q : Fin I → ℝ) (X₁ X₂ : OrderedDraw M₀ K)
    (hfirst₀ : ∀ j : Fin M₀,
      (orderedDrawCount X₁).count j ≠ 0 ∨ (orderedDrawCount X₂).count j ≠ 0 ↔ j.val < N) :
    let a : Fin N → ℕ :=
      fun j => (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩
    let b : Fin N → ℕ :=
      fun j => (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩
    identityStateProb p q (toIdentityState (liftDraw hI X₁, liftDraw hI X₂)) =
      ((statePrefactorNum X₁ X₂ : ℝ) / (statePrefactorDen X₁ X₂ : ℝ)) *
        distinctTupleSum fun ι : Fin N → Fin I =>
          tupleMonomial p q a b ι + tupleMonomial p q b a ι := by
  intro a b
  obtain ⟨hcount, hfirst, hstab⟩ := nonzeroCol_liftDraw_props hI hN X₁ X₂ hfirst₀
  rw [identityStateProb_eq p q (liftDraw hI X₁) (liftDraw hI X₂) hfirst]
  have hpre :
      (1 / ((1 + if (toMultiplicityMatrix (countVec (liftDraw hI X₁),
          countVec (liftDraw hI X₂))).transpose =
          toMultiplicityMatrix (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂))
          then (1 : ℝ) else 0) *
        (nonzeroColStabCard (countVec (liftDraw hI X₁)) (countVec (liftDraw hI X₂)) : ℝ))) *
        (Nat.multinomial Finset.univ (countVec (liftDraw hI X₁)).count : ℝ) *
        (Nat.multinomial Finset.univ (countVec (liftDraw hI X₂)).count : ℝ) =
      (statePrefactorNum X₁ X₂ : ℝ) / (statePrefactorDen X₁ X₂ : ℝ) := by
    simp_rw [toMultiplicityMatrix_liftDraw_transpose_eq hI X₁ X₂]
    rw [hstab, multinomial_liftDraw hI X₁, multinomial_liftDraw hI X₂]
    dsimp only [statePrefactorNum, statePrefactorDen]
    split_ifs <;> push_cast <;> ring
  rw [hpre]
  congr 1
  generalize nonzeroColCount_le (countVec (liftDraw hI X₁), countVec (liftDraw hI X₂)) = hL
  revert hL
  rw [hcount]
  intro hL
  refine Fintype.sum_equiv (Equiv.refl (Fin N ↪ Fin I)) _ _ fun ι => ?_
  have ha : ∀ j : Fin N,
      (countVec (liftDraw hI X₁)).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL⟩ = a j := by
    intro j
    have hjM : j.val < M₀ := Nat.lt_of_lt_of_le j.isLt hN
    rw [countVec_liftDraw_lt hI X₁ hjM]
  have hb : ∀ j : Fin N,
      (countVec (liftDraw hI X₂)).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL⟩ = b j := by
    intro j
    have hjM : j.val < M₀ := Nat.lt_of_lt_of_le j.isLt hN
    rw [countVec_liftDraw_lt hI X₂ hjM]
  simp only [tupleMonomial, ha, hb]
  rfl

/-- Evaluate `identityStateProb` on a symmetric lifted pair `(liftDraw hI X₁, liftDraw hI X₂)`
using a column-swapping permutation $\pi \in S_N$. -/
theorem eval_identityStateProb_liftDraw_symm {M₀ I K N : ℕ} (hI : M₀ ≤ I) (hN : N ≤ M₀)
    (p q : Fin I → ℝ) (X₁ X₂ : OrderedDraw M₀ K)
    (hfirst₀ : ∀ j : Fin M₀,
      (orderedDrawCount X₁).count j ≠ 0 ∨ (orderedDrawCount X₂).count j ≠ 0 ↔ j.val < N)
    (π : Equiv.Perm (Fin N))
    (hπ : ∀ j : Fin N,
      (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ =
        (orderedDrawCount X₁).count ⟨(π j).val, Nat.lt_of_lt_of_le (π j).isLt hN⟩ ∧
      (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ =
        (orderedDrawCount X₂).count ⟨(π j).val, Nat.lt_of_lt_of_le (π j).isLt hN⟩) :
    let a : Fin N → ℕ :=
      fun j => (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩
    let b : Fin N → ℕ :=
      fun j => (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩
    identityStateProb p q (toIdentityState (liftDraw hI X₁, liftDraw hI X₂)) =
      (2 * ((statePrefactorNum X₁ X₂ : ℝ) / (statePrefactorDen X₁ X₂ : ℝ))) *
        distinctTupleSum (tupleMonomial p q a b) := by
  intro a b
  rw [eval_identityStateProb_liftDraw hI hN p q X₁ X₂ hfirst₀]
  have hswap :
      distinctTupleSum (fun ι : Fin N → Fin I => tupleMonomial p q b a ι) =
        distinctTupleSum (tupleMonomial p q a b) := by
    calc
      distinctTupleSum (fun ι : Fin N → Fin I => tupleMonomial p q b a ι)
        = distinctTupleSum (fun ι : Fin N → Fin I => tupleMonomial p q a b (ι ∘ π.symm)) :=
            Finset.sum_congr rfl fun ι _ =>
              tupleMonomial_comp_perm p q a b b a π (fun j => (hπ j).1) (fun j => (hπ j).2) ι
      _ = distinctTupleSum (tupleMonomial p q a b) :=
            distinctTupleSum_perm π.symm (tupleMonomial p q a b)
  have hadd :
      distinctTupleSum (fun ι : Fin N → Fin I =>
        tupleMonomial p q a b ι + tupleMonomial p q b a ι) =
        2 * distinctTupleSum (tupleMonomial p q a b) := by
    change (∑ ι : Fin N ↪ Fin I, (tupleMonomial p q a b ι + tupleMonomial p q b a ι)) = _
    rw [Finset.sum_add_distrib]
    change distinctTupleSum (tupleMonomial p q a b) +
      distinctTupleSum (fun ι : Fin N → Fin I => tupleMonomial p q b a ι) = _
    rw [hswap, two_mul]
  rw [hadd]
  ring

/-- Evaluate `dissimilarity` on a lifted pair `(liftDraw hI X₁, liftDraw hI X₂)` from a rational
identity on `Fin M₀`. -/
theorem dissimilarity_liftDraw_eq {M₀ I K : ℕ} (hI : M₀ ≤ I)
    (X₁ X₂ : OrderedDraw M₀ K) (r : ℝ) (q : ℚ) (hqr : (q : ℝ) = r)
    (h : (1 : ℚ) - ((∑ i : Fin K, ∑ j : Fin K,
      if X₁ i = X₂ j then (1 : ℕ) else 0 : ℕ) : ℚ) / ((K ^ 2 : ℕ) : ℚ) = q) :
    dissimilarity (liftDraw hI X₁) (liftDraw hI X₂) = r := by
  rw [dissimilarity_liftDraw, dissimilarity_toUnorderedDraw, dissimilarityOrd_def]
  have hcast :
      (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) =
        ((∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hcast, ← hqr]
  have hq := congrArg (Rat.cast : ℚ → ℝ) h
  simpa using hq

/-- Injectivity criterion for `c ↦ toIdentityState (liftDrawPair hI (base c))` via multiplicity
matrices on `Fin M₀`. -/
theorem eq_of_toIdentityState_liftDrawPair {M₀ I K M : ℕ} (hI : M₀ ≤ I)
    (base : Fin M → OrderedDraw M₀ K × OrderedDraw M₀ K)
    (hinj : ∀ c₁ c₂ : Fin M,
      let M₁ := toMultiplicityMatrix (orderedDrawCount (base c₁).1, orderedDrawCount (base c₁).2)
      let M₂ := toMultiplicityMatrix (orderedDrawCount (base c₂).1, orderedDrawCount (base c₂).2)
      (M₁ = M₂ ∨ M₁ = M₂.transpose) → c₁ = c₂) :
    Function.Injective fun c : Fin M => toIdentityState (liftDrawPair hI (base c)) := by
  intro c₁ c₂ h
  have hquot := congrArg (identityStateEquivMultiplicityMatrixQuot I K) h
  simp only [identityStateEquivMultiplicityMatrixQuot_toIdentityState] at hquot
  rcases Quotient.exact hquot with ⟨τ, hτ⟩
  change τ • toMultiplicityMatrix (countVec (liftDraw hI (base c₂).1),
      countVec (liftDraw hI (base c₂).2)) =
    toMultiplicityMatrix (countVec (liftDraw hI (base c₁).1),
      countVec (liftDraw hI (base c₁).2)) at hτ
  apply hinj c₁ c₂
  rcases perm_fin2_cases τ with rfl | rfl
  · left
    ext a b
    have hab := congrArg (fun N : MultiplicityMatrix K I => N.entry a b) hτ
    rw [one_smul, toMultiplicityMatrix_liftDraw_entry, toMultiplicityMatrix_liftDraw_entry] at hab
    omega
  · right
    ext a b
    have hab := congrArg (fun N : MultiplicityMatrix K I => N.entry a b) hτ
    simp only [swap_smul_multiplicityMatrix, MultiplicityMatrix.transpose_entry,
      toMultiplicityMatrix_liftDraw_entry] at hab
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [Nat.add_right_cancel_iff] at hab
      exact hab.symm
    · have h0' : ¬ (b = 0 ∧ a = 0) := fun h => h0 ⟨h.2, h.1⟩
      simp only [h0, h0', ↓reduceIte, add_zero] at hab
      exact hab.symm

/-- Rewrite a `Fin 1` `distinctTupleSum` as a `distinctSum1`. -/
theorem dsum1_eq {I : ℕ} {f : (Fin 1 → Fin I) → ℝ} {g : Fin I → ℝ}
    (h : ∀ i₁, f ![i₁] = g i₁) : distinctTupleSum f = distinctSum1 g := by
  rw [distinctTupleSum_fin1]; exact Finset.sum_congr rfl fun i₁ _ => h i₁

/-- Rewrite a `Fin 2` `distinctTupleSum` as a `distinctSum2`. -/
theorem dsum2_eq {I : ℕ} {f : (Fin 2 → Fin I) → ℝ} {g : Fin I → Fin I → ℝ}
    (h : ∀ i₁ i₂, f ![i₁, i₂] = g i₁ i₂) : distinctTupleSum f = distinctSum2 g := by
  rw [distinctTupleSum_fin2]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => h i₁ i₂

/-- Rewrite a `Fin 3` `distinctTupleSum` as a `distinctSum3`. -/
theorem dsum3_eq {I : ℕ} {f : (Fin 3 → Fin I) → ℝ} {g : Fin I → Fin I → Fin I → ℝ}
    (h : ∀ i₁ i₂ i₃, f ![i₁, i₂, i₃] = g i₁ i₂ i₃) : distinctTupleSum f = distinctSum3 g := by
  rw [distinctTupleSum_fin3]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => h i₁ i₂ i₃

/-- Rewrite a `Fin 4` `distinctTupleSum` as a `distinctSum4`. -/
theorem dsum4_eq {I : ℕ} {f : (Fin 4 → Fin I) → ℝ}
    {g : Fin I → Fin I → Fin I → Fin I → ℝ}
    (h : ∀ i₁ i₂ i₃ i₄, f ![i₁, i₂, i₃, i₄] = g i₁ i₂ i₃ i₄) :
    distinctTupleSum f = distinctSum4 g := by
  rw [distinctTupleSum_fin4]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ => h i₁ i₂ i₃ i₄

/-- Rewrite a `Fin 5` `distinctTupleSum` as a `distinctSum5`. -/
theorem dsum5_eq {I : ℕ} {f : (Fin 5 → Fin I) → ℝ}
    {g : Fin I → Fin I → Fin I → Fin I → Fin I → ℝ}
    (h : ∀ i₁ i₂ i₃ i₄ i₅, f ![i₁, i₂, i₃, i₄, i₅] = g i₁ i₂ i₃ i₄ i₅) :
    distinctTupleSum f = distinctSum5 g := by
  rw [distinctTupleSum_fin5]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
      Finset.sum_congr rfl fun i₅ _ => h i₁ i₂ i₃ i₄ i₅

/-- Rewrite a `Fin 6` `distinctTupleSum` as a `distinctSum6`. -/
theorem dsum6_eq {I : ℕ} {f : (Fin 6 → Fin I) → ℝ}
    {g : Fin I → Fin I → Fin I → Fin I → Fin I → Fin I → ℝ}
    (h : ∀ i₁ i₂ i₃ i₄ i₅ i₆, f ![i₁, i₂, i₃, i₄, i₅, i₆] = g i₁ i₂ i₃ i₄ i₅ i₆) :
    distinctTupleSum f = distinctSum6 g := by
  rw [distinctTupleSum_fin6]
  exact Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
      Finset.sum_congr rfl fun i₅ _ => Finset.sum_congr rfl fun i₆ _ => h i₁ i₂ i₃ i₄ i₅ i₆

/-- Evaluate `identityStateProb` on an asymmetric lifted pair `(liftDraw hI X₁, liftDraw hI X₂)`.
-/
theorem eval_asymm_tuple {M₀ I K N : ℕ} (hI : M₀ ≤ I) (hN : N ≤ M₀)
    (p q : Fin I → ℝ) (X₁ X₂ : OrderedDraw M₀ K)
    (hfirst₀ : ∀ j : Fin M₀,
      (orderedDrawCount X₁).count j ≠ 0 ∨ (orderedDrawCount X₂).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N => (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N => (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (num den : ℕ) (hnum : statePrefactorNum X₁ X₂ = num) (hden : statePrefactorDen X₁ X₂ = den)
    (c : ℝ) (hc : (num : ℝ) / (den : ℝ) = c) (rhs : ℝ)
    (hrhs : distinctTupleSum (fun ι : Fin N → Fin I =>
      tupleMonomial p q a b ι + tupleMonomial p q b a ι) = rhs) :
    identityStateProb p q (toIdentityState (liftDraw hI X₁, liftDraw hI X₂)) = c * rhs := by
  rw [eval_identityStateProb_liftDraw hI hN p q X₁ X₂ hfirst₀, ha, hb, hnum, hden, hc, hrhs]

/-- Evaluate `identityStateProb` on a symmetric lifted pair `(liftDraw hI X₁, liftDraw hI X₂)`.
-/
theorem eval_symm_tuple {M₀ I K N : ℕ} (hI : M₀ ≤ I) (hN : N ≤ M₀)
    (p q : Fin I → ℝ) (X₁ X₂ : OrderedDraw M₀ K)
    (hfirst₀ : ∀ j : Fin M₀,
      (orderedDrawCount X₁).count j ≠ 0 ∨ (orderedDrawCount X₂).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N => (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N => (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (π : Equiv.Perm (Fin N)) (hπ : ∀ j : Fin N, b j = a (π j) ∧ a j = b (π j))
    (num den : ℕ) (hnum : statePrefactorNum X₁ X₂ = num) (hden : statePrefactorDen X₁ X₂ = den)
    (c : ℝ) (hc : 2 * ((num : ℝ) / (den : ℝ)) = c) (rhs : ℝ)
    (hrhs : distinctTupleSum (tupleMonomial p q a b) = rhs) :
    identityStateProb p q (toIdentityState (liftDraw hI X₁, liftDraw hI X₂)) = c * rhs := by
  have ha' : ∀ j : Fin N,
      (orderedDrawCount X₁).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ = a j :=
    fun j => congrFun ha j
  have hb' : ∀ j : Fin N,
      (orderedDrawCount X₂).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ = b j :=
    fun j => congrFun hb j
  have h := eval_identityStateProb_liftDraw_symm hI hN p q X₁ X₂ hfirst₀ π
    (fun j => by rw [hb' j, ha' j, ha' (π j), hb' (π j)]; exact hπ j)
  rw [h, ha, hb, hnum, hden, hc, hrhs]

end SmallSupportLift

end Papers.arxiv_2410_00221
