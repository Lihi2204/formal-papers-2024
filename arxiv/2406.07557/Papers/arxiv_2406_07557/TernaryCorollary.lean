module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.DegenerationGraph
public import Papers.arxiv_2406_07557.TernaryAlgebras
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2406_07557.Congruence4

/-!
# Classification and Degeneration Graph of $4$-Dimensional Anticommutative $3$-Ary Algebras

This module completes Section 3 (*The algebraic classification of four dimensional anticommutative
$3$-ary algebras ($\mathfrak{ACom}^3_4$)*) of Ivan Kaygorodov and Yury Volkov, *Degenerations of
noncommutative Heisenberg algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`).

Using Filippov cofactor duality (`PaperLib.Algebra.AlgebraVariety.Multilinear`) together with
Theorem 1 (`Classification`) and Theorem 2 (`DegenerationGraph`), we prove:
* Unique isomorphism classification of all nonzero algebras in `alternatingMultilinearVariety ℂ 3 4`
  into the fifteen canonical models `acom3_4StructOfModel m` (`theorem_classification_acom3_4`).
* Equivalence between Zariski degenerations on $\mathfrak{ACom}^3_4$ and reachability in the
  Figure 1 primary degeneration digraph `PrimaryDegEdge` (`corollary_acom3_4_degeneration_graph`
  and `corollary_acom3_4_variety_degeneration_iff`).
* Explicit verification that the printed $\mathfrak{H}_{07}$ multiplication entry in `main.tex`,
  line 1021, yields a $3$-ary algebra (`acom3_4PrintedH07`) not isomorphic to
  `acom3_4StructOfModel .h07` (`erratum_acom3_4_h07_printed_not_isomorphic`).

## Main declarations

* `Papers.«arxiv-2406.07557».acom3_4Struct`: canonical $4$-dimensional anticommutative $3$-ary
  algebra structures indexed by `Option Heisenberg5Model` (`none ↦ 0`).
* `Papers.«arxiv-2406.07557».acom3_4_isomorphic_model_iff`,
  `Papers.«arxiv-2406.07557».theorem_classification_acom3_4`: unique isomorphism classification of
  nonzero algebras in $\mathfrak{ACom}^3_4$.
* `Papers.«arxiv-2406.07557».acom3_4_degeneratesTo_iff_heisenberg`,
  `Papers.«arxiv-2406.07557».corollary_acom3_4_degeneration_graph`,
  `Papers.«arxiv-2406.07557».corollary_acom3_4_variety_degeneration_iff`: Corollary identifying the
  degeneration graph of $\mathfrak{ACom}^3_4$ with Theorem 2's Figure 1 graph.
* `Papers.«arxiv-2406.07557».matH07Printed`,
  `Papers.«arxiv-2406.07557».acom3_4PrintedH07`,
  `Papers.«arxiv-2406.07557».acom3_4PrintedH07_mult_table`,
  `Papers.«arxiv-2406.07557».erratum_acom3_4_h07_printed_not_isomorphic`: compiling counterexample
  for the $\mathfrak{H}_{07}$ sign discrepancy in `main.tex`, line 1021.

## Source correspondence

* `main.tex`, lines 993–1105 (algebraic classification of
  $\mathfrak{ACom}^3_4$ and Corollary on its degeneration graph).

## Formalization notes

* `main.tex`, line 1021 (`arXiv:2406.07557v1`): the table entry for
  $\mathfrak{H}_{07}$ prints $[e_1, e_2, e_4] = -e_1 - e_2$, which yields Filippov matrix
  `matH07Printed` with symmetric-part rank $\le 2$, whereas $\mathfrak{H}_{07}$ has
  $[e_1, e_2, e_4] = e_1 + e_2$ and symmetric-part rank $3$
  (`erratum_acom3_4_h07_printed_not_isomorphic`).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Canonical $3$-Ary Representatives and Unique Classification of $\mathfrak{ACom}^3_4$ -/

section Classification3Ary

/-- The $4$-dimensional complex anticommutative $3$-ary structure tensor attached to
`u : Option Heisenberg5Model`, mapping `none` to the zero $3$-ary algebra and `some m` to
`acom3_4StructOfModel m`. -/
noncomputable def acom3_4Struct : Option Heisenberg5Model → MultilinearAlgStruct ℂ 3 4
  | none => 0
  | some m => acom3_4StructOfModel m

@[simp, grind =] lemma acom3_4Struct_none : acom3_4Struct none = 0 := rfl

@[simp, grind =] lemma acom3_4Struct_some (m : Heisenberg5Model) :
    acom3_4Struct (some m) = acom3_4StructOfModel m := rfl

/-- Every canonical representative `acom3_4Struct u` lies in `alternatingMultilinearVariety ℂ 3 4`.
-/
theorem acom3_4Struct_mem_alternating (u : Option Heisenberg5Model) :
    acom3_4Struct u ∈ alternatingMultilinearVariety ℂ 3 4 := by
  cases u with
  | none => exact (alternatingMultilinearSubmodule ℂ 3 4).zero_mem
  | some m => exact acom3_4StructOfModel_mem_alternating m

lemma filippovMatrix_acom3_4Struct_none :
    filippovMatrix (acom3_4Struct none) = 0 := by
  simp [acom3_4Struct_none]

lemma filippovMatrix_acom3_4Struct_some (m : Heisenberg5Model) :
    filippovMatrix (acom3_4Struct (some m)) = m.toMatrix := by
  simp [acom3_4Struct_some, acom3_4StructOfModel_def]

/-- Two canonical models `m₁, m₂ : Heisenberg5Model` yield isomorphic $4$-dimensional
anticommutative $3$-ary algebras if and only if `m₁ = m₂`. -/
theorem acom3_4_isomorphic_model_iff {m₁ m₂ : Heisenberg5Model}
    (hm₁ : m₁.IsCanonical) (hm₂ : m₂.IsCanonical) :
    MultilinearIsomorphic (acom3_4StructOfModel m₁) (acom3_4StructOfModel m₂) ↔ m₁ = m₂ := by
  rw [acom3_4_isomorphic_iff_isCongruent, ← isomorphic_heisenbergStructOfMatrix_iff,
    isomorphic_model_iff hm₁ hm₂]

/-- Two canonical `Option Heisenberg5Model` representatives yield isomorphic $4$-dimensional
anticommutative $3$-ary algebras if and only if they are equal. -/
theorem acom3_4_isomorphic_option_iff {u v : Option Heisenberg5Model}
    (hu : modelIsCanonical u) (hv : modelIsCanonical v) :
    MultilinearIsomorphic (acom3_4Struct u) (acom3_4Struct v) ↔ u = v := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ by subst h; exact MultilinearIsomorphic.refl _⟩
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some m₂ =>
      rcases hiso with ⟨g, hg⟩
      dsimp only [acom3_4Struct_none] at hg
      rw [multilinearConjAction_zero] at hg
      exact absurd hg.symm (acom3_4StructOfModel_ne_zero m₂)
  | some m₁ =>
    cases v with
    | none =>
      rcases hiso.symm with ⟨g, hg⟩
      dsimp only [acom3_4Struct_none] at hg
      rw [multilinearConjAction_zero] at hg
      exact absurd hg.symm (acom3_4StructOfModel_ne_zero m₁)
    | some m₂ =>
      exact congrArg some ((acom3_4_isomorphic_model_iff hu hv).mp hiso)

private lemma filippovMatrix_ne_zero_of_mem_alternating {c : MultilinearAlgStruct ℂ 3 4}
    (hc : c ∈ alternatingMultilinearVariety ℂ 3 4) (hne : c ≠ 0) :
    filippovMatrix c ≠ 0 := by
  intro h0
  apply hne
  have hrec := filippovFromMatrix_filippovMatrix hc
  rw [h0, map_zero] at hrec
  exact hrec.symm

/-- **Algebraic Classification of $\mathfrak{ACom}^3_4$** (`arXiv:2406.07557v1`, lines 993–1101):
every nonzero complex $4$-dimensional anticommutative $3$-ary algebra
`c ∈ alternatingMultilinearVariety ℂ 3 4` is isomorphic to a unique canonical model
`acom3_4StructOfModel m` (`m.IsCanonical`) among $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$. -/
theorem theorem_classification_acom3_4 (c : MultilinearAlgStruct ℂ 3 4)
    (hc : c ∈ alternatingMultilinearVariety ℂ 3 4) (hne : c ≠ 0) :
    ∃! m : Heisenberg5Model,
      m.IsCanonical ∧ MultilinearIsomorphic c (acom3_4StructOfModel m) := by
  have hM : filippovMatrix c ≠ 0 := filippovMatrix_ne_zero_of_mem_alternating hc hne
  obtain ⟨m, hm, hcong⟩ := exists_canonical_model_congruent (filippovMatrix c) hM
  have hiso : MultilinearIsomorphic c (acom3_4StructOfModel m) := by
    rw [multilinearIsomorphic_iff_isCongruent_filippovMatrix (K := ℂ) (by decide) hc
      (acom3_4StructOfModel_mem_alternating m), acom3_4StructOfModel_def,
      filippovMatrix_filippovFromMatrix]
    exact hcong
  refine ⟨m, ⟨hm, hiso⟩, ?_⟩
  rintro m' ⟨hm', hiso'⟩
  exact (acom3_4_isomorphic_model_iff hm' hm).mp (hiso'.symm.trans hiso)

end Classification3Ary

/-! ### Degeneration Graph of $\mathfrak{ACom}^3_4$ (Corollary, `main.tex:1103-1105`) -/

section Corollary3Ary

private lemma heisenbergStruct_filippovMatrix_acom3_4Struct (u : Option Heisenberg5Model) :
    heisenbergStructOfMatrix (filippovMatrix (acom3_4Struct u)) = modelStruct u := by
  cases u with
  | none =>
    rw [filippovMatrix_acom3_4Struct_none, heisenbergStructOfMatrix_zero, modelStruct_none]
  | some m =>
    rw [filippovMatrix_acom3_4Struct_some, modelStruct_some]

/-- Zariski degeneration between canonical models in $\mathfrak{ACom}^3_4$ coincides with
Zariski degeneration between the corresponding five-dimensional noncommutative Heisenberg algebras.
-/
theorem acom3_4_degeneratesTo_iff_heisenberg (u v : Option Heisenberg5Model) :
    MultilinearDegeneratesTo (acom3_4Struct u) (acom3_4Struct v) ↔
      DegeneratesTo (modelStruct u) (modelStruct v) := by
  rw [multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix (K := ℂ) (by decide)
      (acom3_4Struct_mem_alternating u) (acom3_4Struct_mem_alternating v),
    ← degeneratesTo_heisenbergStructOfMatrix_iff (K := ℂ),
    heisenbergStruct_filippovMatrix_acom3_4Struct u,
    heisenbergStruct_filippovMatrix_acom3_4Struct v]

/-- **Corollary** (`arXiv:2406.07557v1`, lines 1103–1105): For canonical models
`u, v : Option Heisenberg5Model`, `acom3_4Struct u` degenerates to `acom3_4Struct v` in
`alternatingMultilinearVariety ℂ 3 4` if and only if `v` is reachable from `u` in the Figure 1
primary degeneration digraph `PrimaryDegEdge`. -/
theorem corollary_acom3_4_degeneration_graph {u v : Option Heisenberg5Model}
    (hu : modelIsCanonical u) (hv : modelIsCanonical v) :
    MultilinearDegeneratesTo (acom3_4Struct u) (acom3_4Struct v) ↔ GraphReachable u v :=
  (acom3_4_degeneratesTo_iff_heisenberg u v).trans (theorem2_degeneration_graph hu hv)

private lemma exists_canonical_acom3_4_isomorphic {c : MultilinearAlgStruct ℂ 3 4}
    (hc : c ∈ alternatingMultilinearVariety ℂ 3 4) :
    ∃ u : Option Heisenberg5Model,
      modelIsCanonical u ∧ MultilinearIsomorphic c (acom3_4Struct u) := by
  by_cases h0 : c = 0
  · subst h0; exact ⟨none, trivial, MultilinearIsomorphic.refl 0⟩
  · obtain ⟨m, ⟨hm, hiso⟩, _⟩ := theorem_classification_acom3_4 c hc h0
    exact ⟨.some m, hm, hiso⟩

/-- **Corollary (Variety Form)**: Arbitrary four-dimensional complex anticommutative $3$-ary
algebras `c₁, c₂ ∈ alternatingMultilinearVariety ℂ 3 4` admit canonical models `u, v` such that
`MultilinearDegeneratesTo c₁ c₂ ↔ GraphReachable u v`. -/
theorem corollary_acom3_4_variety_degeneration_iff {c₁ c₂ : MultilinearAlgStruct ℂ 3 4}
    (hc₁ : c₁ ∈ alternatingMultilinearVariety ℂ 3 4)
    (hc₂ : c₂ ∈ alternatingMultilinearVariety ℂ 3 4) :
    ∃ u v : Option Heisenberg5Model, modelIsCanonical u ∧ modelIsCanonical v ∧
      MultilinearIsomorphic c₁ (acom3_4Struct u) ∧
      MultilinearIsomorphic c₂ (acom3_4Struct v) ∧
      (MultilinearDegeneratesTo c₁ c₂ ↔ GraphReachable u v) := by
  obtain ⟨u, hu, h1u⟩ := exists_canonical_acom3_4_isomorphic hc₁
  obtain ⟨v, hv, h2v⟩ := exists_canonical_acom3_4_isomorphic hc₂
  refine ⟨u, v, hu, hv, h1u, h2v, ?_⟩
  rw [multilinearDegeneratesTo_congr h1u h2v, corollary_acom3_4_degeneration_graph hu hv]

end Corollary3Ary

/-! ### Source Erratum Check for $\mathfrak{H}_{07}$ in $\mathfrak{ACom}^3_4$ (`main.tex:1021`) -/

section ErratumH07Ternary

/-- The $4 \times 4$ Filippov cofactor matrix corresponding to the printed $\mathfrak{H}_{07}$
multiplication table in `main.tex`, line 1021, which prints $[e_1, e_2, e_4] = -e_1 - e_2$
(row $2$ equal to `(-1, -1, 0, 0)`) instead of $[e_1, e_2, e_4] = e_1 + e_2$. -/
def matH07Printed : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1
    | 1, 1 => -1 | 1, 2 => -1
    | 2, 0 => -1 | 2, 1 => -1
    | _, _ => 0

@[simp, grind =] lemma matH07Printed_apply (i j : Fin 4) :
    matH07Printed i j = match i, j with
      | 0, 2 => 1
      | 1, 1 => -1 | 1, 2 => -1
      | 2, 0 => -1 | 2, 1 => -1
      | _, _ => 0 := rfl

/-- The $4$-dimensional anticommutative $3$-ary algebra corresponding to the printed
$\mathfrak{H}_{07}$ row in `main.tex`, line 1021. -/
noncomputable def acom3_4PrintedH07 : MultilinearAlgStruct ℂ 3 4 :=
  filippovFromMatrix matH07Printed

lemma acom3_4PrintedH07_def : acom3_4PrintedH07 = filippovFromMatrix matH07Printed := rfl

theorem acom3_4PrintedH07_mem_alternating :
    acom3_4PrintedH07 ∈ alternatingMultilinearVariety ℂ 3 4 :=
  filippovFromMatrix_mem_alternating matH07Printed

private lemma evalTriple_eq (c : MultilinearAlgStruct ℂ 3 4) (i₁ i₂ i₃ j : Fin 4) :
    evalTriple c i₁ i₂ i₃ j = c (![i₁, i₂, i₃], j) := by
  rw [evalTriple_def]
  exact c.toMultilinearMap_single ![i₁, i₂, i₃] j

private lemma evalTriple_filippov_succAbove (A : Matrix (Fin 4) (Fin 4) ℂ) (i i₁ i₂ i₃ j : Fin 4)
    (hs : i.succAbove = ![i₁, i₂, i₃]) :
    (-1 : ℂ) ^ (i : ℕ) * evalTriple (filippovFromMatrix A) i₁ i₂ i₃ j = A i j := by
  have h := congrFun (congrFun (filippovMatrix_filippovFromMatrix A) i) j
  rw [filippovMatrix_apply, hs, ← evalTriple_eq (filippovFromMatrix A) i₁ i₂ i₃ j] at h
  exact h

private lemma evalTriple_filippov_012 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 1 2 j = -A 3 j := by
  have h := evalTriple_filippov_succAbove A 3 0 1 2 j (by ext r; fin_cases r <;> rfl)
  norm_num at h
  linear_combination -h

private lemma evalTriple_filippov_013 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 1 3 j = A 2 j := by
  have h := evalTriple_filippov_succAbove A 2 0 1 3 j (by ext r; fin_cases r <;> rfl)
  norm_num at h
  exact h

private lemma evalTriple_filippov_023 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 0 2 3 j = -A 1 j := by
  have h := evalTriple_filippov_succAbove A 1 0 2 3 j (by ext r; fin_cases r <;> rfl)
  norm_num at h
  linear_combination -h

private lemma evalTriple_filippov_123 (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    evalTriple (filippovFromMatrix A) 1 2 3 j = A 0 j := by
  have h := evalTriple_filippov_succAbove A 0 1 2 3 j (by ext r; fin_cases r <;> rfl)
  norm_num at h
  exact h

/-- Verification that `acom3_4PrintedH07` satisfies the exact printed multiplication table in
`main.tex`, line 1021: $[e_1, e_2, e_4] = -e_1 - e_2$, $[e_1, e_3, e_4] = e_2 + e_3$,
$[e_2, e_3, e_4] = e_3$. -/
theorem acom3_4PrintedH07_mult_table :
    evalTriple acom3_4PrintedH07 0 1 2 = 0 ∧
    evalTriple acom3_4PrintedH07 0 1 3 = -Pi.single 0 1 - Pi.single 1 1 ∧
    evalTriple acom3_4PrintedH07 0 2 3 = Pi.single 1 1 + Pi.single 2 1 ∧
    evalTriple acom3_4PrintedH07 1 2 3 = Pi.single 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j <;>
      simp [acom3_4PrintedH07_def, evalTriple_filippov_012, matH07Printed_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4PrintedH07_def, evalTriple_filippov_013, matH07Printed_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4PrintedH07_def, evalTriple_filippov_023, matH07Printed_apply]
  · funext j; fin_cases j <;>
      simp [acom3_4PrintedH07_def, evalTriple_filippov_123, matH07Printed_apply]

/-- Source erratum witness (`main.tex:1021`, `arXiv:2406.07557v1`): the $3$-ary algebra
`acom3_4PrintedH07` given by the printed $\mathfrak{H}_{07}$ row is not isomorphic to
`acom3_4StructOfModel .h07`, because its Filippov matrix `matH07Printed` satisfies
$\mathrm{rank}(M^T + M) \le 2$ whereas $\mathrm{rank}(\mathrm{matH07}^T + \mathrm{matH07}) = 3$.
-/
theorem erratum_acom3_4_h07_printed_not_isomorphic :
    ¬ MultilinearIsomorphic acom3_4PrintedH07 (acom3_4StructOfModel .h07) := by
  intro hiso
  rw [acom3_4PrintedH07_def, acom3_4StructOfModel_def, Heisenberg5Model.toMatrix_h07,
    multilinearIsomorphic_iff_isCongruent_filippovMatrix (K := ℂ) (by decide)
      (filippovFromMatrix_mem_alternating matH07Printed)
      (filippovFromMatrix_mem_alternating matH07),
    filippovMatrix_filippovFromMatrix, filippovMatrix_filippovFromMatrix] at hiso
  have hrk := isCongruent_rank_eq (isCongruent_pencilMat (-1) hiso)
  have hle : (matH07Printedᵀ - (-1 : ℂ) • matH07Printed).rank ≤ 2 := by
    refine rank_le_two_of_eq_sum_outer ![0, -2, 0, 0] ![0, 0, -2, 0]
      ![0, 1, 1, 0] ![0, 1, 0, 0] fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [matH07Printed_apply] <;> norm_num
  rw [pencilMat_rank_neg_one_h07] at hrk
  omega

end ErratumH07Ternary

end Papers.arxiv_2406_07557
