module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import Papers.arxiv_2408_02352.AntiSynchrony
public import Papers.arxiv_2408_02352.System

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivalent/Trivalent Eigenvectors, Proposition 5 Counterexamples, and 1-d.o.f. Hamiltonian Reduction

Formalization of bivalent and trivalent Laplacian eigenvectors, their relationship to odd-balanced
matched partitions (including both errata counterexamples to Proposition 5), and the 1-d.o.f.
reduced Hamiltonian system together with its fourth-order Taylor expansion (including the
cross-quartic coefficient erratum) from Section 3 (`sections/general_theory.tex`, lines 305–414)
of Bonetto, Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with Diffusive Interactions*
(`arXiv:2408.02352v1`).

## Main declarations

- **Bivalent and trivalent eigenvectors and partitions**:
  - `Papers.arxiv_2408_02352.IsBivalentVec`, `Papers.arxiv_2408_02352.IsTrivalentVec`,
    `Papers.arxiv_2408_02352.IsBivalentEigenvector`,
    `Papers.arxiv_2408_02352.IsTrivalentEigenvector`,
    `Papers.arxiv_2408_02352.IsBivalentGraph`, `Papers.arxiv_2408_02352.IsTrivalentGraph`,
    `Papers.arxiv_2408_02352.trivalentPartition`.
  - `Papers.arxiv_2408_02352.isTrivalentEigenvector_eigenvalue_eq`,
    `Papers.arxiv_2408_02352.laplacian_eigenvalue_eq_two_mul_add`,
    `Papers.arxiv_2408_02352.isOddBalanced_trivalentPartition_iff`,
    `Papers.arxiv_2408_02352.IsBivalentEigenvector.isOddBalanced`,
    `Papers.arxiv_2408_02352.isOddBalanced_threePart_isTrivalentEigenvector`,
    `Papers.arxiv_2408_02352.linear_commuting_odd_monomials`.
- **Errata counterexamples to Proposition 5**:
  - `Papers.arxiv_2408_02352.pathFivePartition`,
    `Papers.arxiv_2408_02352.pathGraph_five_oddBalanced_not_trivalent`.
  - `Papers.arxiv_2408_02352.counterexampleH7`,
    `Papers.arxiv_2408_02352.counterexampleH7_connected`,
    `Papers.arxiv_2408_02352.counterexampleH7_trivalent_not_oddBalanced`,
    `Papers.arxiv_2408_02352.counterexampleH7_no_nontrivial_oddBalanced`.
- **1-d.o.f. reduced vector field, Hamiltonian, and quartic Taylor expansion**:
  - `Papers.arxiv_2408_02352.reducedVectorFieldF`,
    `Papers.arxiv_2408_02352.reducedVectorFieldG`,
    `Papers.arxiv_2408_02352.reducedHamiltonian`,
    `Papers.arxiv_2408_02352.reducedVectorFieldF_def`,
    `Papers.arxiv_2408_02352.reducedVectorFieldG_def`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_def`,
    `Papers.arxiv_2408_02352.vectorField_trivalent_eq_reduced`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_hasDerivAt`.
  - `Papers.arxiv_2408_02352.reducedHamiltonian_xx_coeff`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_yy_coeff`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_xxxx_coeff`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_yyyy_coeff`,
    `Papers.arxiv_2408_02352.reducedHamiltonian_xxyy_coeff`,
    `Papers.arxiv_2408_02352.xxyyInteraction`,
    `Papers.arxiv_2408_02352.xxyy_coeff_erratum_counterexample`.

## Source correspondence

Corresponds to `sections/general_theory.tex` (lines 305–414):
- Proposition 5 (`\label{prop:odd_iff}`): `linear_commuting_odd_monomials`,
  `IsBivalentEigenvector.isOddBalanced`, `isOddBalanced_threePart_isTrivalentEigenvector`,
  `pathGraph_five_oddBalanced_not_trivalent`, `counterexampleH7_trivalent_not_oddBalanced`,
  `counterexampleH7_no_nontrivial_oddBalanced`.
- Lemma 3 (lines 374–387): `isTrivalentEigenvector_eigenvalue_eq`,
  `laplacian_eigenvalue_eq_two_mul_add`.
- `\label{eq:reduced}` and `\label{eq:h_red}`: `reducedVectorFieldF`, `reducedVectorFieldG`,
  `reducedHamiltonian`, `vectorField_trivalent_eq_reduced`, `reducedHamiltonian_hasDerivAt`.
- `\label{eq:h_red_exp}`: `reducedHamiltonian_xx_coeff`, `reducedHamiltonian_yy_coeff`,
  `reducedHamiltonian_xxxx_coeff`, `reducedHamiltonian_yyyy_coeff`,
  `reducedHamiltonian_xxyy_coeff`, `xxyy_coeff_erratum_counterexample`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Set

namespace Papers.arxiv_2408_02352

/-! ### Bivalent and trivalent Laplacian eigenvectors -/

section TrivalentEigenvectors

variable {V : Type*}

/-- A vector `v : V → ℝ` is *bivalent* if all entries lie in `{-1, 1}` and both `1` and `-1`
occur. -/
def IsBivalentVec (v : V → ℝ) : Prop :=
  (∀ i, v i = 1 ∨ v i = -1) ∧ (∃ i, v i = 1) ∧ (∃ j, v j = -1)

/-- A vector `v : V → ℝ` is *trivalent* if all entries lie in `{-1, 0, 1}` and both `1` and `-1`
occur. -/
def IsTrivalentVec (v : V → ℝ) : Prop :=
  (∀ i, v i = 1 ∨ v i = 0 ∨ v i = -1) ∧ (∃ i, v i = 1) ∧ (∃ j, v j = -1)

/-- Every bivalent vector is trivalent. -/
theorem IsBivalentVec.isTrivalentVec {v : V → ℝ} (hv : IsBivalentVec v) : IsTrivalentVec v :=
  ⟨fun i ↦ (hv.1 i).elim Or.inl (fun h ↦ Or.inr (Or.inr h)), hv.2⟩

/-- A *bivalent eigenvector* of a simple graph `Γ` is a bivalent vector `v` satisfying
`Γ.lapMatrix ℝ *ᵥ v = lam • v`. -/
def IsBivalentEigenvector (Γ : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    (v : V → ℝ) (lam : ℝ) : Prop :=
  IsBivalentVec v ∧ Γ.lapMatrix ℝ *ᵥ v = lam • v

/-- A *trivalent eigenvector* of a simple graph `Γ` is a trivalent vector `v` satisfying
`Γ.lapMatrix ℝ *ᵥ v = lam • v`. -/
def IsTrivalentEigenvector (Γ : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    (v : V → ℝ) (lam : ℝ) : Prop :=
  IsTrivalentVec v ∧ Γ.lapMatrix ℝ *ᵥ v = lam • v

/-- Every bivalent eigenvector is a trivalent eigenvector. -/
theorem IsBivalentEigenvector.isTrivalentEigenvector {Γ : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel Γ.Adj] {v : V → ℝ} {lam : ℝ}
    (h : IsBivalentEigenvector Γ v lam) : IsTrivalentEigenvector Γ v lam :=
  ⟨h.1.isTrivalentVec, h.2⟩

/-- A simple graph `Γ` is *bivalent* if its Laplacian admits a bivalent eigenvector. -/
def IsBivalentGraph (Γ : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] : Prop :=
  ∃ v lam, IsBivalentEigenvector Γ v lam

/-- A simple graph `Γ` is *trivalent* if its Laplacian admits a trivalent eigenvector. -/
def IsTrivalentGraph (Γ : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] : Prop :=
  ∃ v lam, IsTrivalentEigenvector Γ v lam

/-- Every bivalent graph is trivalent. -/
theorem IsBivalentGraph.isTrivalentGraph {Γ : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] (h : IsBivalentGraph Γ) : IsTrivalentGraph Γ :=
  let ⟨v, lam, hv⟩ := h
  ⟨v, lam, hv.isTrivalentEigenvector⟩

/-- The 3-part matched partition induced by a trivalent vector `v`, assigning class `1` to
entries equal to `1`, class `-1` to entries equal to `-1`, and class `0` to zero entries. -/
noncomputable def trivalentPartition (v : V → ℝ) (hv : IsTrivalentVec v) : MatchedPartition V := by
  classical
  refine MatchedPartition.ofNeg (fun i ↦ if v i = 1 then 1 else if v i = -1 then -1 else 0) ?_
  intro i
  obtain ⟨i₁, hi₁⟩ := hv.2.1
  obtain ⟨i₂, hi₂⟩ := hv.2.2
  rcases hv.1 i with h | h | h
  · refine ⟨i₂, ?_⟩
    simp [h, hi₂]
    norm_num
  · refine ⟨i, ?_⟩
    simp [h]
  · refine ⟨i₁, ?_⟩
    simp [h, hi₁]
    norm_num

@[simp]
theorem trivalentPartition_cls_of_eq_one {v : V → ℝ} (hv : IsTrivalentVec v) {i : V}
    (hi : v i = 1) : (trivalentPartition v hv).cls i = 1 := by
  classical
  simp [trivalentPartition, hi]

@[simp]
theorem trivalentPartition_cls_of_eq_neg_one {v : V → ℝ} (hv : IsTrivalentVec v) {i : V}
    (hi : v i = -1) : (trivalentPartition v hv).cls i = -1 := by
  classical
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [trivalentPartition, hi, hne]

@[simp]
theorem trivalentPartition_cls_of_eq_zero {v : V → ℝ} (hv : IsTrivalentVec v) {i : V}
    (hi : v i = 0) : (trivalentPartition v hv).cls i = 0 := by
  classical
  have h1 : (0 : ℝ) ≠ 1 := by norm_num
  have h2 : (0 : ℝ) ≠ -1 := by norm_num
  simp [trivalentPartition, hi, h1, h2]

/-- Casting the integer class label of `trivalentPartition v hv` to `ℝ` recovers `v`. -/
theorem trivalentPartition_cls_cast {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    ((trivalentPartition v hv).cls i : ℝ) = v i := by
  rcases hv.1 i with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-- Equivalence between `cls i = 1` and `v i = 1` for `trivalentPartition`. -/
theorem trivalentPartition_cls_eq_one_iff {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    (trivalentPartition v hv).cls i = 1 ↔ v i = 1 := by
  constructor
  · intro h; rw [← trivalentPartition_cls_cast hv i, h]; norm_num
  · exact trivalentPartition_cls_of_eq_one hv

/-- Equivalence between `cls i = -1` and `v i = -1` for `trivalentPartition`. -/
theorem trivalentPartition_cls_eq_neg_one_iff {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    (trivalentPartition v hv).cls i = -1 ↔ v i = -1 := by
  constructor
  · intro h; rw [← trivalentPartition_cls_cast hv i, h]; norm_num
  · exact trivalentPartition_cls_of_eq_neg_one hv

/-- Equivalence between `cls i = 0` and `v i = 0` for `trivalentPartition`. -/
theorem trivalentPartition_cls_eq_zero_iff {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    (trivalentPartition v hv).cls i = 0 ↔ v i = 0 := by
  constructor
  · intro h; rw [← trivalentPartition_cls_cast hv i, h]; norm_num
  · exact trivalentPartition_cls_of_eq_zero hv

/-- Every class label in `trivalentPartition v hv` lies in `{1, 0, -1}`. -/
theorem trivalentPartition_cls_mem {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    (trivalentPartition v hv).cls i = 1 ∨ (trivalentPartition v hv).cls i = 0 ∨
      (trivalentPartition v hv).cls i = -1 := by
  rcases hv.1 i with h | h | h
  · exact Or.inl (trivalentPartition_cls_of_eq_one hv h)
  · exact Or.inr (Or.inl (trivalentPartition_cls_of_eq_zero hv h))
  · exact Or.inr (Or.inr (trivalentPartition_cls_of_eq_neg_one hv h))

/-- Evaluation of `(Γ.lapMatrix ℝ *ᵥ v) i` for any trivalent vector `v` in terms of part degrees
of `trivalentPartition v hv`. -/
private lemma lapMatrix_mulVec_trivalent_apply {Γ : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] {v : V → ℝ} (hv : IsTrivalentVec v) (i : V) :
    (Γ.lapMatrix ℝ *ᵥ v) i =
      (partDegree Γ (trivalentPartition v hv) 1 i : ℝ) * (v i - 1) +
      (partDegree Γ (trivalentPartition v hv) 0 i : ℝ) * v i +
      (partDegree Γ (trivalentPartition v hv) (-1) i : ℝ) * (v i + 1) := by
  set P := trivalentPartition v hv
  have hlap : (Γ.lapMatrix ℝ *ᵥ v) i = ∑ j : V, if Γ.Adj i j then v i - v j else 0 := by
    have h := congrFun (oddDiffVectorField_zero_id_eq_lapMatrix_mulVec Γ v) i
    rw [oddDiffVectorField_apply, zero_add] at h
    exact h.symm
  have h1 : (partDegree Γ P 1 i : ℝ) * (v i - 1) =
      ∑ j : V, if Γ.Adj i j ∧ P.cls j = 1 then v i - 1 else 0 := by
    rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have h0 : (partDegree Γ P 0 i : ℝ) * v i =
      ∑ j : V, if Γ.Adj i j ∧ P.cls j = 0 then v i else 0 := by
    rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hm1 : (partDegree Γ P (-1) i : ℝ) * (v i + 1) =
      ∑ j : V, if Γ.Adj i j ∧ P.cls j = -1 then v i + 1 else 0 := by
    rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hlap, h1, h0, hm1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : Γ.Adj i j
  · rcases hv.1 j with hj | hj | hj
    · have hc : P.cls j = 1 := trivalentPartition_cls_of_eq_one hv hj
      simp [hadj, hj, hc]
    · have hc : P.cls j = 0 := trivalentPartition_cls_of_eq_zero hv hj
      simp [hadj, hj, hc]
    · have hc : P.cls j = -1 := trivalentPartition_cls_of_eq_neg_one hv hj
      simp [hadj, hj, hc]
  · simp [hadj]

/-- Pointwise eigenvalue identities for a trivalent Laplacian eigenvector:
- at every `+1` vertex `i`, `lam = 2 * d_{-1}(i) + d_0(i)`;
- at every `-1` vertex `j`, `lam = 2 * d_1(j) + d_0(j)`;
- at every `0` vertex `z`, `d_1(z) = d_{-1}(z)`. -/
theorem isTrivalentEigenvector_eigenvalue_eq {Γ : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam) :
    (∀ i, v i = 1 →
      lam = 2 * (partDegree Γ (trivalentPartition v heig.1) (-1) i : ℝ) +
        (partDegree Γ (trivalentPartition v heig.1) 0 i : ℝ)) ∧
    (∀ j, v j = -1 →
      lam = 2 * (partDegree Γ (trivalentPartition v heig.1) 1 j : ℝ) +
        (partDegree Γ (trivalentPartition v heig.1) 0 j : ℝ)) ∧
    (∀ z, v z = 0 →
      partDegree Γ (trivalentPartition v heig.1) 1 z =
        partDegree Γ (trivalentPartition v heig.1) (-1) z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h := congrFun heig.2 i
    rw [lapMatrix_mulVec_trivalent_apply heig.1 i, Pi.smul_apply, smul_eq_mul, hi] at h
    linarith
  · intro j hj
    have h := congrFun heig.2 j
    rw [lapMatrix_mulVec_trivalent_apply heig.1 j, Pi.smul_apply, smul_eq_mul, hj] at h
    linarith
  · intro z hz
    have h := congrFun heig.2 z
    rw [lapMatrix_mulVec_trivalent_apply heig.1 z, Pi.smul_apply, smul_eq_mul, hz] at h
    have heq : (partDegree Γ (trivalentPartition v heig.1) 1 z : ℝ) =
        (partDegree Γ (trivalentPartition v heig.1) (-1) z : ℝ) := by linarith
    exact_mod_cast heq

/-- For an odd-balanced trivalent eigenvector `v` with eigenvalue `lam` and common cross-class and
zero-class degrees `d_pm = d_{-1}(i₀)` and `d_0 = d_0(i₀)` (at any `i₀` with `v i₀ = 1`),
`lam = 2 * d_pm + d_0`, and every `+1` and `-1` vertex shares these exact external degrees. -/
theorem laplacian_eigenvalue_eq_two_mul_add {Γ : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam)
    (hbal : IsOddBalanced Γ (trivalentPartition v heig.1))
    {i₀ : V} (hi₀ : v i₀ = 1) :
    lam = 2 * (partDegree Γ (trivalentPartition v heig.1) (-1) i₀ : ℝ) +
      (partDegree Γ (trivalentPartition v heig.1) 0 i₀ : ℝ) ∧
    (∀ i, v i = 1 →
      partDegree Γ (trivalentPartition v heig.1) (-1) i =
        partDegree Γ (trivalentPartition v heig.1) (-1) i₀ ∧
      partDegree Γ (trivalentPartition v heig.1) 0 i =
        partDegree Γ (trivalentPartition v heig.1) 0 i₀) ∧
    (∀ j, v j = -1 →
      partDegree Γ (trivalentPartition v heig.1) 1 j =
        partDegree Γ (trivalentPartition v heig.1) (-1) i₀ ∧
      partDegree Γ (trivalentPartition v heig.1) 0 j =
        partDegree Γ (trivalentPartition v heig.1) 0 i₀) := by
  refine ⟨(isTrivalentEigenvector_eigenvalue_eq heig).1 i₀ hi₀, ?_, ?_⟩
  · intro i hi
    have hi0' : (trivalentPartition v heig.1).cls i₀ = 1 :=
      trivalentPartition_cls_of_eq_one heig.1 hi₀
    have hi' : (trivalentPartition v heig.1).cls i = 1 :=
      trivalentPartition_cls_of_eq_one heig.1 hi
    exact ⟨hbal.partDegree_eq_of_cls_eq (by omega) (by omega) (by omega),
      hbal.partDegree_eq_of_cls_eq (by omega) (by omega) (by omega)⟩
  · intro j hj
    have hi0' : (trivalentPartition v heig.1).cls i₀ = 1 :=
      trivalentPartition_cls_of_eq_one heig.1 hi₀
    have hj' : (trivalentPartition v heig.1).cls j = -1 :=
      trivalentPartition_cls_of_eq_neg_one heig.1 hj
    have h1 : partDegree Γ (trivalentPartition v heig.1) (-1) i₀ =
        partDegree Γ (trivalentPartition v heig.1) 1 j := by
      simpa using hbal.1 (-1) i₀ j (by omega) (by omega) (by omega)
    have h2 : partDegree Γ (trivalentPartition v heig.1) 0 i₀ =
        partDegree Γ (trivalentPartition v heig.1) 0 j := by
      simpa using hbal.1 0 i₀ j (by omega) (by omega) (by omega)
    exact ⟨h1.symm, h2.symm⟩

/-- Exact characterization of odd-balance for the matched partition induced by a trivalent vector
`v`. -/
theorem isOddBalanced_trivalentPartition_iff {Γ : SimpleGraph V} [Fintype V] [DecidableRel Γ.Adj]
    {v : V → ℝ} (hv : IsTrivalentVec v) :
    IsOddBalanced Γ (trivalentPartition v hv) ↔
      (∀ i j, v i = 1 → v j = -1 →
        partDegree Γ (trivalentPartition v hv) (-1) i =
          partDegree Γ (trivalentPartition v hv) 1 j ∧
        partDegree Γ (trivalentPartition v hv) 0 i =
          partDegree Γ (trivalentPartition v hv) 0 j) ∧
      (∀ z, v z = 0 →
        partDegree Γ (trivalentPartition v hv) 1 z =
          partDegree Γ (trivalentPartition v hv) (-1) z) := by
  set P := trivalentPartition v hv
  have hzero_other : ∀ c : ℤ, c ≠ 1 → c ≠ 0 → c ≠ -1 → ∀ u : V, partDegree Γ P c u = 0 := by
    intro c h1 h0 hm1 u
    apply partDegree_eq_zero_of_not_mem_range
    rintro ⟨w, hw⟩
    have hm := trivalentPartition_cls_mem hv w
    change P.cls w = 1 ∨ P.cls w = 0 ∨ P.cls w = -1 at hm
    rcases hm with h | h | h <;> omega
  constructor
  · intro hbal
    refine ⟨fun i j hi hj ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
    · have hi' : P.cls i = 1 := trivalentPartition_cls_of_eq_one hv hi
      have hj' : P.cls j = -1 := trivalentPartition_cls_of_eq_neg_one hv hj
      simpa using hbal.1 (-1) i j (by omega) (by omega) (by omega)
    · have hi' : P.cls i = 1 := trivalentPartition_cls_of_eq_one hv hi
      have hj' : P.cls j = -1 := trivalentPartition_cls_of_eq_neg_one hv hj
      simpa using hbal.1 0 i j (by omega) (by omega) (by omega)
    · have hz' : P.cls z = 0 := trivalentPartition_cls_of_eq_zero hv hz
      exact hbal.2 1 z hz' (by omega)
  · rintro ⟨hpm, hz⟩
    rw [isOddBalanced_iff]
    refine ⟨?_, ?_⟩
    · intro c i j hi0 hci hij
      have hmi : P.cls i = 1 ∨ P.cls i = 0 ∨ P.cls i = -1 := trivalentPartition_cls_mem hv i
      rcases hmi with hi | hi | hi
      · have hj : P.cls j = -1 := by omega
        have hvi : v i = 1 := (trivalentPartition_cls_eq_one_iff hv i).mp hi
        have hvj : v j = -1 := (trivalentPartition_cls_eq_neg_one_iff hv j).mp hj
        by_cases hc0 : c = 0
        · subst hc0; simpa using (hpm i j hvi hvj).2
        · by_cases hcm1 : c = -1
          · subst hcm1; simpa using (hpm i j hvi hvj).1
          · have hc1 : c ≠ 1 := by omega
            rw [hzero_other c hc1 hc0 hcm1 i, hzero_other (-c) (by omega) (by omega) (by omega) j]
      · exact absurd hi hi0
      · have hj : P.cls j = 1 := by omega
        have hvi : v i = -1 := (trivalentPartition_cls_eq_neg_one_iff hv i).mp hi
        have hvj : v j = 1 := (trivalentPartition_cls_eq_one_iff hv j).mp hj
        by_cases hc0 : c = 0
        · subst hc0; simpa using (hpm j i hvj hvi).2.symm
        · by_cases hc1 : c = 1
          · subst hc1; simpa using (hpm j i hvj hvi).1.symm
          · have hcm1 : c ≠ -1 := by omega
            rw [hzero_other c hc1 hc0 hcm1 i, hzero_other (-c) (by omega) (by omega) (by omega) j]
    · intro c z hz0 hc0
      have hvz : v z = 0 := (trivalentPartition_cls_eq_zero_iff hv z).mp hz0
      by_cases hc1 : c = 1
      · subst hc1; exact hz z hvz
      · by_cases hcm1 : c = -1
        · subst hcm1; simpa using (hz z hvz).symm
        · rw [hzero_other c hc1 hc0 hcm1 z, hzero_other (-c) (by omega) (by omega) (by omega) z]

/-- Every bivalent Laplacian eigenvector induces an odd-balanced matched partition. -/
theorem IsBivalentEigenvector.isOddBalanced {Γ : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] {v : V → ℝ} {lam : ℝ} (heig : IsBivalentEigenvector Γ v lam) :
    IsOddBalanced Γ (trivalentPartition v heig.1.isTrivalentVec) := by
  have htriv := heig.isTrivalentEigenvector
  have h0_zero : ∀ u : V, partDegree Γ (trivalentPartition v htriv.1) 0 u = 0 := fun u ↦ by
    apply partDegree_eq_zero_of_not_mem_range
    rintro ⟨w, hw⟩
    have hvw : v w = 0 := (trivalentPartition_cls_eq_zero_iff htriv.1 w).mp hw
    rcases heig.1.1 w with h | h <;> linarith
  obtain ⟨hpos, hneg, hzero⟩ := isTrivalentEigenvector_eigenvalue_eq htriv
  rw [isOddBalanced_trivalentPartition_iff htriv.1]
  refine ⟨fun i j hi hj ↦ ⟨?_, ?_⟩, hzero⟩
  · have h1 := hpos i hi
    have h2 := hneg j hj
    rw [h0_zero i] at h1
    rw [h0_zero j] at h2
    have heq : (partDegree Γ (trivalentPartition v htriv.1) (-1) i : ℝ) =
        (partDegree Γ (trivalentPartition v htriv.1) 1 j : ℝ) := by linarith
    exact_mod_cast heq
  · rw [h0_zero i, h0_zero j]

/-- Converse for 3-part partitions: every nontrivial odd-balanced matched partition taking values
in `{-1, 0, 1}` defines a trivalent Laplacian eigenvector `v i = (P.cls i : ℝ)` with eigenvalue
`2 * d_{-1}(i₀) + d_0(i₀)` (for any `i₀` with `P.cls i₀ = 1`). -/
theorem isOddBalanced_threePart_isTrivalentEigenvector {Γ : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel Γ.Adj] {P : MatchedPartition V} (hbal : IsOddBalanced Γ P)
    (hvals : ∀ i, P.cls i = 1 ∨ P.cls i = 0 ∨ P.cls i = -1) {i₀ : V} (hi₀ : P.cls i₀ = 1) :
    IsTrivalentEigenvector Γ (fun i ↦ (P.cls i : ℝ))
      (2 * (partDegree Γ P (-1) i₀ : ℝ) + (partDegree Γ P 0 i₀ : ℝ)) := by
  obtain ⟨j₀, hj₀⟩ := P.symm_range 1 ⟨i₀, hi₀⟩
  have hv : IsTrivalentVec (fun i ↦ (P.cls i : ℝ)) := by
    refine ⟨fun i ↦ ?_, ⟨i₀, by simp [hi₀]⟩, ⟨j₀, by simp [hj₀]⟩⟩
    rcases hvals i with h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))
  have hPeq : trivalentPartition (fun i ↦ (P.cls i : ℝ)) hv = P := by
    ext i
    rcases hvals i with h | h | h
    · rw [h, trivalentPartition_cls_of_eq_one hv (by simp [h])]
    · rw [h, trivalentPartition_cls_of_eq_zero hv (by simp [h])]
    · rw [h, trivalentPartition_cls_of_eq_neg_one hv (by simp [h])]
  refine ⟨hv, ?_⟩
  ext i
  rw [lapMatrix_mulVec_trivalent_apply hv i, hPeq, Pi.smul_apply, smul_eq_mul]
  rcases hvals i with hi | hi | hi
  · have hd_pm : partDegree Γ P (-1) i = partDegree Γ P (-1) i₀ :=
      hbal.partDegree_eq_of_cls_eq (by omega) (by omega) (by omega)
    have hd_0 : partDegree Γ P 0 i = partDegree Γ P 0 i₀ :=
      hbal.partDegree_eq_of_cls_eq (by omega) (by omega) (by omega)
    rw [hi, hd_pm, hd_0]; norm_num; ring
  · have hz : partDegree Γ P 1 i = partDegree Γ P (-1) i := hbal.2 1 i hi (by omega)
    rw [hi, hz]; norm_num
  · have hd_pm : partDegree Γ P 1 i = partDegree Γ P (-1) i₀ := by
      simpa using (hbal.1 (-1) i₀ i (by omega) (by omega) (by omega)).symm
    have hd_0 : partDegree Γ P 0 i = partDegree Γ P 0 i₀ := by
      simpa using (hbal.1 0 i₀ i (by omega) (by omega) (by omega)).symm
    rw [hi, hd_pm, hd_0]; norm_num; ring

/-- The only nonconstant affine maps `x ↦ α * x + β` (`α ≠ 0`) on `ℝ` commuting with every odd
monomial `x ↦ x ^ (2 * n + 1)` are `x ↦ x` and `x ↦ -x` (constant maps with `α = 0` and
`β ∈ {-1, 0, 1}` also satisfy the functional equation). -/
theorem linear_commuting_odd_monomials {α β : ℝ} (hα : α ≠ 0)
    (h : ∀ n : ℕ, ∀ x : ℝ, α * x ^ (2 * n + 1) + β = (α * x + β) ^ (2 * n + 1)) :
    (α = 1 ∨ α = -1) ∧ β = 0 := by
  have h1 := h 1
  have h0 : β = β ^ 3 := by simpa using h1 0
  have hp : α + β = (α + β) ^ 3 := by simpa using h1 1
  have hm : -α + β = (-α + β) ^ 3 := by
    have := h1 (-1)
    ring_nf at this ⊢
    linarith
  have hp2 : 8 * α + β = (2 * α + β) ^ 3 := by
    have := h1 2
    ring_nf at this ⊢
    linarith
  have hsum : 6 * α ^ 2 * β = 0 := by nlinarith
  have hβ0 : β = 0 := by
    have hα2 : 6 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
    exact (mul_eq_zero.mp hsum).resolve_left hα2
  subst hβ0
  have hα3 : α * (α - 1) * (α + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hα3 with h12 | h3
  · rcases mul_eq_zero.mp h12 with h0' | h1'
    · exact absurd h0' hα
    · exact ⟨Or.inl (by linarith), rfl⟩
  · exact ⟨Or.inr (by linarith), rfl⟩

end TrivalentEigenvectors

/-! ### Errata counterexamples to Proposition 5 (`prop:odd_iff`) -/

section Prop5Counterexamples

/-- Odd-balanced 5-part matched partition of `pathGraph 5` with `cls = ![1, 2, 0, -2, -1]`. -/
def pathFivePartition : MatchedPartition (Fin 5) :=
  MatchedPartition.ofNeg ![1, 2, 0, -2, -1] (by
    intro i; fin_cases i
    · exact ⟨4, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩)

/-- Class labels of `pathFivePartition`. -/
theorem pathFivePartition_cls (i : Fin 5) :
    pathFivePartition.cls i = (![1, 2, 0, -2, -1] : Fin 5 → ℤ) i := rfl

private lemma isOddBalanced_pathGraph_five :
    IsOddBalanced (pathGraph 5) pathFivePartition := by
  have hdeg : ∀ (c : ℤ) (u : Fin 5),
      partDegree (pathGraph 5) pathFivePartition c u =
        partDegree (pathGraph 5) pathFivePartition (-c) (Fin.revPerm u) := fun c u ↦ by
    rw [partDegree_def, partDegree_def]
    refine Finset.card_bij (fun k _ ↦ Fin.revPerm k) ?_ (fun _ _ _ _ h ↦ Fin.revPerm.injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨by have h1 := hk.1; fin_cases u <;> fin_cases k <;> simp_all [pathGraph_adj],
        by have h2 := hk.2; fin_cases k <;> simp [pathFivePartition_cls] at h2 ⊢ <;> omega⟩
    · intro k hk
      refine ⟨Fin.revPerm.symm k, ?_, Fin.revPerm.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨by have h1 := hk.1; fin_cases u <;> fin_cases k <;> simp_all [pathGraph_adj],
        by have h2 := hk.2; fin_cases k <;> simp [pathFivePartition_cls] at h2 ⊢ <;> omega⟩
  refine ⟨fun c i j hi _ hij ↦ ?_, fun c i hi _ ↦ ?_⟩
  · have hj : j = Fin.revPerm i := by
      fin_cases i <;> fin_cases j <;> simp [pathFivePartition_cls] at hi hij ⊢
    rw [hj]; exact hdeg c i
  · have hi2 : Fin.revPerm i = i := by
      fin_cases i <;> simp [pathFivePartition_cls] at hi ⊢
    simpa [hi2] using hdeg c i

private lemma pathFive_lap_entries (v : Fin 5 → ℝ) (lam : ℝ)
    (heig : (pathGraph 5).lapMatrix ℝ *ᵥ v = lam • v) :
    v 0 - v 1 = lam * v 0 ∧ 2 * v 1 - v 0 - v 2 = lam * v 1 ∧
    2 * v 2 - v 1 - v 3 = lam * v 2 ∧ 2 * v 3 - v 2 - v 4 = lam * v 3 ∧
    v 4 - v 3 = lam * v 4 := by
  have hrow : ∀ i : Fin 5, (∑ j : Fin 5, if (pathGraph 5).Adj i j then v i - v j else 0) =
      lam * v i := fun i ↦ by
    have h1 := congrFun (oddDiffVectorField_zero_id_eq_lapMatrix_mulVec (pathGraph 5) v) i
    rw [oddDiffVectorField_apply, zero_add] at h1
    have h2 := congrFun heig i; rw [Pi.smul_apply, smul_eq_mul] at h2; exact h1.trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (have h := hrow 0; rw [Fin.sum_univ_five] at h; simp [pathGraph_adj] at h; linarith)
    | (have h := hrow 1; rw [Fin.sum_univ_five] at h; simp [pathGraph_adj] at h; linarith)
    | (have h := hrow 2; rw [Fin.sum_univ_five] at h; simp [pathGraph_adj] at h; linarith)
    | (have h := hrow 3; rw [Fin.sum_univ_five] at h; simp [pathGraph_adj] at h; linarith)
    | (have h := hrow 4; rw [Fin.sum_univ_five] at h; simp [pathGraph_adj] at h; linarith)

private lemma pathFive_no_trivalent_v0_one {v : Fin 5 → ℝ} {lam : ℝ}
    (hv : IsTrivalentVec v) (heig : (pathGraph 5).lapMatrix ℝ *ᵥ v = lam • v)
    (hv0 : v 0 = 1) : False := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := pathFive_lap_entries v lam heig
  rcases hv.1 1 with hv1 | hv1 | hv1
  · have hlam : lam = 0 := by nlinarith
    have hv2 : v 2 = 1 := by nlinarith
    have hv3 : v 3 = 1 := by nlinarith
    have hv4 : v 4 = 1 := by nlinarith
    obtain ⟨j, hj⟩ := hv.2.2
    fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hj <;> linarith
  · have hlam : lam = 1 := by nlinarith
    have hv2 : v 2 = -1 := by nlinarith
    have hv3 : v 3 = -1 := by nlinarith
    have hv4 : v 4 = 0 := by nlinarith
    nlinarith
  · have hlam : lam = 2 := by nlinarith
    have hv2 : v 2 = -1 := by nlinarith
    have hv3 : v 3 = 1 := by nlinarith
    have hv4 : v 4 = 1 := by nlinarith
    nlinarith

/-- Connected counterexample refuting the forward implication of the odd-balanced vs. trivalent
characterization: the connected graph `pathGraph 5` admits the nontrivial odd-balanced matched
partition `pathFivePartition`, yet is neither trivalent nor bivalent. -/
theorem pathGraph_five_oddBalanced_not_trivalent :
    (pathGraph 5).Connected ∧
      IsOddBalanced (pathGraph 5) pathFivePartition ∧
      pathFivePartition.cls 0 ≠ 0 ∧
      ¬ IsTrivalentGraph (pathGraph 5) ∧
      ¬ IsBivalentGraph (pathGraph 5) := by
  have hnot_triv : ¬ IsTrivalentGraph (pathGraph 5) := by
    rintro ⟨v, lam, hv, heig⟩
    obtain ⟨e0, e1, e2, e3, _⟩ := pathFive_lap_entries v lam heig
    rcases hv.1 0 with hv0 | hv0 | hv0
    · exact pathFive_no_trivalent_v0_one hv heig hv0
    · have hv1 : v 1 = 0 := by rw [hv0, mul_zero, zero_sub, neg_eq_zero] at e0; exact e0
      have hv2 : v 2 = 0 := by rw [hv0, hv1] at e1; linarith [mul_zero lam]
      have hv3 : v 3 = 0 := by rw [hv1, hv2] at e2; linarith [mul_zero lam]
      have hv4 : v 4 = 0 := by rw [hv2, hv3] at e3; linarith [mul_zero lam]
      obtain ⟨i, hi⟩ := hv.2.1
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hi <;> linarith
    · have hnv : IsTrivalentVec (-v) := by
        refine ⟨fun i ↦ ?_, let ⟨j, hj⟩ := hv.2.2; ⟨j, by simp [hj]⟩,
          let ⟨i, hi⟩ := hv.2.1; ⟨i, by simp [hi]⟩⟩
        rcases hv.1 i with h | h | h
        · exact Or.inr (Or.inr (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inl (by simp [h])
      exact pathFive_no_trivalent_v0_one hnv (by rw [Matrix.mulVec_neg, heig, smul_neg])
        (by simp [hv0])
  have hconn : (pathGraph 5).Connected := by
    have h01 : (pathGraph 5).Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have h12 : (pathGraph 5).Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have h23 : (pathGraph 5).Reachable 2 3 := SimpleGraph.Adj.reachable (by decide)
    have h34 : (pathGraph 5).Reachable 3 4 := SimpleGraph.Adj.reachable (by decide)
    have h0 : ∀ k : Fin 5, (pathGraph 5).Reachable 0 k := fun k ↦ by
      fin_cases k
      · exact SimpleGraph.Reachable.refl 0
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact ((h01.trans h12).trans h23).trans h34
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)
  exact ⟨hconn, isOddBalanced_pathGraph_five, by decide, hnot_triv,
    fun hb ↦ hnot_triv hb.isTrivalentGraph⟩

/-- The connected 7-vertex graph $H_7$ with edges
`{0,1}, {0,2}, {1,4}, {1,5}, {3,4}, {3,5}, {4,6}` admitting a trivalent eigenvector without any
nontrivial odd-balanced matched partition. -/
def counterexampleH7 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun u v : Fin 7 ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨
    (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 6))

/-- Explicit adjacency relation of `counterexampleH7`. -/
theorem counterexampleH7_adj (u v : Fin 7) :
    counterexampleH7.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := by
  simp only [counterexampleH7, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency instance for `counterexampleH7`. -/
instance instDecidableRelCounterexampleH7Adj : DecidableRel counterexampleH7.Adj :=
  fun u v ↦ decidable_of_iff _ (counterexampleH7_adj u v).symm

/-- `counterexampleH7` is connected. -/
theorem counterexampleH7_connected : counterexampleH7.Connected := by
  have h10 : counterexampleH7.Reachable 1 0 := SimpleGraph.Adj.reachable (by decide)
  have h02 : counterexampleH7.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
  have h14 : counterexampleH7.Reachable 1 4 := SimpleGraph.Adj.reachable (by decide)
  have h43 : counterexampleH7.Reachable 4 3 := SimpleGraph.Adj.reachable (by decide)
  have h15 : counterexampleH7.Reachable 1 5 := SimpleGraph.Adj.reachable (by decide)
  have h46 : counterexampleH7.Reachable 4 6 := SimpleGraph.Adj.reachable (by decide)
  have h1 : ∀ k : Fin 7, counterexampleH7.Reachable 1 k := fun k ↦ by
    fin_cases k
    · exact h10
    · exact SimpleGraph.Reachable.refl 1
    · exact h10.trans h02
    · exact h14.trans h43
    · exact h14
    · exact h15
    · exact h14.trans h46
  exact SimpleGraph.Connected.mk fun u v ↦ (h1 u).symm.trans (h1 v)

private lemma h7_pd0 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 0 =
      (if P.cls 1 = c then 1 else 0) + (if P.cls 2 = c then 1 else 0) := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd1 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 1 =
      (if P.cls 0 = c then 1 else 0) + (if P.cls 4 = c then 1 else 0) +
      (if P.cls 5 = c then 1 else 0) := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd2 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 2 = if P.cls 0 = c then 1 else 0 := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd3 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 3 =
      (if P.cls 4 = c then 1 else 0) + (if P.cls 5 = c then 1 else 0) := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd4 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 4 =
      (if P.cls 1 = c then 1 else 0) + (if P.cls 3 = c then 1 else 0) +
      (if P.cls 6 = c then 1 else 0) := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd5 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 5 =
      (if P.cls 1 = c then 1 else 0) + (if P.cls 3 = c then 1 else 0) := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

private lemma h7_pd6 (P : MatchedPartition (Fin 7)) (c : ℤ) :
    partDegree counterexampleH7 P c 6 = if P.cls 4 = c then 1 else 0 := by
  rw [partDegree_eq_sum_adj, Fin.sum_univ_seven]; simp [counterexampleH7_adj]

/-- The trivalent vector `![1, 1, -1, -1, 0, 0, 0]` is a Laplacian eigenvector of
`counterexampleH7` with eigenvalue `2`, yet its induced matched partition is not odd-balanced. -/
theorem counterexampleH7_trivalent_not_oddBalanced :
    let v : Fin 7 → ℝ := ![1, 1, -1, -1, 0, 0, 0]
    ∃ hv : IsTrivalentVec v,
      IsTrivalentEigenvector counterexampleH7 v 2 ∧
      IsTrivalentGraph counterexampleH7 ∧
      ¬ IsOddBalanced counterexampleH7 (trivalentPartition v hv) := by
  intro v
  have hv : IsTrivalentVec v := ⟨fun i ↦ by fin_cases i <;> simp [v], ⟨0, by simp [v]⟩,
    ⟨2, by simp [v]⟩⟩
  have heig : IsTrivalentEigenvector counterexampleH7 v 2 := by
    refine ⟨hv, ?_⟩
    ext i
    have h := congrFun (oddDiffVectorField_zero_id_eq_lapMatrix_mulVec counterexampleH7 v) i
    rw [oddDiffVectorField_apply, zero_add] at h
    rw [← h, Fin.sum_univ_seven, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [v, counterexampleH7_adj] <;> norm_num
  refine ⟨hv, heig, ⟨v, 2, heig⟩, fun hbal ↦ ?_⟩
  have h0 : (trivalentPartition v hv).cls 0 = 1 := trivalentPartition_cls_of_eq_one hv (by simp [v])
  have h1 : (trivalentPartition v hv).cls 1 = 1 := trivalentPartition_cls_of_eq_one hv (by simp [v])
  have h2 : (trivalentPartition v hv).cls 2 = -1 :=
    trivalentPartition_cls_of_eq_neg_one hv (by simp [v])
  have h4 : (trivalentPartition v hv).cls 4 = 0 :=
    trivalentPartition_cls_of_eq_zero hv (by simp [v])
  have h5 : (trivalentPartition v hv).cls 5 = 0 :=
    trivalentPartition_cls_of_eq_zero hv (by simp [v])
  have hdeg := hbal.partDegree_eq_of_cls_eq (c := 0) (i := 0) (j := 1)
    (by omega) (by omega) (by omega)
  rw [h7_pd0, h7_pd1, h0, h1, h2, h4, h5] at hdeg; norm_num at hdeg

private lemma h7_deg1_zero_2 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h2 : P.cls 2 = 0) : P.cls 0 = 0 := by
  by_contra h0; have h := hbal.2 (P.cls 0) 2 h2 h0
  rw [h7_pd2, h7_pd2] at h; split_ifs at h <;> omega

private lemma h7_deg1_zero_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 = 0) : P.cls 4 = 0 := by
  by_contra h4; have h := hbal.2 (P.cls 4) 6 h6 h4
  rw [h7_pd6, h7_pd6] at h; split_ifs at h <;> omega

private lemma h7_cls_ne_cls2 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h2 : P.cls 2 ≠ 0) : P.cls 0 ≠ P.cls 2 := by
  obtain ⟨w, hadj, hw⟩ := hbal.exists_adj_ne_cls_of_connected counterexampleH7_connected h2
  rw [counterexampleH7_adj] at hadj; have hw0 : w = 0 := by fin_cases w <;> simp_all
  exact hw0 ▸ hw

private lemma h7_cls_ne_cls6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 4 ≠ P.cls 6 := by
  obtain ⟨w, hadj, hw⟩ := hbal.exists_adj_ne_cls_of_connected counterexampleH7_connected h6
  rw [counterexampleH7_adj] at hadj; have hw4 : w = 4 := by fin_cases w <;> simp_all
  exact hw4 ▸ hw

private lemma h7_cls_4_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 4 ≠ -P.cls 6 := by
  intro h4
  have hc1 : P.cls 1 = -P.cls 6 := by
    by_contra h1; have h := hbal.1 (-P.cls 1) 6 4 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd4] at h; split_ifs at h <;> omega
  have hc3 : P.cls 3 = -P.cls 6 := by
    by_contra h3; have h := hbal.1 (-P.cls 3) 6 4 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd4] at h; split_ifs at h <;> omega
  have h3eq := hbal.partDegree_eq_of_cls_eq (c := P.cls 6) (i := 3) (j := 4)
    (by omega) (by omega) (by omega)
  rw [h7_pd3, h7_pd4] at h3eq
  have hc5 : P.cls 5 = P.cls 6 := by split_ifs at h3eq <;> omega
  have h5eq := hbal.partDegree_eq_of_cls_eq (c := -P.cls 6) (i := 5) (j := 6)
    (by omega) (by omega) (by omega)
  rw [h7_pd5, h7_pd6] at h5eq; simp [hc1, hc3, h4] at h5eq

private lemma h7_cls_5_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 5 ≠ -P.cls 6 := by
  intro h5
  have h4ne6 := h7_cls_ne_cls6 hbal h6; have h4nen6 := h7_cls_4_ne_neg_6 hbal h6
  have h5_d := hbal.1 (P.cls 4) 6 5 h6 h4ne6 (by omega); rw [h7_pd6, h7_pd5] at h5_d
  have h13 : (P.cls 1 = -P.cls 4 ∧ P.cls 3 = -P.cls 6) ∨
      (P.cls 3 = -P.cls 4 ∧ P.cls 1 = -P.cls 6) := by
    have h1_opt : P.cls 1 = -P.cls 4 ∨ P.cls 1 = -P.cls 6 := by
      by_contra h1; push Not at h1
      have hd := hbal.1 (-P.cls 1) 6 5 h6 (by omega) (by omega)
      rw [h7_pd6, h7_pd5] at hd; split_ifs at hd <;> omega
    have h3_opt : P.cls 3 = -P.cls 4 ∨ P.cls 3 = -P.cls 6 := by
      by_contra h3; push Not at h3
      have hd := hbal.1 (-P.cls 3) 6 5 h6 (by omega) (by omega)
      rw [h7_pd6, h7_pd5] at hd; split_ifs at hd <;> omega
    rcases h1_opt with h1 | h1 <;> rcases h3_opt with h3 | h3
    · exfalso; split_ifs at h5_d; omega
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h3, h1⟩
    · exfalso; split_ifs at h5_d <;> omega
  by_cases h40 : P.cls 4 = 0
  · rcases h13 with ⟨h1, h3⟩ | ⟨h3, h1⟩
    · rw [h40, neg_zero] at h1
      have h1b := hbal.2 (-P.cls 6) 1 h1 (by omega); rw [h7_pd1, h7_pd1] at h1b
      have h0eq : P.cls 0 = P.cls 6 := by split_ifs at h1b <;> omega
      have h0d := hbal.partDegree_eq_of_cls_eq (c := P.cls 2) (i := 0) (j := 6) (by omega)
        (fun h2eq ↦ h7_cls_ne_cls2 hbal (by omega) (by omega)) (by omega)
      rw [h7_pd0, h7_pd6] at h0d
      have h2eq : P.cls 2 = 0 := by split_ifs at h0d <;> omega
      have h00 := h7_deg1_zero_2 hbal h2eq; omega
    · rw [h40, neg_zero] at h3
      have h3b := hbal.2 (-P.cls 6) 3 h3 (by omega); rw [h7_pd3, h7_pd3] at h3b
      split_ifs at h3b <;> omega
  · rcases h13 with ⟨h1, h3⟩ | ⟨h3, h1⟩
    · have h41 := hbal.1 (-P.cls 6) 4 1 h40 (by omega) (by omega); rw [h7_pd4, h7_pd1] at h41
      have h0eq : P.cls 0 = P.cls 6 := by split_ifs at h41 <;> omega
      have h06 := hbal.partDegree_eq_of_cls_eq (c := -P.cls 4) (i := 0) (j := 6)
        (by omega) (by omega) (by omega)
      rw [h7_pd0, h7_pd6] at h06; split_ifs at h06 <;> omega
    · have h43 := hbal.1 (-P.cls 6) 4 3 h40 (by omega) (by omega); rw [h7_pd4, h7_pd3] at h43
      split_ifs at h43 <;> omega

private lemma h7_cls_3_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 3 ≠ -P.cls 6 := by
  intro h3
  have h4ne6 := h7_cls_ne_cls6 hbal h6; have h4nen6 := h7_cls_4_ne_neg_6 hbal h6
  have h5nen6 := h7_cls_5_ne_neg_6 hbal h6
  have h40 : P.cls 4 = 0 := by
    by_contra h4; have hd := hbal.1 (-P.cls 4) 6 3 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd3] at hd; split_ifs at hd <;> omega
  have hd := hbal.1 (0 : ℤ) 6 3 h6 (by omega) (by omega); rw [h7_pd6, h7_pd3] at hd
  have h5ne0 : P.cls 5 ≠ 0 := by split_ifs at hd <;> omega
  have hd5 := hbal.1 (-P.cls 5) 6 3 h6 (by omega) (by omega); rw [h7_pd6, h7_pd3] at hd5
  split_ifs at hd5 <;> omega

private lemma h7_cls_1_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 1 ≠ -P.cls 6 := by
  intro h1
  have h4ne6 := h7_cls_ne_cls6 hbal h6; have h4nen6 := h7_cls_4_ne_neg_6 hbal h6
  have h5nen6 := h7_cls_5_ne_neg_6 hbal h6
  have h40 : P.cls 4 = 0 := by
    by_contra h4; have hd := hbal.1 (-P.cls 4) 6 1 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd1] at hd; split_ifs at hd <;> omega
  have hd := hbal.1 (0 : ℤ) 6 1 h6 (by omega) (by omega); rw [h7_pd6, h7_pd1] at hd
  have h5ne0 : P.cls 5 ≠ 0 := by split_ifs at hd <;> omega
  have hd5 := hbal.1 (-P.cls 5) 6 1 h6 (by omega) (by omega); rw [h7_pd6, h7_pd1] at hd5
  split_ifs at hd5 <;> omega

private lemma h7_cls_0_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 0 ≠ -P.cls 6 := by
  intro h0
  have h4ne6 := h7_cls_ne_cls6 hbal h6; have h1nen6 := h7_cls_1_ne_neg_6 hbal h6
  have h2ne0 : P.cls 2 ≠ -P.cls 6 := fun h2 ↦ h7_cls_ne_cls2 hbal (by omega) (by omega)
  have h1eq : P.cls 1 = -P.cls 4 := by
    by_contra h1; have hd := hbal.1 (-P.cls 1) 6 0 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd0] at hd; split_ifs at hd <;> omega
  have h2eq : P.cls 2 = -P.cls 4 := by
    by_contra h2; have hd := hbal.1 (-P.cls 2) 6 0 h6 (by omega) (by omega)
    rw [h7_pd6, h7_pd0] at hd; split_ifs at hd <;> omega
  have hd := hbal.1 (P.cls 4) 6 0 h6 h4ne6 (by omega); rw [h7_pd6, h7_pd0] at hd
  split_ifs at hd; omega

private lemma h7_cls_2_ne_neg_6 {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) (h6 : P.cls 6 ≠ 0) : P.cls 2 ≠ -P.cls 6 := by
  intro h2
  have h4ne6 := h7_cls_ne_cls6 hbal h6; have h4nen6 := h7_cls_4_ne_neg_6 hbal h6
  have hd := hbal.1 (P.cls 4) 6 2 h6 h4ne6 (by omega); rw [h7_pd6, h7_pd2] at hd
  have h0eq : P.cls 0 = -P.cls 4 := by split_ifs at hd <;> omega
  by_cases h40 : P.cls 4 = 0
  · rw [h40, neg_zero] at h0eq
    have h0b := hbal.2 (-P.cls 6) 0 h0eq (by omega); rw [h7_pd0, h7_pd0] at h0b
    have h1eq : P.cls 1 = P.cls 6 := by split_ifs at h0b <;> omega
    have h16 := hbal.partDegree_eq_of_cls_eq (c := 0) (i := 1) (j := 6)
      (by omega) (by omega) (by omega)
    rw [h7_pd1, h7_pd6] at h16; split_ifs at h16 <;> omega
  · have h13_eq : P.cls 1 = P.cls 4 ∨ P.cls 3 = P.cls 4 := by
      by_contra hno; push Not at hno
      have hd1 := hbal.1 (P.cls 1) 4 0 h40 hno.1 (by omega)
      have hd3 := hbal.1 (P.cls 3) 4 0 h40 hno.2 (by omega)
      rw [h7_pd4, h7_pd0] at hd1 hd3
      by_cases h16 : P.cls 1 = P.cls 6
      · have h16_d := hbal.partDegree_eq_of_cls_eq (c := -P.cls 4) (i := 1) (j := 6)
          (by omega) (by omega) (by omega)
        rw [h7_pd1, h7_pd6] at h16_d; split_ifs at h16_d <;> omega
      · by_cases h36 : P.cls 3 = P.cls 6
        · have hd6 := hbal.1 (P.cls 6) 4 0 h40 (by omega) (by omega)
          rw [h7_pd4, h7_pd0] at hd6
          exact h7_cls_1_ne_neg_6 hbal h6 (by split_ifs at hd6 <;> omega)
        · have h10 : P.cls 1 = 0 := by split_ifs at hd1 <;> omega
          have h30 : P.cls 3 = 0 := by split_ifs at hd3 <;> omega
          have hd0 := hbal.1 (0 : ℤ) 4 0 h40 (by omega) (by omega)
          rw [h7_pd4, h7_pd0] at hd0; split_ifs at hd0 <;> omega
    rcases h13_eq with h1eq | h3eq
    · have h14_n4 := hbal.partDegree_eq_of_cls_eq (c := -P.cls 4) (i := 1) (j := 4)
        (by omega) (by omega) (by omega)
      rw [h7_pd1, h7_pd4] at h14_n4
      have h3eq : P.cls 3 = -P.cls 4 := by split_ifs at h14_n4 <;> omega
      have h14_6 := hbal.partDegree_eq_of_cls_eq (c := P.cls 6) (i := 1) (j := 4)
        (by omega) (by omega) (by omega)
      rw [h7_pd1, h7_pd4] at h14_6
      have h5eq : P.cls 5 = P.cls 6 := by split_ifs at h14_6 <;> omega
      have h30 := hbal.partDegree_eq_of_cls_eq (c := P.cls 6) (i := 3) (j := 0)
        (by omega) (by omega) (by omega)
      rw [h7_pd3, h7_pd0] at h30; split_ifs at h30 <;> omega
    · have h34_6 := hbal.partDegree_eq_of_cls_eq (c := P.cls 6) (i := 3) (j := 4)
        (by omega) (by omega) (by omega)
      rw [h7_pd3, h7_pd4] at h34_6
      have h5eq : P.cls 5 = P.cls 6 := by split_ifs at h34_6 <;> omega
      have h56_4 := hbal.partDegree_eq_of_cls_eq (c := P.cls 4) (i := 5) (j := 6)
        (by omega) (by omega) (by omega)
      rw [h7_pd5, h7_pd6] at h56_4
      have h1ne4 : P.cls 1 ≠ P.cls 4 := by split_ifs at h56_4 <;> omega
      have h1eq : P.cls 1 = P.cls 6 := by
        by_contra h1ne6
        have h56_1 := hbal.partDegree_eq_of_cls_eq (c := P.cls 1) (i := 5) (j := 6)
          (by omega) (by omega) (by omega)
        rw [h7_pd5, h7_pd6] at h56_1; split_ifs at h56_1 <;> omega
      have h16 := hbal.partDegree_eq_of_cls_eq (c := -P.cls 4) (i := 1) (j := 6)
        (by omega) (by omega) (by omega)
      rw [h7_pd1, h7_pd6] at h16; split_ifs at h16 <;> omega

/-- Connected counterexample refuting the converse implication of the odd-balanced vs. trivalent
characterization: although `counterexampleH7` is connected and trivalent, every odd-balanced
matched partition of `counterexampleH7` is identically `0`. -/
theorem counterexampleH7_no_nontrivial_oddBalanced {P : MatchedPartition (Fin 7)}
    (hbal : IsOddBalanced counterexampleH7 P) : ∀ i : Fin 7, P.cls i = 0 := by
  have h6 : P.cls 6 = 0 := by
    by_contra h6; obtain ⟨j, hj⟩ := P.symm_range (P.cls 6) ⟨6, rfl⟩
    fin_cases j
    · exact h7_cls_0_ne_neg_6 hbal h6 hj
    · exact h7_cls_1_ne_neg_6 hbal h6 hj
    · exact h7_cls_2_ne_neg_6 hbal h6 hj
    · exact h7_cls_3_ne_neg_6 hbal h6 hj
    · exact h7_cls_4_ne_neg_6 hbal h6 hj
    · exact h7_cls_5_ne_neg_6 hbal h6 hj
    · change P.cls 6 = -P.cls 6 at hj; exact h6 (by omega)
  have h4 : P.cls 4 = 0 := h7_deg1_zero_6 hbal h6
  have h1 : P.cls 1 = 0 := by
    by_contra h1
    have h4b := hbal.2 (P.cls 1) 4 h4 h1; rw [h7_pd4, h7_pd4] at h4b
    have h3 : P.cls 3 = -P.cls 1 := by split_ifs at h4b <;> omega
    have h13_0 := hbal.1 (0 : ℤ) 1 3 h1 (by omega) (by omega); rw [h7_pd1, h7_pd3] at h13_0
    have h0ne0 : P.cls 0 ≠ 0 := by split_ifs at h13_0 <;> omega
    by_cases h01 : P.cls 0 = P.cls 1
    · have h03 := hbal.1 (0 : ℤ) 0 3 (by omega) (by omega) (by omega); rw [h7_pd0, h7_pd3] at h03
      exact h0ne0 (h7_deg1_zero_2 hbal (by split_ifs at h03 <;> omega))
    · have h13_c0 := hbal.1 (P.cls 0) 1 3 h1 h01 (by omega); rw [h7_pd1, h7_pd3] at h13_c0
      have h5eq : P.cls 5 = -P.cls 0 := by split_ifs at h13_c0 <;> omega
      by_cases h51 : P.cls 5 = P.cls 1
      · have h53 := hbal.1 (0 : ℤ) 5 3 (by omega) (by omega) (by omega)
        rw [h7_pd5, h7_pd3] at h53; split_ifs at h53 <;> omega
      · have h13_c5 := hbal.1 (P.cls 5) 1 3 h1 h51 (by omega)
        rw [h7_pd1, h7_pd3] at h13_c5; split_ifs at h13_c5 <;> omega
  have h3 : P.cls 3 = 0 := by
    by_contra h3; have h := hbal.2 (P.cls 3) 4 h4 h3; rw [h7_pd4, h7_pd4] at h
    split_ifs at h <;> omega
  have h5 : P.cls 5 = 0 := by
    by_contra h5; have h := hbal.2 (P.cls 5) 3 h3 h5; rw [h7_pd3, h7_pd3] at h
    split_ifs at h <;> omega
  have h0 : P.cls 0 = 0 := by
    by_contra h0; have h := hbal.2 (P.cls 0) 1 h1 h0; rw [h7_pd1, h7_pd1] at h
    split_ifs at h <;> omega
  have h2 : P.cls 2 = 0 := by
    by_contra h2; have h := hbal.2 (P.cls 2) 0 h0 h2; rw [h7_pd0, h7_pd0] at h
    split_ifs at h <;> omega
  intro i; fin_cases i <;> assumption

end Prop5Counterexamples

/-! ### 1-d.o.f. reduced system, Hamiltonian, and fourth-order Taylor expansion -/

section ReducedSystem

/-- Position component of the 1-d.o.f. reduced vector field:
$\dot{x} = y + \kappa d_\pm G_{01}(2x, 2y) + \kappa d_0 G_{01}(x, y)$. -/
noncomputable def reducedVectorFieldF (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (κ x y : ℝ) : ℝ :=
  y + κ * (dpm : ℝ) * G.partialY (2 * x) (2 * y) + κ * (d0 : ℝ) * G.partialY x y

/-- Momentum component of the 1-d.o.f. reduced vector field:
$\dot{y} = -\sin x - \kappa d_\pm G_{10}(2x, 2y) - \kappa d_0 G_{10}(x, y)$. -/
noncomputable def reducedVectorFieldG (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (κ x y : ℝ) : ℝ :=
  -Real.sin x - κ * (dpm : ℝ) * G.partialX (2 * x) (2 * y) - κ * (d0 : ℝ) * G.partialX x y

/-- The 1-d.o.f. reduced Hamiltonian:
$K(x, y) = \frac{1}{2} y^2 - \cos x + \kappa \frac{d_\pm}{2} G(2x, 2y) + \kappa d_0 G(x, y)$. -/
noncomputable def reducedHamiltonian (G : DiffusiveInteraction) (dpm d0 : ℕ)
    (κ x y : ℝ) : ℝ :=
  y ^ 2 / 2 - Real.cos x + κ * ((dpm : ℝ) / 2) * G.toFun (2 * x, 2 * y) +
    κ * (d0 : ℝ) * G.toFun (x, y)

/-- Definitional unfolding of `Papers.arxiv_2408_02352.reducedVectorFieldF`. -/
lemma reducedVectorFieldF_def (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x y : ℝ) :
    reducedVectorFieldF G dpm d0 κ x y =
      y + κ * (dpm : ℝ) * G.partialY (2 * x) (2 * y) + κ * (d0 : ℝ) * G.partialY x y := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.reducedVectorFieldG`. -/
lemma reducedVectorFieldG_def (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x y : ℝ) :
    reducedVectorFieldG G dpm d0 κ x y =
      -Real.sin x - κ * (dpm : ℝ) * G.partialX (2 * x) (2 * y) -
        κ * (d0 : ℝ) * G.partialX x y := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.reducedHamiltonian`. -/
lemma reducedHamiltonian_def (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x y : ℝ) :
    reducedHamiltonian G dpm d0 κ x y =
      y ^ 2 / 2 - Real.cos x + κ * ((dpm : ℝ) / 2) * G.toFun (2 * x, 2 * y) +
        κ * (d0 : ℝ) * G.toFun (x, y) := rfl

private lemma sum_adj_odd_trivalent {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {v : V → ℝ} (hv : IsTrivalentVec v)
    (hbal : IsOddBalanced Γ (trivalentPartition v hv))
    {dpm d0 : ℕ}
    (hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v hv) (-1) i = dpm)
    (hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v hv) 0 i = d0)
    (H : ℝ → ℝ → ℝ) (hodd : ∀ a b, H (-a) (-b) = -H a b) (h00 : H 0 0 = 0)
    (x y : ℝ) (i : V) :
    (∑ j : V, if Γ.Adj i j then H (x * v i - x * v j) (y * v i - y * v j) else 0) =
      ((dpm : ℝ) * H (2 * x) (2 * y) + (d0 : ℝ) * H x y) * v i := by
  set P := trivalentPartition v hv
  have hsum_split : ∀ (a b c : ℝ),
      (∑ j : V, if Γ.Adj i j then
          (if P.cls j = 1 then a else if P.cls j = 0 then b else c) else 0) =
        (partDegree Γ P 1 i : ℝ) * a + (partDegree Γ P 0 i : ℝ) * b +
        (partDegree Γ P (-1) i : ℝ) * c := fun a b c ↦ by
    have h1 : (partDegree Γ P 1 i : ℝ) * a =
        ∑ j : V, if Γ.Adj i j ∧ P.cls j = 1 then a else 0 := by
      rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have h0 : (partDegree Γ P 0 i : ℝ) * b =
        ∑ j : V, if Γ.Adj i j ∧ P.cls j = 0 then b else 0 := by
      rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hm1 : (partDegree Γ P (-1) i : ℝ) * c =
        ∑ j : V, if Γ.Adj i j ∧ P.cls j = -1 then c else 0 := by
      rw [partDegree_eq_sum_adj, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [h1, h0, hm1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : Γ.Adj i j
    · rcases trivalentPartition_cls_mem hv j with hj | hj | hj <;>
        simp [hadj, show P.cls j = _ from hj]
    · simp [hadj]
  have hbal_neg : ∀ j, v j = -1 → partDegree Γ P 1 j = dpm ∧ partDegree Γ P 0 j = d0 := by
    intro j hj; obtain ⟨i₀, hi₀⟩ := hv.2.1
    have hiff := (isOddBalanced_trivalentPartition_iff hv).mp hbal
    exact ⟨(hiff.1 i₀ j hi₀ hj).1.symm.trans (hdpm i₀ hi₀),
      (hiff.1 i₀ j hi₀ hj).2.symm.trans (hd0 i₀ hi₀)⟩
  rcases hv.1 i with hi | hi | hi
  · have heq : (∑ j : V, if Γ.Adj i j then H (x * v i - x * v j) (y * v i - y * v j) else 0) =
        ∑ j : V, if Γ.Adj i j then
          (if P.cls j = 1 then (0 : ℝ) else if P.cls j = 0 then H x y else H (2 * x) (2 * y))
        else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hadj : Γ.Adj i j
      · rcases hv.1 j with hj | hj | hj
        · simp [hadj, hi, hj, P, h00]
        · simp [hadj, hi, hj, P]
        · have hc : P.cls j = -1 := trivalentPartition_cls_of_eq_neg_one hv hj
          simp only [hadj, hi, hj, hc, ↓reduceIte, mul_one, mul_neg, sub_neg_eq_add,
            show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide]
          rw [two_mul, two_mul]
      · simp [hadj]
    rw [heq, hsum_split, hdpm i hi, hd0 i hi, hi]; ring
  · have hz := ((isOddBalanced_trivalentPartition_iff hv).mp hbal).2 i hi
    have heq : (∑ j : V, if Γ.Adj i j then H (x * v i - x * v j) (y * v i - y * v j) else 0) =
        ∑ j : V, if Γ.Adj i j then
          (if P.cls j = 1 then -H x y else if P.cls j = 0 then (0 : ℝ) else H x y)
        else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hadj : Γ.Adj i j
      · rcases hv.1 j with hj | hj | hj
        · simp only [hadj, hi, hj, P, trivalentPartition_cls_of_eq_one hv hj, ↓reduceIte,
            mul_zero, mul_one, zero_sub]
          exact hodd x y
        · simp [hadj, hi, hj, P, h00]
        · simp [hadj, hi, hj, P]
      · simp [hadj]
    rw [heq, hsum_split, hz, hi]; ring
  · obtain ⟨h1j, h0j⟩ := hbal_neg i hi
    have heq : (∑ j : V, if Γ.Adj i j then H (x * v i - x * v j) (y * v i - y * v j) else 0) =
        ∑ j : V, if Γ.Adj i j then
          (if P.cls j = 1 then -H (2 * x) (2 * y) else if P.cls j = 0 then -H x y else (0 : ℝ))
        else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hadj : Γ.Adj i j
      · rcases hv.1 j with hj | hj | hj
        · simp only [hadj, hi, hj, P, trivalentPartition_cls_of_eq_one hv hj, ↓reduceIte,
            mul_neg, mul_one]
          rw [show -x - x = -(2 * x) by ring, show -y - y = -(2 * y) by ring, hodd]
        · simp only [hadj, hi, hj, P, trivalentPartition_cls_of_eq_zero hv hj, ↓reduceIte,
            mul_neg, mul_one, mul_zero, sub_zero, show (0 : ℤ) ≠ 1 by decide]
          exact hodd x y
        · simp [hadj, hi, hj, P, h00]
      · simp [hadj]
    rw [heq, hsum_split, h1j, h0j, hi]; ring

/-- Restriction of the full coupled-pendula vector field to the 1-d.o.f. anti-synchrony subspace
spanned by an odd-balanced trivalent eigenvector `v` with common external degrees `dpm` and `d0`. -/
theorem vectorField_trivalent_eq_reduced {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ x y : ℝ)
    {v : V → ℝ} {lam : ℝ} (heig : IsTrivalentEigenvector Γ v lam)
    (hbal : IsOddBalanced Γ (trivalentPartition v heig.1))
    {dpm d0 : ℕ}
    (hdpm : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) (-1) i = dpm)
    (hd0 : ∀ i, v i = 1 → partDegree Γ (trivalentPartition v heig.1) 0 i = d0) :
    vectorField Γ G κ (x • v, y • v) =
      (reducedVectorFieldF G dpm d0 κ x y • v, reducedVectorFieldG G dpm d0 κ x y • v) := by
  apply Prod.ext
  · funext i
    simp only [vectorField_fst, vectorFieldQ_def, Pi.smul_apply, smul_eq_mul]
    rw [show y * v i + κ * ∑ j : V, (if Γ.Adj i j then
        G.partialY (x * v i - x * v j) (y * v i - y * v j) else 0) =
        reducedVectorFieldF G dpm d0 κ x y * v i by
      rw [sum_adj_odd_trivalent heig.1 hbal hdpm hd0 G.partialY G.partialY_neg
        (G.partialY_zero_snd 0) x y i, reducedVectorFieldF_def]; ring]
  · funext i
    simp only [vectorField_snd, vectorFieldP_def, Pi.smul_apply, smul_eq_mul]
    rw [sum_adj_odd_trivalent heig.1 hbal hdpm hd0 G.partialX G.partialX_neg
      (G.partialX_zero_fst 0) x y i, reducedVectorFieldG_def]
    rcases heig.1.1 i with hi | hi | hi
    · rw [hi]; simp; ring
    · rw [hi]; simp
    · rw [hi]; simp [Real.sin_neg]; ring

/-- Hamilton's equations for the 1-d.o.f. reduced Hamiltonian `K`:
$\partial_y K = F$ and $\partial_x K = -G$. -/
theorem reducedHamiltonian_hasDerivAt (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ x y : ℝ) :
    HasDerivAt (fun v ↦ reducedHamiltonian G dpm d0 κ x v)
      (reducedVectorFieldF G dpm d0 κ x y) y ∧
    HasDerivAt (fun u ↦ reducedHamiltonian G dpm d0 κ u y)
      (-reducedVectorFieldG G dpm d0 κ x y) x := by
  constructor
  · have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const (2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun v : ℝ ↦ G.toFun (2 * x, 2 * v))
        (G.partialY (2 * x) (2 * y) * 2) y :=
      (G.hasDerivAt_snd (2 * x) (2 * y)).comp y (by simpa using (hasDerivAt_id y).const_mul (2 : ℝ))
    have hall := ((h1.fun_sub (hasDerivAt_const y (Real.cos x))).fun_add
      (h2.const_mul (κ * ((dpm : ℝ) / 2)))).fun_add
        ((G.hasDerivAt_snd x y).const_mul (κ * (d0 : ℝ)))
    have hfun : (fun v ↦ reducedHamiltonian G dpm d0 κ x v) =
        fun v ↦ v ^ 2 / 2 - Real.cos x + κ * ((dpm : ℝ) / 2) * G.toFun (2 * x, 2 * v) +
          κ * (d0 : ℝ) * G.toFun (x, v) := rfl
    rw [hfun]; convert hall using 1; simp only [reducedVectorFieldF_def]; ring
  · have h1 : HasDerivAt (fun u : ℝ ↦ -Real.cos u) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).fun_neg
    have h2 : HasDerivAt (fun u : ℝ ↦ G.toFun (2 * u, 2 * y))
        (G.partialX (2 * x) (2 * y) * 2) x :=
      (G.hasDerivAt_fst (2 * x) (2 * y)).comp x (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
    have hall := (((hasDerivAt_const x (y ^ 2 / 2)).fun_add h1).fun_add
      (h2.const_mul (κ * ((dpm : ℝ) / 2)))).fun_add
        ((G.hasDerivAt_fst x y).const_mul (κ * (d0 : ℝ)))
    have hfun : (fun u ↦ reducedHamiltonian G dpm d0 κ u y) =
        fun u ↦ y ^ 2 / 2 + -Real.cos u + κ * ((dpm : ℝ) / 2) * G.toFun (2 * u, 2 * y) +
          κ * (d0 : ℝ) * G.toFun (u, y) := by
      ext u; simp only [reducedHamiltonian_def]; ring
    rw [hfun]; convert hall using 1; simp only [reducedVectorFieldG_def]; ring

private lemma iteratedDeriv_comp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    ∀ n : ℕ, ∀ x : ℝ,
      iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n * iteratedDeriv n f (c * x) := by
  intro n; induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun t ↦ f (c * t)) =
      fun t ↦ c ^ n * iteratedDeriv n f (c * t) from funext ih]
    have hfn1 : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) f := hf.of_le (by simp)
    have hdn : DifferentiableAt ℝ (iteratedDeriv n f) (c * x) :=
      (hfn1.differentiable_iteratedDeriv' n).differentiableAt
    have hcomp : HasDerivAt (fun t ↦ iteratedDeriv n f (c * t))
        (deriv (iteratedDeriv n f) (c * x) * c) x :=
      hdn.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul c)
    rw [(hcomp.const_mul (c ^ n)).deriv, pow_succ]; ring

private lemma contDiff_G_fst (G : DiffusiveInteraction) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ G.toFun (u, y)) :=
  (G.contDiff.of_le le_top).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_G_snd (G : DiffusiveInteraction) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ G.toFun (x, v)) :=
  (G.contDiff.of_le le_top).comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_G_partialX_fst (G : DiffusiveInteraction) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ G.partialX u y) :=
  (G.contDiff_partialX.of_le le_top).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_G_partialY_snd (G : DiffusiveInteraction) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ G.partialY x v) :=
  (G.contDiff_partialY.of_le le_top).comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_G_partialYY_fst (G : DiffusiveInteraction) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ G.partialYY u 0) := by
  have h : (fun u : ℝ ↦ G.partialYY u 0) =
      fun u ↦ fderiv ℝ (fun z : ℝ × ℝ ↦ G.partialY z.1 z.2) (u, 0) (0, 1) := by
    ext u
    have hd : HasDerivAt (fun v ↦ G.partialY u v)
        (fderiv ℝ (fun z : ℝ × ℝ ↦ G.partialY z.1 z.2) (u, 0) (0, 1)) 0 :=
      ((G.contDiff_partialY.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        0 (HasDerivAt.prodMk (hasDerivAt_const 0 u) (hasDerivAt_id 0))
    rw [DiffusiveInteraction.partialYY_def, hd.deriv]
  rw [h]
  have hfderiv : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ G.partialY w.1 w.2) z) :=
    (G.contDiff_partialY.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.of_le le_top).comp
    hfderiv).comp (contDiff_id.prodMk contDiff_const)

private lemma iteratedDeriv_linear_comb {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (h₃ : ContDiff ℝ (⊤ : ℕ∞) f₃) (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ f₁ t + a * f₂ t + b * f₃ t) x =
      iteratedDeriv n f₁ x + a * iteratedDeriv n f₂ x + b * iteratedDeriv n f₃ x := by
  have h12 : ContDiffAt ℝ (n : ℕ∞) (fun t ↦ f₁ t + a * f₂ t) x :=
    (h₁.add (contDiff_const.mul h₂)).contDiffAt.of_le (by simp)
  have h3' : ContDiffAt ℝ (n : ℕ∞) (fun t ↦ b * f₃ t) x :=
    (contDiff_const.mul h₃).contDiffAt.of_le (by simp)
  have h1' : ContDiffAt ℝ (n : ℕ∞) f₁ x := h₁.contDiffAt.of_le (by simp)
  have h2' : ContDiffAt ℝ (n : ℕ∞) (fun t ↦ a * f₂ t) x :=
    (contDiff_const.mul h₂).contDiffAt.of_le (by simp)
  rw [show (fun t ↦ f₁ t + a * f₂ t + b * f₃ t) =
      (fun t ↦ f₁ t + a * f₂ t) + (fun t ↦ b * f₃ t) from rfl,
    iteratedDeriv_add h12 h3',
    show (fun t ↦ f₁ t + a * f₂ t) = f₁ + (fun t ↦ a * f₂ t) from rfl,
    iteratedDeriv_add h1' h2', iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_neg_cos_zero :
    iteratedDeriv 2 (fun u : ℝ ↦ -Real.cos u) 0 = 1 ∧
      iteratedDeriv 4 (fun u : ℝ ↦ -Real.cos u) 0 = -1 := by
  have h1 : deriv (fun u : ℝ ↦ -Real.cos u) = Real.sin := by
    ext u
    exact (by simpa using (Real.hasDerivAt_cos u).fun_neg : HasDerivAt _ (Real.sin u) u).deriv
  have h2 : deriv Real.cos = fun u ↦ -Real.sin u := by
    ext u; exact (Real.hasDerivAt_cos u).deriv
  have h3 : deriv (fun u : ℝ ↦ -Real.sin u) 0 = -1 := by
    rw [(Real.hasDerivAt_sin 0).fun_neg.deriv, Real.cos_zero]
  refine ⟨by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, Real.deriv_sin, Real.cos_zero], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    h1, Real.deriv_sin, h2, h3]

private lemma iteratedDeriv_half_sq_zero :
    iteratedDeriv 2 (fun y : ℝ ↦ y ^ 2 / 2 - 1) 0 = 1 ∧
      iteratedDeriv 4 (fun y : ℝ ↦ y ^ 2 / 2 - 1) 0 = 0 := by
  have h1 : deriv (fun y : ℝ ↦ y ^ 2 / 2 - 1) = fun y ↦ y := by
    ext y
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 1) y y := by
      convert ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).fun_sub (hasDerivAt_const y (1 : ℝ))
        using 1; ring
    exact hd.deriv
  have h2 : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := by ext y; exact (hasDerivAt_id y).deriv
  refine ⟨by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2]; simp

/-- Coefficient of $x^2$ in the Taylor expansion of `reducedHamiltonian` at $(0, 0)$:
$\frac{1}{2} + \kappa (2 d_\pm + d_0) c_{10}$. -/
theorem reducedHamiltonian_xx_coeff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    deriv (deriv (fun x ↦ reducedHamiltonian G dpm d0 κ x 0)) 0 / 2 =
      1 / 2 + κ * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c10 := by
  have hfun : (fun x ↦ reducedHamiltonian G dpm d0 κ x 0) =
      fun x ↦ (-Real.cos x) + (κ * ((dpm : ℝ) / 2)) * G.toFun (2 * x, 0) +
        (κ * (d0 : ℝ)) * G.toFun (x, 0) := by
    ext x; simp only [reducedHamiltonian_def, mul_zero]; ring
  have h2 := iteratedDeriv_linear_comb (f₁ := fun u ↦ -Real.cos u)
    (f₂ := fun u ↦ G.toFun (2 * u, 0)) (f₃ := fun u ↦ G.toFun (u, 0))
    ((Real.contDiff_cos.of_le le_top).neg)
    ((contDiff_G_fst G 0).comp (contDiff_const.mul contDiff_id))
    (contDiff_G_fst G 0) (κ * ((dpm : ℝ) / 2)) (κ * (d0 : ℝ)) 2 0
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hG2 : iteratedDeriv 2 (fun t ↦ G.toFun (t, 0)) 0 = 2 * G.c10 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ G.toFun (t, 0)) = fun t ↦ G.partialX t 0 from
        funext fun t ↦ (G.hasDerivAt_fst t 0).deriv,
      ← DiffusiveInteraction.partialXX_def, G.partialXX_zero_zero]
  have hG2s : iteratedDeriv 2 (fun t ↦ G.toFun (2 * t, 0)) 0 = 4 * (2 * G.c10) := by
    have hs := iteratedDeriv_comp_const_mul (contDiff_G_fst G 0) 2 2 0
    rw [mul_zero, hG2] at hs; norm_num at hs ⊢; exact hs
  rw [hfun, h2, iteratedDeriv_neg_cos_zero.1, hG2s, hG2]; ring

/-- Coefficient of $y^2$ in the Taylor expansion of `reducedHamiltonian` at $(0, 0)$:
$\frac{1}{2} + \kappa (2 d_\pm + d_0) c_{01}$. -/
theorem reducedHamiltonian_yy_coeff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    deriv (deriv (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y)) 0 / 2 =
      1 / 2 + κ * (2 * (dpm : ℝ) + (d0 : ℝ)) * G.c01 := by
  have hfun : (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y) =
      fun y ↦ (y ^ 2 / 2 - 1) + (κ * ((dpm : ℝ) / 2)) * G.toFun (0, 2 * y) +
        (κ * (d0 : ℝ)) * G.toFun (0, y) := by
    ext y; rw [reducedHamiltonian_def]; simp
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y ^ 2 / 2 - 1) :=
    ((contDiff_id.pow 2).div_const 2).sub contDiff_const
  have h2 := iteratedDeriv_linear_comb (f₁ := fun y ↦ y ^ 2 / 2 - 1)
    (f₂ := fun y ↦ G.toFun (0, 2 * y)) (f₃ := fun y ↦ G.toFun (0, y))
    hpoly ((contDiff_G_snd G 0).comp (contDiff_const.mul contDiff_id))
    (contDiff_G_snd G 0) (κ * ((dpm : ℝ) / 2)) (κ * (d0 : ℝ)) 2 0
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hG2 : iteratedDeriv 2 (fun t ↦ G.toFun (0, t)) 0 = 2 * G.c01 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ G.toFun (0, t)) = fun t ↦ G.partialY 0 t from
        funext fun t ↦ (G.hasDerivAt_snd 0 t).deriv,
      ← DiffusiveInteraction.partialYY_def, G.partialYY_zero_zero]
  have hG2s : iteratedDeriv 2 (fun t ↦ G.toFun (0, 2 * t)) 0 = 4 * (2 * G.c01) := by
    have hs := iteratedDeriv_comp_const_mul (contDiff_G_snd G 0) 2 2 0
    rw [mul_zero, hG2] at hs; norm_num at hs ⊢; exact hs
  rw [hfun, h2, iteratedDeriv_half_sq_zero.1, hG2s, hG2]; ring

/-- Coefficient of $x^4$ in the Taylor expansion of `reducedHamiltonian` at $(0, 0)$:
$\kappa c_{20}(8 d_\pm + d_0) - \frac{1}{24}$. -/
theorem reducedHamiltonian_xxxx_coeff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    iteratedDeriv 4 (fun x ↦ reducedHamiltonian G dpm d0 κ x 0) 0 / 24 =
      κ * G.c20 * (8 * (dpm : ℝ) + (d0 : ℝ)) - 1 / 24 := by
  have hfun : (fun x ↦ reducedHamiltonian G dpm d0 κ x 0) =
      fun x ↦ (-Real.cos x) + (κ * ((dpm : ℝ) / 2)) * G.toFun (2 * x, 0) +
        (κ * (d0 : ℝ)) * G.toFun (x, 0) := by
    ext x; simp only [reducedHamiltonian_def, mul_zero]; ring
  have h4 := iteratedDeriv_linear_comb (f₁ := fun u ↦ -Real.cos u)
    (f₂ := fun u ↦ G.toFun (2 * u, 0)) (f₃ := fun u ↦ G.toFun (u, 0))
    ((Real.contDiff_cos.of_le le_top).neg)
    ((contDiff_G_fst G 0).comp (contDiff_const.mul contDiff_id))
    (contDiff_G_fst G 0) (κ * ((dpm : ℝ) / 2)) (κ * (d0 : ℝ)) 4 0
  have hG4 : iteratedDeriv 4 (fun u ↦ G.toFun (u, 0)) 0 = 24 * G.c20 := by
    rw [DiffusiveInteraction.c20_def]; ring
  have hG4s : iteratedDeriv 4 (fun u ↦ G.toFun (2 * u, 0)) 0 = 16 * (24 * G.c20) := by
    have hs := iteratedDeriv_comp_const_mul (contDiff_G_fst G 0) 2 4 0
    rw [mul_zero, hG4] at hs; norm_num at hs ⊢; exact hs
  rw [hfun, h4, iteratedDeriv_neg_cos_zero.2, hG4s, hG4]; ring

/-- Coefficient of $y^4$ in the Taylor expansion of `reducedHamiltonian` at $(0, 0)$:
$\kappa c_{02}(8 d_\pm + d_0)$. -/
theorem reducedHamiltonian_yyyy_coeff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    iteratedDeriv 4 (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y) 0 / 24 =
      κ * G.c02 * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  have hfun : (fun y ↦ reducedHamiltonian G dpm d0 κ 0 y) =
      fun y ↦ (y ^ 2 / 2 - 1) + (κ * ((dpm : ℝ) / 2)) * G.toFun (0, 2 * y) +
        (κ * (d0 : ℝ)) * G.toFun (0, y) := by
    ext y; rw [reducedHamiltonian_def]; simp
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y ^ 2 / 2 - 1) :=
    ((contDiff_id.pow 2).div_const 2).sub contDiff_const
  have h4 := iteratedDeriv_linear_comb (f₁ := fun y ↦ y ^ 2 / 2 - 1)
    (f₂ := fun y ↦ G.toFun (0, 2 * y)) (f₃ := fun y ↦ G.toFun (0, y))
    hpoly ((contDiff_G_snd G 0).comp (contDiff_const.mul contDiff_id))
    (contDiff_G_snd G 0) (κ * ((dpm : ℝ) / 2)) (κ * (d0 : ℝ)) 4 0
  have hG4 : iteratedDeriv 4 (fun v ↦ G.toFun (0, v)) 0 = 24 * G.c02 := by
    rw [DiffusiveInteraction.c02_def]; ring
  have hG4s : iteratedDeriv 4 (fun v ↦ G.toFun (0, 2 * v)) 0 = 16 * (24 * G.c02) := by
    have hs := iteratedDeriv_comp_const_mul (contDiff_G_snd G 0) 2 4 0
    rw [mul_zero, hG4] at hs; norm_num at hs ⊢; exact hs
  rw [hfun, h4, iteratedDeriv_half_sq_zero.2, hG4s, hG4]; ring

/-- Exact coefficient of $x^2 y^2$ in the Taylor expansion of `reducedHamiltonian` at $(0, 0)$:
$\kappa c_{11} (8 d_\pm + d_0)$. -/
theorem reducedHamiltonian_xxyy_coeff (G : DiffusiveInteraction) (dpm d0 : ℕ) (κ : ℝ) :
    deriv (deriv (fun x ↦ deriv (deriv (fun y ↦ reducedHamiltonian G dpm d0 κ x y)) 0)) 0 / 4 =
      κ * G.c11 * (8 * (dpm : ℝ) + (d0 : ℝ)) := by
  have hinner : (fun x ↦ deriv (deriv (fun y ↦ reducedHamiltonian G dpm d0 κ x y)) 0) =
      fun x ↦ (1 : ℝ) + (2 * κ * (dpm : ℝ)) * G.partialYY (2 * x) 0 +
        (κ * (d0 : ℝ)) * G.partialYY x 0 := by
    ext x
    have hd1 : deriv (fun y ↦ reducedHamiltonian G dpm d0 κ x y) =
        fun y ↦ reducedVectorFieldF G dpm d0 κ x y :=
      funext fun y ↦ (reducedHamiltonian_hasDerivAt G dpm d0 κ x y).1.deriv
    rw [hd1]
    have hpy1 : HasDerivAt (fun v : ℝ ↦ G.partialY (2 * x) (2 * v))
        (G.partialYY (2 * x) 0 * 2) 0 := by
      have hd : HasDerivAt (fun v : ℝ ↦ G.partialY (2 * x) v) (G.partialYY (2 * x) 0) (2 * 0) := by
        simpa [DiffusiveInteraction.partialYY_def] using
          (((contDiff_G_partialY_snd G (2 * x)).differentiable (by simp)).differentiableAt
            (x := 0)).hasDerivAt
      exact hd.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
    have hpy2 : HasDerivAt (fun v : ℝ ↦ G.partialY x v) (G.partialYY x 0) 0 := by
      simpa [DiffusiveInteraction.partialYY_def] using
        (((contDiff_G_partialY_snd G x).differentiable (by simp)).differentiableAt
          (x := 0)).hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ reducedVectorFieldF G dpm d0 κ x y)
        (1 + κ * (dpm : ℝ) * (G.partialYY (2 * x) 0 * 2) + κ * (d0 : ℝ) * G.partialYY x 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).fun_add (hpy1.const_mul (κ * (dpm : ℝ)))).fun_add
        (hpy2.const_mul (κ * (d0 : ℝ)))
    rw [hd2.deriv]; ring
  have h2 := iteratedDeriv_linear_comb (f₁ := fun _ : ℝ ↦ (1 : ℝ))
    (f₂ := fun u ↦ G.partialYY (2 * u) 0) (f₃ := fun u ↦ G.partialYY u 0)
    contDiff_const ((contDiff_G_partialYY_fst G).comp (contDiff_const.mul contDiff_id))
    (contDiff_G_partialYY_fst G) (2 * κ * (dpm : ℝ)) (κ * (d0 : ℝ)) 2 0
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hc11 : iteratedDeriv 2 (fun u ↦ G.partialYY u 0) 0 = 4 * G.c11 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, DiffusiveInteraction.c11_def]; ring
  have hc11s : iteratedDeriv 2 (fun u ↦ G.partialYY (2 * u) 0) 0 = 4 * (4 * G.c11) := by
    have hs := iteratedDeriv_comp_const_mul (contDiff_G_partialYY_fst G) 2 2 0
    rw [mul_zero, hc11] at hs; norm_num at hs ⊢; exact hs
  have hc0 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by simp [iteratedDeriv_const]
  rw [hinner, h2, hc0, hc11s, hc11]; ring

/-- Concrete mixed-quartic diffusive interaction $G(x, y) = x^2 y^2$ (`c11 = 1`). -/
noncomputable def xxyyInteraction : DiffusiveInteraction where
  toFun z := z.1 ^ 2 * z.2 ^ 2
  analytic :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ).pow 2 |>.mul
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ).pow 2)
  even_fst _ _ := by ring
  even_snd _ _ := by ring
  nonneg _ _ := mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Counterexample showing that for $G(x, y) = x^2 y^2$, $d_\pm = 1$, $d_0 = 0$, and $\kappa = 1$,
the exact $x^2 y^2$ coefficient of `reducedHamiltonian` is $8$ rather than
$\kappa c_{11}(\frac{4}{3} d_\pm + \frac{1}{6} d_0) = \frac{4}{3}$. -/
theorem xxyy_coeff_erratum_counterexample :
    xxyyInteraction.c11 = 1 ∧
      deriv (deriv (fun x ↦
        deriv (deriv (fun y ↦ reducedHamiltonian xxyyInteraction 1 0 1 x y)) 0)) 0 / 4 = 8 ∧
      (8 : ℝ) ≠ 1 * xxyyInteraction.c11 * ((4 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 0) := by
  have hpy : ∀ x y : ℝ, xxyyInteraction.partialY x y = 2 * x ^ 2 * y := fun x y ↦ by
    rw [DiffusiveInteraction.partialY_def]
    exact (by convert (hasDerivAt_pow 2 y).const_mul (x ^ 2) using 1; ring :
      HasDerivAt (fun v : ℝ ↦ x ^ 2 * v ^ 2) (2 * x ^ 2 * y) y).deriv
  have hpyy : ∀ x y : ℝ, xxyyInteraction.partialYY x y = 2 * x ^ 2 := fun x y ↦ by
    rw [DiffusiveInteraction.partialYY_def,
      show (fun v ↦ xxyyInteraction.partialY x v) = fun v ↦ 2 * x ^ 2 * v from funext (hpy x)]
    exact (by simpa using (hasDerivAt_id y).const_mul (2 * x ^ 2) :
      HasDerivAt (fun v : ℝ ↦ 2 * x ^ 2 * v) (2 * x ^ 2) y).deriv
  have hc11 : xxyyInteraction.c11 = 1 := by
    rw [DiffusiveInteraction.c11_def,
      show (fun u ↦ xxyyInteraction.partialYY u 0) = fun u ↦ 2 * u ^ 2 from
        funext fun u ↦ hpyy u 0,
      show deriv (fun u : ℝ ↦ 2 * u ^ 2) = fun u ↦ 4 * u from funext fun u ↦
        (by convert (hasDerivAt_pow 2 u).const_mul (2 : ℝ) using 1; ring :
          HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * u) u).deriv,
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ) :
        HasDerivAt (fun u : ℝ ↦ (4 : ℝ) * u) 4 0).deriv]
    norm_num
  have hcoeff := reducedHamiltonian_xxyy_coeff xxyyInteraction 1 0 1
  rw [hc11] at hcoeff
  refine ⟨hc11, by simpa using hcoeff, by rw [hc11]; norm_num⟩

end ReducedSystem

end Papers.arxiv_2408_02352
