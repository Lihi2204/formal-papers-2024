module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Conti, "An alternative formulation of
   attention pooling function in translation", arXiv:2409.00068 (v1),
   https://arxiv.org/abs/2409.00068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import «Papers».arxiv_2409_00068.BandApproximation
public import «Papers».arxiv_2409_00068.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compactness of the Band-Plus-Sparse Approximation Space and Existence of Minimizers

This module formalizes the structured-plus-sparse approximation set `𝒳 = ℬ_{[0,1]} + 𝒮(n, k, ε)`,
its boundedness, closedness, and compactness in `Matrix (Fin n) (Fin n) ℝ`, and the existence
of a global entrywise-`ℓ¹` minimizer improving on the best band-matrix approximation `B̃`, from
Section 2.2 of Eddie Conti, *"An alternative formulation of attention pooling function in
translation"*, `arXiv:2409.00068v1` (`main.tex`, lines 222–276).

## Main declarations

- `Papers.«arxiv-2409.00068».unitBandSet`: The set `ℬ_{[0,1]}` of `w`-banded matrices with
  entries in `[0, 1]`.
- `Papers.«arxiv-2409.00068».sparseErrorSet`: The set `𝒮(n, k, ε)` of matrices with at most `k`
  nonzero entries (`Matrix.nnz E ≤ k`) and entrywise bound `|E i j| ≤ ε`.
- `Papers.«arxiv-2409.00068».structuredApproxSet`: The Minkowski sum
  `𝒳 = unitBandSet n w + sparseErrorSet n k ε` (`main.tex:224`).
- `Papers.«arxiv-2409.00068».entrywiseL1Norm_sub_le_of_mem_structuredApproxSet`: Sharp diameter
  bound `|X₁ - X₂|₁ ≤ n₁ + 2 * min k (n * n) * ε` on `𝒳`.
- `Papers.«arxiv-2409.00068».isCompact_structuredApproxSet`: Compactness of `𝒳` (`main.tex:238`).
- `Papers.«arxiv-2409.00068».exists_min_entrywiseL1_on_structuredApproxSet`: Existence of a global
  minimizer of `X ↦ |H - X|₁` on `𝒳` (`main.tex:238-241`).
- `Papers.«arxiv-2409.00068».exists_min_entrywiseL1_le_bestBandApprox`: Comparison inequality
  `min_{X ∈ 𝒳} |H - X|₁ ≤ |H - B̃|₁` for any `[0, 1]`-valued matrix `H` (`main.tex:242`).
- `Papers.«arxiv-2409.00068».exists_nondegenerate_structuredApprox_witness`: Concrete `4 × 4`
  non-vacuity and strict approximation-improvement witness.

## Source correspondence

- `main.tex:224-229`: `unitBandSet`, `sparseErrorSet`, `structuredApproxSet`.
- `main.tex:230-237`: `entrywiseL1Norm_sub_le_of_mem_structuredApproxSet`,
  `isBounded_structuredApproxSet`.
- `main.tex:238-276`: `isClosed_structuredApproxSet`, `isCompact_structuredApproxSet`,
  `exists_min_entrywiseL1_on_structuredApproxSet`, `exists_min_entrywiseL1_le_bestBandApprox`.

## Formalization notes

- `main.tex:226-229, 271-275` defines sparsity informally without fixing an explicit support
  bound `k`; we formalize `k`-sparsity via `Matrix.nnz E ≤ k` (see `Errata.lean` for a
  counterexample when `nnz` is only bounded by `n^2 - 1`).
- `main.tex:236` states the diameter bound `|X₁ - X₂| < n₁ + ε n₂`; we prove the sharp bound
  `entrywiseL1Norm (X₁ - X₂) ≤ n₁ + 2 * min k (n * n) * ε ≤ n₁ + 2 * n^2 * ε` (see
  `Errata.lean` for a counterexample to `n₁ + ε n₂`).
-/

@[expose] public section

namespace Papers.arxiv_2409_00068

open Finset Matrix
open scoped Matrix.Norms.Elementwise Pointwise

/-! ### Unit-interval band matrices `ℬ_{[0,1]}` (`main.tex:224-226`) -/

/-- The set `ℬ_{[0,1]}` of `w`-banded matrices in `Matrix (Fin n) (Fin n) ℝ` with entries in
`[0, 1]` (`main.tex:224-226`). -/
def unitBandSet (n w : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {B : Matrix (Fin n) (Fin n) ℝ | B.IsBanded w w ∧ ∀ i j : Fin n, B i j ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding lemma for `unitBandSet`. -/
theorem unitBandSet_def (n w : ℕ) :
    unitBandSet n w =
      {B : Matrix (Fin n) (Fin n) ℝ | B.IsBanded w w ∧ ∀ i j : Fin n, B i j ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitBandSet`. -/
@[simp]
theorem mem_unitBandSet_iff {n w : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    B ∈ unitBandSet n w ↔ B.IsBanded w w ∧ ∀ i j : Fin n, B i j ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The zero matrix belongs to `unitBandSet n w`. -/
theorem zero_mem_unitBandSet (n w : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ unitBandSet n w :=
  ⟨Matrix.IsBanded.zero n w w, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- `unitBandSet n w` is nonempty. -/
theorem nonempty_unitBandSet (n w : ℕ) : (unitBandSet n w).Nonempty :=
  ⟨0, zero_mem_unitBandSet n w⟩

/-- `unitBandSet n w` is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_unitBandSet (n w : ℕ) : IsClosed (unitBandSet n w) := by
  have heq : unitBandSet n w =
      (bandSubmodule n w : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
        ⋂ (i : Fin n) (j : Fin n), {B : Matrix (Fin n) (Fin n) ℝ | B i j ∈ Set.Icc (0 : ℝ) 1} := by
    ext B
    simp only [mem_unitBandSet_iff, Set.mem_inter_iff, SetLike.mem_coe, mem_bandSubmodule_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_bandSubmodule n w) ?_
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_Icc.preimage (by fun_prop)

/-- `unitBandSet n w` is bounded in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isBounded_unitBandSet (n w : ℕ) : Bornology.IsBounded (unitBandSet n w) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin n) ℝ)]
  refine ⟨1, fun B hB ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_def, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  rcases hB.2 i j with ⟨h0, h1⟩
  exact ⟨by linarith, h1⟩

/-- `unitBandSet n w` is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_unitBandSet (n w : ℕ) : IsCompact (unitBandSet n w) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unitBandSet n w, isBounded_unitBandSet n w⟩

/-! ### Bounded `k`-sparse error matrices `𝒮(n, k, ε)` (`main.tex:226-229`) -/

/-- The set `𝒮(n, k, ε)` of real `n × n` matrices with at most `k` nonzero entries
(`E.nnz ≤ k`) and entrywise magnitude bounded by `ε` (`|E i j| ≤ ε`) (`main.tex:226-229`). -/
def sparseErrorSet (n k : ℕ) (ε : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {E : Matrix (Fin n) (Fin n) ℝ | E.nnz ≤ k ∧ ∀ i j : Fin n, |E i j| ≤ ε}

/-- Unfolding lemma for `sparseErrorSet`. -/
theorem sparseErrorSet_def (n k : ℕ) (ε : ℝ) :
    sparseErrorSet n k ε =
      {E : Matrix (Fin n) (Fin n) ℝ | E.nnz ≤ k ∧ ∀ i j : Fin n, |E i j| ≤ ε} := rfl

/-- Membership characterization for `sparseErrorSet`. -/
@[simp]
theorem mem_sparseErrorSet_iff {n k : ℕ} {ε : ℝ} {E : Matrix (Fin n) (Fin n) ℝ} :
    E ∈ sparseErrorSet n k ε ↔ E.nnz ≤ k ∧ ∀ i j : Fin n, |E i j| ≤ ε := Iff.rfl

/-- For `0 ≤ ε`, the zero matrix belongs to `sparseErrorSet n k ε`. -/
theorem zero_mem_sparseErrorSet (n k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ sparseErrorSet n k ε := by
  simp [hε]

/-- For `0 ≤ ε`, `sparseErrorSet n k ε` is nonempty. -/
theorem nonempty_sparseErrorSet (n k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (sparseErrorSet n k ε).Nonempty :=
  ⟨0, zero_mem_sparseErrorSet n k hε⟩

private def supportMaskBox (n : ℕ) (S : Finset (Fin n × Fin n)) (ε : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {E : Matrix (Fin n) (Fin n) ℝ |
    (∀ i j : Fin n, (i, j) ∉ S → E i j = 0) ∧ ∀ i j : Fin n, |E i j| ≤ ε}

private theorem isClosed_supportMaskBox (n : ℕ) (S : Finset (Fin n × Fin n)) (ε : ℝ) :
    IsClosed (supportMaskBox n S ε) := by
  have heq : supportMaskBox n S ε =
      (⋂ (i : Fin n) (j : Fin n) (_ : (i, j) ∉ S),
        {E : Matrix (Fin n) (Fin n) ℝ | E i j = 0}) ∩
      (⋂ (i : Fin n) (j : Fin n),
        {E : Matrix (Fin n) (Fin n) ℝ | E i j ∈ Set.Icc (-ε) ε}) := by
    ext E
    simp only [supportMaskBox, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_Icc, abs_le]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_singleton.preimage (by fun_prop)
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_Icc.preimage (by fun_prop)

private theorem sparseErrorSet_eq_biUnion (n k : ℕ) (ε : ℝ) :
    sparseErrorSet n k ε =
      ⋃ S ∈ (univ.powerset.filter fun S : Finset (Fin n × Fin n) ↦ S.card ≤ k),
        supportMaskBox n S ε := by
  ext E
  simp only [mem_sparseErrorSet_iff, Set.mem_iUnion, mem_filter, mem_powerset, subset_univ,
    true_and, exists_prop, supportMaskBox, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hnnz, hbound⟩ ↦ ?_, fun ⟨S, hScard, hzero, hbound⟩ ↦ ⟨?_, hbound⟩⟩
  · let S : Finset (Fin n × Fin n) := univ.filter fun p : Fin n × Fin n ↦ E p.1 p.2 ≠ 0
    have hSset : (S : Set (Fin n × Fin n)) = E.supportPattern := by
      ext ⟨i, j⟩
      simp [S, Matrix.mem_supportPattern_iff]
    refine ⟨S, ?_, fun i j hij ↦ ?_, hbound⟩
    · rw [← Set.ncard_coe_finset, hSset, ← Matrix.nnz_def]
      exact hnnz
    · simp only [S, mem_filter, mem_univ, true_and, ne_eq, not_not] at hij
      exact hij
  · have hsub : E.supportPattern ⊆ (S : Set (Fin n × Fin n)) := by
      intro ⟨i, j⟩ hij
      rw [Matrix.mem_supportPattern_iff] at hij
      by_contra hnot
      exact hij (hzero i j hnot)
    rw [Matrix.nnz_def]
    calc E.supportPattern.ncard
        ≤ (S : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ k := hScard

/-- `sparseErrorSet n k ε` is closed in `Matrix (Fin n) (Fin n) ℝ` (`main.tex:264-275`). -/
theorem isClosed_sparseErrorSet (n k : ℕ) (ε : ℝ) :
    IsClosed (sparseErrorSet n k ε) := by
  rw [sparseErrorSet_eq_biUnion]
  exact isClosed_biUnion_finset fun S _ ↦ isClosed_supportMaskBox n S ε

/-- `sparseErrorSet n k ε` is bounded in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isBounded_sparseErrorSet (n k : ℕ) (ε : ℝ) :
    Bornology.IsBounded (sparseErrorSet n k ε) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin n) ℝ)]
  refine ⟨max ε 0, fun E hE ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_def,
    pi_norm_le_iff_of_nonneg (le_max_right ε 0)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (le_max_right ε 0)]
  intro j
  rw [Real.norm_eq_abs]
  exact (hE.2 i j).trans (le_max_left ε 0)

/-- `sparseErrorSet n k ε` is compact in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_sparseErrorSet (n k : ℕ) (ε : ℝ) :
    IsCompact (sparseErrorSet n k ε) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_sparseErrorSet n k ε, isBounded_sparseErrorSet n k ε⟩

/-! ### Structured-plus-sparse approximation space `𝒳` (`main.tex:224-276`) -/

/-- The structured-plus-sparse approximation set
`𝒳(n, w, k, ε) = {B + E | B ∈ ℬ_{[0,1]}(n, w), E ∈ 𝒮(n, k, ε)}` (`main.tex:224`). -/
def structuredApproxSet (n w k : ℕ) (ε : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  unitBandSet n w + sparseErrorSet n k ε

/-- Unfolding lemma for `structuredApproxSet`. -/
theorem structuredApproxSet_def (n w k : ℕ) (ε : ℝ) :
    structuredApproxSet n w k ε = unitBandSet n w + sparseErrorSet n k ε := rfl

/-- Membership characterization for `structuredApproxSet`. -/
theorem mem_structuredApproxSet_iff {n w k : ℕ} {ε : ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ structuredApproxSet n w k ε ↔
      ∃ B ∈ unitBandSet n w, ∃ E ∈ sparseErrorSet n k ε, B + E = X :=
  Set.mem_add

/-- For `0 ≤ ε`, the zero matrix belongs to `structuredApproxSet n w k ε`. -/
theorem zero_mem_structuredApproxSet (n w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ structuredApproxSet n w k ε :=
  ⟨0, zero_mem_unitBandSet n w, 0, zero_mem_sparseErrorSet n k hε, zero_add 0⟩

/-- For `0 ≤ ε`, `structuredApproxSet n w k ε` is nonempty. -/
theorem nonempty_structuredApproxSet (n w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (structuredApproxSet n w k ε).Nonempty :=
  ⟨0, zero_mem_structuredApproxSet n w k hε⟩

/-- **Compactness (`main.tex:238`)**: `structuredApproxSet n w k ε` is compact in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_structuredApproxSet (n w k : ℕ) (ε : ℝ) :
    IsCompact (structuredApproxSet n w k ε) :=
  (isCompact_unitBandSet n w).add (isCompact_sparseErrorSet n k ε)

/-- **Closedness (`main.tex:238, 243-276`)**: `structuredApproxSet n w k ε` is closed in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_structuredApproxSet (n w k : ℕ) (ε : ℝ) :
    IsClosed (structuredApproxSet n w k ε) :=
  (isCompact_structuredApproxSet n w k ε).isClosed

/-- **Boundedness (`main.tex:230-237`)**: `structuredApproxSet n w k ε` is bounded in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isBounded_structuredApproxSet (n w k : ℕ) (ε : ℝ) :
    Bornology.IsBounded (structuredApproxSet n w k ε) :=
  (isCompact_structuredApproxSet n w k ε).isBounded

private theorem entrywiseL1Norm_sub_unitBand_le {n w : ℕ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁ ∈ unitBandSet n w)
    (hB₂ : B₂ ∈ unitBandSet n w) :
    entrywiseL1Norm (B₁ - B₂) ≤ ((bandSparsityPattern n w).ncard : ℝ) := by
  let S : Finset (Fin n × Fin n) :=
    univ.filter fun p : Fin n × Fin n ↦ Nat.dist p.1.val p.2.val ≤ w
  have hSset : (S : Set (Fin n × Fin n)) = bandSparsityPattern n w := by
    ext p; simp [S]
  have hB₁_out := (Matrix.isBanded_self_iff_natDist B₁ w).mp hB₁.1
  have hB₂_out := (Matrix.isBanded_self_iff_natDist B₂ w).mp hB₂.1
  have hsum : entrywiseL1Norm (B₁ - B₂) =
      ∑ p ∈ (univ : Finset (Fin n × Fin n)), |(B₁ - B₂) p.1 p.2| := by
    rw [entrywiseL1Norm_def, Fintype.sum_prod_type]
  have hle : ∑ p ∈ (univ : Finset (Fin n × Fin n)), |(B₁ - B₂) p.1 p.2| ≤
      ∑ p ∈ S, (1 : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n ↦ Nat.dist p.1.val p.2.val ≤ w)]
    have hout : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ ¬ Nat.dist p.1.val p.2.val ≤ w),
        |(B₁ - B₂) p.1 p.2| = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      simp only [mem_filter, mem_univ, true_and, not_le] at hp
      simp [Matrix.sub_apply, hB₁_out p.1 p.2 hp, hB₂_out p.1 p.2 hp]
    rw [hout, add_zero]
    refine sum_le_sum fun p _ ↦ ?_
    simp only [Matrix.sub_apply, abs_le]
    rcases hB₁.2 p.1 p.2 with ⟨h1_0, h1_1⟩
    rcases hB₂.2 p.1 p.2 with ⟨h2_0, h2_1⟩
    exact ⟨by linarith, by linarith⟩
  rw [hsum]
  calc ∑ p ∈ (univ : Finset (Fin n × Fin n)), |(B₁ - B₂) p.1 p.2|
      ≤ ∑ _p ∈ S, (1 : ℝ) := hle
    _ = (S.card : ℝ) := by simp
    _ = ((bandSparsityPattern n w).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset, hSset]

private theorem entrywiseL1Norm_sparseError_le {n k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E ∈ sparseErrorSet n k ε) :
    entrywiseL1Norm E ≤ (min k (n * n) : ℝ) * ε := by
  let S : Finset (Fin n × Fin n) := univ.filter fun p : Fin n × Fin n ↦ E p.1 p.2 ≠ 0
  have hSset : (S : Set (Fin n × Fin n)) = E.supportPattern := by
    ext p; simp [S, Matrix.mem_supportPattern_iff]
  have hsum : entrywiseL1Norm E = ∑ p ∈ (univ : Finset (Fin n × Fin n)), |E p.1 p.2| := by
    rw [entrywiseL1Norm_def, Fintype.sum_prod_type]
  have hle : ∑ p ∈ (univ : Finset (Fin n × Fin n)), |E p.1 p.2| ≤ ∑ _p ∈ S, ε := by
    rw [← sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n ↦ E p.1 p.2 ≠ 0)]
    have hout : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ ¬ E p.1 p.2 ≠ 0), |E p.1 p.2| = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      simp only [mem_filter, mem_univ, true_and, ne_eq, not_not] at hp
      simp [hp]
    rw [hout, add_zero]
    exact sum_le_sum fun p _ ↦ hE.2 p.1 p.2
  have hScard_le : (S.card : ℝ) ≤ min (k : ℝ) ((n : ℝ) * (n : ℝ)) := by
    refine le_min ?_ ?_
    · have h1 : S.card ≤ k := by
        rw [← Set.ncard_coe_finset, hSset, ← Matrix.nnz_def]
        exact hE.1
      exact Nat.cast_le.mpr h1
    · have h2 : S.card ≤ n * n := by
        calc S.card ≤ (univ : Finset (Fin n × Fin n)).card := card_le_univ S
          _ = n * n := by simp
      exact_mod_cast h2
  rw [hsum]
  calc ∑ p ∈ (univ : Finset (Fin n × Fin n)), |E p.1 p.2|
      ≤ ∑ _p ∈ S, ε := hle
    _ = (S.card : ℝ) * ε := by simp
    _ ≤ min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε :=
        mul_le_mul_of_nonneg_right hScard_le hε

/-- **Sharp entrywise-`ℓ¹` diameter bound on `𝒳` (`main.tex:230-237`)**: for any
`X₁, X₂ ∈ structuredApproxSet n w k ε` with `0 ≤ ε`,
`entrywiseL1Norm (X₁ - X₂) ≤ n₁ + 2 * min k (n * n) * ε ≤ n₁ + 2 * n^2 * ε`, where
`n₁ = (bandSparsityPattern n w).ncard`. -/
theorem entrywiseL1Norm_sub_le_of_mem_structuredApproxSet {n w k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℝ}
    (hX₁ : X₁ ∈ structuredApproxSet n w k ε) (hX₂ : X₂ ∈ structuredApproxSet n w k ε) :
    entrywiseL1Norm (X₁ - X₂) ≤
        ((bandSparsityPattern n w).ncard : ℝ) + 2 * min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε ∧
      entrywiseL1Norm (X₁ - X₂) ≤
        ((bandSparsityPattern n w).ncard : ℝ) + 2 * ((n : ℝ) * (n : ℝ)) * ε := by
  rcases mem_structuredApproxSet_iff.mp hX₁ with ⟨B₁, hB₁, E₁, hE₁, rfl⟩
  rcases mem_structuredApproxSet_iff.mp hX₂ with ⟨B₂, hB₂, E₂, hE₂, rfl⟩
  have hdecomp : (B₁ + E₁) - (B₂ + E₂) = (B₁ - B₂) + (E₁ - E₂) := by abel
  have hE_diff : entrywiseL1Norm (E₁ - E₂) ≤ 2 * min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε := by
    rw [sub_eq_add_neg]
    calc entrywiseL1Norm (E₁ + -E₂)
        ≤ entrywiseL1Norm E₁ + entrywiseL1Norm (-E₂) := entrywiseL1Norm_add_le E₁ (-E₂)
      _ = entrywiseL1Norm E₁ + entrywiseL1Norm E₂ := by rw [entrywiseL1Norm_neg]
      _ ≤ min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε + min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε :=
          add_le_add (entrywiseL1Norm_sparseError_le hε hE₁)
            (entrywiseL1Norm_sparseError_le hε hE₂)
      _ = 2 * min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε := by ring
  have h1 : entrywiseL1Norm ((B₁ + E₁) - (B₂ + E₂)) ≤
      ((bandSparsityPattern n w).ncard : ℝ) + 2 * min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε := by
    rw [hdecomp]
    exact (entrywiseL1Norm_add_le (B₁ - B₂) (E₁ - E₂)).trans
      (add_le_add (entrywiseL1Norm_sub_unitBand_le hB₁ hB₂) hE_diff)
  have hmin_le : min (k : ℝ) ((n : ℝ) * (n : ℝ)) ≤ (n : ℝ) * (n : ℝ) := min_le_right _ _
  refine ⟨h1, h1.trans ?_⟩
  have hmul : 2 * min (k : ℝ) ((n : ℝ) * (n : ℝ)) * ε ≤ 2 * ((n : ℝ) * (n : ℝ)) * ε := by
    nlinarith
  linarith

/-! ### Existence of global minimizers on `𝒳` (`main.tex:238-242`) -/

/-- **Main optimization theorem (`main.tex:238-241`)**: for any target matrix
`H : Matrix (Fin n) (Fin n) ℝ` and any `0 ≤ ε`, the objective `X ↦ entrywiseL1Norm (H - X)`
attains a global minimum on `structuredApproxSet n w k ε`. -/
theorem exists_min_entrywiseL1_on_structuredApproxSet {n : ℕ} (w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ∃ X_star ∈ structuredApproxSet n w k ε,
      ∀ X ∈ structuredApproxSet n w k ε,
        entrywiseL1Norm (H - X_star) ≤ entrywiseL1Norm (H - X) := by
  have hcont : Continuous fun X : Matrix (Fin n) (Fin n) ℝ ↦ entrywiseL1Norm (H - X) :=
    (continuous_entrywiseL1Norm n).comp (continuous_const.sub continuous_id)
  rcases (isCompact_structuredApproxSet n w k ε).exists_isMinOn
      (nonempty_structuredApproxSet n w k hε) hcont.continuousOn with
    ⟨X_star, hX_star, hmin⟩
  exact ⟨X_star, hX_star, fun X hX ↦ hmin hX⟩

/-- If `H` has entries in `[0, 1]` and `0 ≤ ε`, then its unique best band approximation
`B̃ = Matrix.bandedPart w H` belongs to `structuredApproxSet n w k ε` (`main.tex:230`). -/
theorem bandedPart_mem_structuredApproxSet {n : ℕ} (w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i j : Fin n, H i j ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.bandedPart w H ∈ structuredApproxSet n w k ε :=
  ⟨Matrix.bandedPart w H, ⟨Matrix.isBanded_bandedPart w H, bandedPart_mem_unitInterval w hH⟩,
    0, zero_mem_sparseErrorSet n k hε, add_zero _⟩

/-- **Approximation improvement theorem (`main.tex:242`)**: for any `[0, 1]`-valued matrix `H`
and `0 ≤ ε`, there exists a global minimizer `X* ∈ structuredApproxSet n w k ε` achieving
`entrywiseL1Norm (H - X*) ≤ entrywiseL1Norm (H - Matrix.bandedPart w H)`. -/
theorem exists_min_entrywiseL1_le_bestBandApprox {n : ℕ} (w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i j : Fin n, H i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X_star ∈ structuredApproxSet n w k ε,
      (∀ X ∈ structuredApproxSet n w k ε,
        entrywiseL1Norm (H - X_star) ≤ entrywiseL1Norm (H - X)) ∧
      entrywiseL1Norm (H - X_star) ≤ entrywiseL1Norm (H - Matrix.bandedPart w H) := by
  rcases exists_min_entrywiseL1_on_structuredApproxSet w k hε H with ⟨X_star, hX_star, hmin⟩
  exact ⟨X_star, hX_star, hmin,
    hmin (Matrix.bandedPart w H) (bandedPart_mem_structuredApproxSet w k hε hH)⟩

/-- Corollary for scaled dot-product self-attention score matrices
`H = scaledDotProductAttention Q K` (`main.tex:280-284`). -/
theorem exists_min_entrywiseL1_scaledDotProductAttention {n d_k : ℕ} (w k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (Q K : Matrix (Fin n) (Fin d_k) ℝ) :
    ∃ X_star ∈ structuredApproxSet n w k ε,
      (∀ X ∈ structuredApproxSet n w k ε,
        entrywiseL1Norm (scaledDotProductAttention Q K - X_star) ≤
          entrywiseL1Norm (scaledDotProductAttention Q K - X)) ∧
      entrywiseL1Norm (scaledDotProductAttention Q K - X_star) ≤
        entrywiseL1Norm (scaledDotProductAttention Q K -
          Matrix.bandedPart w (scaledDotProductAttention Q K)) :=
  exists_min_entrywiseL1_le_bestBandApprox w k hε
    (scaledDotProductAttention_mem_unitInterval Q K)

/-! ### Non-vacuity and strict approximation-improvement witness -/

/-- Intended-domain witness on `4 × 4` matrices (`w = 1, k = 2, ε = 1 / 10`): a positional
attention matrix perturbed by a single off-band rare-token spike lies in
`structuredApproxSet 4 1 2 (1 / 10)` and strictly improves on the best `1`-band approximation
`Matrix.bandedPart 1 H`. -/
theorem exists_nondegenerate_structuredApprox_witness :
    ∃ H : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, H i j ∈ Set.Icc (0 : ℝ) 1) ∧
      H ∈ structuredApproxSet 4 1 2 (1 / 10 : ℝ) ∧
      entrywiseL1Norm (H - H) < entrywiseL1Norm (H - Matrix.bandedPart 1 H) := by
  let E₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 3 (1 / 10 : ℝ)
  let H : Matrix (Fin 4) (Fin 4) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) + E₀
  have hE₀_nnz : E₀.nnz ≤ 2 := by
    have hsub : E₀.supportPattern ⊆ {((0 : Fin 4), (3 : Fin 4))} := by
      intro ⟨i, j⟩ hij
      rw [Matrix.mem_supportPattern_iff] at hij
      simp only [E₀, Matrix.single_apply, ne_eq, ite_eq_right_iff, one_div, inv_eq_zero,
        OfNat.ofNat_ne_zero, imp_false, not_not] at hij
      simp [hij.1, hij.2]
    rw [Matrix.nnz_def]
    calc E₀.supportPattern.ncard
        ≤ ({((0 : Fin 4), (3 : Fin 4))} : Set (Fin 4 × Fin 4)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
      _ ≤ 2 := by norm_num
  have hE₀_bound : ∀ i j : Fin 4, |E₀ i j| ≤ (1 / 10 : ℝ) := by
    intro i j
    simp only [E₀, Matrix.single_apply]
    split_ifs <;> norm_num
  have hH_unit : ∀ i j : Fin 4, H i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    simp only [H, E₀, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Set.mem_Icc]
    fin_cases i <;> fin_cases j <;> norm_num
  have hH_mem : H ∈ structuredApproxSet 4 1 2 (1 / 10 : ℝ) :=
    ⟨1, ⟨Matrix.IsBanded.one 4 1 1, isPositionalHead_mem_unitInterval rfl⟩,
      E₀, ⟨hE₀_nnz, hE₀_bound⟩, rfl⟩
  have hband_H : Matrix.bandedPart 1 H = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp only [H, E₀, Matrix.bandedPart_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Nat.dist]
  have hdiff_norm : entrywiseL1Norm (H - Matrix.bandedPart 1 H) = 1 / 10 := by
    rw [hband_H]
    have hsub : H - (1 : Matrix (Fin 4) (Fin 4) ℝ) = E₀ := by simp [H]
    rw [hsub, entrywiseL1Norm_def]
    simp only [E₀, Matrix.single_apply, Fin.sum_univ_four]
    norm_num
  refine ⟨H, hH_unit, hH_mem, ?_⟩
  rw [sub_self, entrywiseL1Norm_zero, hdiff_norm]
  norm_num

end Papers.arxiv_2409_00068
