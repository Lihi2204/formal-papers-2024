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

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import «Papers».arxiv_2409_00068.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Band Matrix Subspace, Dimension Formula, and Best Approximation

This module formalizes the subspace structure, exact vector-space dimension, Hilbert space
projection theorem, and unique entrywise-`ℓ¹` best band approximation from Section 2.2 of
Eddie Conti, *"An alternative formulation of attention pooling function in translation"*,
`arXiv:2409.00068v1` (`main.tex`, lines 195–220).

## Main declarations

- `Papers.«arxiv-2409.00068».bandSparsityPattern`: The index set `{(i, j) | Nat.dist i j ≤ w}`.
- `Papers.«arxiv-2409.00068».bandSubmodule`: The linear subspace `ℬ` of `w`-banded matrices in
  `Matrix (Fin n) (Fin n) ℝ`, together with convexity (`convex_bandSubmodule`) and closedness
  (`isClosed_bandSubmodule`).
- `Papers.«arxiv-2409.00068».finrank_bandSubmodule_of_lt`: Exact dimension formula
  `dim ℬ = (w + 1) * (2 * n - w) - n` (and signed form `-(w + 1)(w - 2n) - n`) for `w < n`,
  plus `finrank_bandSubmodule_of_ge` (`n * n` for `n ≤ w`).
- `Papers.«arxiv-2409.00068».hilbert_existsUnique_bestApprox`: Hilbert space unique best
  approximation on a nonempty closed convex subset (`main.tex:215-220`, Theorem 2.1).
- `Papers.«arxiv-2409.00068».existsUnique_bestBandApprox_entrywiseL1`: Existence and uniqueness
  of the best entrywise-`ℓ¹` approximation `B̃ = Matrix.bandedPart w H` in `ℬ`, together with
  entry-range preservation `bandedPart_mem_unitInterval`.

## Source correspondence

- `main.tex:195-206`: `bandSparsityPattern`, `bandSubmodule`, `convex_bandSubmodule`,
  `isClosed_bandSubmodule`.
- `main.tex:206-209`: `finrank_bandSubmodule_of_lt`, `finrank_bandSubmodule_of_lt_int`.
- `main.tex:215-220`: `hilbert_existsUnique_bestApprox` (Theorem 2.1).
- `main.tex:210-213`: `bandedPart_isBestBandApprox_entrywiseL1`,
  `existsUnique_bestBandApprox_entrywiseL1`.

## Formalization notes

- In `main.tex:210-220`, unique best approximation in `ℬ` with respect to the entrywise `1`-norm
  `entrywiseL1Norm` is deduced from the Hilbert space projection theorem (`Theorem 2.1`). Because
  `entrywiseL1Norm` is not an inner-product norm for `n ≥ 2` (see `Errata.lean`), we prove
  `existsUnique_bestBandApprox_entrywiseL1` directly via entrywise optimality of
  `Matrix.bandedPart w H`.
-/

@[expose] public section

namespace Papers.arxiv_2409_00068

open Finset Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Band sparsity pattern and band matrix subspace (`main.tex:195-206`) -/

/-- Index set `{(i, j) : Fin n × Fin n | Nat.dist i.val j.val ≤ w}` of entries within bandwidth
`w`. -/
def bandSparsityPattern (n w : ℕ) : Set (Fin n × Fin n) :=
  {p : Fin n × Fin n | Nat.dist p.1.val p.2.val ≤ w}

/-- Unfolding lemma for `bandSparsityPattern`. -/
theorem bandSparsityPattern_def (n w : ℕ) :
    bandSparsityPattern n w = {p : Fin n × Fin n | Nat.dist p.1.val p.2.val ≤ w} := rfl

/-- Membership characterization for `bandSparsityPattern`. -/
@[simp]
theorem mem_bandSparsityPattern_iff {n w : ℕ} {p : Fin n × Fin n} :
    p ∈ bandSparsityPattern n w ↔ Nat.dist p.1.val p.2.val ≤ w := Iff.rfl

/-- The linear subspace `ℬ ⊆ Matrix (Fin n) (Fin n) ℝ` of `w`-banded real `n × n` matrices
(`main.tex:196`). -/
noncomputable def bandSubmodule (n w : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.sparsitySubmodule ℝ (bandSparsityPattern n w)

/-- Unfolding lemma for `bandSubmodule`. -/
theorem bandSubmodule_def (n w : ℕ) :
    bandSubmodule n w = Matrix.sparsitySubmodule ℝ (bandSparsityPattern n w) := rfl

/-- A matrix belongs to `bandSubmodule n w` if and only if it is `w`-banded (`B.IsBanded w w`). -/
@[simp]
theorem mem_bandSubmodule_iff {n w : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    B ∈ bandSubmodule n w ↔ B.IsBanded w w := by
  rw [bandSubmodule_def, Matrix.mem_sparsitySubmodule_iff, Matrix.isBanded_self_iff_natDist]
  simp only [mem_bandSparsityPattern_iff, not_le]

/-- `bandSubmodule n w` is a convex subset of `Matrix (Fin n) (Fin n) ℝ` (`main.tex:206`). -/
theorem convex_bandSubmodule (n w : ℕ) :
    Convex ℝ (bandSubmodule n w : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  (bandSubmodule n w).convex

/-- `bandSubmodule n w` is a closed subset of `Matrix (Fin n) (Fin n) ℝ` (`main.tex:206`). -/
theorem isClosed_bandSubmodule (n w : ℕ) :
    IsClosed (bandSubmodule n w : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  (bandSubmodule n w).isClosed_of_finiteDimensional

/-! ### Exact dimension of `bandSubmodule n w` (`main.tex:206-209`) -/

private theorem natDist_eq_iff (a b d : ℕ) :
    Nat.dist a b = d ↔ (a ≤ b ∧ b - a = d) ∨ (b < a ∧ a - b = d) := by
  unfold Nat.dist
  omega

private theorem natDist_le_iff (a b w : ℕ) :
    Nat.dist a b ≤ w ↔ (a ≤ b ∧ b - a ≤ w) ∨ (b < a ∧ a - b ≤ w) := by
  unfold Nat.dist
  omega

private def upperDiagSlice (n d : ℕ) (hd : d ≤ n) (k : Fin (n - d)) : Fin n × Fin n :=
  (⟨k.val, by omega⟩, ⟨k.val + d, by omega⟩)

private def lowerDiagSlice (n d : ℕ) (hd : d ≤ n) (k : Fin (n - d)) : Fin n × Fin n :=
  (⟨k.val + d, by omega⟩, ⟨k.val, by omega⟩)

private theorem upperDiagSlice_injective (n d : ℕ) (hd : d ≤ n) :
    Function.Injective (upperDiagSlice n d hd) := by
  intro a b hab
  have h1 : a.val = b.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hab
  exact Fin.ext h1

private theorem lowerDiagSlice_injective (n d : ℕ) (hd : d ≤ n) :
    Function.Injective (lowerDiagSlice n d hd) := by
  intro a b hab
  have h1 : a.val = b.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
  exact Fin.ext h1

private theorem natDist_eq_succ_iff_mem_slices {n w : ℕ} (hw : w + 1 ≤ n) (p : Fin n × Fin n) :
    Nat.dist p.1.val p.2.val = w + 1 ↔
      p ∈ Set.range (upperDiagSlice n (w + 1) hw) ∪
        Set.range (lowerDiagSlice n (w + 1) hw) := by
  cases p with
  | mk i j =>
    simp only at *
    rw [natDist_eq_iff]
    refine ⟨fun hdist ↦ ?_, fun hmem ↦ ?_⟩
    · rcases hdist with ⟨hij, hsub⟩ | ⟨hji, hsub⟩
      · left
        refine ⟨⟨i.val, by omega⟩,
          Prod.ext (Fin.ext rfl) (Fin.ext (by simp [upperDiagSlice]; omega))⟩
      · right
        refine ⟨⟨j.val, by omega⟩,
          Prod.ext (Fin.ext (by simp [lowerDiagSlice]; omega)) (Fin.ext rfl)⟩
    · rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hi : i.val = k.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hk.symm
        have hj : j.val = k.val + (w + 1) := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hk.symm
        left; omega
      · have hi : i.val = k.val + (w + 1) := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hk.symm
        have hj : j.val = k.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hk.symm
        right; omega

private theorem ncard_natDist_eq_succ {n w : ℕ} (hw : w + 1 ≤ n) :
    {p : Fin n × Fin n | Nat.dist p.1.val p.2.val = w + 1}.ncard = 2 * (n - (w + 1)) := by
  have hset :
      {p : Fin n × Fin n | Nat.dist p.1.val p.2.val = w + 1} =
        Set.range (upperDiagSlice n (w + 1) hw) ∪ Set.range (lowerDiagSlice n (w + 1) hw) := by
    ext p; exact natDist_eq_succ_iff_mem_slices hw p
  have hdisj :
      Disjoint (Set.range (upperDiagSlice n (w + 1) hw))
        (Set.range (lowerDiagSlice n (w + 1) hw)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : b.val + (w + 1) = a.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hb
    have h2 : b.val = a.val + (w + 1) := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hb
    omega
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (upperDiagSlice_injective n (w + 1) hw),
    Set.ncard_range_of_injective (lowerDiagSlice_injective n (w + 1) hw),
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Number of entries in the `w`-band of an `n × n` matrix when `w < n`. -/
theorem ncard_bandSparsityPattern_of_lt {n w : ℕ} (hw : w < n) :
    (bandSparsityPattern n w).ncard = (w + 1) * (2 * n - w) - n := by
  induction w with
  | zero =>
    have hdiag : bandSparsityPattern n 0 = Set.range (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [mem_bandSparsityPattern_iff, Set.mem_range]
      rw [natDist_le_iff]
      refine ⟨fun h ↦ ⟨i, Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))⟩,
        fun ⟨k, hk⟩ ↦ ?_⟩
      have h1 : k.val = i.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hk
      have h2 : k.val = j.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hk
      omega
    rw [hdiag, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  | succ w ih =>
    have hsplit :
        bandSparsityPattern n (w + 1) =
          bandSparsityPattern n w ∪ {p : Fin n × Fin n | Nat.dist p.1.val p.2.val = w + 1} := by
      ext p
      simp only [mem_bandSparsityPattern_iff, Set.mem_union, Set.mem_ofPred_eq]
      omega
    have hdisj :
        Disjoint (bandSparsityPattern n w)
          {p : Fin n × Fin n | Nat.dist p.1.val p.2.val = w + 1} := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [mem_bandSparsityPattern_iff, Set.mem_ofPred_eq] at hp1 hp2
      omega
    have hge1 : n ≤ (w + 1) * (2 * n - w) := by
      have : n + 1 ≤ 2 * n - w := by omega
      nlinarith
    have hge2 : n ≤ (w + 1 + 1) * (2 * n - (w + 1)) := by
      have : n ≤ 2 * n - (w + 1) := by omega
      nlinarith
    rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ih (by omega), ncard_natDist_eq_succ (by omega)]
    zify [show w ≤ 2 * n by omega, hge1,
      show w + 1 ≤ n by omega, show w + 1 ≤ 2 * n by omega, hge2]
    ring

/-- Number of entries in the `w`-band of an `n × n` matrix when `n ≤ w` (the entire matrix). -/
theorem ncard_bandSparsityPattern_of_ge {n w : ℕ} (hw : n ≤ w) :
    (bandSparsityPattern n w).ncard = n * n := by
  have huniv : bandSparsityPattern n w = Set.univ := by
    ext ⟨i, j⟩
    simp only [mem_bandSparsityPattern_iff, Set.mem_univ, iff_true]
    rw [natDist_le_iff]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    omega
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]

/-- Dimension formula `Module.finrank ℝ (bandSubmodule n w) = (bandSparsityPattern n w).ncard`. -/
theorem finrank_bandSubmodule_eq_ncard (n w : ℕ) :
    Module.finrank ℝ (bandSubmodule n w) = (bandSparsityPattern n w).ncard := by
  rw [bandSubmodule_def, Matrix.finrank_sparsitySubmodule]

/-- Exact dimension formula `dim ℬ = (w + 1) * (2 * n - w) - n` for `w < n` (`main.tex:208`). -/
theorem finrank_bandSubmodule_of_lt {n w : ℕ} (hw : w < n) :
    Module.finrank ℝ (bandSubmodule n w) = (w + 1) * (2 * n - w) - n := by
  rw [finrank_bandSubmodule_eq_ncard, ncard_bandSparsityPattern_of_lt hw]

/-- Signed polynomial form `dim ℬ = -(w + 1)(w - 2n) - n` for `w < n` (`main.tex:208`). -/
theorem finrank_bandSubmodule_of_lt_int {n w : ℕ} (hw : w < n) :
    (Module.finrank ℝ (bandSubmodule n w) : ℤ) =
      -((w : ℤ) + 1) * ((w : ℤ) - 2 * (n : ℤ)) - (n : ℤ) := by
  have hge : n ≤ (w + 1) * (2 * n - w) := by
    have : n + 1 ≤ 2 * n - w := by omega
    nlinarith
  rw [finrank_bandSubmodule_of_lt hw]
  zify [show w ≤ 2 * n by omega, hge]
  ring

/-- Dimension formula `dim ℬ = n^2` when `n ≤ w`. -/
theorem finrank_bandSubmodule_of_ge {n w : ℕ} (hw : n ≤ w) :
    Module.finrank ℝ (bandSubmodule n w) = n * n := by
  rw [finrank_bandSubmodule_eq_ncard, ncard_bandSparsityPattern_of_ge hw]

/-! ### Theorem 2.1: Hilbert space best approximation (`main.tex:215-220`) -/

/-- **Theorem 2.1 (`main.tex:215-220`)**: In a real Hilbert space `H`, for every nonempty, closed,
convex subset `C` and every point `q : H`, there exists a unique `p ∈ C` minimizing `‖p - q‖`
over `C`. -/
theorem hilbert_existsUnique_bestApprox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (q : H) :
    ∃! p : H, p ∈ C ∧ ‖p - q‖ = ⨅ x : C, ‖(x : H) - q‖ := by
  rcases exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv q with
    ⟨p, hpC, hpmin_raw⟩
  have hsymm_inf : (⨅ x : C, ‖q - (x : H)‖) = ⨅ x : C, ‖(x : H) - q‖ := by
    refine iInf_congr fun x ↦ norm_sub_rev q (x : H)
  have hpmin : ‖p - q‖ = ⨅ x : C, ‖(x : H) - q‖ := by
    rw [norm_sub_rev, hpmin_raw, hsymm_inf]
  refine ⟨p, ⟨hpC, hpmin⟩, ?_⟩
  rintro p' ⟨hp'C, hp'min⟩
  set d : ℝ := ⨅ x : C, ‖(x : H) - q‖
  have hmidC : (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • p ∈ C :=
    hconv hp'C hpC (by norm_num) (by norm_num) (by norm_num)
  have hbdd : BddBelow (Set.range fun x : C ↦ ‖(x : H) - q‖) :=
    ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _⟩
  have hd_le : d ≤ ‖((1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • p) - q‖ :=
    ciInf_le hbdd ⟨(1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • p, hmidC⟩
  have hmid_eq : ((1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • p) - q =
      (1 / 2 : ℝ) • ((p' - q) + (p - q)) := by
    rw [smul_add, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul]
    norm_num
  have hhalf_le : 2 * d ≤ ‖(p' - q) + (p - q)‖ := by
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hd_le
    linarith
  have hd_nonneg : 0 ≤ d := hpmin ▸ norm_nonneg (p - q)
  have hsq_le : (2 * d) ^ 2 ≤ ‖(p' - q) + (p - q)‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)])
  have hpar := parallelogram_law_with_norm (𝕜 := ℝ) (p' - q) (p - q)
  have hdiff_eq : (p' - q) - (p - q) = p' - p := by abel
  rw [hdiff_eq, hp'min, hpmin] at hpar
  have hnorm_sq_le : ‖p' - p‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_zero : ‖p' - p‖ = 0 := by nlinarith [norm_nonneg (p' - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-! ### Unique best entrywise-`ℓ¹` band approximation (`main.tex:210-213`) -/

/-- `Matrix.bandedPart w H` minimizes `entrywiseL1Norm (H - B)` among all `w`-banded matrices
`B`, with strict inequality for every `B ≠ Matrix.bandedPart w H`. -/
theorem bandedPart_isBestBandApprox_entrywiseL1 {n : ℕ} (w : ℕ)
    (H B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsBanded w w) :
    entrywiseL1Norm (H - Matrix.bandedPart w H) ≤ entrywiseL1Norm (H - B) ∧
      (entrywiseL1Norm (H - Matrix.bandedPart w H) = entrywiseL1Norm (H - B) →
        B = Matrix.bandedPart w H) := by
  have hB_out : ∀ i j : Fin n, w < Nat.dist i.val j.val → B i j = 0 :=
    (Matrix.isBanded_self_iff_natDist B w).mp hB
  have hterm : ∀ i j : Fin n,
      |(H - Matrix.bandedPart w H) i j| ≤ |(H - B) i j| := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.bandedPart_apply]
    split_ifs with hdist
    · simp
    · rw [not_le] at hdist
      exact le_of_eq (congrArg abs (by rw [hB_out i j hdist, sub_zero]))
  refine ⟨?_, fun heq ↦ ?_⟩
  · simp only [entrywiseL1Norm_def]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
  · have hrow : ∀ i ∈ (univ : Finset (Fin n)),
        ∑ j : Fin n, |(H - Matrix.bandedPart w H) i j| = ∑ j : Fin n, |(H - B) i j| :=
      (sum_eq_sum_iff_of_le fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j).mp heq
    ext i j
    have hentry : |(H - Matrix.bandedPart w H) i j| = |(H - B) i j| :=
      (sum_eq_sum_iff_of_le fun j' _ ↦ hterm i j').mp (hrow i (mem_univ i)) j (mem_univ j)
    simp only [Matrix.sub_apply, Matrix.bandedPart_apply] at hentry ⊢
    split_ifs with hdist
    · simp only [hdist, ↓reduceIte, sub_self, abs_zero] at hentry
      linarith [abs_eq_zero.mp hentry.symm]
    · rw [not_le] at hdist
      exact hB_out i j hdist

/-- Existence and uniqueness of the best entrywise-`ℓ¹` approximation `B̃ ∈ ℬ` to any matrix
`H : Matrix (Fin n) (Fin n) ℝ` (`main.tex:210-213`). -/
theorem existsUnique_bestBandApprox_entrywiseL1 {n : ℕ} (w : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ∃! B_tilde : Matrix (Fin n) (Fin n) ℝ,
      B_tilde.IsBanded w w ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsBanded w w →
          entrywiseL1Norm (H - B_tilde) ≤ entrywiseL1Norm (H - B) := by
  refine ⟨Matrix.bandedPart w H,
    ⟨Matrix.isBanded_bandedPart w H, fun B hB ↦
      (bandedPart_isBestBandApprox_entrywiseL1 w H B hB).1⟩, ?_⟩
  rintro B ⟨hB, hmin⟩
  have h1 := (bandedPart_isBestBandApprox_entrywiseL1 w H B hB).1
  have h2 := hmin (Matrix.bandedPart w H) (Matrix.isBanded_bandedPart w H)
  exact (bandedPart_isBestBandApprox_entrywiseL1 w H B hB).2 (le_antisymm h1 h2)

/-- If all entries of `H` lie in `[0, 1]`, then all entries of `Matrix.bandedPart w H` also lie in
`[0, 1]` (`main.tex:230`). -/
theorem bandedPart_mem_unitInterval {n : ℕ} (w : ℕ) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i j : Fin n, H i j ∈ Set.Icc (0 : ℝ) 1) (i j : Fin n) :
    Matrix.bandedPart w H i j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Matrix.bandedPart_apply]
  split_ifs
  · exact hH i j
  · exact ⟨le_rfl, zero_le_one⟩

end Papers.arxiv_2409_00068
