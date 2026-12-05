module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Binned Approximate CDFs, Sensitivity, and Laplace Mechanisms

This module formalizes the foundational definitions and sensitivity results from Section II
(`prelim.tex`) of Rameshwar, Tandon, and Sharma
(`arXiv:2409.18573`) under standard Lean axioms:

1. **Uniform-width binning and approximate CDFs**: partition of $[a, b)$ into $K$ uniform-width
   bins $B_j$, bin counts $c_j(\mathcal{D})$, cumulative counts $\overline{c}_j(\mathcal{D})$, and
   the approximate CDF $\mathbf{F}(\mathcal{D}) = \frac{1}{N} \overline{\mathbf{c}}(\mathcal{D})$.
2. **Error metrics and $\ell_1$-sensitivity**: expected $\ell_1$-error $E_1(M_g; \mathcal{D})$,
   expected squared $\ell_2$-error $E_2(M_g; \mathcal{D})$, and sharp $\ell_1$-sensitivity bounds
   $\Delta_{\mathbf{c}} = 2$, $\Delta_{\overline{\mathbf{c}}} = K - 1$, and
   $\Delta_{\mathbf{F}} = (K - 1) / N$ under swap-model dataset adjacency.
3. **Laplace mechanism**: pure $\varepsilon$-differential privacy of the vector Laplace mechanism
   for the approximate CDF query.

## Main declarations

- `Papers.arxiv_2409_18573.binInterval`: $j$-th uniform bin $B_j \subseteq [a, b)$.
- `Papers.arxiv_2409_18573.binCount`, `Papers.arxiv_2409_18573.histogram`,
  `Papers.arxiv_2409_18573.cumCount`, `Papers.arxiv_2409_18573.approxCDF`:
  bin counts, histogram, cumulative counts, and approximate CDF vector.
- `Papers.arxiv_2409_18573.l1Error`, `Papers.arxiv_2409_18573.sqL2Error`:
  expected $\ell_1$-error $E_1$ and expected squared $\ell_2$-error $E_2$.
- `Papers.arxiv_2409_18573.histogram_l1_dist_le_two`,
  `Papers.arxiv_2409_18573.cumCount_l1_dist_le_pred`,
  `Papers.arxiv_2409_18573.approxCDF_l1_dist_le`:
  $\ell_1$-sensitivity bounds for $\mathbf{c}$, $\overline{\mathbf{c}}$, and $\mathbf{F}$,
  together with sharpness witnesses.
- `Papers.arxiv_2409_18573.laplaceApproxCDF_isDifferentiallyPrivate`:
  $\varepsilon$-differential privacy of the vector Laplace mechanism for $\mathbf{F}$.

## Source correspondence

From `prelim.tex` (Section II):

- Equation `\eqref{eq:cdf}`: `binInterval`, `binCount`, `histogram`, `cumCount`, `approxCDF`.
- Differential privacy & error definitions: `l1Error`, `sqL2Error`.
- Sensitivity bounds: `histogram_l1_dist_le_two`, `cumCount_l1_dist_le_pred`,
  `approxCDF_l1_dist_le`.
- Theorem `\label{thm:dp}`: `laplaceMechanism_isDifferentiallyPrivate`,
  `laplaceApproxCDF_isDifferentiallyPrivate`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_18573

/-! ### Uniform Bins, Histograms, and Approximate CDFs -/

section BinningAndCDF

/-- The $j$-th uniform-width bin $B_j = \bigl[a + \frac{j(b-a)}{K}, a + \frac{(j+1)(b-a)}{K}\bigr)$
for $j \in \{0, \dots, K - 1\}$. -/
noncomputable def binInterval (a b : ℝ) (K : ℕ) (j : Fin K) : Set ℝ :=
  Set.Ico (a + (j.1 : ℝ) * (b - a) / (K : ℝ)) (a + ((j.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ))

/-- Unfolding formula for `binInterval`. -/
lemma binInterval_def (a b : ℝ) (K : ℕ) (j : Fin K) :
    binInterval a b K j =
      Set.Ico (a + (j.1 : ℝ) * (b - a) / (K : ℝ))
        (a + ((j.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ)) := rfl

/-- Distinct bins in $[a, b)$ are pairwise disjoint when $a < b$ and $K \ge 1$. -/
lemma pairwise_disjoint_binInterval {a b : ℝ} (hab : a < b) (K : ℕ) :
    Pairwise (Function.onFun Disjoint (binInterval a b K)) := by
  intro (j₁ : Fin K) (j₂ : Fin K) hne
  wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))).symm
  have hK : (0 : ℝ) < K :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j₁.1) (lt_trans hlt j₂.2))
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  simp only [binInterval_def, Set.mem_Ico] at hy₁ hy₂
  have hle : ((j₁.1 + 1 : ℕ) : ℝ) ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hbound : a + ((j₁.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤
      a + (j₂.1 : ℝ) * (b - a) / (K : ℝ) := by
    gcongr
  linarith [hy₁.2, hy₂.1]

/-- Every bin $B_j$ is a subset of $[a, b)$ when $a \le b$. -/
lemma binInterval_subset_Ico {a b : ℝ} (hab : a ≤ b) (K : ℕ) (j : Fin K) :
    binInterval a b K j ⊆ Set.Ico a b := by
  intro y hy
  simp only [binInterval_def, Set.mem_Ico] at hy ⊢
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.2)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor
  · have h0 : 0 ≤ (j.1 : ℝ) * (b - a) / (K : ℝ) := by positivity
    linarith [hy.1]
  · have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have h1 : ((j.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hK]
      nlinarith
    linarith [hy.2]

/-- Every point $y \in [a, b)$ falls into a unique bin $B_j$ when $a < b$ and $K \ge 1$. -/
lemma existsUnique_binInterval_mem {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {y : ℝ} (hy : y ∈ Set.Ico a b) :
    ∃! j : Fin K, y ∈ binInterval a b K j := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ (y - a) * (K : ℝ) / (b - a) := by
    have : 0 ≤ y - a := sub_nonneg.mpr hy.1
    positivity
  have htK : (y - a) * (K : ℝ) / (b - a) < (K : ℝ) := by
    rw [div_lt_iff₀ hba]
    have : y - a < b - a := sub_lt_sub_right hy.2 a
    nlinarith
  let idx : ℕ := Nat.floor ((y - a) * (K : ℝ) / (b - a))
  have hidx_lt : idx < K := (Nat.floor_lt ht0).mpr htK
  let j₀ : Fin K := ⟨idx, hidx_lt⟩
  have hj₀_mem : y ∈ binInterval a b K j₀ := by
    simp only [binInterval_def, Set.mem_Ico, j₀, Nat.cast_add, Nat.cast_one]
    have hfl_le : (idx : ℝ) ≤ (y - a) * (K : ℝ) / (b - a) := Nat.floor_le ht0
    have hlt_fl : (y - a) * (K : ℝ) / (b - a) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hba] at hfl_le
    rw [div_lt_iff₀ hba] at hlt_fl
    constructor
    · have : (idx : ℝ) * (b - a) / (K : ℝ) ≤ y - a := by
        rw [div_le_iff₀ hKr]
        linarith
      linarith
    · have : y - a < ((idx : ℝ) + 1) * (b - a) / (K : ℝ) := by
        rw [lt_div_iff₀ hKr]
        linarith
      linarith
  refine ⟨j₀, hj₀_mem, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hne) hj hj₀_mem

/-- Predicate stating that all $N$ samples of dataset $x : \mathrm{Fin}\,N \to \mathbb{R}$ lie in
$[a, b)$. -/
def InInterval {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, x i ∈ Set.Ico a b

/-- Characterization of `InInterval`. -/
@[simp, grind =] lemma inInterval_iff {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    InInterval a b x ↔ ∀ i : Fin N, x i ∈ Set.Ico a b := Iff.rfl

/-- Coordinatewise clamping of a dataset into $[a, b)$ (mapping samples outside $[a, b)$ to $a$). -/
noncomputable def clampToInterval {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) : Fin N → ℝ := by
  classical
  exact fun i ↦ if x i ∈ Set.Ico a b then x i else a

/-- Clamping preserves datasets already in $[a, b)$. -/
lemma clampToInterval_eq_of_inInterval {N : ℕ} {a b : ℝ} {x : Fin N → ℝ} (hx : InInterval a b x) :
    clampToInterval a b x = x := by
  classical
  ext i
  simp [clampToInterval, hx i]

/-- Every clamped dataset lies in $[a, b)$ whenever $a < b$. -/
lemma inInterval_clampToInterval {N : ℕ} {a b : ℝ} (hab : a < b) (x : Fin N → ℝ) :
    InInterval a b (clampToInterval a b x) := by
  classical
  intro i
  simp only [clampToInterval]
  split_ifs with hi
  · exact hi
  · exact Set.left_mem_Ico.mpr hab

/-- Clamping preserves dataset adjacency. -/
lemma adjacentDatasets_clampToInterval {N : ℕ} (a b : ℝ) {x x' : Fin N → ℝ}
    (hAdj : AdjacentDatasets x x') :
    AdjacentDatasets (clampToInterval a b x) (clampToInterval a b x') := by
  classical
  rw [adjacentDatasets_iff] at hAdj ⊢
  rcases hAdj with ⟨i₀, hEq⟩
  refine ⟨i₀, fun i hi ↦ ?_⟩
  simp [clampToInterval, hEq i hi]

/-- Bin count $c_j(\mathcal{D}) = |\{i \in \mathrm{Fin}\,N : x_i \in B_j\}|$ as a real number. -/
noncomputable def binCount {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b K j).card : ℝ)

/-- Unfolding formula for `binCount`. -/
lemma binCount_def {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) :
    binCount a b K x j = by
      classical
      exact ((Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b K j).card : ℝ) := rfl

/-- Histogram vector $\mathbf{c}(\mathcal{D}) = (c_0, \dots, c_{K-1}) \in \mathbb{R}^K$. -/
noncomputable def histogram {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) : Fin K → ℝ :=
  fun j ↦ binCount a b K x j

/-- Unfolding formula for `histogram`. -/
lemma histogram_def {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) :
    histogram a b K x j = binCount a b K x j := rfl

/-- Cumulative bin count $\overline{c}_j(\mathcal{D}) = \sum_{r \le j} c_r(\mathcal{D})$. -/
noncomputable def cumCount {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j), binCount a b K x r

/-- Unfolding formula for `cumCount`. -/
lemma cumCount_def {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) :
    cumCount a b K x j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j), binCount a b K x r := rfl

/-- Approximate cumulative distribution function $\mathbf{F}(\mathcal{D}) = \frac{1}{N} \cdot
\overline{\mathbf{c}}(\mathcal{D})$ (`\eqref{eq:cdf}`). -/
noncomputable def approxCDF {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) : Fin K → ℝ :=
  fun j ↦ cumCount a b K x j / (N : ℝ)

/-- Unfolding formula for `approxCDF`. -/
lemma approxCDF_def {N : ℕ} (a b : ℝ) (K : ℕ) (x : Fin N → ℝ) (j : Fin K) :
    approxCDF a b K x j = cumCount a b K x j / (N : ℝ) := rfl

/-- The sum of all bin counts equals $N$ whenever $a < b$, $K \ge 1$, and all samples lie in
$[a, b)$. -/
lemma sum_binCount_eq {N : ℕ} {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    ∑ j : Fin K, binCount a b K x j = (N : ℝ) := by
  classical
  simp only [binCount_def, ← Nat.cast_sum]
  congr 1
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion
        (fun j : Fin K ↦ Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b K j) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    obtain ⟨j, hj, _⟩ := existsUnique_binInterval_mem hab hK (hx i)
    exact ⟨j, hj⟩
  have hcard : (Finset.univ : Finset (Fin N)).card =
      ∑ j : Fin K, (Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b K j).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ hi₁ hi₂
    exact Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hne) hi₁ hi₂
  simpa using hcard.symm

/-- For $K \ge 1$ and samples in $[a, b)$, the last cumulative count $\overline{c}_{K-1}(x)$
equals $N$. -/
lemma cumCount_last_eq {N : ℕ} {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    cumCount a b K x ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = (N : ℝ) := by
  have huniv : Finset.univ.filter (fun r : Fin K ↦ r ≤ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) =
      Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [cumCount_def, huniv, sum_binCount_eq hab hK hx]

/-- For $N \ge 1$, $K \ge 1$, and samples in $[a, b)$, the last entry of $\mathbf{F}(x)$ equals
$1$. -/
lemma approxCDF_last_eq_one {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 0 < K) {x : Fin N → ℝ} (hx : InInterval a b x) :
    approxCDF a b K x ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = 1 := by
  rw [approxCDF_def, cumCount_last_eq hab hK hx, div_self (Nat.cast_ne_zero.mpr hN.ne')]

end BinningAndCDF

/-! ### Error Metrics and $\ell_1$-Sensitivity Bounds -/

section ErrorsAndSensitivity

/-- Expected $\ell_1$-error $E_1(M_g; \mathcal{D}) = \mathbb{E}[\|M_g(\mathcal{D}) -
g(\mathcal{D})\|_1]$ of a measure-valued mechanism $M$ estimating $g$ on dataset $x$. -/
noncomputable def l1Error {D ι : Type*} [Fintype ι] (M : D → Measure (ι → ℝ))
    (g : D → ι → ℝ) (x : D) : ℝ :=
  ∫ y, ∑ i : ι, |y i - g x i| ∂(M x)

/-- Unfolding formula for `l1Error`. -/
lemma l1Error_def {D ι : Type*} [Fintype ι] (M : D → Measure (ι → ℝ))
    (g : D → ι → ℝ) (x : D) :
    l1Error M g x = ∫ y, ∑ i : ι, |y i - g x i| ∂(M x) := rfl

/-- Expected squared $\ell_2$-error $E_2(M_g; \mathcal{D}) = \mathbb{E}[\|M_g(\mathcal{D}) -
g(\mathcal{D})\|_2^2]$ of a measure-valued mechanism $M$ estimating $g$ on dataset $x$. -/
noncomputable def sqL2Error {D ι : Type*} [Fintype ι] (M : D → Measure (ι → ℝ))
    (g : D → ι → ℝ) (x : D) : ℝ :=
  ∫ y, ∑ i : ι, (y i - g x i) ^ 2 ∂(M x)

/-- Unfolding formula for `sqL2Error`. -/
lemma sqL2Error_def {D ι : Type*} [Fintype ι] (M : D → Measure (ι → ℝ))
    (g : D → ι → ℝ) (x : D) :
    sqL2Error M g x = ∫ y, ∑ i : ι, (y i - g x i) ^ 2 ∂(M x) := rfl

/-- The $\ell_1$-sensitivity of the histogram vector $\mathbf{c}$ is at most $2$. -/
theorem histogram_l1_dist_le_two {N : ℕ} (a b : ℝ) (K : ℕ) {x x' : Fin N → ℝ}
    (hAdj : AdjacentDatasets x x') :
    ∑ j : Fin K, |histogram a b K x j - histogram a b K x' j| ≤ 2 := by
  classical
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  have hsum : ∀ (z : Fin N → ℝ) (j : Fin K),
      histogram a b K z j =
        ∑ i : Fin N, (if z i ∈ binInterval a b K j then (1 : ℝ) else 0) := by
    intro z j
    simp [histogram_def, binCount_def, Finset.sum_boole]
  have hterm : ∀ j : Fin K,
      |histogram a b K x j - histogram a b K x' j| ≤
        (if x i₀ ∈ binInterval a b K j then (1 : ℝ) else 0) +
          (if x' i₀ ∈ binInterval a b K j then (1 : ℝ) else 0) := by
    intro j
    rw [hsum x j, hsum x' j, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · split_ifs <;> norm_num
    · intro i _ hi
      rw [hEq i hi, sub_self]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  have hsum_le1 : ∀ z : ℝ,
      (∑ j : Fin K, if z ∈ binInterval a b K j then (1 : ℝ) else 0) ≤ 1 := by
    intro z
    by_cases hab : a < b
    · by_cases hz : ∃ j : Fin K, z ∈ binInterval a b K j
      · rcases hz with ⟨j₀, hj₀⟩
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj
          have hdisj := Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hj)
          have hnot : z ∉ binInterval a b K j := fun hmem ↦ hdisj hmem hj₀
          simp [hnot]
        · simp
      · push Not at hz
        simp [hz]
    · have hemp : ∀ j : Fin K, binInterval a b K j = ∅ := by
        intro j
        ext y
        simp only [binInterval_def, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and,
          not_lt]
        intro hy
        have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.2)
        have hba : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
        have h1 : ((j.1 + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) ≤ (j.1 : ℝ) * (b - a) / (K : ℝ) := by
          rw [div_le_div_iff_of_pos_right hK]
          have : (j.1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j.1
          nlinarith
        linarith
      simp [hemp]
  calc
    ∑ j : Fin K, |histogram a b K x j - histogram a b K x' j|
        ≤ ∑ j : Fin K, ((if x i₀ ∈ binInterval a b K j then (1 : ℝ) else 0) +
            (if x' i₀ ∈ binInterval a b K j then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin K, if x i₀ ∈ binInterval a b K j then (1 : ℝ) else 0) +
          (∑ j : Fin K, if x' i₀ ∈ binInterval a b K j then (1 : ℝ) else 0) :=
      Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (hsum_le1 (x i₀)) (hsum_le1 (x' i₀))
    _ = 2 := by norm_num

/-- Sharpness of $\Delta_{\mathbf{c}} = 2$: when $N \ge 1$, $K \ge 2$, and $a < b$, moving a single
sample from $B_0$ to $B_1$ yields $\ell_1$-distance $2$. -/
lemma exists_adjacentDatasets_histogram_l1_dist_eq_two {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 2 ≤ K) :
    ∃ x x' : Fin N → ℝ, InInterval a b x ∧ InInterval a b x' ∧ AdjacentDatasets x x' ∧
      ∑ j : Fin K, |histogram a b K x j - histogram a b K x' j| = 2 := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hba : 0 < b - a := sub_pos.mpr hab
  let j₀ : Fin K := ⟨0, hKpos⟩
  let j₁ : Fin K := ⟨1, hK⟩
  let y₀ : ℝ := a + (b - a) / (2 * (K : ℝ))
  let y₁ : ℝ := a + 3 * (b - a) / (2 * (K : ℝ))
  have hy₀_mem : y₀ ∈ binInterval a b K j₀ := by
    simp only [binInterval_def, Set.mem_Ico, j₀, y₀, Nat.cast_zero, zero_mul,
      zero_div, add_zero, zero_add, Nat.cast_one, one_mul]
    constructor
    · linarith [show 0 < (b - a) / (2 * (K : ℝ)) by positivity]
    · have : (b - a) / (2 * (K : ℝ)) < (b - a) / (K : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hKr]
        nlinarith
      linarith
  have hy₁_mem : y₁ ∈ binInterval a b K j₁ := by
    simp only [binInterval_def, Set.mem_Ico, j₁, y₁, Nat.cast_add, Nat.cast_one, one_mul]
    norm_num
    constructor
    · have : (b - a) / (K : ℝ) < 3 * (b - a) / (2 * (K : ℝ)) := by
        rw [div_lt_div_iff₀ hKr (by positivity)]
        nlinarith
      linarith
    · have : 3 * (b - a) / (2 * (K : ℝ)) < 2 * (b - a) / (K : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hKr]
        nlinarith
      linarith
  let i₀ : Fin N := ⟨0, hN⟩
  let x : Fin N → ℝ := fun _ ↦ y₀
  let x' : Fin N → ℝ := Function.update x i₀ y₁
  refine ⟨x, x', fun _ ↦ binInterval_subset_Ico hab.le K j₀ hy₀_mem, ?_,
    adjacentDatasets_update x i₀ y₁, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [x', binInterval_subset_Ico hab.le K j₁ hy₁_mem]
    · simp [x', hi, x, binInterval_subset_Ico hab.le K j₀ hy₀_mem]
  · have h01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
        |histogram a b K x j - histogram a b K x' j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase] at hj
      have hnot0 : y₀ ∉ binInterval a b K j := fun hmem ↦
        Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hj.2.1) hmem hy₀_mem
      have hnot1 : y₁ ∉ binInterval a b K j := fun hmem ↦
        Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hj.1) hmem hy₁_mem
      have hx0 : histogram a b K x j = 0 := by
        simp [histogram_def, binCount_def, x, hnot0]
      have hx'0 : histogram a b K x' j = 0 := by
        have hall : ∀ i : Fin N, x' i ∉ binInterval a b K j := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [x', hnot1]
          · simp [x', hi, x, hnot0]
        simp [histogram_def, binCount_def, hall]
      rw [hx0, hx'0, sub_self, abs_zero]
    have h_at_j0 : |histogram a b K x j₀ - histogram a b K x' j₀| = 1 := by
      have hx_j0 : histogram a b K x j₀ = (N : ℝ) := by
        simp [histogram_def, binCount_def, x, hy₀_mem]
      have hx'_j0 : histogram a b K x' j₀ = ((N - 1 : ℕ) : ℝ) := by
        have hnot1 : y₁ ∉ binInterval a b K j₀ := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K h01) hmem hy₁_mem
        have hfilt : (Finset.univ.filter fun i : Fin N ↦ x' i ∈ binInterval a b K j₀) =
            Finset.univ.erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hi : i = i₀
          · subst hi; simp [x', hnot1]
          · simp [x', hi, x, hy₀_mem]
        simp [histogram_def, binCount_def, hfilt]
      rw [hx_j0, hx'_j0, Nat.cast_sub hN, Nat.cast_one]
      norm_num
    have h_at_j1 : |histogram a b K x j₁ - histogram a b K x' j₁| = 1 := by
      have hnot0 : y₀ ∉ binInterval a b K j₁ := fun hmem ↦
        Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K h01) hy₀_mem hmem
      have hx_j1 : histogram a b K x j₁ = 0 := by
        simp [histogram_def, binCount_def, x, hnot0]
      have hx'_j1 : histogram a b K x' j₁ = 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin N ↦ x' i ∈ binInterval a b K j₁) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hi : i = i₀
          · subst hi; simp [x', hy₁_mem]
          · simp [x', hi, x, hnot0]
        simp [histogram_def, binCount_def, hfilt]
      rw [hx_j1, hx'_j1]
      norm_num
    rw [h_at_j0, h_at_j1, hrest]
    norm_num

/-- For datasets with samples in $[a, b)$, the $\ell_1$-sensitivity of the cumulative count vector
$\overline{\mathbf{c}}$ is at most $K - 1$. -/
theorem cumCount_l1_dist_le_pred {N : ℕ} {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {x x' : Fin N → ℝ} (hx : InInterval a b x) (hx' : InInterval a b x')
    (hAdj : AdjacentDatasets x x') :
    ∑ j : Fin K, |cumCount a b K x j - cumCount a b K x' j| ≤ (K - 1 : ℕ) := by
  classical
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  let jLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jLast)]
  have hlast : |cumCount a b K x jLast - cumCount a b K x' jLast| = 0 := by
    rw [cumCount_last_eq hab hK hx, cumCount_last_eq hab hK hx', sub_self, abs_zero]
  have heach : ∀ j : Fin K, |cumCount a b K x j - cumCount a b K x' j| ≤ 1 := by
    intro j
    have hsum_eq : ∀ z : Fin N → ℝ,
        cumCount a b K z j =
          ∑ i : Fin N, (if z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
            binInterval a b K r then (1 : ℝ) else 0) := by
      intro z
      have hrhs : (∑ i : Fin N, (if z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
          binInterval a b K r then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun i : Fin N ↦
            z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
              binInterval a b K r).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hrhs]
      simp only [cumCount_def, binCount_def, ← Nat.cast_sum, Finset.card_filter]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ∃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j), z i ∈ binInterval a b K r
      · rcases hi with ⟨r₀, hr₀, hmem₀⟩
        have hunion : z i ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
            binInterval a b K r := Set.mem_biUnion hr₀ hmem₀
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hunion)), Finset.sum_eq_single r₀]
        · simp [hmem₀]
        · intro r _ hne
          have hnot : z i ∉ binInterval a b K r := fun hmem ↦
            Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hne) hmem hmem₀
          simp [hnot]
        · intro hnot
          exact False.elim (hnot hr₀)
      · have hunion : z i ∉ ⋃ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ≤ j),
            binInterval a b K r := by
          simpa [Set.mem_iUnion] using hi
        rw [ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hunion hmem))]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot : z i ∉ binInterval a b K r := fun hmem ↦ hi ⟨r, hr, hmem⟩
        simp [hnot]
    rw [hsum_eq x, hsum_eq x', ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · split_ifs <;> norm_num
    · intro i _ hi
      rw [hEq i hi, sub_self]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  calc
    |cumCount a b K x jLast - cumCount a b K x' jLast| +
        ∑ j ∈ Finset.univ.erase jLast, |cumCount a b K x j - cumCount a b K x' j|
        ≤ 0 + ∑ _j ∈ Finset.univ.erase jLast, (1 : ℝ) :=
      add_le_add (le_of_eq hlast) (Finset.sum_le_sum fun j _ ↦ heach j)
    _ = ((K - 1 : ℕ) : ℝ) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ jLast)]

/-- For $N \ge 1$, $K \ge 1$, $a < b$, and datasets in $[a, b)$, the $\ell_1$-sensitivity of the
approximate CDF $\mathbf{F}$ is at most $(K - 1) / N$. -/
theorem approxCDF_l1_dist_le {N : ℕ} {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {x x' : Fin N → ℝ} (hx : InInterval a b x) (hx' : InInterval a b x')
    (hAdj : AdjacentDatasets x x') :
    ∑ j : Fin K, |approxCDF a b K x j - approxCDF a b K x' j| ≤
      ((K - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  simp only [approxCDF_def, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (cumCount_l1_dist_le_pred hab hK hx hx' hAdj) hNnonneg

/-- Sharpness of $\Delta_{\overline{\mathbf{c}}} = K - 1$: when $N \ge 1$, $K \ge 1$, and $a < b$,
moving one sample from the first bin $B_0$ to the last bin $B_{K-1}$ yields $\ell_1$-distance
$K - 1$. -/
lemma exists_adjacentDatasets_cumCount_l1_dist_eq_pred {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) :
    ∃ x x' : Fin N → ℝ, InInterval a b x ∧ InInterval a b x' ∧ AdjacentDatasets x x' ∧
      ∑ j : Fin K, |cumCount a b K x j - cumCount a b K x' j| = ((K - 1 : ℕ) : ℝ) := by
  classical
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hba : 0 < b - a := sub_pos.mpr hab
  let j₀ : Fin K := ⟨0, hK⟩
  let jLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  let y₀ : ℝ := a + (b - a) / (4 * (K : ℝ))
  let y₁ : ℝ := a + (4 * (K : ℝ) - 1) * (b - a) / (4 * (K : ℝ))
  have hy₀_mem : y₀ ∈ binInterval a b K j₀ := by
    simp only [binInterval_def, Set.mem_Ico, j₀, y₀, Nat.cast_zero, zero_mul,
      zero_div, add_zero, zero_add, Nat.cast_one, one_mul]
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have : (b - a) / (4 * (K : ℝ)) < (b - a) / (K : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hKr]
      nlinarith
    linarith
  have hy₁_mem : y₁ ∈ binInterval a b K jLast := by
    simp only [binInterval_def, Set.mem_Ico, jLast, y₁]
    have hKeq : ((K - 1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
    have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    rw [hKeq, hKm1]
    constructor
    · have : ((K : ℝ) - 1) * (b - a) / (K : ℝ) <
          (4 * (K : ℝ) - 1) * (b - a) / (4 * (K : ℝ)) := by
        rw [div_lt_div_iff₀ hKr (by positivity)]
        nlinarith
      linarith
    · have : (4 * (K : ℝ) - 1) * (b - a) / (4 * (K : ℝ)) < (K : ℝ) * (b - a) / (K : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hKr]
        nlinarith
      linarith
  let i₀ : Fin N := ⟨0, hN⟩
  let x : Fin N → ℝ := fun _ ↦ y₀
  let x' : Fin N → ℝ := Function.update x i₀ y₁
  refine ⟨x, x', fun _ ↦ binInterval_subset_Ico hab.le K j₀ hy₀_mem, ?_,
    adjacentDatasets_update x i₀ y₁, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [x', binInterval_subset_Ico hab.le K jLast hy₁_mem]
    · simp [x', hi, x, binInterval_subset_Ico hab.le K j₀ hy₀_mem]
  · have hx_all : ∀ j : Fin K, cumCount a b K x j = (N : ℝ) := by
      intro j
      have hsub : ∀ r : Fin K, r ≠ j₀ → binCount a b K x r = 0 := fun r hr ↦ by
        have hnot : y₀ ∉ binInterval a b K r := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hr) hmem hy₀_mem
        simp [binCount_def, x, hnot]
      have hj₀_le : j₀ ∈ Finset.univ.filter fun r : Fin K ↦ r ≤ j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
        exact Fin.le_def.mpr (Nat.zero_le _)
      rw [cumCount_def, ← Finset.add_sum_erase _ _ hj₀_le]
      have hrest : ∑ r ∈ (Finset.univ.filter fun r : Fin K ↦ r ≤ j).erase j₀,
          binCount a b K x r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ hsub r (Finset.mem_erase.mp hr).1
      have h0 : binCount a b K x j₀ = (N : ℝ) := by simp [binCount_def, x, hy₀_mem]
      rw [h0, hrest, add_zero]
    have hx'_lt : ∀ j : Fin K, j ≠ jLast → cumCount a b K x' j = ((N - 1 : ℕ) : ℝ) := by
      intro j hj
      have hj₀_le : j₀ ∈ Finset.univ.filter fun r : Fin K ↦ r ≤ j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
        exact Fin.le_def.mpr (Nat.zero_le _)
      rw [cumCount_def, ← Finset.add_sum_erase _ _ hj₀_le]
      have hnot_last : jLast ≠ j₀ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [j₀, jLast] at hval
        have : j.1 < K := j.2
        have : j.1 ≠ K - 1 := fun h ↦ hj (Fin.ext h)
        omega
      have h0 : binCount a b K x' j₀ = ((N - 1 : ℕ) : ℝ) := by
        have hnot1 : y₁ ∉ binInterval a b K j₀ := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hnot_last) hy₁_mem hmem
        have hfilt : (Finset.univ.filter fun i : Fin N ↦ x' i ∈ binInterval a b K j₀) =
            Finset.univ.erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hi : i = i₀
          · subst hi; simp [x', hnot1]
          · simp [x', hi, x, hy₀_mem]
        simp [binCount_def, hfilt]
      have hrest : ∑ r ∈ (Finset.univ.filter fun r : Fin K ↦ r ≤ j).erase j₀,
          binCount a b K x' r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_mem := Finset.mem_erase.mp hr
        have hr_le : r ≤ j := (Finset.mem_filter.mp hr_mem.2).2
        have hr_ne_last : r ≠ jLast := by
          intro heq
          have : r.1 = K - 1 := congrArg Fin.val heq
          have hj_lt : j.1 < K - 1 := by
            have := j.2
            have : j.1 ≠ K - 1 := fun h ↦ hj (Fin.ext h)
            omega
          have : r.1 ≤ j.1 := Fin.le_def.mp hr_le
          omega
        have hnot0 : y₀ ∉ binInterval a b K r := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hr_mem.1) hmem hy₀_mem
        have hnot1 : y₁ ∉ binInterval a b K r := fun hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hr_ne_last) hmem hy₁_mem
        have hall : ∀ i : Fin N, x' i ∉ binInterval a b K r := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [x', hnot1]
          · simp [x', hi, x, hnot0]
        simp [binCount_def, hall]
      rw [h0, hrest, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jLast)]
    have hlast_eq : |cumCount a b K x jLast - cumCount a b K x' jLast| = 0 := by
      have hx_last : cumCount a b K x jLast = (N : ℝ) := hx_all jLast
      have hx'_last : cumCount a b K x' jLast = (N : ℝ) := by
        refine cumCount_last_eq hab hK fun i ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [x', binInterval_subset_Ico hab.le K jLast hy₁_mem]
        · simp [x', hi, x, binInterval_subset_Ico hab.le K j₀ hy₀_mem]
      rw [hx_last, hx'_last, sub_self, abs_zero]
    have herase : ∑ j ∈ Finset.univ.erase jLast, |cumCount a b K x j - cumCount a b K x' j| =
        ((K - 1 : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.univ.erase jLast, |cumCount a b K x j - cumCount a b K x' j|
            = ∑ _j ∈ Finset.univ.erase jLast, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hx_all j, hx'_lt j (Finset.mem_erase.mp hj).1, Nat.cast_sub hN, Nat.cast_one]
          norm_num
        _ = ((K - 1 : ℕ) : ℝ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ jLast)]
    rw [hlast_eq, zero_add, herase]

/-- Sharpness of $\Delta_{\mathbf{F}} = (K - 1) / N$: when $N \ge 1$, $K \ge 1$, and $a < b$, the
upper bound `(K - 1) / N` in `approxCDF_l1_dist_le` is attained by datasets in $[a, b)^N$. -/
lemma exists_adjacentDatasets_approxCDF_l1_dist_eq {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) :
    ∃ x x' : Fin N → ℝ, InInterval a b x ∧ InInterval a b x' ∧ AdjacentDatasets x x' ∧
      ∑ j : Fin K, |approxCDF a b K x j - approxCDF a b K x' j| =
        ((K - 1 : ℕ) : ℝ) / (N : ℝ) := by
  obtain ⟨x, x', hx, hx', hAdj, hsum⟩ := exists_adjacentDatasets_cumCount_l1_dist_eq_pred hN hab hK
  refine ⟨x, x', hx, hx', hAdj, ?_⟩
  simp only [approxCDF_def, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div, hsum]

/-! ### Laplace Mechanism for Approximate CDFs -/

/-- Any query $g : (\mathrm{Fin}\,N \to Z) \to (\iota \to \mathbb{R})$ with $\ell_1$-sensitivity
at most $\Delta > 0$ perturbed by coordinatewise i.i.d. $\mathrm{Lap}(0, \Delta / \varepsilon)$
noise ($\varepsilon > 0$) is $(\varepsilon, 0)$-differentially private. -/
theorem laplaceMechanism_isDifferentiallyPrivate {Z ι : Type*} [Fintype ι] {N : ℕ}
    {g : (Fin N → Z) → (ι → ℝ)} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : Fin N → Z, AdjacentDatasets x x' → ∑ i : ι, |g x i - g x' i| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ laplacePiMeasure (g x) (Δ / ε)) ε 0 :=
  isDifferentiallyPrivate_laplaceMechanism hΔ hε hq

/-- Direct Laplace mechanism for the approximate CDF query $\mathbf{F}$ (`\label{thm:dp}`, with
coordinatewise clamping to $[a, b)$ so the mechanism is defined on all datasets in $\mathbb{R}^N$
and coincides with $\mathbf{F}$ on datasets in $[a, b)$): adding coordinatewise i.i.d.
$\mathrm{Lap}(0, (K - 1)/(N \varepsilon))$ noise yields an $(\varepsilon, 0)$-differentially private
mechanism when $K \ge 2$ and $N \ge 1$. -/
theorem laplaceApproxCDF_isDifferentiallyPrivate {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (fun x : Fin N → ℝ ↦
        laplacePiMeasure (approxCDF a b K (clampToInterval a b x))
          (((K - 1 : ℕ) : ℝ) / ((N : ℝ) * ε))) ε 0 := by
  have hKpos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hΔ : 0 < ((K - 1 : ℕ) : ℝ) / (N : ℝ) := by
    have : 0 < K - 1 := Nat.sub_pos_of_lt hK
    positivity
  have hdiv : (((K - 1 : ℕ) : ℝ) / (N : ℝ)) / ε =
      ((K - 1 : ℕ) : ℝ) / ((N : ℝ) * ε) := by
    rw [div_div]
  rw [← hdiv]
  refine isDifferentiallyPrivate_laplaceMechanism hΔ hε fun x x' hAdj ↦ ?_
  exact approxCDF_l1_dist_le hab hKpos
    (inInterval_clampToInterval hab x) (inInterval_clampToInterval hab x')
    (adjacentDatasets_clampToInterval a b hAdj)

end ErrorsAndSensitivity

end Papers.arxiv_2409_18573
