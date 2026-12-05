module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boniface Yogendran, Daniel Charlton, Miriam
   Beddig, Ioannis Kolotouros, Petros Wallden, "Big data applications on small quantum
   computers", arXiv:2402.01529, https://arxiv.org/abs/2402.01529. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01529.QuantumVQA
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Means Clustering, MaxCut Hamiltonian Formulation, and Coreset Normalization

This module formalizes Section 2.3 (`subsec:2-means_clustering`, `main.tex:161-177`) and
Appendix A.2 (`main.tex:468-512`) of Yogendran, Charlton, Beddig, Kolotouros, and Wallden,
*"Big data applications on small quantum computers"* (`arXiv:2402.01529`).

## Main definitions

* `Papers.arxiv_2402_01529.cluster0`, `Papers.arxiv_2402_01529.cluster1`: the two clusters
  `S₀, S₁` encoded by a bitstring `s : Fin m → Bool`.
* `Papers.arxiv_2402_01529.clusterCentroid`, `Papers.arxiv_2402_01529.clusterCost`,
  `Papers.arxiv_2402_01529.twoMeansCost`: weighted cluster centroids and 2-means clustering cost.
* `Papers.arxiv_2402_01529.pauliZAt`, `Papers.arxiv_2402_01529.twoMeansHamiltonian`:
  single-qubit `Z_i` operator and the exact 2-means Hamiltonian `H_{2-Means}` of Eq. 5
  (`main.tex:174`).
* `Papers.arxiv_2402_01529.twoMeansEnergy`: computational-basis energy `-⟪M₀, M₁⟫` of
  `H_{2-Means}`.
* `Papers.arxiv_2402_01529.normalizeWeights`, `Papers.arxiv_2402_01529.centerFeatures`:
  coreset weight normalization and feature centering (Appendix A.2, `main.tex:472`).

## Main results

* `Papers.arxiv_2402_01529.clusterCost_centroid_le`,
  `Papers.arxiv_2402_01529.clusterCost_centroid_eq`: centroid optimality and variance
  decomposition for weighted clustering.
* `Papers.arxiv_2402_01529.twoMeansHamiltonian_eq_diagonal`,
  `Papers.arxiv_2402_01529.expectationValue_twoMeansHamiltonian_ket`: exact diagonal spectral
  characterization of Eq. 5 (`⟨s | H_{2-Means} | s⟩ = -⟪M₀, M₁⟫`).
* `Papers.arxiv_2402_01529.twoMeansCost_eq_of_balanced`,
  `Papers.arxiv_2402_01529.twoMeansCost_le_iff_energy_ge_of_balanced`,
  `Papers.arxiv_2402_01529.twoMeansCost_of_centered`: exact correspondence between weighted
  2-means clustering and maximizing `H_{2-Means}` (equivalently minimizing `-H_{2-Means}`).
* `Papers.arxiv_2402_01529.all_positive_maximizer_is_trivial`: mathematical proof of the
  Appendix A.2 / Figure 4(A) phenomenon (`main.tex:474,507-512`) that all-positive data points
  make every nontrivial split strictly suboptimal relative to the trivial partition.
* `Papers.arxiv_2402_01529.twoMeansHamiltonian_normalizeWeights`,
  `Papers.arxiv_2402_01529.sum_centerFeatures_eq_zero`: weight-normalization invariance and
  zero-mean centering.
* `Papers.arxiv_2402_01529.literalTwoMeansCostEq4_negative_and_asymmetric`,
  `Papers.arxiv_2402_01529.twoMeansHamiltonian_minimization_fails_counterexample`,
  `Papers.arxiv_2402_01529.feature_max_norm_exceeds_one_counterexample`: witnesses for the
  compiled-source discrepancies noted in `README.md`.
-/

public section

namespace Papers.arxiv_2402_01529

open Cslib.Quantum Finset Matrix
open scoped BigOperators RealInnerProductSpace

section TwoMeansCost

variable {m d : ℕ}

/-- Cluster `S₀ = {i | s i = false}` encoded by bitstring `s : Fin m → Bool`. -/
def cluster0 (s : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ s i = false

/-- Cluster `S₁ = {i | s i = true}` encoded by bitstring `s : Fin m → Bool`. -/
def cluster1 (s : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ s i = true

/-- `cluster0 s` and `cluster1 s` are disjoint. -/
theorem cluster0_disjoint_cluster1 (s : Fin m → Bool) :
    Disjoint (cluster0 s) (cluster1 s) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  simp only [cluster0, cluster1, Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1
  rw [hi0] at hi1
  cases hi1

/-- `cluster0 s` and `cluster1 s` partition `Finset.univ`. -/
theorem cluster0_union_cluster1 (s : Fin m → Bool) :
    cluster0 s ∪ cluster1 s = Finset.univ := by
  ext i
  simp only [cluster0, cluster1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  cases s i <;> simp

/-- Flipping all bits swaps `cluster0` and `cluster1`. -/
theorem cluster0_not (s : Fin m → Bool) :
    cluster0 (fun i ↦ !s i) = cluster1 s := by
  ext i
  cases h : s i <;> simp [cluster0, cluster1, h]

/-- Flipping all bits swaps `cluster1` and `cluster0`. -/
theorem cluster1_not (s : Fin m → Bool) :
    cluster1 (fun i ↦ !s i) = cluster0 s := by
  ext i
  cases h : s i <;> simp [cluster0, cluster1, h]

/-- Weighted vector sum `∑ i ∈ S, w i • x i` of points in cluster `S`. -/
def weightedSum (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (S : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ S, w i • x i

/-- Total weight `∑ i ∈ S, w i` of cluster `S`. -/
def clusterWeight (w : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ i ∈ S, w i

/-- Weighted centroid `(∑ i ∈ S, w i)⁻¹ • ∑ i ∈ S, w i • x i` of cluster `S` (`main.tex:164`). -/
noncomputable def clusterCentroid (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Finset (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  (clusterWeight w S)⁻¹ • weightedSum x w S

/-- Weighted within-cluster squared Euclidean cost `∑ i ∈ S, w i * ‖x i - c‖²` about center `c`. -/
noncomputable def clusterCost (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ S, w i * ‖x i - c‖ ^ 2

/-- Standard weighted 2-means clustering cost (sum over both clusters `S₀` and `S₁`). -/
noncomputable def twoMeansCost (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (s : Fin m → Bool) : ℝ :=
  clusterCost x w (cluster0 s) (clusterCentroid x w (cluster0 s)) +
    clusterCost x w (cluster1 s) (clusterCentroid x w (cluster1 s))

/-- Parallel-axis (Steiner) identity: for `clusterWeight w S ≠ 0`,
`clusterCost x w S c = clusterCost x w S μ + clusterWeight w S * ‖μ - c‖²`. -/
theorem clusterCost_eq_centroid_add (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hW : clusterWeight w S ≠ 0) (c : EuclideanSpace ℝ (Fin d)) :
    clusterCost x w S c =
      clusterCost x w S (clusterCentroid x w S) +
        clusterWeight w S * ‖clusterCentroid x w S - c‖ ^ 2 := by
  set μ := clusterCentroid x w S
  have hzero : ∑ i ∈ S, w i • (x i - μ) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change weightedSum x w S - clusterWeight w S • ((clusterWeight w S)⁻¹ • weightedSum x w S) = 0
    rw [smul_smul, mul_inv_cancel₀ hW, one_smul, sub_self]
  have hexpand : ∀ i ∈ S,
      w i * ‖x i - c‖ ^ 2 =
        w i * ‖x i - μ‖ ^ 2 + 2 * inner ℝ (w i • (x i - μ)) (μ - c) + w i * ‖μ - c‖ ^ 2 := by
    intro i _
    have hsplit : x i - c = (x i - μ) + (μ - c) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_left]
    ring
  unfold clusterCost
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, hzero, inner_zero_left, mul_zero, add_zero,
    ← Finset.sum_mul]
  rfl

/-- Centroid optimality: for `0 < clusterWeight w S`, `clusterCentroid x w S` minimizes
`clusterCost x w S c` over all `c : EuclideanSpace ℝ (Fin d)`. -/
theorem clusterCost_centroid_le (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hW : 0 < clusterWeight w S) (c : EuclideanSpace ℝ (Fin d)) :
    clusterCost x w S (clusterCentroid x w S) ≤ clusterCost x w S c := by
  rw [clusterCost_eq_centroid_add x w S (ne_of_gt hW) c]
  have : 0 ≤ clusterWeight w S * ‖clusterCentroid x w S - c‖ ^ 2 := by positivity
  linarith

/-- Variance decomposition: for `clusterWeight w S ≠ 0`,
`clusterCost x w S μ = (∑ i ∈ S, w i * ‖x i‖²) - ‖weightedSum x w S‖² / clusterWeight w S`. -/
theorem clusterCost_centroid_eq (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Finset (Fin m)) (hW : clusterWeight w S ≠ 0) :
    clusterCost x w S (clusterCentroid x w S) =
      (∑ i ∈ S, w i * ‖x i‖ ^ 2) - ‖weightedSum x w S‖ ^ 2 / clusterWeight w S := by
  have h0 := clusterCost_eq_centroid_add x w S hW 0
  have hleft : clusterCost x w S 0 = ∑ i ∈ S, w i * ‖x i‖ ^ 2 := by
    simp [clusterCost]
  have hnorm :
      clusterWeight w S * ‖clusterCentroid x w S - 0‖ ^ 2 =
        ‖weightedSum x w S‖ ^ 2 / clusterWeight w S := by
    rw [sub_zero]
    unfold clusterCentroid
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    field_simp [hW]
  rw [hleft, hnorm] at h0
  linarith

/-- Literal Eq. 4 (`eq:2_means_cost_function`, `main.tex:166`), which carries a minus sign between
the two cluster sums rather than a plus sign. -/
noncomputable def literalTwoMeansCostEq4 (x : Fin m → EuclideanSpace ℝ (Fin d))
    (s : Fin m → Bool) : ℝ :=
  clusterCost x (fun _ ↦ 1) (cluster0 s) (clusterCentroid x (fun _ ↦ 1) (cluster0 s)) -
    clusterCost x (fun _ ↦ 1) (cluster1 s) (clusterCentroid x (fun _ ↦ 1) (cluster1 s))

/-- Source note witness (`main.tex:166`): literal Eq. 4 can be strictly negative and is not
invariant under swapping the two cluster labels `s ↦ !s`. -/
theorem literalTwoMeansCostEq4_negative_and_asymmetric :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 1)) (s : Fin 3 → Bool),
      literalTwoMeansCostEq4 x s < 0 ∧
      literalTwoMeansCostEq4 x (fun i ↦ !s i) ≠ literalTwoMeansCostEq4 x s := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2], WithLp.toLp 2 ![4]]
  let s : Fin 3 → Bool := ![false, true, true]
  have h0 : cluster0 s = {0} := by
    ext i; fin_cases i <;> simp [cluster0, s]
  have h1 : cluster1 s = {1, 2} := by
    ext i; fin_cases i <;> simp [cluster1, s]
  have hc0 : clusterCost x (fun _ ↦ 1) (cluster0 s)
      (clusterCentroid x (fun _ ↦ 1) (cluster0 s)) = 0 := by
    rw [h0]
    simp [clusterCost, clusterCentroid, clusterWeight, weightedSum]
  have hW1 : clusterWeight (fun _ : Fin 3 ↦ (1 : ℝ)) (cluster1 s) = 2 := by
    rw [h1]
    simp [clusterWeight]
  have hc1 : clusterCost x (fun _ ↦ 1) (cluster1 s)
      (clusterCentroid x (fun _ ↦ 1) (cluster1 s)) = 2 := by
    rw [clusterCost_centroid_eq x (fun _ ↦ 1) (cluster1 s) (by rw [hW1]; norm_num), hW1, h1]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [Finset.sum_pair h12]
    have hsum : weightedSum x (fun _ ↦ 1) {1, 2} = WithLp.toLp 2 ![6] := by
      ext r
      fin_cases r
      simp only [weightedSum, Finset.sum_pair h12, one_smul, WithLp.ofLp_add, Pi.add_apply, x]
      norm_num
    rw [hsum]
    have hn1 : ‖x 1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x]
      norm_num
    have hn2 : ‖x 2‖ ^ 2 = 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x]
      norm_num
    have hn6 : ‖(WithLp.toLp 2 ![6] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 36 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
      norm_num
    rw [hn1, hn2, hn6]
    norm_num
  refine ⟨x, s, ?_, ?_⟩
  · unfold literalTwoMeansCostEq4
    rw [hc0, hc1]
    norm_num
  · unfold literalTwoMeansCostEq4
    rw [cluster0_not, cluster1_not, hc0, hc1]
    norm_num

end TwoMeansCost

section HamiltonianFormulation

variable {m d : ℕ}

/-- Single-qubit Pauli-`Z` operator acting on qubit `i : Fin m` and identity on all other qubits
(`main.tex:176`). -/
noncomputable def pauliZAt (m : ℕ) (i : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  pauliStringMatrix fun k ↦ if k = i then .Z else .I

/-- `pauliZAt m i` is diagonal in the computational basis with entries `(-1)^{s i}`. -/
theorem pauliZAt_eq_diagonal (m : ℕ) (i : Fin m) :
    pauliZAt m i = Matrix.diagonal fun s ↦ if s i then (-1 : ℂ) else 1 := by
  ext y x
  unfold pauliZAt
  rw [pauliStringMatrix_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single i]
    · simp [pauliMatrix_Z, Cslib.Quantum.pauliZ_apply]
    · intro k _ hk
      simp [hk, pauliMatrix_I]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, y k ≠ x k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    split_ifs with hki
    · simp [pauliMatrix_Z, Cslib.Quantum.pauliZ_apply, hk]
    · simp [pauliMatrix_I, hk]

/-- Eq. 5 (`eq:hamiltonian-2means`, `main.tex:174`): the 2-means MaxCut Hamiltonian
`H_{2-Means} = (1 / 2) ∑_{i < j} w_i w_j (x_i · x_j) (Z_i Z_j - I)`. -/
noncomputable def twoMeansHamiltonian (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      ((w i * w j * inner ℝ (x i) (x j)) : ℂ) • (pauliZAt m i * pauliZAt m j - 1)

/-- Computational-basis eigenvalue `-⟪M₀, M₁⟫` of `twoMeansHamiltonian x w` on state `|s⟩`. -/
noncomputable def twoMeansEnergy (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (s : Fin m → Bool) : ℝ :=
  -inner ℝ (weightedSum x w (cluster0 s)) (weightedSum x w (cluster1 s))

/-- Exact diagonalization of Eq. 5 (`main.tex:174`): `twoMeansHamiltonian x w` is diagonal in the
computational basis with eigenvalue `twoMeansEnergy x w s = -⟪M₀, M₁⟫` on `|s⟩`. -/
theorem twoMeansHamiltonian_eq_diagonal (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    twoMeansHamiltonian x w = Matrix.diagonal fun s ↦ (twoMeansEnergy x w s : ℂ) := by
  have hpair : ∀ i j : Fin m,
      pauliZAt m i * pauliZAt m j - 1 =
        Matrix.diagonal fun s ↦ if s i = s j then (0 : ℂ) else (-2 : ℂ) := by
    intro i j
    rw [pauliZAt_eq_diagonal, pauliZAt_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h
      cases hyi : y i <;> cases hyj : y j <;> simp [hyi, hyj] <;> norm_num
    · simp [h]
  have hsum_diag : ∀ s : Fin m → Bool,
      ((1 / 2 : ℝ) : ℂ) *
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          ((w i * w j * inner ℝ (x i) (x j)) : ℂ) *
            (if s i = s j then (0 : ℂ) else (-2 : ℂ))) =
        (twoMeansEnergy x w s : ℂ) := by
    intro s
    have hreal :
        (1 / 2 : ℝ) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            w i * w j * inner ℝ (x i) (x j) * (if s i = s j then (0 : ℝ) else (-2 : ℝ))) =
          twoMeansEnergy x w s := by
      have hmul2 :
          (1 / 2 : ℝ) *
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              w i * w j * inner ℝ (x i) (x j) * (if s i = s j then (0 : ℝ) else (-2 : ℝ))) =
          -(∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else w i * w j * inner ℝ (x i) (x j)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hmul2]
      unfold twoMeansEnergy
      congr 1
      have hinner :
          inner ℝ (weightedSum x w (cluster0 s)) (weightedSum x w (cluster1 s)) =
            ∑ i ∈ cluster0 s, ∑ j ∈ cluster1 s, w i * w j * inner ℝ (x i) (x j) := by
        unfold weightedSum
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hinner]
      let f : Fin m → Fin m → ℝ := fun i j ↦ w i * w j * inner ℝ (x i) (x j)
      have hf_symm : ∀ i j, f i j = f j i := fun i j ↦ by
        dsimp [f]
        rw [real_inner_comm]
        ring
      have hsplit_inner :
          (∑ i ∈ cluster0 s, ∑ j ∈ cluster1 s, f i j) =
            (∑ i ∈ cluster0 s, ∑ j ∈ (cluster1 s).filter (fun j ↦ i < j), f i j) +
            (∑ i ∈ cluster0 s, ∑ j ∈ (cluster1 s).filter (fun j ↦ j < i), f i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hdisj : Disjoint ((cluster1 s).filter (fun j ↦ i < j))
            ((cluster1 s).filter (fun j ↦ j < i)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          exact lt_asymm h1 h2
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          have hne : i ≠ j := fun heq ↦
            Finset.disjoint_left.mp (cluster0_disjoint_cluster1 s) hi (heq ▸ hj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hj, hlt⟩
          · exact Or.inr ⟨hj, hgt⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      have hite : ∀ i j : Fin m,
          (if s i = s j then (0 : ℝ) else f i j) = if s i ≠ s j then f i j else 0 := by
        intro i j
        by_cases h : s i = s j <;> simp [h]
      have hpart1 :
          (∑ i ∈ cluster0 s, ∑ j ∈ (cluster1 s).filter (fun j ↦ i < j), f i j) =
            ∑ i ∈ cluster0 s, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else f i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsi : s i = false := (Finset.mem_filter.mp hi).2
        simp_rw [hite i]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [cluster1, Finset.mem_filter, Finset.mem_univ, true_and, hsi]
        cases s j <;> simp
      have hpart2 :
          (∑ i ∈ cluster0 s, ∑ j ∈ (cluster1 s).filter (fun j ↦ j < i), f i j) =
            ∑ i ∈ cluster1 s, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else f i j := by
        have hswap :
            (∑ i ∈ cluster0 s, ∑ j ∈ (cluster1 s).filter (fun j ↦ j < i), f i j) =
              ∑ j ∈ cluster1 s, ∑ i ∈ (cluster0 s).filter (fun i ↦ j < i), f j i := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · exact hf_symm i j
          · rfl
        rw [hswap]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsi : s i = true := (Finset.mem_filter.mp hi).2
        simp_rw [hite i]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [cluster0, Finset.mem_filter, Finset.mem_univ, true_and, hsi]
        cases s j <;> simp
      have huniv :
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else f i j) =
            (∑ i ∈ cluster0 s, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else f i j) +
            (∑ i ∈ cluster1 s, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              if s i = s j then (0 : ℝ) else f i j) := by
        rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
      rw [huniv, hsplit_inner, hpart1, hpart2]
    rw [← hreal]
    push_cast
    refine congr_arg ((1 / 2 : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  ext y z
  unfold twoMeansHamiltonian
  simp_rw [hpair, Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h
    simp only [↓reduceIte]
    exact hsum_diag y
  · simp [h]

/-- `twoMeansHamiltonian x w` is Hermitian. -/
theorem twoMeansHamiltonian_isHermitian (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    Matrix.IsHermitian (twoMeansHamiltonian x w) := by
  rw [twoMeansHamiltonian_eq_diagonal]
  ext y z
  by_cases h : y = z
  · subst h
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Computational-basis expectation value of Eq. 5 (`main.tex:174`) on `|s⟩`. -/
theorem expectationValue_twoMeansHamiltonian_ket (x : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (s : Fin m → Bool) :
    expectationValue (twoMeansHamiltonian x w) (ket s) = twoMeansEnergy x w s := by
  rw [twoMeansHamiltonian_eq_diagonal, expectationValue_diagonal_ket]

/-- `ℤ₂` spin-flip symmetry of `twoMeansEnergy`: flipping all cluster assignments preserves
energy. -/
theorem twoMeansEnergy_bitflip (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (s : Fin m → Bool) :
    twoMeansEnergy x w (fun i ↦ !s i) = twoMeansEnergy x w s := by
  unfold twoMeansEnergy
  rw [cluster0_not, cluster1_not, real_inner_comm]

/-- Trivial partitions (`all false` or `all true`) have zero `twoMeansEnergy`. -/
theorem twoMeansEnergy_const_false (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    twoMeansEnergy x w (fun _ ↦ false) = 0 := by
  have h1 : cluster1 (fun _ : Fin m ↦ false) = ∅ := by
    ext i; simp [cluster1]
  simp [twoMeansEnergy, h1, weightedSum]

/-- The all-`true` trivial partition also has zero `twoMeansEnergy`. -/
theorem twoMeansEnergy_const_true (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    twoMeansEnergy x w (fun _ ↦ true) = 0 := by
  have h0 : cluster0 (fun _ : Fin m ↦ true) = ∅ := by
    ext i; simp [cluster0]
  simp [twoMeansEnergy, h0, weightedSum]

/-- Exact affine identity connecting weighted 2-means clustering cost to `twoMeansEnergy` for
balanced cluster weights `W₀ = W₁ = W / 2` (`main.tex:172-176`). -/
theorem twoMeansCost_eq_of_balanced (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (s : Fin m → Bool)
    (hbal : clusterWeight w (cluster0 s) = clusterWeight w (cluster1 s))
    (hW : clusterWeight w Finset.univ ≠ 0) :
    twoMeansCost x w s =
      (∑ i : Fin m, w i * ‖x i‖ ^ 2) -
        (2 / clusterWeight w Finset.univ) * ‖weightedSum x w Finset.univ‖ ^ 2 -
        (4 / clusterWeight w Finset.univ) * twoMeansEnergy x w s := by
  have hWsum : clusterWeight w (cluster0 s) + clusterWeight w (cluster1 s) =
      clusterWeight w Finset.univ := by
    unfold clusterWeight
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  have hW0 : clusterWeight w (cluster0 s) = clusterWeight w Finset.univ / 2 := by linarith
  have hW1 : clusterWeight w (cluster1 s) = clusterWeight w Finset.univ / 2 := by linarith
  have hW0ne : clusterWeight w (cluster0 s) ≠ 0 := by
    rw [hW0]
    exact div_ne_zero hW two_ne_zero
  have hW1ne : clusterWeight w (cluster1 s) ≠ 0 := by
    rw [hW1]
    exact div_ne_zero hW two_ne_zero
  have hMsum : weightedSum x w (cluster0 s) + weightedSum x w (cluster1 s) =
      weightedSum x w Finset.univ := by
    unfold weightedSum
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  have hnorm_sum :
      ‖weightedSum x w Finset.univ‖ ^ 2 =
        ‖weightedSum x w (cluster0 s)‖ ^ 2 + ‖weightedSum x w (cluster1 s)‖ ^ 2 -
          2 * twoMeansEnergy x w s := by
    rw [← hMsum, norm_add_sq_real]
    unfold twoMeansEnergy
    ring
  have hsq_sum :
      (∑ i ∈ cluster0 s, w i * ‖x i‖ ^ 2) + (∑ i ∈ cluster1 s, w i * ‖x i‖ ^ 2) =
        ∑ i : Fin m, w i * ‖x i‖ ^ 2 := by
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  unfold twoMeansCost
  rw [clusterCost_centroid_eq x w (cluster0 s) hW0ne,
    clusterCost_centroid_eq x w (cluster1 s) hW1ne, hW0, hW1]
  have hcomb :
      ‖weightedSum x w (cluster0 s)‖ ^ 2 / (clusterWeight w Finset.univ / 2) +
        ‖weightedSum x w (cluster1 s)‖ ^ 2 / (clusterWeight w Finset.univ / 2) =
      (2 / clusterWeight w Finset.univ) * ‖weightedSum x w Finset.univ‖ ^ 2 +
        (4 / clusterWeight w Finset.univ) * twoMeansEnergy x w s := by
    have hM := hnorm_sum
    field_simp [hW]
    linarith
  linarith

/-- On balanced partitions with `0 < totalWeight`, minimizing `twoMeansCost` is equivalent to
maximizing `twoMeansEnergy` (equivalently minimizing `-twoMeansEnergy`). -/
theorem twoMeansCost_le_iff_energy_ge_of_balanced (x : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) {s₁ s₂ : Fin m → Bool}
    (hbal₁ : clusterWeight w (cluster0 s₁) = clusterWeight w (cluster1 s₁))
    (hbal₂ : clusterWeight w (cluster0 s₂) = clusterWeight w (cluster1 s₂))
    (hW : 0 < clusterWeight w Finset.univ) :
    twoMeansCost x w s₁ ≤ twoMeansCost x w s₂ ↔
      twoMeansEnergy x w s₂ ≤ twoMeansEnergy x w s₁ := by
  rw [twoMeansCost_eq_of_balanced x w s₁ hbal₁ (ne_of_gt hW),
    twoMeansCost_eq_of_balanced x w s₂ hbal₂ (ne_of_gt hW)]
  have hpos : 0 < 4 / clusterWeight w Finset.univ := by positivity
  constructor <;> intro h <;> nlinarith

/-- For a weighted-centered dataset (`∑ i, w_i x_i = 0`), the Hamiltonian energy of Eq. 5 is
nonnegative and equals `‖∑_{i ∈ S₀} w_i x_i‖²`. -/
theorem twoMeansEnergy_of_centered (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (hcent : weightedSum x w Finset.univ = 0) (s : Fin m → Bool) :
    twoMeansEnergy x w s = ‖weightedSum x w (cluster0 s)‖ ^ 2 := by
  have hMsum : weightedSum x w (cluster0 s) + weightedSum x w (cluster1 s) = 0 := by
    rw [← hcent]
    unfold weightedSum
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  have hM1 : weightedSum x w (cluster1 s) = -weightedSum x w (cluster0 s) :=
    eq_neg_of_add_eq_zero_right hMsum
  unfold twoMeansEnergy
  rw [hM1, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

/-- For a weighted-centered dataset and any partition with nonzero cluster weights,
`twoMeansCost = (∑ w_i ‖x_i‖²) - (W₀⁻¹ + W₁⁻¹) * twoMeansEnergy`. -/
theorem twoMeansCost_of_centered (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (hcent : weightedSum x w Finset.univ = 0) (s : Fin m → Bool)
    (hW0 : clusterWeight w (cluster0 s) ≠ 0) (hW1 : clusterWeight w (cluster1 s) ≠ 0) :
    twoMeansCost x w s =
      (∑ i : Fin m, w i * ‖x i‖ ^ 2) -
        ((clusterWeight w (cluster0 s))⁻¹ + (clusterWeight w (cluster1 s))⁻¹) *
          twoMeansEnergy x w s := by
  have hMsum : weightedSum x w (cluster0 s) + weightedSum x w (cluster1 s) = 0 := by
    rw [← hcent]
    unfold weightedSum
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  have hM1 : weightedSum x w (cluster1 s) = -weightedSum x w (cluster0 s) :=
    eq_neg_of_add_eq_zero_right hMsum
  have hsq_sum :
      (∑ i ∈ cluster0 s, w i * ‖x i‖ ^ 2) + (∑ i ∈ cluster1 s, w i * ‖x i‖ ^ 2) =
        ∑ i : Fin m, w i * ‖x i‖ ^ 2 := by
    rw [← Finset.sum_union (cluster0_disjoint_cluster1 s), cluster0_union_cluster1]
  unfold twoMeansCost
  rw [clusterCost_centroid_eq x w (cluster0 s) hW0,
    clusterCost_centroid_eq x w (cluster1 s) hW1,
    twoMeansEnergy_of_centered x w hcent s, hM1, norm_neg]
  have hdiv :
      ‖weightedSum x w (cluster0 s)‖ ^ 2 / clusterWeight w (cluster0 s) +
        ‖weightedSum x w (cluster0 s)‖ ^ 2 / clusterWeight w (cluster1 s) =
      ((clusterWeight w (cluster0 s))⁻¹ + (clusterWeight w (cluster1 s))⁻¹) *
        ‖weightedSum x w (cluster0 s)‖ ^ 2 := by
    field_simp [hW0, hW1]
  linarith

/-- Source note witness (`main.tex:174`): for the literal Eq. 5 Hamiltonian
`H_{2-Means} = (1/2) ∑_{i<j} w_i w_j (x_i · x_j) (Z_i Z_j - I)` on centered separated points
`{-1, +1}`, the optimal 2-means split maximizes `⟨s | H_{2-Means} | s⟩ = 1` (ground state of
`-H_{2-Means}`), while minimizing `⟨s | H_{2-Means} | s⟩` selects the trivial degenerate
partition with energy `0 < 1` and strictly worse clustering cost. -/
theorem twoMeansHamiltonian_minimization_fails_counterexample :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (w : Fin 2 → ℝ) (s_opt s_triv : Fin 2 → Bool),
      (∀ i, 0 < w i) ∧
      weightedSum x w Finset.univ = 0 ∧
      twoMeansCost x w s_opt < twoMeansCost x w s_triv ∧
      expectationValue (twoMeansHamiltonian x w) (ket s_triv) <
        expectationValue (twoMeansHamiltonian x w) (ket s_opt) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let s_opt : Fin 2 → Bool := ![false, true]
  let s_triv : Fin 2 → Bool := fun _ ↦ false
  have hcent : weightedSum x w Finset.univ = 0 := by
    ext r
    fin_cases r
    simp [weightedSum, Fin.sum_univ_two, x, w]
  have h0_opt : cluster0 s_opt = {0} := by ext i; fin_cases i <;> simp [cluster0, s_opt]
  have h1_opt : cluster1 s_opt = {1} := by ext i; fin_cases i <;> simp [cluster1, s_opt]
  have h0_triv : cluster0 s_triv = Finset.univ := by ext i; simp [cluster0, s_triv]
  have h1_triv : cluster1 s_triv = ∅ := by ext i; simp [cluster1, s_triv]
  have he_opt : twoMeansEnergy x w s_opt = 1 := by
    rw [twoMeansEnergy_of_centered x w hcent s_opt, h0_opt]
    simp [weightedSum, w, EuclideanSpace.norm_sq_eq, x]
  have he_triv : twoMeansEnergy x w s_triv = 0 := twoMeansEnergy_const_false x w
  have hc_opt : twoMeansCost x w s_opt = 0 := by
    unfold twoMeansCost
    rw [h0_opt, h1_opt]
    simp [clusterCost, clusterCentroid, clusterWeight, weightedSum, w]
  have hc_triv : twoMeansCost x w s_triv = 2 := by
    unfold twoMeansCost
    rw [h0_triv, h1_triv]
    simp [clusterCost, clusterCentroid, hcent, w, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, x]
    norm_num
  refine ⟨x, w, s_opt, s_triv, fun _ ↦ zero_lt_one, hcent, ?_, ?_⟩
  · rw [hc_opt, hc_triv]; norm_num
  · rw [expectationValue_twoMeansHamiltonian_ket, expectationValue_twoMeansHamiltonian_ket,
      he_opt, he_triv]
    norm_num

end HamiltonianFormulation

section NormalizationAndAllPositive

variable {m d : ℕ}

/-- When weights are positive and all pairwise inner products `⟪x_i, x_j⟫` are strictly positive,
every nontrivial partition has strictly negative `twoMeansEnergy`. -/
theorem twoMeansEnergy_neg_of_pos_inner (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hpos : ∀ i j, 0 < inner ℝ (x i) (x j))
    {s : Fin m → Bool} (h0 : (cluster0 s).Nonempty) (h1 : (cluster1 s).Nonempty) :
    twoMeansEnergy x w s < 0 := by
  unfold twoMeansEnergy
  have hsum :
      inner ℝ (weightedSum x w (cluster0 s)) (weightedSum x w (cluster1 s)) =
        ∑ i ∈ cluster0 s, ∑ j ∈ cluster1 s, w i * w j * inner ℝ (x i) (x j) := by
    unfold weightedSum
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hsum]
  have hgt : 0 < ∑ i ∈ cluster0 s, ∑ j ∈ cluster1 s, w i * w j * inner ℝ (x i) (x j) :=
    Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ by
      have hwi := hw i
      have hwj := hw j
      have hij := hpos i j
      positivity) h1) h0
  linarith

/-- Mathematical explanation of Appendix A.2 / Figure 4(A) (`main.tex:474,507-512`): if `d > 0`,
all weights are positive, and all coordinates of every data point are strictly positive, then
`twoMeansEnergy x w s ≤ 0` for every bitstring `s`, with equality (global maximum of
`H_{2-Means}`) if and only if `s` is a trivial all-`false` or all-`true` partition. -/
theorem all_positive_maximizer_is_trivial (hd : 0 < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i (r : Fin d), 0 < x i r) (s : Fin m → Bool) :
    twoMeansEnergy x w s ≤ 0 ∧
      (twoMeansEnergy x w s = 0 ↔ s = (fun _ ↦ false) ∨ s = (fun _ ↦ true)) := by
  have hpos : ∀ i j, 0 < inner ℝ (x i) (x j) := by
    intro i j
    rw [PiLp.inner_apply]
    refine Finset.sum_pos (fun r _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    rw [RCLike.inner_apply, conj_trivial]
    exact mul_pos (hx j r) (hx i r)
  by_cases h0 : (cluster0 s).Nonempty
  · by_cases h1 : (cluster1 s).Nonempty
    · have hneg := twoMeansEnergy_neg_of_pos_inner x w hw hpos h0 h1
      refine ⟨le_of_lt hneg, ⟨fun heq ↦ absurd heq (ne_of_lt hneg), ?_⟩⟩
      rintro (rfl | rfl)
      · obtain ⟨i, hi⟩ := h1; simp [cluster1] at hi
      · obtain ⟨i, hi⟩ := h0; simp [cluster0] at hi
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have hs : s = fun _ ↦ false := by
        funext i
        cases hsi : s i
        · rfl
        · have : i ∈ cluster1 s := by simp [cluster1, hsi]
          rw [h1] at this
          exact absurd this (Finset.notMem_empty i)
      subst hs
      simp [twoMeansEnergy_const_false]
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hs : s = fun _ ↦ true := by
      funext i
      cases hsi : s i
      · have : i ∈ cluster0 s := by simp [cluster0, hsi]
        rw [h0] at this
        exact absurd this (Finset.notMem_empty i)
      · rfl
    subst hs
    simp [twoMeansEnergy_const_true]

/-- Maximum coreset weight `max_i w_i` for `m > 0`. -/
noncomputable def maxWeight {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w

/-- Normalized coreset weights `w'_i = w_i / max_j w_j` (Appendix A.2, `main.tex:472`). -/
noncomputable def normalizeWeights {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ w i / maxWeight hm w

/-- Positive weights normalize into `(0, 1]` and attain `1` (`main.tex:472`). -/
theorem normalizeWeights_mem_Ioc {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ i, 0 < normalizeWeights hm w i ∧ normalizeWeights hm w i ≤ 1) ∧
      ∃ i, normalizeWeights hm w i = 1 := by
  have hmax_pos : 0 < maxWeight hm w :=
    (hw ⟨0, hm⟩).trans_le (Finset.le_sup' w (Finset.mem_univ ⟨0, hm⟩))
  constructor
  · intro i
    have hle : w i ≤ maxWeight hm w := Finset.le_sup' w (Finset.mem_univ i)
    exact ⟨div_pos (hw i) hmax_pos, (div_le_one hmax_pos).mpr hle⟩
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w
    refine ⟨i₀, ?_⟩
    unfold normalizeWeights maxWeight
    rw [hi₀]
    exact div_self (ne_of_gt (by rwa [maxWeight, hi₀] at hmax_pos))

/-- Weight normalization scales `twoMeansEnergy` by `(maxWeight hm w)⁻²`. -/
theorem twoMeansEnergy_normalizeWeights {m d : ℕ} (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (s : Fin m → Bool) :
    twoMeansEnergy x (normalizeWeights hm w) s =
      (maxWeight hm w ^ 2)⁻¹ * twoMeansEnergy x w s := by
  have hws : ∀ S : Finset (Fin m),
      weightedSum x (normalizeWeights hm w) S = (maxWeight hm w)⁻¹ • weightedSum x w S := by
    intro S
    unfold weightedSum normalizeWeights
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul]
  unfold twoMeansEnergy
  rw [hws (cluster0 s), hws (cluster1 s), real_inner_smul_left, real_inner_smul_right]
  ring

/-- Weight normalization scales the full 2-means Hamiltonian `H_{2-Means}` by the positive scalar
`(maxWeight hm w)⁻²`, preserving all eigenspaces and optimal partitions. -/
theorem twoMeansHamiltonian_normalizeWeights {m d : ℕ} (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    twoMeansHamiltonian x (normalizeWeights hm w) =
      (((maxWeight hm w ^ 2)⁻¹ : ℝ) : ℂ) • twoMeansHamiltonian x w := by
  rw [twoMeansHamiltonian_eq_diagonal, twoMeansHamiltonian_eq_diagonal]
  ext y z
  by_cases h : y = z
  · subst h
    simp [Matrix.smul_apply, twoMeansEnergy_normalizeWeights]
  · simp [Matrix.smul_apply, h]

/-- Feature centering (`main.tex:472`): subtract the empirical mean of all `m` vectors. -/
noncomputable def centerFeatures {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ x i - ((m : ℝ)⁻¹ • ∑ j : Fin m, x j)

/-- Centered vectors have exact sum zero (`∑ i, centerFeatures x i = 0`) whenever `0 < m`. -/
theorem sum_centerFeatures_eq_zero {m d : ℕ} (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, centerFeatures x i = 0 := by
  unfold centerFeatures
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [mul_inv_cancel₀ hmne, one_smul, sub_self]

/-- Source note witness (`main.tex:472`): in dimension `d = 2`, points that are already mean-zero
in each feature and have feature maximum `1` can have Euclidean norm `√2 > 1` (and pairwise
distance `2√2 > 1`), showing that per-feature mean-and-max normalization does not guarantee unit
Euclidean distance from the origin. -/
theorem feature_max_norm_exceeds_one_counterexample :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ r : Fin 2, ∑ i : Fin 2, x i r = 0) ∧
      (∀ r : Fin 2, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ x i r) = 1) ∧
      1 < ‖x 0‖ := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1]]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp [Fin.sum_univ_two, x]
  · intro r
    have hsup : ∀ a b : ℝ,
        Finset.univ.sup' Finset.univ_nonempty (![a, b] : Fin 2 → ℝ) = max a b := by
      intro a b
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i <;> simp
      · exact max_le (Finset.le_sup' (![a, b]) (Finset.mem_univ 0))
          (Finset.le_sup' (![a, b]) (Finset.mem_univ 1))
    fin_cases r
    · change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ x i 0) = 1
      have heq : (fun i : Fin 2 ↦ x i 0) = ![1, -1] := by
        funext i; fin_cases i <;> rfl
      rw [heq, hsup]
      norm_num
    · change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ x i 1) = 1
      have heq : (fun i : Fin 2 ↦ x i 1) = ![1, -1] := by
        funext i; fin_cases i <;> rfl
      rw [heq, hsup]
      norm_num
  · have hsq : ‖x 0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, x]
      norm_num
    nlinarith [norm_nonneg (x 0)]

end NormalizationAndAllPositive

end Papers.arxiv_2402_01529
