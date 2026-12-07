module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue Yu, Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and Ufuk Topcu,
"Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing",
arXiv:2404.02876 (v2), https://arxiv.org/abs/2404.02876v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Attack Clustering, Subnetwork Selection, Difference Matrix, and Lexicographic Sensor Allocation

This module formalizes Section 3.1 (clustering), Section 3.2 (difference function), and
Section 3.3 (optimal sensor allocation via lexicographic mixed-integer programming) of Yu, Thorpe,
Milzman, Fridovich-Keil, and Topcu, *Sensing Resource Allocation Against Data-Poisoning Attacks in
Traffic Routing* (`arXiv:2404.02876v2`, `selection/selection.tex`).

## Main declarations

* `Papers.arxiv_2404_02876.l1Dist`, `Papers.arxiv_2404_02876.printedClusterObjective`,
  `Papers.arxiv_2404_02876.kMediansClusterObjective`, `Papers.arxiv_2404_02876.attackCluster`,
  `Papers.arxiv_2404_02876.sameClusterPairs`, `Papers.arxiv_2404_02876.diffClusterPairs`:
  $\ell_1$ distance between route-flow vectors, the printed and repaired attack-clustering
  $\ell_1$ objectives, $\epsilon$-ball clusters $\mathcal{C}_j$, and the sets $\mathcal{Q}$
  (same-cluster pairs) and $\mathcal{P}$
  (distinct-cluster pairs), plus existence of a trivial $n_c = n_a$ exact clustering
  (`Papers.arxiv_2404_02876.trivial_exact_clustering`) and the counterexample to the printed
  cluster-sum objective (`Papers.arxiv_2404_02876.printedClusterObjective_decouples_witness`).
* `Papers.arxiv_2404_02876.selectionMatrix`, `Papers.arxiv_2404_02876.subnetworkMean`,
  `Papers.arxiv_2404_02876.subnetworkCov`,
  `Papers.arxiv_2404_02876.map_selectionMatrix_multivariateGaussian`:
  subnetwork selection matrix $S^j \in \{0, 1\}^{n_s^j \times n_l}$, projected mean $\xi^{ij} =
  S^j \mu^i$, projected covariance
  $\Lambda^{ij} = S^j \mathrm{diag}(v^i) (S^j)^\top$ (with $v^i = \sigma^i \odot \sigma^i$ or
  $\sigma^i$), proof that $S^j a \sim \mathcal{N}(\xi^{ij}, \Lambda^{ij})$ via
  `TauCeti.Probability.map_affine_multivariateGaussian`, and positive-definiteness of $\Lambda^{ij}$
  under positive variances and injective subnetwork indexing.
* `Papers.arxiv_2404_02876.differenceEntry`, `Papers.arxiv_2404_02876.differenceMatrix`:
  the difference matrix $M \in \mathbb{R}^{|\mathcal{P}| \times n_g}$
  with entry $M_{ij} = (\xi^{pj} - \xi^{qj})^\top (\Lambda^{pj} + \Lambda^{qj})^{-1}
  (\xi^{pj} - \xi^{qj})$, nonnegativity, exact coordinate sum formula for diagonal covariances,
  exact equality
  $M_{ij} = \mathrm{KL}(\mathcal{N}(\xi^{pj}, \Lambda) \| \mathcal{N}(\xi^{qj}, \Lambda))$
  in the equal-covariance case $\Lambda^{pj} = \Lambda^{qj} = \Lambda$
  (since $\mathrm{KL} = \frac{1}{2} (\xi^{pj} - \xi^{qj})^\top \Lambda^{-1}
  (\xi^{pj} - \xi^{qj}) = M_{ij}$ via $(\Lambda + \Lambda)^{-1} = \frac{1}{2} \Lambda^{-1}$),
  and a compiling counterexample showing that when $\Lambda^{pj} \neq \Lambda^{qj}$ the printed
  formula in `\label{eqn: metric matrix}` does not equal the Kullback–Leibler divergence
  `InformationTheory.klDiv`.
* `Papers.arxiv_2404_02876.avgDistinguishability`,
  `Papers.arxiv_2404_02876.minDistinguishability`,
  `Papers.arxiv_2404_02876.feasibleSensorAllocations`,
  `Papers.arxiv_2404_02876.IsLowerOptimalAllocation`,
  `Papers.arxiv_2404_02876.IsLexOptimalAllocation`,
  `Papers.arxiv_2404_02876.exists_isLowerOptimalAllocation`,
  `Papers.arxiv_2404_02876.exists_isLexOptimalAllocation`,
  `Papers.arxiv_2404_02876.IsLexOptimalAllocation.isLowerOptimal`:
  finite-set existence and optimality of both levels of the lexicographic binary sensor allocation
  program (`\label{opt: allocation lower}` and `\label{opt: allocation upper}`), budget
  monotonicity of the lower-level optimum $\alpha(\gamma)$, and non-vacuity on a concrete
  2-cluster, 3-subnetwork witness.

## Source correspondence

* `selection/selection.tex`:
  `l1Dist`, `printedClusterObjective`, `kMediansClusterObjective`, `attackCluster`,
  `sameClusterPairs`, `diffClusterPairs`, `trivial_exact_clustering`,
  `printedClusterObjective_decouples_witness`.
* `selection/selection.tex`:
  `selectionMatrix`, `subnetworkMean`, `subnetworkCov`,
  `map_selectionMatrix_multivariateGaussian`, `subnetworkCov_posDef`, `differenceEntry`,
  `differenceMatrix`, `differenceEntry_nonneg`, `differenceEntry_eq_klDiv_same_cov`,
  `exists_differenceEntry_ne_klDiv_diff_cov`.
* `selection/selection.tex`:
  `avgDistinguishability`, `minDistinguishability`, `feasibleSensorAllocations`,
  `IsLowerOptimalAllocation`, `IsLexOptimalAllocation`, `exists_isLowerOptimalAllocation`,
  `exists_isLexOptimalAllocation`, `lowerOptValue_mono_budget`.

## Formalization Notes

* `\label{opt: cluster}` (`selection/selection.tex:90`): printed objective sums `‖v^i - z^j‖₁`
  over all `(i, j)` (also swapping indices `i` and `j`) rather than `min_j ‖v^j - z^i‖₁`; every
  minimizer sets all cluster centers equal to a single coordinatewise median. Formalized in
  `printedClusterObjective_decouples_witness` and documented in `README.md#formalization-notes`.
* `\label{eqn: metric matrix}` (`selection/selection.tex:132-134`): `M_{ij}` agrees exactly with
  the Gaussian KL divergence when `Λ^{pj} = Λ^{qj}` (since `(2Λ)⁻¹ = ½ Λ⁻¹`), but differs from
  the KL divergence when `Λ^{pj} ≠ Λ^{qj}` (e.g., it vanishes when `ξ^{pj} = ξ^{qj}` even if
  `Λ^{pj} ≠ Λ^{qj}`, whereas `KL > 0`). Formalized in `exists_differenceEntry_ne_klDiv_diff_cov`
  and documented in `README.md#formalization-notes`.
* `selection/selection.tex:149`: prose writes `$q \in \mathbb{R}^{n_p}$` instead of
  `$q \in \mathbb{R}^{n_g}$` for the subnetwork cost vector (whose dot product with
  $x \in \{0, 1\}^{n_g}$ appears in `\label{opt: sensor selection}` on line 146).
-/

@[expose] public section

namespace Papers.arxiv_2404_02876

open MeasureTheory ProbabilityTheory Real Set Matrix InformationTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Attack Clustering and Distinct-Cluster Pairs -/

section AttackClustering

/-- The $\ell_1$ distance between two route-flow vectors on a finite route set `R`. -/
def l1Dist {R : Type*} [Fintype R] (u v : R → ℝ) : ℝ :=
  ∑ r : R, |u r - v r|

lemma l1Dist_def {R : Type*} [Fintype R] (u v : R → ℝ) :
    l1Dist u v = ∑ r : R, |u r - v r| := rfl

@[simp]
lemma l1Dist_self {R : Type*} [Fintype R] (u : R → ℝ) : l1Dist u u = 0 := by
  simp [l1Dist]

lemma l1Dist_nonneg {R : Type*} [Fintype R] (u v : R → ℝ) : 0 ≤ l1Dist u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Dist_comm {R : Type*} [Fintype R] (u v : R → ℝ) : l1Dist u v = l1Dist v u := by
  unfold l1Dist
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

lemma l1Dist_eq_zero_iff {R : Type*} [Fintype R] (u v : R → ℝ) :
    l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    ext r
    have h0 : |u r - v r| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp h r (Finset.mem_univ r)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  · rintro rfl
    exact l1Dist_self u

/-- The printed clustering objective in `\label{opt: cluster}` (`selection/selection.tex:90`,
with indices corrected to `v : Fin nc → R → ℝ` and `z : Fin na → R → ℝ`):
$$\sum_{k=1}^{n_c} \sum_{i=1}^{n_a} \|v^k - \hat{z}^i_\star\|_1.$$ -/
def printedClusterObjective {R : Type*} [Fintype R] {na nc : ℕ}
    (z : Fin na → R → ℝ) (v : Fin nc → R → ℝ) : ℝ :=
  ∑ k : Fin nc, ∑ i : Fin na, l1Dist (v k) (z i)

/-- The repaired $k$-medians clustering objective corresponding to the paper's prose (each attack's
best-response flow is assigned to its closest cluster center):
$$\sum_{i=1}^{n_a} \min_{1 \le k \le n_c} \|v^k - \hat{z}^i_\star\|_1.$$ -/
noncomputable def kMediansClusterObjective {R : Type*} [Fintype R] {na nc : ℕ}
    (hnc : 0 < nc) (z : Fin na → R → ℝ) (v : Fin nc → R → ℝ) : ℝ :=
  ∑ i : Fin na, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hnc))
    fun k : Fin nc ↦ l1Dist (v k) (z i)

/-- **Erratum witness for `\label{opt: cluster}`**: in the printed double-sum objective
`∑_k ∑_i ‖v^k - z^i‖₁`, the variables `v^1, ..., v^{n_c}` decouple completely across `k`, so any
single point `m` minimizing `∑_i ‖m - z^i‖₁` replicated across all `n_c` clusters minimizes the
printed objective—and on two distinct points `z^0 = 0`, `z^1 = 2` with `n_c = 2`, the identical
center pair `(v^0, v^1) = (1, 1)` achieves the exact same printed objective value `4` as the
distinct centers `(0, 2)`, whereas the repaired `k`-medians objective strictly prefers `(0, 2)`
(value `0`) over `(1, 1)` (value `2`). -/
theorem printedClusterObjective_decouples_witness :
    let z : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2]
    let vCollapsed : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let vSeparated : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2]
    printedClusterObjective z vCollapsed = printedClusterObjective z vSeparated ∧
      kMediansClusterObjective (by decide : 0 < 2) z vSeparated <
        kMediansClusterObjective (by decide : 0 < 2) z vCollapsed := by
  dsimp only
  constructor
  · simp [printedClusterObjective, l1Dist, Fin.sum_univ_two]
    norm_num
  · have hsep : kMediansClusterObjective (by decide : 0 < 2)
        (![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ)
        (![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) = 0 := by
      unfold kMediansClusterObjective
      rw [Fin.sum_univ_two]
      have h0 : Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 2)))
          (fun k : Fin 2 ↦ l1Dist ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) k)
            ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) 0)) = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by simp [l1Dist])
        · exact Finset.le_inf' _ _ fun k _ ↦ l1Dist_nonneg _ _
      have h1 : Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 2)))
          (fun k : Fin 2 ↦ l1Dist ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) k)
            ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) 1)) = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (by simp [l1Dist])
        · exact Finset.le_inf' _ _ fun k _ ↦ l1Dist_nonneg _ _
      rw [h0, h1, add_zero]
    have hcol : kMediansClusterObjective (by decide : 0 < 2)
        (![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ)
        (![fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Fin 1 → ℝ) = 2 := by
      unfold kMediansClusterObjective
      rw [Fin.sum_univ_two]
      have h0 : Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 2)))
          (fun k : Fin 2 ↦ l1Dist ((![fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Fin 1 → ℝ) k)
            ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) 0)) = 1 := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by simp [l1Dist])
        · refine Finset.le_inf' _ _ fun k _ ↦ ?_
          fin_cases k <;> simp [l1Dist]
      have h1 : Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 2)))
          (fun k : Fin 2 ↦ l1Dist ((![fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Fin 1 → ℝ) k)
            ((![fun _ ↦ (0 : ℝ), fun _ ↦ 2] : Fin 2 → Fin 1 → ℝ) 1)) = 1 := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by simp [l1Dist]; norm_num)
        · refine Finset.le_inf' _ _ fun k _ ↦ ?_
          fin_cases k <;> (simp [l1Dist]; norm_num)
      rw [h0, h1]
      norm_num
    rw [hsep, hcol]
    norm_num

/-- The `j`-th attack cluster:
$$\mathcal{C}_j = \{i \in \mathrm{Fin}\, n_a : \|\hat{z}^i - v^j\|_1 \le \epsilon\}.$$ -/
noncomputable def attackCluster {R : Type*} [Fintype R] {na nc : ℕ}
    (z : Fin na → R → ℝ) (v : Fin nc → R → ℝ) (ε : ℝ) (j : Fin nc) : Finset (Fin na) :=
  by classical exact Finset.univ.filter fun i : Fin na ↦ l1Dist (z i) (v j) ≤ ε

lemma mem_attackCluster_iff {R : Type*} [Fintype R] {na nc : ℕ}
    (z : Fin na → R → ℝ) (v : Fin nc → R → ℝ) (ε : ℝ) (j : Fin nc) (i : Fin na) :
    i ∈ attackCluster z v ε j ↔ l1Dist (z i) (v j) ≤ ε := by
  classical
  simp [attackCluster]

/-- Trivial exact clustering (`selection/selection.tex:93`): choosing `n_c = n_a` and `v^i = z^i`
places every attack type `i` in cluster `C_i` at distance `0 ≤ ε`, and when the best-response flows
are pairwise separated by more than `ε`, the clusters are pairwise disjoint singletons. -/
theorem trivial_exact_clustering {R : Type*} [Fintype R] {na : ℕ}
    (z : Fin na → R → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i : Fin na, i ∈ attackCluster z z ε i) ∧
      ((∀ i j : Fin na, i ≠ j → ε < l1Dist (z i) (z j)) →
        ∀ j₁ j₂ : Fin na, j₁ ≠ j₂ →
          Disjoint (attackCluster z z ε j₁) (attackCluster z z ε j₂)) := by
  constructor
  · intro i
    rw [mem_attackCluster_iff, l1Dist_self]
    exact hε
  · intro hsep j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_attackCluster_iff] at hi₁ hi₂
    by_cases h1 : i = j₁
    · subst h1
      exact not_lt_of_ge hi₂ (hsep i j₂ hne)
    · exact not_lt_of_ge hi₁ (hsep i j₁ h1)

/-- The set `Q` of attack-type pairs belonging to the same cluster
(`selection/selection.tex:110`). -/
def sameClusterPairs {na nc : ℕ} (C : Fin nc → Finset (Fin na)) : Finset (Fin na × Fin na) :=
  by classical exact Finset.univ.filter fun p ↦ ∃ k : Fin nc, p.1 ∈ C k ∧ p.2 ∈ C k

lemma mem_sameClusterPairs_iff {na nc : ℕ} (C : Fin nc → Finset (Fin na)) (p : Fin na × Fin na) :
    p ∈ sameClusterPairs C ↔ ∃ k : Fin nc, p.1 ∈ C k ∧ p.2 ∈ C k := by
  classical
  simp [sameClusterPairs]

/-- The set `P` of ordered attack-type pairs `(i, j)` with `i < j` belonging to different clusters
(`selection/selection.tex:106`). -/
def diffClusterPairs {na nc : ℕ} (C : Fin nc → Finset (Fin na)) : Finset (Fin na × Fin na) :=
  by classical exact (Finset.univ.filter fun p : Fin na × Fin na ↦ p.1 < p.2) \ sameClusterPairs C

lemma mem_diffClusterPairs_iff {na nc : ℕ} (C : Fin nc → Finset (Fin na)) (p : Fin na × Fin na) :
    p ∈ diffClusterPairs C ↔ p.1 < p.2 ∧ ∀ k : Fin nc, ¬ (p.1 ∈ C k ∧ p.2 ∈ C k) := by
  classical
  simp [diffClusterPairs, mem_sameClusterPairs_iff]

/-- Every pair in `P` has distinct entries (`p.1 ≠ p.2`). -/
theorem ne_of_mem_diffClusterPairs {na nc : ℕ} {C : Fin nc → Finset (Fin na)}
    {p : Fin na × Fin na} (hp : p ∈ diffClusterPairs C) : p.1 ≠ p.2 :=
  ne_of_lt ((mem_diffClusterPairs_iff C p).mp hp).1

end AttackClustering

/-! ### 2. Subnetwork Selection Matrices, Projected Gaussian Laws, and Difference Matrix -/

section SubnetworkAndDifference

variable {nl ns : ℕ}

/-- The subnetwork selection matrix `S ∈ {0, 1}^{ns × nl}`
associated to a list/embedding `idx : Fin ns → Fin nl` enumerating the links of a subnetwork. -/
def selectionMatrix (idx : Fin ns → Fin nl) : Matrix (Fin ns) (Fin nl) ℝ :=
  Matrix.of fun k j ↦ if j = idx k then (1 : ℝ) else 0

lemma selectionMatrix_def (idx : Fin ns → Fin nl) :
    selectionMatrix idx = Matrix.of fun k j ↦ if j = idx k then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma selectionMatrix_apply (idx : Fin ns → Fin nl) (k : Fin ns) (j : Fin nl) :
    selectionMatrix idx k j = if j = idx k then (1 : ℝ) else 0 := rfl

/-- Applying the selection matrix `S` extracts the coordinates indexed by `idx`. -/
@[simp]
theorem selectionMatrix_mulVec (idx : Fin ns → Fin nl) (x : Fin nl → ℝ) (k : Fin ns) :
    (selectionMatrix idx).mulVec x k = x (idx k) := by
  simp [Matrix.mulVec, dotProduct, selectionMatrix_apply]

/-- Applying `S.toEuclideanLin` extracts the `idx`-indexed coordinates in `EuclideanSpace`. -/
theorem selectionMatrix_toEuclideanLin (idx : Fin ns → Fin nl) (x : EuclideanSpace ℝ (Fin nl)) :
    (selectionMatrix idx).toEuclideanLin x = WithLp.toLp 2 (fun k ↦ x (idx k)) := by
  ext k
  change ((selectionMatrix idx).mulVec x.ofLp) k = x (idx k)
  exact selectionMatrix_mulVec idx x.ofLp k

/-- The projected diagonal covariance matrix `S * diag(v) * Sᵀ` is diagonal when `idx` is
injective, with diagonal entries `v (idx k)`. -/
theorem selectionMatrix_mul_diagonal_mul_transpose {idx : Fin ns → Fin nl}
    (hidx : Function.Injective idx) (v : Fin nl → ℝ) :
    selectionMatrix idx * Matrix.diagonal v * (selectionMatrix idx)ᵀ =
      Matrix.diagonal (fun k ↦ v (idx k)) := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, selectionMatrix_apply]
  have hinner : ∀ j : Fin nl,
      (∑ l : Fin nl, (if l = idx k₁ then (1 : ℝ) else 0) * (if l = j then v l else 0)) =
        if idx k₁ = j then v (idx k₁) else 0 := by
    intro j
    rw [Finset.sum_eq_single (idx k₁)]
    · simp
    · intro l _ hl
      simp [hl]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_eq_single (idx k₁)]
  · by_cases h : k₁ = k₂
    · subst h; simp
    · have hne : idx k₁ ≠ idx k₂ := fun heq ↦ h (hidx heq)
      simp [h, hne]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Projected mean vector `ξ = S μ` on subnetwork `idx` (`selection/selection.tex:126`). -/
noncomputable def subnetworkMean (idx : Fin ns → Fin nl) (μ : EuclideanSpace ℝ (Fin nl)) :
    EuclideanSpace ℝ (Fin ns) :=
  (selectionMatrix idx).toEuclideanLin μ

/-- Projected covariance matrix `Λ = S diag(v) Sᵀ` on subnetwork `idx`
(`selection/selection.tex:126`). -/
def subnetworkCov (idx : Fin ns → Fin nl) (v : Fin nl → ℝ) : Matrix (Fin ns) (Fin ns) ℝ :=
  selectionMatrix idx * Matrix.diagonal v * (selectionMatrix idx)ᵀ

/-- If `a ~ N(μ, diag(v))` with nonnegative variances `v ≥ 0`, then the subnetwork observation
`S a` has law `N(S μ, S diag(v) Sᵀ)` (`selection/selection.tex:122`). -/
theorem map_selectionMatrix_multivariateGaussian (idx : Fin ns → Fin nl)
    (μ : EuclideanSpace ℝ (Fin nl)) {v : Fin nl → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (multivariateGaussian μ (Matrix.diagonal v)).map
        (fun a ↦ (selectionMatrix idx).toEuclideanLin a) =
      multivariateGaussian (subnetworkMean idx μ) (subnetworkCov idx v) := by
  have hpsd : (Matrix.diagonal v).PosSemidef := Matrix.PosSemidef.diagonal hv
  simpa [subnetworkMean, subnetworkCov] using
    TauCeti.Probability.map_affine_multivariateGaussian μ hpsd (selectionMatrix idx) 0

/-- For an injective subnetwork enumeration `idx` and strictly positive variances `v > 0`, the
projected covariance matrix `Λ = S diag(v) Sᵀ` is positive definite. -/
theorem subnetworkCov_posDef {idx : Fin ns → Fin nl} (hidx : Function.Injective idx)
    {v : Fin nl → ℝ} (hv : ∀ j, 0 < v j) :
    (subnetworkCov idx v).PosDef := by
  unfold subnetworkCov
  rw [selectionMatrix_mul_diagonal_mul_transpose hidx v]
  exact Matrix.PosDef.diagonal fun k ↦ hv (idx k)

/-- The difference-matrix entry between two Gaussian subnetwork
distributions `N(ξ₁, Λ₁)` and `N(ξ₂, Λ₂)` with positive-definite covariances:
$$(\xi_1 - \xi_2)^\top (\Lambda_1 + \Lambda_2)^{-1} (\xi_1 - \xi_2).$$ -/
noncomputable def differenceEntry (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin ns))
    (Λ₁ Λ₂ : Matrix (Fin ns) (Fin ns) ℝ) : ℝ :=
  ⟪ξ₁ - ξ₂, (Λ₁ + Λ₂)⁻¹.toEuclideanLin (ξ₁ - ξ₂)⟫

lemma differenceEntry_def (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin ns))
    (Λ₁ Λ₂ : Matrix (Fin ns) (Fin ns) ℝ) :
    differenceEntry ξ₁ ξ₂ Λ₁ Λ₂ = ⟪ξ₁ - ξ₂, (Λ₁ + Λ₂)⁻¹.toEuclideanLin (ξ₁ - ξ₂)⟫ := rfl

/-- The difference entry is symmetric in its two distributions. -/
theorem differenceEntry_symm (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin ns))
    (Λ₁ Λ₂ : Matrix (Fin ns) (Fin ns) ℝ) :
    differenceEntry ξ₁ ξ₂ Λ₁ Λ₂ = differenceEntry ξ₂ ξ₁ Λ₂ Λ₁ := by
  unfold differenceEntry
  have hsub : ξ₁ - ξ₂ = -(ξ₂ - ξ₁) := by abel
  rw [hsub, add_comm Λ₁ Λ₂, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The difference entry is nonnegative whenever `Λ₁` and `Λ₂` are positive definite. -/
theorem differenceEntry_nonneg (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin ns))
    {Λ₁ Λ₂ : Matrix (Fin ns) (Fin ns) ℝ} (h₁ : Λ₁.PosDef) (h₂ : Λ₂.PosDef) :
    0 ≤ differenceEntry ξ₁ ξ₂ Λ₁ Λ₂ := by
  unfold differenceEntry
  have hinv : (Λ₁ + Λ₂)⁻¹.PosDef := (h₁.add h₂).inv
  have hpos := hinv.posSemidef.dotProduct_mulVec_nonneg (ξ₁ - ξ₂).ofLp
  have hinner : ⟪ξ₁ - ξ₂, (Λ₁ + Λ₂)⁻¹.toEuclideanLin (ξ₁ - ξ₂)⟫ =
      (ξ₁ - ξ₂).ofLp ⬝ᵥ (Λ₁ + Λ₂)⁻¹.mulVec (ξ₁ - ξ₂).ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((Λ₁ + Λ₂)⁻¹.mulVec (ξ₁ - ξ₂).ofLp) k * (ξ₁ - ξ₂).ofLp k =
      (ξ₁ - ξ₂).ofLp k * ((Λ₁ + Λ₂)⁻¹.mulVec (ξ₁ - ξ₂).ofLp) k
    ring
  rw [hinner]
  exact hpos

/-- Explicit diagonal closed form: for injective subnetwork index `idx` and positive variances
`v₁, v₂ > 0`, the difference entry is the sum of squared mean differences divided by summed
variances:
$$\sum_{k=1}^{n_s} \frac{(\mu^1_{\mathrm{idx}(k)} - \mu^2_{\mathrm{idx}(k)})^2}
  {v^1_{\mathrm{idx}(k)} + v^2_{\mathrm{idx}(k)}}.$$ -/
theorem differenceEntry_subnetwork_eq_sum {idx : Fin ns → Fin nl} (hidx : Function.Injective idx)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin nl)) {v₁ v₂ : Fin nl → ℝ}
    (hv₁ : ∀ j, 0 < v₁ j) (hv₂ : ∀ j, 0 < v₂ j) :
    differenceEntry (subnetworkMean idx μ₁) (subnetworkMean idx μ₂)
        (subnetworkCov idx v₁) (subnetworkCov idx v₂) =
      ∑ k : Fin ns, (μ₁ (idx k) - μ₂ (idx k)) ^ 2 / (v₁ (idx k) + v₂ (idx k)) := by
  unfold differenceEntry subnetworkMean subnetworkCov
  rw [selectionMatrix_mul_diagonal_mul_transpose hidx v₁,
    selectionMatrix_mul_diagonal_mul_transpose hidx v₂]
  have hadd : Matrix.diagonal (fun k ↦ v₁ (idx k)) + Matrix.diagonal (fun k ↦ v₂ (idx k)) =
      Matrix.diagonal (fun k ↦ v₁ (idx k) + v₂ (idx k)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hadd]
  have hne : ∀ k : Fin ns, v₁ (idx k) + v₂ (idx k) ≠ 0 :=
    fun k ↦ (add_pos (hv₁ (idx k)) (hv₂ (idx k))).ne'
  have hinv : (Matrix.diagonal (fun k ↦ v₁ (idx k) + v₂ (idx k)))⁻¹ =
      Matrix.diagonal (fun k ↦ (v₁ (idx k) + v₂ (idx k))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, hne, Matrix.one_apply]
  rw [hinv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : ((selectionMatrix idx).toEuclideanLin μ₁ -
      (selectionMatrix idx).toEuclideanLin μ₂).ofLp k = μ₁ (idx k) - μ₂ (idx k) := by
    rw [selectionMatrix_toEuclideanLin, selectionMatrix_toEuclideanLin]
    rfl
  change ((Matrix.diagonal fun k ↦ (v₁ (idx k) + v₂ (idx k))⁻¹).mulVec
      ((selectionMatrix idx).toEuclideanLin μ₁ - (selectionMatrix idx).toEuclideanLin μ₂).ofLp) k *
    ((selectionMatrix idx).toEuclideanLin μ₁ - (selectionMatrix idx).toEuclideanLin μ₂).ofLp k =
    (μ₁ (idx k) - μ₂ (idx k)) ^ 2 / (v₁ (idx k) + v₂ (idx k))
  rw [Matrix.mulVec_diagonal, hdiff]
  ring

/-- **Exact KL divergence match under equal covariances**: when `Λ₁ = Λ₂ = Λ` is positive definite
(which holds in the paper's numerical experiments where `σ^i = (1/10) c` is independent of `i`),
the difference entry `(ξ₁ - ξ₂)ᵀ (Λ + Λ)⁻¹ (ξ₁ - ξ₂)` equals the exact real Kullback–Leibler
divergence `klDiv (multivariateGaussian ξ₁ Λ) (multivariateGaussian ξ₂ Λ)`. -/
theorem differenceEntry_eq_klDiv_same_cov (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin ns))
    {Λ : Matrix (Fin ns) (Fin ns) ℝ} (hΛ : Λ.PosDef) :
    differenceEntry ξ₁ ξ₂ Λ Λ =
      (klDiv (multivariateGaussian ξ₁ Λ) (multivariateGaussian ξ₂ Λ)).toReal := by
  rw [toReal_klDiv_multivariateGaussian_same_cov ξ₁ ξ₂ hΛ]
  unfold differenceEntry
  have htwo : Λ + Λ = (2 : ℝ) • Λ := by rw [two_smul]
  have hinv_two : ((2 : ℝ) • Λ)⁻¹ = (2⁻¹ : ℝ) • Λ⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')]
  have hsym : ⟪ξ₁ - ξ₂, Λ⁻¹.toEuclideanLin (ξ₁ - ξ₂)⟫ =
      ⟪ξ₂ - ξ₁, Λ⁻¹.toEuclideanLin (ξ₂ - ξ₁)⟫ := by
    have h : ξ₁ - ξ₂ = -(ξ₂ - ξ₁) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [htwo, hinv_two, map_smul, LinearMap.smul_apply, inner_smul_right, hsym]

/-- **Erratum witness for `\label{eqn: metric matrix}` (`selection/selection.tex:132-134`)**: when
the two Gaussian attack distributions have distinct positive-definite covariances (`Λ₁ ≠ Λ₂`),
the printed quadratic form `M_{ij} = (ξ₁ - ξ₂)ᵀ (Λ₁ + Λ₂)⁻¹ (ξ₁ - ξ₂)` does **not** equal the
Kullback–Leibler divergence `klDiv (N(ξ₁, Λ₁)) (N(ξ₂, Λ₂))`. In particular, for equal means
`ξ₁ = ξ₂ = 0` on `Fin 1` with `Λ₁ = 1` and `Λ₂ = 2`, `differenceEntry = 0` whereas
`(klDiv (N(0, 1)) (N(0, 2))).toReal = (log 2 - 1/2) / 2 > 0`. -/
theorem exists_differenceEntry_ne_klDiv_diff_cov :
    ∃ (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 1)) (Λ₁ Λ₂ : Matrix (Fin 1) (Fin 1) ℝ),
      Λ₁.PosDef ∧ Λ₂.PosDef ∧
      differenceEntry ξ₁ ξ₂ Λ₁ Λ₂ = 0 ∧
      0 < (klDiv (multivariateGaussian ξ₁ Λ₁) (multivariateGaussian ξ₂ Λ₂)).toReal := by
  let ξ : EuclideanSpace ℝ (Fin 1) := 0
  let Λ₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ 1)
  let Λ₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ 2)
  have hΛ₁ : Λ₁.PosDef := Matrix.PosDef.diagonal (fun _ ↦ by norm_num)
  have hΛ₂ : Λ₂.PosDef := Matrix.PosDef.diagonal (fun _ ↦ by norm_num)
  refine ⟨ξ, ξ, Λ₁, Λ₂, hΛ₁, hΛ₂, ?_, ?_⟩
  · simp [differenceEntry]
  · rw [toReal_klDiv_multivariateGaussian_same_mean ξ hΛ₁ hΛ₂]
    have hdet1 : Λ₁.det = 1 := by simp [Λ₁]
    have hdet2 : Λ₂.det = 2 := by simp [Λ₂]
    have hinv2 : Λ₂⁻¹ = Matrix.diagonal (fun _ ↦ (2⁻¹ : ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i; fin_cases j; simp
    have htr : (Λ₂⁻¹ * Λ₁).trace = 2⁻¹ := by
      rw [hinv2]
      simp [Λ₁, Matrix.trace]
    rw [hdet1, hdet2, div_one, htr]
    simp only [Fintype.card_fin, Nat.cast_one]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
        linarith
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have h2 : 1 / 2 * Real.exp (1 / 2 : ℝ) < 1 := by
          have := mul_lt_mul_of_pos_right h1 hpos
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      have := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp
      rwa [Real.log_exp] at this
    linarith

/-- The full difference matrix `M ∈ ℝ^{P × G}` indexed by
distinct-cluster pairs `p : P` (elements of `diffClusterPairs C`) and subnetworks `g : Fin ng`. -/
noncomputable def differenceMatrix {na ng nl : ℕ}
    {P : Finset (Fin na × Fin na)}
    (ns : Fin ng → ℕ)
    (subIdx : ∀ g : Fin ng, Fin (ns g) → Fin nl)
    (μ : Fin na → EuclideanSpace ℝ (Fin nl))
    (v : Fin na → Fin nl → ℝ) : Matrix P (Fin ng) ℝ :=
  Matrix.of fun p g ↦
    differenceEntry
      (subnetworkMean (subIdx g) (μ p.1.1))
      (subnetworkMean (subIdx g) (μ p.1.2))
      (subnetworkCov (subIdx g) (v p.1.1))
      (subnetworkCov (subIdx g) (v p.1.2))

/-- Every entry of the difference matrix is nonnegative when all attack variances are positive and
each subnetwork index map is injective. -/
theorem differenceMatrix_nonneg {na ng nl : ℕ} {P : Finset (Fin na × Fin na)}
    (ns : Fin ng → ℕ)
    (subIdx : ∀ g : Fin ng, Fin (ns g) → Fin nl)
    (hidx : ∀ g, Function.Injective (subIdx g))
    (μ : Fin na → EuclideanSpace ℝ (Fin nl))
    (v : Fin na → Fin nl → ℝ)
    (hv : ∀ i j, 0 < v i j) (p : P) (g : Fin ng) :
    0 ≤ differenceMatrix ns subIdx μ v p g :=
  differenceEntry_nonneg _ _
    (subnetworkCov_posDef (hidx g) (hv p.1.1))
    (subnetworkCov_posDef (hidx g) (hv p.1.2))

end SubnetworkAndDifference

/-! ### 3. Lexicographic Mixed-Integer Sensor Allocation -/

section SensorAllocation

/-- Average distinguishability objective `f_avg(u) = (1 / |P|) ∑_{i ∈ P} u_i`. -/
noncomputable def avgDistinguishability {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  (∑ i : ι, u i) / (Fintype.card ι : ℝ)

lemma avgDistinguishability_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    avgDistinguishability u = (∑ i : ι, u i) / (Fintype.card ι : ℝ) := rfl

/-- Worst-case (minimum) distinguishability objective `f_min(u) = min_{i ∈ P} u_i`, defined on
any nonempty finite index type `ι`. -/
def minDistinguishability {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty u

lemma minDistinguishability_le {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (i : ι) :
    minDistinguishability u ≤ u i :=
  Finset.inf'_le u (Finset.mem_univ i)

lemma le_minDistinguishability_iff {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → ℝ} {α : ℝ} :
    α ≤ minDistinguishability u ↔ ∀ i : ι, α ≤ u i := by
  simp [minDistinguishability, Finset.le_inf'_iff]

/-- Convert a binary sensor allocation vector `x : Fin ng → Bool` into a real `0`--`1` vector. -/
def binaryToReal {ng : ℕ} (x : Fin ng → Bool) : Fin ng → ℝ :=
  fun g ↦ if x g then (1 : ℝ) else 0

@[simp]
lemma binaryToReal_false {ng : ℕ} :
    binaryToReal (fun _ : Fin ng ↦ false) = 0 := by
  ext g; simp [binaryToReal]

/-- The finite set of budget-feasible binary sensor allocations `{x ∈ {0, 1}^{n_g} : qᵀ x ≤ γ}`. -/
noncomputable def feasibleSensorAllocations {ng : ℕ} (q : Fin ng → ℝ) (γ : ℝ) :
    Finset (Fin ng → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ dotProduct q (binaryToReal x) ≤ γ

lemma mem_feasibleSensorAllocations_iff {ng : ℕ} (q : Fin ng → ℝ) (γ : ℝ)
    (x : Fin ng → Bool) :
    x ∈ feasibleSensorAllocations q γ ↔ dotProduct q (binaryToReal x) ≤ γ := by
  classical
  simp [feasibleSensorAllocations]

/-- The zero allocation `x = 0` is budget-feasible whenever `0 ≤ γ`. -/
theorem zero_mem_feasibleSensorAllocations {ng : ℕ} (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun _ : Fin ng ↦ false) ∈ feasibleSensorAllocations q γ := by
  rw [mem_feasibleSensorAllocations_iff, binaryToReal_false, dotProduct_zero]
  exact hγ

/-- Whenever `0 ≤ γ`, the set of budget-feasible binary sensor allocations is nonempty. -/
theorem feasibleSensorAllocations_nonempty {ng : ℕ} (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (feasibleSensorAllocations q γ).Nonempty :=
  ⟨fun _ ↦ false, zero_mem_feasibleSensorAllocations q hγ⟩

/-- Lower-level optimality predicate for `\label{opt: allocation lower}`: `x` is budget-feasible
and maximizes `f_min(M x)` over all budget-feasible binary allocations. -/
def IsLowerOptimalAllocation {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) (γ : ℝ) (x : Fin ng → Bool) : Prop :=
  x ∈ feasibleSensorAllocations q γ ∧
    ∀ x' ∈ feasibleSensorAllocations q γ,
      minDistinguishability (M.mulVec (binaryToReal x')) ≤
        minDistinguishability (M.mulVec (binaryToReal x))

/-- Optimal lower-level value `α = max { f_min(M x) : x ∈ {0, 1}^{n_g}, qᵀ x ≤ γ }`,
well-defined whenever `0 ≤ γ`. -/
noncomputable def lowerOptValue {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : ℝ :=
  (feasibleSensorAllocations q γ).sup' (feasibleSensorAllocations_nonempty q hγ)
    fun x ↦ minDistinguishability (M.mulVec (binaryToReal x))

/-- Upper-level lexicographic optimality predicate: `x` is
budget-feasible, satisfies the worst-case floor `M x ≥ α · 1`, and maximizes `f_avg(M x)` among
all such allocations. -/
def IsLexOptimalAllocation {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin ng → Bool) : Prop :=
  x ∈ feasibleSensorAllocations q γ ∧
    (∀ i : ι, lowerOptValue M q hγ ≤ M.mulVec (binaryToReal x) i) ∧
    ∀ x' ∈ feasibleSensorAllocations q γ,
      (∀ i : ι, lowerOptValue M q hγ ≤ M.mulVec (binaryToReal x') i) →
      avgDistinguishability (M.mulVec (binaryToReal x')) ≤
        avgDistinguishability (M.mulVec (binaryToReal x))

/-- Existence of a lower-level optimal binary sensor allocation
achieving `lowerOptValue M q hγ`. -/
theorem exists_isLowerOptimalAllocation {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ x, IsLowerOptimalAllocation M q γ x ∧
      minDistinguishability (M.mulVec (binaryToReal x)) = lowerOptValue M q hγ := by
  obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image (feasibleSensorAllocations q γ)
    (fun x ↦ minDistinguishability (M.mulVec (binaryToReal x)))
    (feasibleSensorAllocations_nonempty q hγ)
  refine ⟨x, ⟨hx_mem, hx_max⟩, ?_⟩
  apply le_antisymm
  · exact Finset.le_sup' (fun x ↦ minDistinguishability (M.mulVec (binaryToReal x))) hx_mem
  · exact Finset.sup'_le _ _ fun x' hx' ↦ hx_max x' hx'

/-- Characterization of the upper-level constraint `M x ≥ α · 1`: a budget-feasible allocation
satisfies `∀ i, α ≤ (M x)_i` if and only if it is a lower-level optimizer of
`\label{opt: allocation lower}` (`selection/selection.tex:173`). -/
theorem forall_lowerOptValue_le_iff_isLowerOptimal {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : Fin ng → Bool} (hx : x ∈ feasibleSensorAllocations q γ) :
    (∀ i : ι, lowerOptValue M q hγ ≤ M.mulVec (binaryToReal x) i) ↔
      IsLowerOptimalAllocation M q γ x := by
  rw [← le_minDistinguishability_iff]
  constructor
  · intro hle
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    exact (Finset.le_sup' (fun y ↦ minDistinguishability (M.mulVec (binaryToReal y))) hx').trans hle
  · intro hopt
    exact Finset.sup'_le _ _ fun x' hx' ↦ hopt.2 x' hx'

/-- Existence of a lexicographically optimal binary sensor allocation. -/
theorem exists_isLexOptimalAllocation {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ x, IsLexOptimalAllocation M q hγ x := by
  classical
  let S : Finset (Fin ng → Bool) :=
    (feasibleSensorAllocations q γ).filter
      fun x ↦ ∀ i : ι, lowerOptValue M q hγ ≤ M.mulVec (binaryToReal x) i
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀, _⟩ := exists_isLowerOptimalAllocation M q hγ
    refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀.1, ?_⟩⟩
    exact (forall_lowerOptValue_le_iff_isLowerOptimal M q hγ hx₀.1).mpr hx₀
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S
    (fun x ↦ avgDistinguishability (M.mulVec (binaryToReal x))) hSne
  rcases Finset.mem_filter.mp hxS with ⟨hx_feas, hx_floor⟩
  refine ⟨x, hx_feas, hx_floor, fun x' hx'_feas hx'_floor ↦ ?_⟩
  exact hxmax x' (Finset.mem_filter.mpr ⟨hx'_feas, hx'_floor⟩)

/-- Every lexicographically optimal allocation solving `\label{opt: allocation upper}` is in
particular optimal for the lower-level max-min problem `\label{opt: allocation lower}`. -/
theorem IsLexOptimalAllocation.isLowerOptimal {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    {M : Matrix ι (Fin ng) ℝ} {q : Fin ng → ℝ} {γ : ℝ} {hγ : 0 ≤ γ} {x : Fin ng → Bool}
    (h : IsLexOptimalAllocation M q hγ x) :
    IsLowerOptimalAllocation M q γ x :=
  (forall_lowerOptValue_le_iff_isLowerOptimal M q hγ h.1).mp h.2.1

/-- Monotonicity of the lower-level optimal worst-case distinguishability `α(γ)` in the sensing
budget `γ`. -/
theorem lowerOptValue_mono_budget {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    (M : Matrix ι (Fin ng) ℝ) (q : Fin ng → ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    lowerOptValue M q hγ₁ ≤ lowerOptValue M q hγ₂ := by
  unfold lowerOptValue
  refine Finset.sup'_le _ _ fun x hx ↦ ?_
  have hx₂ : x ∈ feasibleSensorAllocations q γ₂ := by
    rw [mem_feasibleSensorAllocations_iff] at hx ⊢
    exact hx.trans hle
  exact Finset.le_sup' (fun y ↦ minDistinguishability (M.mulVec (binaryToReal y))) hx₂

/-- When all entries of `M` are nonnegative and the budget `γ` suffices to deploy sensors on every
subnetwork (`∑ g, q g ≤ γ`), allocating to all subnetworks simultaneously maximizes both `f_min`
and `f_avg` (agreeing with the high-budget observation in Section 4.2, Fig. 3a). -/
theorem isLexOptimalAllocation_all_of_full_budget {ι : Type*} [Fintype ι] [Nonempty ι] {ng : ℕ}
    {M : Matrix ι (Fin ng) ℝ} (hM : ∀ i g, 0 ≤ M i g)
    {q : Fin ng → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hfull : ∑ g : Fin ng, q g ≤ γ) :
    IsLexOptimalAllocation M q hγ (fun _ ↦ true) := by
  have hall_feas : (fun _ : Fin ng ↦ true) ∈ feasibleSensorAllocations q γ := by
    rw [mem_feasibleSensorAllocations_iff]
    simpa [dotProduct, binaryToReal] using hfull
  have hmul_le : ∀ (x : Fin ng → Bool) (i : ι),
      M.mulVec (binaryToReal x) i ≤ M.mulVec (binaryToReal (fun _ ↦ true)) i := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, binaryToReal]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    cases x g
    · simpa using hM i g
    · simp
  have hlower : IsLowerOptimalAllocation M q γ (fun _ ↦ true) := by
    refine ⟨hall_feas, fun x' _ ↦ ?_⟩
    rw [le_minDistinguishability_iff]
    intro i
    exact (minDistinguishability_le _ i).trans (hmul_le x' i)
  refine ⟨hall_feas, (forall_lowerOptValue_le_iff_isLowerOptimal M q hγ hall_feas).mpr hlower, ?_⟩
  intro x' _ _
  unfold avgDistinguishability
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hmul_le x' i) (Nat.cast_nonneg _)

/-- Concrete intended-domain witness: a 3-subnetwork, 2-pair sensor allocation problem where two
distinct allocations tie on `f_min` (value `2`) and the lexicographic upper level uniquely selects
the higher-average allocation (value `5/2` vs `2`). -/
theorem exists_lexOptimalAllocation_strict_tiebreak_witness :
    ∃ (M : Matrix (Fin 2) (Fin 3) ℝ) (q : Fin 3 → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
      (x₁ x₂ : Fin 3 → Bool),
      (∀ i g, 0 ≤ M i g) ∧ (∀ g, 0 < q g) ∧
      IsLowerOptimalAllocation M q γ x₁ ∧
      IsLowerOptimalAllocation M q γ x₂ ∧
      IsLexOptimalAllocation M q hγ x₁ ∧
      ¬ IsLexOptimalAllocation M q hγ x₂ := by
  let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i g ↦
    match i.1, g.1 with
    | 0, 0 => 3
    | 1, 0 => 2
    | 0, 1 => 2
    | 1, 1 => 2
    | 0, 2 => 1
    | 1, 2 => 0
    | _, _ => 0
  let q : Fin 3 → ℝ := fun _ ↦ 1
  let γ : ℝ := 1
  have hγ : 0 ≤ γ := by norm_num [γ]
  let x₁ : Fin 3 → Bool := ![true, false, false]
  let x₂ : Fin 3 → Bool := ![false, true, false]
  have hM_nn : ∀ i g, 0 ≤ M i g := by
    intro i g; fin_cases i <;> fin_cases g <;> norm_num [M]
  have hq_pos : ∀ g, 0 < q g := fun _ ↦ by norm_num [q]
  have hmul_x1 : M.mulVec (binaryToReal x₁) = ![3, 2] := by
    ext i; fin_cases i <;> simp [M, x₁, binaryToReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmul_x2 : M.mulVec (binaryToReal x₂) = ![2, 2] := by
    ext i; fin_cases i <;> simp [M, x₂, binaryToReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmin_x1 : minDistinguishability (M.mulVec (binaryToReal x₁)) = 2 := by
    rw [hmul_x1]
    apply le_antisymm
    · exact (minDistinguishability_le _ (1 : Fin 2)).trans (by norm_num)
    · rw [le_minDistinguishability_iff]; intro i; fin_cases i <;> norm_num
  have hmin_x2 : minDistinguishability (M.mulVec (binaryToReal x₂)) = 2 := by
    rw [hmul_x2]
    apply le_antisymm
    · exact (minDistinguishability_le _ (0 : Fin 2)).trans (by norm_num)
    · rw [le_minDistinguishability_iff]; intro i; fin_cases i <;> norm_num
  have hfeas_x1 : x₁ ∈ feasibleSensorAllocations q γ := by
    rw [mem_feasibleSensorAllocations_iff]
    simp only [q, γ, x₁, binaryToReal, dotProduct, Fin.sum_univ_three]
    norm_num
  have hfeas_x2 : x₂ ∈ feasibleSensorAllocations q γ := by
    rw [mem_feasibleSensorAllocations_iff]
    simp only [q, γ, x₂, binaryToReal, dotProduct, Fin.sum_univ_three]
    norm_num
  have hfeas_bound : ∀ x ∈ feasibleSensorAllocations q γ,
      minDistinguishability (M.mulVec (binaryToReal x)) ≤ 2 := by
    intro x hx
    rw [mem_feasibleSensorAllocations_iff] at hx
    simp only [q, γ, dotProduct, Fin.sum_univ_three, binaryToReal, one_mul] at hx
    have hx012 : (if x 0 = true then (1 : ℝ) else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) ≤ 1 := hx
    have h1 : M.mulVec (binaryToReal x) 1 ≤ 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, binaryToReal]
      cases h0 : x 0 <;> cases h1' : x 1 <;> cases h2 : x 2 <;>
        simp [h0, h1', h2] at hx012 ⊢ <;> linarith
    exact (minDistinguishability_le _ (1 : Fin 2)).trans h1
  have hlow1 : IsLowerOptimalAllocation M q γ x₁ :=
    ⟨hfeas_x1, fun x' hx' ↦ by rw [hmin_x1]; exact hfeas_bound x' hx'⟩
  have hlow2 : IsLowerOptimalAllocation M q γ x₂ :=
    ⟨hfeas_x2, fun x' hx' ↦ by rw [hmin_x2]; exact hfeas_bound x' hx'⟩
  have havg1 : avgDistinguishability (M.mulVec (binaryToReal x₁)) = 5 / 2 := by
    rw [hmul_x1]; simp [avgDistinguishability, Fin.sum_univ_two]; norm_num
  have havg2 : avgDistinguishability (M.mulVec (binaryToReal x₂)) = 2 := by
    rw [hmul_x2]; simp [avgDistinguishability, Fin.sum_univ_two]
  have hlex1 : IsLexOptimalAllocation M q hγ x₁ := by
    refine ⟨hfeas_x1, (forall_lowerOptValue_le_iff_isLowerOptimal M q hγ hfeas_x1).mpr hlow1, ?_⟩
    intro x' hx'_feas _
    rw [mem_feasibleSensorAllocations_iff] at hx'_feas
    simp only [q, γ, dotProduct, Fin.sum_univ_three, binaryToReal, one_mul] at hx'_feas
    rw [havg1]
    unfold avgDistinguishability
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, binaryToReal,
      Fintype.card_fin, Nat.cast_ofNat]
    cases h0 : x' 0 <;> cases h1' : x' 1 <;> cases h2 : x' 2 <;>
      simp [h0, h1', h2] at hx'_feas ⊢ <;> linarith
  have hnot_lex2 : ¬ IsLexOptimalAllocation M q hγ x₂ := by
    intro hlex2
    have hle := hlex2.2.2 x₁ hfeas_x1
      ((forall_lowerOptValue_le_iff_isLowerOptimal M q hγ hfeas_x1).mpr hlow1)
    rw [havg1, havg2] at hle
    norm_num at hle
  exact ⟨M, q, γ, hγ, x₁, x₂, hM_nn, hq_pos, hlow1, hlow2, hlex1, hnot_lex2⟩

end SensorAllocation

end Papers.arxiv_2404_02876
