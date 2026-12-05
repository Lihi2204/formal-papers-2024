module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# System Model and Variance Functional Definitions for PriCER

This module formalizes the system model, two-stage collaborative relaying protocol
(`PriCER`), and variance/bias functionals from Sections II–III and V of
`arXiv:2406.03766v1`:

1. **Sample mean and Euclidean ball**: `sampleMean` (`\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i`)
   on `EuclideanSpace ℝ (Fin d)`.
2. **Two-stage collaborative relaying (`PriCER`)**:
   - Stage 1 (`pricerLocalSignal`, Algorithm 1): each node $i$ aggregates
     $\tilde{x}_i = \sum_{j \in [n]} \tau_{ji} (\alpha_{ji} x_j + n_{ji})$.
   - Stage 2 (`pricerGlobalEstimate`, Algorithm 2): the parameter server computes
     $\hat{\bar{x}} = \frac{1}{n} \sum_{i \in [n]} \tau_i \tilde{x}_i$.
   - Relay-only and leave-one-out aggregates (`relayAggregate`, `relayAggregateWithout`,
     `relaySignalWithout`) used in the central privacy analysis.
3. **Expected node weight, bias, and variance bounds**:
   - `expectedNodeWeight`: $S_i = \sum_{j \in [n]} p_j p_{ij} \alpha_{ij}$.
   - `tivUpperBound` ($\sigma_{\mathrm{tiv}}^2$) and `pivUpperBound` ($\sigma_{\mathrm{pr}}^2$).
   - `biasL1` ($\sum_i |S_i - 1|$) and `biasL2` ($\sum_i (S_i - 1)^2$).

## Main declarations

- `Papers.arxiv_2406_03766.sampleMean`
- `Papers.arxiv_2406_03766.pricerLocalSignal`
- `Papers.arxiv_2406_03766.pricerGlobalEstimate`
- `Papers.arxiv_2406_03766.relayAggregate`
- `Papers.arxiv_2406_03766.relayAggregateWithout`
- `Papers.arxiv_2406_03766.relaySignalWithout`
- `Papers.arxiv_2406_03766.expectedNodeWeight`
- `Papers.arxiv_2406_03766.tivUpperBound`
- `Papers.arxiv_2406_03766.tivUpperBoundPaper`
- `Papers.arxiv_2406_03766.pivUpperBound`
- `Papers.arxiv_2406_03766.biasL1`
- `Papers.arxiv_2406_03766.biasL2`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Section II, Algorithms 1 and 2: `sampleMean`, `pricerLocalSignal`, `pricerGlobalEstimate`.
- Section III, Equations (4) and (5): `expectedNodeWeight`, `tivUpperBound`,
  `tivUpperBoundPaper`, `pivUpperBound`.
- Subsections IV-B and IV-C: `relayAggregate`, `relayAggregateWithout`, `relaySignalWithout`.
- Section V: `biasL1`, `biasL2`.

## Formalization notes

In Equation (4), the bias term of $\sigma_{\mathrm{tiv}}^2$ is written as
$(\sum_{i} (S_i - 1))^2$ without absolute values inside the sum, whereas the Cauchy--Schwarz
bound on $\sum_{i,l} (S_i - 1)(S_l - 1) x_i^\top x_l$ requires $(\sum_{i} |S_i - 1|)^2$; both
`tivUpperBound` (amended) and `tivUpperBoundPaper` (verbatim) are defined here, with a
counterexample in `EstimationError.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2406_03766

open scoped BigOperators

/-! ### Mean vector and two-stage PriCER signals -/

/-- Sample mean $\bar{x} = \frac{1}{n} \sum_{i=1}^n x_i$ of $n$ vectors in $\mathbb{R}^d$. -/
noncomputable def sampleMean {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, x i

theorem sampleMean_def {n d : ℕ} :
    (sampleMean : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, x i :=
  rfl

@[simp]
theorem sampleMean_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean x = ((n : ℝ)⁻¹) • ∑ i : Fin n, x i :=
  rfl

/-- Local aggregate $\tilde{x}_i = \sum_{j=1}^n \tau_{ji}(\alpha_{ji} x_j + n_{ji})$ computed at
node $i$ in Stage 1 of `PriCER` (Algorithm 1), where `τ j i ∈ {0, 1}` is the link indicator from
node $j$ to node $i$, `A j i = α_{ji}` is the collaboration weight, and `noise j i = n_{ji}` is
the additive Gaussian perturbation. -/
noncomputable def pricerLocalSignal {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin n, τ j i • (A j i • x j + noise j i)

theorem pricerLocalSignal_def {n d : ℕ} :
    (pricerLocalSignal : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) →
      Fin n → EuclideanSpace ℝ (Fin d)) =
      fun τ A x noise i ↦ ∑ j : Fin n, τ j i • (A j i • x j + noise j i) :=
  rfl

@[simp]
theorem pricerLocalSignal_apply {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    pricerLocalSignal τ A x noise i = ∑ j : Fin n, τ j i • (A j i • x j + noise j i) :=
  rfl

/-- Global mean estimate $\hat{\bar{x}} = \frac{1}{n} \sum_{i=1}^n \tau_i \tilde{x}_i$ computed
at the parameter server in Stage 2 of `PriCER` (Algorithm 2), where `τPS i = τ_i` is the link
indicator from relay $i$ to the parameter server. -/
noncomputable def pricerGlobalEstimate {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • pricerLocalSignal τ A x noise i

theorem pricerGlobalEstimate_def {n d : ℕ} :
    (pricerGlobalEstimate : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) =
      fun τPS τ A x noise ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • pricerLocalSignal τ A x noise i :=
  rfl

@[simp]
theorem pricerGlobalEstimate_apply {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerGlobalEstimate τPS τ A x noise =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • pricerLocalSignal τ A x noise i :=
  rfl

/-- Neighbor-only local aggregate $\underline{\tilde{x}}_j = \sum_{k \ne j} \tau_{kj}
(\alpha_{kj} x_k + n_{kj})$ received by node $j$ acting as a relay prior to adding its own
self-term $\tilde{x}_{jj}$. -/
noncomputable def relayAggregate {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.univ.erase j, τ k j • (A k j • x k + noise k j)

theorem relayAggregate_def {n d : ℕ} :
    (relayAggregate : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) →
      Fin n → EuclideanSpace ℝ (Fin d)) =
      fun τ A x noise j ↦ ∑ k ∈ Finset.univ.erase j, τ k j • (A k j • x k + noise k j) :=
  rfl

@[simp]
theorem relayAggregate_apply {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    relayAggregate τ A x noise j =
      ∑ k ∈ Finset.univ.erase j, τ k j • (A k j • x k + noise k j) :=
  rfl

/-- Leave-one-out neighbor aggregate $\underline{\tilde{x}}_j^{(-i)} = \sum_{k \notin \{i, j\}}
\tau_{kj} (\alpha_{kj} x_k + n_{kj})$ at relay $j$ when node $i$'s contribution is removed. -/
noncomputable def relayAggregateWithout {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ (Finset.univ.erase j).erase i, τ k j • (A k j • x k + noise k j)

theorem relayAggregateWithout_def {n d : ℕ} :
    (relayAggregateWithout : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) →
      Fin n → Fin n → EuclideanSpace ℝ (Fin d)) =
      fun τ A x noise j i ↦
        ∑ k ∈ (Finset.univ.erase j).erase i, τ k j • (A k j • x k + noise k j) :=
  rfl

@[simp]
theorem relayAggregateWithout_apply {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    relayAggregateWithout τ A x noise j i =
      ∑ k ∈ (Finset.univ.erase j).erase i, τ k j • (A k j • x k + noise k j) :=
  rfl

/-- Leave-one-out relay output $\tilde{x}_j^{(-i)} = \sum_{k \ne i} \tau_{kj} (\alpha_{kj} x_k +
n_{kj})$ before transmission from relay $j$ to the parameter server. -/
noncomputable def relaySignalWithout {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.univ.erase i, τ k j • (A k j • x k + noise k j)

theorem relaySignalWithout_def {n d : ℕ} :
    (relaySignalWithout : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) →
      Fin n → Fin n → EuclideanSpace ℝ (Fin d)) =
      fun τ A x noise j i ↦ ∑ k ∈ Finset.univ.erase i, τ k j • (A k j • x k + noise k j) :=
  rfl

@[simp]
theorem relaySignalWithout_apply {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    relaySignalWithout τ A x noise j i =
      ∑ k ∈ Finset.univ.erase i, τ k j • (A k j • x k + noise k j) :=
  rfl

/-- Splitting `pricerLocalSignal` into the neighbor aggregate `relayAggregate` and self-term
`τ j j • (A j j • x j + noise j j)`. -/
theorem pricerLocalSignal_eq_relayAggregate_add_self {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    pricerLocalSignal τ A x noise j =
      relayAggregate τ A x noise j + τ j j • (A j j • x j + noise j j) := by
  simp only [pricerLocalSignal_apply, relayAggregate_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]

/-- Splitting `relayAggregate` into `relayAggregateWithout` and node `i`'s contribution when
`i ≠ j`. -/
theorem relayAggregate_eq_without_add {n d : ℕ}
    (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) {j i : Fin n} (hij : i ≠ j) :
    relayAggregate τ A x noise j =
      relayAggregateWithout τ A x noise j i + τ i j • (A i j • x i + noise i j) := by
  simp only [relayAggregate_apply, relayAggregateWithout_apply]
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hi, add_comm]

/-! ### Expected node weights, bias regularizers, and MSE upper-bound functionals -/

/-- Expected total contribution weight $S_i = \sum_{j=1}^n p_j p_{ij} \alpha_{ij}$ of node $i$'s
vector $x_i$ to the parameter server's global estimate. -/
def expectedNodeWeight {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, p j * P i j * A i j

theorem expectedNodeWeight_def {n : ℕ} :
    (expectedNodeWeight : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → Fin n → ℝ) =
      fun p P A i ↦ ∑ j : Fin n, p j * P i j * A i j :=
  rfl

@[simp]
theorem expectedNodeWeight_apply {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (i : Fin n) :
    expectedNodeWeight p P A i = ∑ j : Fin n, p j * P i j * A i j :=
  rfl

/-- Repaired topology-induced variance upper bound $\sigma_{\mathrm{tiv}}^2(\mathbf{p},
\mathbf{P}, \mathbf{A})$ with the $\ell_1$ bias square $(\sum_{i=1}^n |S_i - 1|)^2$, where
`E i j = E_{\{i, j\}}` is the pairwise reciprocal channel correlation $\mathbb{E}[\tau_{ij}
\tau_{ji}]$. -/
noncomputable def tivUpperBound {n : ℕ} (R : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  (R ^ 2 / (n : ℝ) ^ 2) *
    ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
     (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        p j * (1 - p j) * P i j * P l j * A i j * A l j) +
     (∑ i : Fin n, ∑ j : Fin n,
        p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
     (∑ i : Fin n, |expectedNodeWeight p P A i - 1|) ^ 2)

theorem tivUpperBound_def {n : ℕ} :
    (tivUpperBound : ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → Fin n → ℝ) → ℝ) =
      fun R p P E A ↦
        (R ^ 2 / (n : ℝ) ^ 2) *
          ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
           (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              p j * (1 - p j) * P i j * P l j * A i j * A l j) +
           (∑ i : Fin n, ∑ j : Fin n,
              p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
           (∑ i : Fin n, |expectedNodeWeight p P A i - 1|) ^ 2) :=
  rfl

@[simp]
theorem tivUpperBound_apply {n : ℕ} (R : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) :
    tivUpperBound R p P E A =
      (R ^ 2 / (n : ℝ) ^ 2) *
        ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
         (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            p j * (1 - p j) * P i j * P l j * A i j * A l j) +
         (∑ i : Fin n, ∑ j : Fin n,
            p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
         (∑ i : Fin n, |expectedNodeWeight p P A i - 1|) ^ 2) :=
  rfl

/-- Verbatim topology-induced variance expression from Equation (4) of `arXiv:2406.03766v1`, which
uses $(\sum_{i=1}^n (S_i - 1))^2$ without absolute values inside the sum. -/
noncomputable def tivUpperBoundPaper {n : ℕ} (R : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) : ℝ :=
  (R ^ 2 / (n : ℝ) ^ 2) *
    ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
     (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        p j * (1 - p j) * P i j * P l j * A i j * A l j) +
     (∑ i : Fin n, ∑ j : Fin n,
        p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
     (∑ i : Fin n, (expectedNodeWeight p P A i - 1)) ^ 2)

theorem tivUpperBoundPaper_def {n : ℕ} :
    (tivUpperBoundPaper : ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → Fin n → ℝ) → ℝ) =
      fun R p P E A ↦
        (R ^ 2 / (n : ℝ) ^ 2) *
          ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
           (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              p j * (1 - p j) * P i j * P l j * A i j * A l j) +
           (∑ i : Fin n, ∑ j : Fin n,
              p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
           (∑ i : Fin n, (expectedNodeWeight p P A i - 1)) ^ 2) :=
  rfl

@[simp]
theorem tivUpperBoundPaper_apply {n : ℕ} (R : ℝ) (p : Fin n → ℝ) (P E : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) :
    tivUpperBoundPaper R p P E A =
      (R ^ 2 / (n : ℝ) ^ 2) *
        ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2) +
         (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            p j * (1 - p j) * P i j * P l j * A i j * A l j) +
         (∑ i : Fin n, ∑ j : Fin n,
            p i * p j * (E i j - P i j * P j i) * A i j * A j i) +
         (∑ i : Fin n, (expectedNodeWeight p P A i - 1)) ^ 2) :=
  rfl

/-- Privacy-induced variance $\sigma_{\mathrm{pr}}^2(\mathbf{p}, \mathbf{P}, \mathbf{\Sigma}) =
\frac{d}{n^2} \sum_{i, j \in [n]} p_j p_{ij} \sigma_{ij}^2$, where `Sigma i j = \sigma_{ij}` is
the standard deviation of the Gaussian noise added by node $i$ on link $i \to j$. -/
noncomputable def pivUpperBound {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (Sigma : Fin n → Fin n → ℝ) : ℝ :=
  ((d : ℝ) / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, p j * P i j * Sigma i j ^ 2

theorem pivUpperBound_def {n : ℕ} :
    (@pivUpperBound n : ℕ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) =
      fun (d : ℕ) p P Sigma ↦
        ((d : ℝ) / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, p j * P i j * Sigma i j ^ 2 :=
  rfl

@[simp]
theorem pivUpperBound_apply {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (Sigma : Fin n → Fin n → ℝ) :
    pivUpperBound d p P Sigma =
      ((d : ℝ) / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, p j * P i j * Sigma i j ^ 2 :=
  rfl

/-- $\ell_1$ cumulative bias regularizer $\beta_1(\mathbf{p}, \mathbf{P}, \mathbf{A}) =
\sum_{i=1}^n |S_i - 1|$. -/
def biasL1 {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |expectedNodeWeight p P A i - 1|

theorem biasL1_def {n : ℕ} :
    (biasL1 : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) =
      fun p P A ↦ ∑ i : Fin n, |expectedNodeWeight p P A i - 1| :=
  rfl

@[simp]
theorem biasL1_apply {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    biasL1 p P A = ∑ i : Fin n, |expectedNodeWeight p P A i - 1| :=
  rfl

/-- $\ell_2$ cumulative bias regularizer $\beta_2(\mathbf{p}, \mathbf{P}, \mathbf{A}) =
\sum_{i=1}^n (S_i - 1)^2$. -/
def biasL2 {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (expectedNodeWeight p P A i - 1) ^ 2

theorem biasL2_def {n : ℕ} :
    (biasL2 : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) =
      fun p P A ↦ ∑ i : Fin n, (expectedNodeWeight p P A i - 1) ^ 2 :=
  rfl

@[simp]
theorem biasL2_apply {n : ℕ} (p : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    biasL2 p P A = ∑ i : Fin n, (expectedNodeWeight p P A i - 1) ^ 2 :=
  rfl

end Papers.arxiv_2406_03766
