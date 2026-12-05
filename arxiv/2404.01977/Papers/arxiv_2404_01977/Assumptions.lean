module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Network Distance, Neighborhood Growth, and Correlation Decay Assumptions

Formalization of the network distance structure, neighborhood balls, covariance matrix, and the
three standing assumptions (bounded design and fourth moments, exponential correlation decay, and
sub-exponential neighborhood growth) from Section 2 of Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`).

## Main declarations

- `Papers.arxiv_2404_01977.graphEdist`, `Papers.arxiv_2404_01977.IsNetworkDistance`,
  `Papers.arxiv_2404_01977.isNetworkDistance_graphEdist`,
  `Papers.arxiv_2404_01977.isNetworkDistance_edist`: extended network distance predicate and
  instances for simple graph shortest-path extended distance and pseudometric spaces.
- `Papers.arxiv_2404_01977.neighborhoodBall`, `Papers.arxiv_2404_01977.neighborhoodSize`,
  `Papers.arxiv_2404_01977.setDist`, `Papers.arxiv_2404_01977.pairSetDist`,
  `Papers.arxiv_2404_01977.decayPow`: $m$-step neighborhood balls, point-to-set and
  pair-to-pair distances, and exponential decay weights $\rho^r$ on $\mathbb{R}_{\ge 0}^\infty$.
- `Papers.arxiv_2404_01977.covMatrix`, `Papers.arxiv_2404_01977.covMatrix_isSymm`,
  `Papers.arxiv_2404_01977.covMatrix_posSemidef`: noise covariance matrix
  $\Sigma = \mathbb{E}[\epsilon \epsilon^{\mathsf{T}}]$, symmetry, and positive semidefiniteness.
- `Papers.arxiv_2404_01977.IsBoundedDesignAndMoment`: Assumption 1 (centered noise, uniform
  entrywise design bound, fourth-moment integrability and bound, and two-sided Loewner bounds on
  $n^{-1} X^{\mathsf{T}} \Sigma X$).
- `Papers.arxiv_2404_01977.IsExpCorrDecay`, `Papers.arxiv_2404_01977.IsLiteralPaperDecay`,
  `Papers.arxiv_2404_01977.IsUnweightedExpCorrDecay`: Assumption 2 (exponential decay of second
  and third cross-moments, fourth-order cumulant/covariance bounds, and smooth test-function
  covariance bounds).
- `Papers.arxiv_2404_01977.IsSubExpNeighborGrowth`: Assumption 3 (sub-exponential growth of
  second and third empirical moments of $m$-step neighborhood sizes).
- `Papers.arxiv_2404_01977.gramMatrix_posDef_of_isBoundedDesignAndMoment`: positive definiteness
  of the design Gram matrix $X^{\mathsf{T}} X$ under Assumption 1.
- `Papers.arxiv_2404_01977.uniform_gram_lower_bound_of_assumptions`: uniform positive lower bound
  on the smallest eigenvalue of $n^{-1} X^{\mathsf{T}} X$ under Assumptions 1--3 and
  $2 c_1 < \log(\rho^{-1})$.
- `Papers.arxiv_2404_01977.literalPaperDecay_imp_ae_eq_zero`: degeneracy of any centered
  process satisfying the literal Assumption 2(c) bound without test-function norms.

## Source correspondence

From `OLSnetwork.tex` (Section 2):

- Shortest-path and general triangle-inequality network distances: `graphEdist`,
  `IsNetworkDistance`, `isNetworkDistance_graphEdist`, `isNetworkDistance_edist`.
- Neighborhood sets $U_m(i)$ and sizes $N_m(i)$: `neighborhoodBall`, `neighborhoodSize`.
- Set distances $d(i, U)$ and $d(\{i, j\}, \{k, l\})$: `setDist`, `pairSetDist`.
- `\label{ass:bound}`: `IsBoundedDesignAndMoment`.
- `\label{ass:decay}`: `IsExpCorrDecay`, `IsUnweightedExpCorrDecay`, `IsLiteralPaperDecay`.
- `\label{ass:neighbor}` and `\label{eq:neighbor_growth_v3}`: `IsSubExpNeighborGrowth`.

## Formalization Notes

1. **Test-function norm and weighted-sum omission in Assumption 2(c)**
   (`OLSnetwork.tex`, `\label{ass:decay}` part (c),
   `arXiv:2404.01977v1`):
   - In `\label{ass:decay}` part (c), the constant $c$ is quantified outside the uniformly bounded
     smooth test function $h$, omitting the test-function norm factor $\|h\|_\infty + \|h'\|_\infty$
     (whereas the Appendix proof of Theorem 2.1(a) explicitly uses $\|h'\|_\infty$). As proved in
     `literalPaperDecay_imp_ae_eq_zero`, testing $h(x) = M \arctan(x)$ and letting $M \to \infty$
     forces $\epsilon_i = 0$ almost surely for every centered integrable process satisfying the
     literal inequality.
   - In addition, `\label{ass:decay}` part (c) writes $(1 + t |U|)$ for the unweighted sum
     $S_U = \sum_{j \in U} \epsilon_j$, which can become negative when $t < 0$ and does not cover
     the bounded-weight sums $\sum_{j \in U} w_j \epsilon_j$ ($\xi_j = z_j \epsilon_j$) used in
     the Appendix proof of Theorem 2.1(a). `IsUnweightedExpCorrDecay` records the norm- and
     sign-repaired unweighted bound, and `IsExpCorrDecay` records the weighted-sum bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_01977

/-! ### Network Distance, Neighborhood Balls, and Decay Weights -/

section NetworkDistance

/-- Extended shortest-path distance on a simple graph `G`, valued in `ℝ≥0∞`. -/
noncomputable def graphEdist {V : Type*} (G : SimpleGraph V) (u v : V) : ℝ≥0∞ :=
  (G.edist u v : ℝ≥0∞)

lemma graphEdist_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphEdist G u v = (G.edist u v : ℝ≥0∞) := rfl

@[simp, grind =]
theorem graphEdist_self {V : Type*} (G : SimpleGraph V) (u : V) : graphEdist G u u = 0 := by
  simp [graphEdist_def]

theorem graphEdist_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphEdist G u v = graphEdist G v u := by
  simp only [graphEdist_def, SimpleGraph.edist_comm]

theorem graphEdist_triangle {V : Type*} (G : SimpleGraph V) (u v w : V) :
    graphEdist G u w ≤ graphEdist G u v + graphEdist G v w := by
  simp only [graphEdist_def]
  calc ((G.edist u w : ℕ∞) : ℝ≥0∞)
      ≤ ((G.edist u v + G.edist v w : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_mono SimpleGraph.edist_triangle
    _ = (G.edist u v : ℝ≥0∞) + (G.edist v w : ℝ≥0∞) := ENat.toENNReal_add _ _

@[simp, grind =]
theorem graphEdist_eq_zero_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    graphEdist G u v = 0 ↔ u = v := by simp [graphEdist_def]

/-- A network distance on `V` is a symmetric `ℝ≥0∞`-valued function vanishing on the diagonal and
satisfying the triangle inequality. -/
def IsNetworkDistance {V : Type*} (d : V → V → ℝ≥0∞) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k)

lemma isNetworkDistance_def {V : Type*} (d : V → V → ℝ≥0∞) :
    IsNetworkDistance d ↔
      (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k) := Iff.rfl

theorem IsNetworkDistance.self {V : Type*} {d : V → V → ℝ≥0∞}
    (hd : IsNetworkDistance d) (i : V) : d i i = 0 := hd.1 i

theorem IsNetworkDistance.symm {V : Type*} {d : V → V → ℝ≥0∞}
    (hd : IsNetworkDistance d) (i j : V) : d i j = d j i := hd.2.1 i j

theorem IsNetworkDistance.triangle {V : Type*} {d : V → V → ℝ≥0∞}
    (hd : IsNetworkDistance d) (i j k : V) : d i k ≤ d i j + d j k := hd.2.2 i j k

/-- The graph extended shortest-path distance `graphEdist G` is a network distance. -/
theorem isNetworkDistance_graphEdist {V : Type*} (G : SimpleGraph V) :
    IsNetworkDistance (graphEdist G) :=
  ⟨graphEdist_self G, graphEdist_comm G, graphEdist_triangle G⟩

/-- The extended distance `edist` of any pseudometric space is a network distance. -/
theorem isNetworkDistance_edist {V : Type*} [PseudoMetricSpace V] :
    IsNetworkDistance (edist : V → V → ℝ≥0∞) := ⟨edist_self, edist_comm, edist_triangle⟩

end NetworkDistance

section NeighborhoodBalls

/-- Closed `m`-step neighborhood ball $\{j : d(i, j) \le m\}$ around node `i`. -/
noncomputable def neighborhoodBall {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    Finset (Fin n) := Finset.univ.filter (fun j ↦ d i j ≤ m)

/-- Cardinality $N_m(i) = |\{j : d(i, j) \le m\}|$ of the closed `m`-step neighborhood ball. -/
noncomputable def neighborhoodSize {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    ℕ := (neighborhoodBall d m i).card

lemma neighborhoodBall_def {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    neighborhoodBall d m i = Finset.univ.filter (fun j ↦ d i j ≤ m) := rfl

lemma neighborhoodSize_def {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    neighborhoodSize d m i = (neighborhoodBall d m i).card := rfl

@[simp, grind =]
theorem mem_neighborhoodBall {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i j : Fin n) :
    j ∈ neighborhoodBall d m i ↔ d i j ≤ m := by simp [neighborhoodBall_def]

theorem mem_neighborhoodBall_comm {n : ℕ} {d : Fin n → Fin n → ℝ≥0∞}
    (hsymm : ∀ a b, d a b = d b a) (m : ℝ≥0∞) (i j : Fin n) :
    j ∈ neighborhoodBall d m i ↔ i ∈ neighborhoodBall d m j := by
  simp only [mem_neighborhoodBall, hsymm i j]

theorem IsNetworkDistance.mem_neighborhoodBall_comm {n : ℕ} {d : Fin n → Fin n → ℝ≥0∞}
    (hd : IsNetworkDistance d) (m : ℝ≥0∞) (i j : Fin n) :
    j ∈ neighborhoodBall d m i ↔ i ∈ neighborhoodBall d m j :=
  Papers.arxiv_2404_01977.mem_neighborhoodBall_comm hd.symm m i j

theorem self_mem_neighborhoodBall {n : ℕ} {d : Fin n → Fin n → ℝ≥0∞}
    (hd : IsNetworkDistance d) (m : ℝ≥0∞) (i : Fin n) : i ∈ neighborhoodBall d m i := by
  simp [hd.self i]

theorem neighborhoodBall_mono {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) {m₁ m₂ : ℝ≥0∞}
    (hm : m₁ ≤ m₂) (i : Fin n) : neighborhoodBall d m₁ i ⊆ neighborhoodBall d m₂ i := by
  intro j hj; simp only [mem_neighborhoodBall] at hj ⊢; exact hj.trans hm

theorem neighborhoodSize_mono {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) {m₁ m₂ : ℝ≥0∞}
    (hm : m₁ ≤ m₂) (i : Fin n) : neighborhoodSize d m₁ i ≤ neighborhoodSize d m₂ i :=
  Finset.card_le_card (neighborhoodBall_mono d hm i)

theorem card_neighborhoodBall_le {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    (neighborhoodBall d m i).card ≤ n := by
  simpa using Finset.card_le_univ (neighborhoodBall d m i)

theorem neighborhoodSize_le {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (m : ℝ≥0∞) (i : Fin n) :
    neighborhoodSize d m i ≤ n := card_neighborhoodBall_le d m i

theorem neighborhoodSize_pos {n : ℕ} {d : Fin n → Fin n → ℝ≥0∞}
    (hd : IsNetworkDistance d) (m : ℝ≥0∞) (i : Fin n) : 0 < neighborhoodSize d m i :=
  Finset.card_pos.mpr ⟨i, self_mem_neighborhoodBall hd m i⟩

/-- Minimum distance $d(i, U) = \min_{j \in U} d(i, j)$ from node `i` to a finite subset `U`,
taking the value `⊤` when `U = ∅`. -/
noncomputable def setDist {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n) (U : Finset (Fin n)) :
    ℝ≥0∞ := U.inf (d i)

lemma setDist_def {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n) (U : Finset (Fin n)) :
    setDist d i U = U.inf (d i) := rfl

@[simp, grind =]
theorem setDist_empty {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n) : setDist d i ∅ = ⊤ := by
  simp [setDist_def]

@[simp, grind =]
theorem setDist_singleton {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j : Fin n) :
    setDist d i {j} = d i j := by simp [setDist_def]

theorem setDist_le_of_mem {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n)
    {U : Finset (Fin n)} {j : Fin n} (hj : j ∈ U) : setDist d i U ≤ d i j := Finset.inf_le hj

theorem le_setDist_iff {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n)
    (U : Finset (Fin n)) (r : ℝ≥0∞) : r ≤ setDist d i U ↔ ∀ j ∈ U, r ≤ d i j :=
  Finset.le_inf_iff

theorem exists_mem_eq_setDist {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i : Fin n)
    {U : Finset (Fin n)} (hU : U.Nonempty) : ∃ j ∈ U, d i j = setDist d i U := by
  obtain ⟨j, hjU, hjEq⟩ := Finset.exists_mem_eq_inf U hU (d i); exact ⟨j, hjU, hjEq.symm⟩

/-- Pair-to-pair distance $d(\{i, j\}, \{k, l\}) = \min\{d(i,k), d(i,l), d(j,k), d(j,l)\}$. -/
noncomputable def pairSetDist {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) : ℝ≥0∞ :=
  min (min (d i k) (d i l)) (min (d j k) (d j l))

lemma pairSetDist_def {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) :
    pairSetDist d i j k l = min (min (d i k) (d i l)) (min (d j k) (d j l)) := rfl

theorem pairSetDist_le_left_left {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) :
    pairSetDist d i j k l ≤ d i k := (min_le_left _ _).trans (min_le_left _ _)

theorem pairSetDist_le_left_right {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) :
    pairSetDist d i j k l ≤ d i l := (min_le_left _ _).trans (min_le_right _ _)

theorem pairSetDist_le_right_left {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) :
    pairSetDist d i j k l ≤ d j k := (min_le_right _ _).trans (min_le_left _ _)

theorem pairSetDist_le_right_right {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n) :
    pairSetDist d i j k l ≤ d j l := (min_le_right _ _).trans (min_le_right _ _)

theorem pairSetDist_comm {n : ℕ} {d : Fin n → Fin n → ℝ≥0∞}
    (hsymm : ∀ a b, d a b = d b a) (i j k l : Fin n) :
    pairSetDist d i j k l = pairSetDist d k l i j := by
  simp only [pairSetDist_def, hsymm i k, hsymm i l, hsymm j k, hsymm j l]; ac_rfl

end NeighborhoodBalls

section DecayPow

/-- Exponential decay weight $\rho^r$ for $r \in \mathbb{R}_{\ge 0}^\infty$,
with $\rho^\infty = 0$. -/
noncomputable def decayPow (ρ : ℝ) (r : ℝ≥0∞) : ℝ := if r = ⊤ then 0 else ρ ^ r.toReal

lemma decayPow_def (ρ : ℝ) (r : ℝ≥0∞) :
    decayPow ρ r = if r = ⊤ then 0 else ρ ^ r.toReal := rfl

@[simp, grind =]
theorem decayPow_zero (ρ : ℝ) : decayPow ρ 0 = 1 := by simp [decayPow_def]

@[simp, grind =]
theorem decayPow_top (ρ : ℝ) : decayPow ρ ⊤ = 0 := by simp [decayPow_def]

theorem decayPow_of_ne_top {ρ : ℝ} {r : ℝ≥0∞} (hr : r ≠ ⊤) : decayPow ρ r = ρ ^ r.toReal := by
  rw [decayPow_def]
  split_ifs with h
  · exact False.elim (hr h)
  · rfl

@[simp, grind =]
theorem decayPow_coe (ρ : ℝ) (r : ℝ≥0) : decayPow ρ (r : ℝ≥0∞) = ρ ^ (r : ℝ) := by
  simp [decayPow_def]

@[simp, grind =]
theorem decayPow_natCast (ρ : ℝ) (k : ℕ) : decayPow ρ (k : ℝ≥0∞) = ρ ^ k := by
  rw [decayPow_of_ne_top (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast, Real.rpow_natCast]

theorem decayPow_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (r : ℝ≥0∞) : 0 ≤ decayPow ρ r := by
  by_cases hr : r = ⊤
  · simp [hr]
  · rw [decayPow_of_ne_top hr]; exact Real.rpow_nonneg hρ _

theorem decayPow_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r : ℝ≥0∞) : decayPow ρ r ≤ 1 := by
  by_cases hr : r = ⊤
  · simp [hr]
  · rw [decayPow_of_ne_top hr]; exact Real.rpow_le_one hρ0 hρ1 ENNReal.toReal_nonneg

theorem decayPow_antitone {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Antitone (decayPow ρ) := by
  intro r₁ r₂ hr
  by_cases hr₂ : r₂ = ⊤
  · rw [hr₂, decayPow_top]; exact decayPow_nonneg hρ0 r₁
  · have hr₁ : r₁ ≠ ⊤ := ne_top_of_le_ne_top hr₂ hr
    rw [decayPow_of_ne_top hr₁, decayPow_of_ne_top hr₂]
    exact Real.rpow_le_rpow_of_exponent_ge' hρ0 hρ1 ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hr₂ hr)

theorem decayPow_le_decayPow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) : decayPow ρ r₂ ≤ decayPow ρ r₁ :=
  decayPow_antitone hρ0 hρ1 hr

theorem decayPow_add {ρ : ℝ} (hρ : 0 < ρ) (r₁ r₂ : ℝ≥0∞) :
    decayPow ρ (r₁ + r₂) = decayPow ρ r₁ * decayPow ρ r₂ := by
  by_cases hr₁ : r₁ = ⊤
  · simp [hr₁]
  by_cases hr₂ : r₂ = ⊤
  · simp [hr₂]
  have hr₁₂ : r₁ + r₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hr₁, hr₂⟩
  rw [decayPow_of_ne_top hr₁₂, decayPow_of_ne_top hr₁, decayPow_of_ne_top hr₂,
    ENNReal.toReal_add hr₁ hr₂, Real.rpow_add hρ]

theorem decayPow_le_pow_nat {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {r : ℝ≥0∞} {k : ℕ} (hk : (k : ℝ≥0∞) ≤ r) : decayPow ρ r ≤ ρ ^ k :=
  (decayPow_le_decayPow hρ0 hρ1 hk).trans_eq (decayPow_natCast ρ k)

end DecayPow

/-! ### Noise Covariance Matrix and Standing Assumptions 1, 2, and 3 -/

section CovarianceMatrix

/-- Covariance matrix $\Sigma_{ij} = \mathbb{E}[\epsilon_{n,i} \epsilon_{n,j}]$ of the
$n$-dimensional noise vector $\epsilon_n$ under $P_n$. -/
noncomputable def covMatrix {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, ε n ω i * ε n ω j ∂(P n)

lemma covMatrix_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) :
    covMatrix P ε n = Matrix.of fun i j ↦ ∫ ω, ε n ω i * ε n ω j ∂(P n) := rfl

@[simp, grind =]
theorem covMatrix_apply {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) (i j : Fin n) :
    covMatrix P ε n i j = ∫ ω, ε n ω i * ε n ω j ∂(P n) := rfl

/-- The covariance matrix `covMatrix P ε n` is symmetric. -/
theorem covMatrix_isSymm {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) :
    (covMatrix P ε n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, covMatrix_apply, mul_comm]

@[simp, grind =]
theorem covMatrix_transpose {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) :
    (covMatrix P ε n)ᵀ = covMatrix P ε n := covMatrix_isSymm P ε n

/-- The covariance matrix `covMatrix P ε n` is positive semidefinite when all coordinates are
a.e.-strongly measurable and square-integrable. -/
theorem covMatrix_posSemidef_of_aestronglyMeasurable {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ)
    (hMeas : ∀ i, AEStronglyMeasurable (fun ω ↦ ε n ω i) (P n))
    (hInt : ∀ i, Integrable (fun ω ↦ (ε n ω i) ^ 2) (P n)) :
    (covMatrix P ε n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covMatrix_isSymm P ε n) fun x ↦ ?_
  have hPair : ∀ i j : Fin n,
      Integrable (fun ω ↦ (x i * ε n ω i) * (x j * ε n ω j)) (P n) := by
    intro i j
    have hAes := ((hMeas i).const_mul (x i)).mul ((hMeas j).const_mul (x j))
    have hDom := (((hInt i).const_mul (x i ^ 2)).add ((hInt j).const_mul (x j ^ 2))).div_const 2
    refine hDom.mono' hAes (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    have h1 : 0 ≤ (x i * ε n ω i - x j * ε n ω j) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x i * ε n ω i + x j * ε n ω j) ^ 2 := sq_nonneg _
    constructor <;> nlinarith
  have hSum : star x ⬝ᵥ (covMatrix P ε n *ᵥ x) =
      ∫ ω, (∑ i : Fin n, x i * ε n ω i) ^ 2 ∂(P n) := by
    calc star x ⬝ᵥ (covMatrix P ε n *ᵥ x)
        = ∑ i : Fin n, ∑ j : Fin n, (x i * ∫ ω, ε n ω i * ε n ω j ∂(P n)) * x j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∫ ω, (x i * ε n ω i) * (x j * ε n ω j) ∂(P n) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul, ← integral_mul_const]; congr 1 with ω; ring
      _ = ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (x i * ε n ω i) * (x j * ε n ω j) ∂(P n) :=
          Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum Finset.univ fun j _ ↦ hPair i j).symm
      _ = ∫ ω, ∑ i : Fin n, ∑ j : Fin n, (x i * ε n ω i) * (x j * ε n ω j) ∂(P n) :=
          (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hPair i j).symm
      _ = ∫ ω, (∑ i : Fin n, x i * ε n ω i) ^ 2 ∂(P n) := by
          congr 1 with ω; rw [sq, Finset.sum_mul_sum]
  rw [hSum]; exact integral_nonneg fun ω ↦ sq_nonneg _

/-- The covariance matrix `covMatrix P ε n` is positive semidefinite when all coordinates are
measurable and square-integrable. -/
theorem covMatrix_posSemidef {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ)
    (hMeas : ∀ i, Measurable (fun ω ↦ ε n ω i))
    (hInt : ∀ i, Integrable (fun ω ↦ (ε n ω i) ^ 2) (P n)) :
    (covMatrix P ε n).PosSemidef :=
  covMatrix_posSemidef_of_aestronglyMeasurable P ε n
    (fun i ↦ (hMeas i).aestronglyMeasurable) hInt

end CovarianceMatrix

section Assumptions

/-- Centered measurable noise, uniform entrywise bound `|X n i j| ≤ c` on the design matrix,
fourth-moment integrability and uniform bound `𝔼[ε_{n,i}^4] ≤ c^4`, and uniform two-sided Loewner
bounds $c^{-1} I \preceq n^{-1} X^{\mathsf{T}} \Sigma X \preceq c I$. -/
def IsBoundedDesignAndMoment {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Matrix (Fin n) (Fin p) ℝ)
    (ε : ∀ n, Ω n → Fin n → ℝ) (c : ℝ) : Prop :=
  (∀ n i, Measurable (fun ω ↦ ε n ω i)) ∧ (∀ n i, ∫ ω, ε n ω i ∂(P n) = 0) ∧
  (∀ n i j, |X n i j| ≤ c) ∧ (∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n)) ∧
  (∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n) ≤ c ^ 4) ∧
  (∀ n : ℕ, 0 < n →
    c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) ∧
    (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ))

lemma isBoundedDesignAndMoment_def {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Matrix (Fin n) (Fin p) ℝ)
    (ε : ∀ n, Ω n → Fin n → ℝ) (c : ℝ) :
    IsBoundedDesignAndMoment P X ε c ↔
      (∀ n i, Measurable (fun ω ↦ ε n ω i)) ∧ (∀ n i, ∫ ω, ε n ω i ∂(P n) = 0) ∧
      (∀ n i j, |X n i j| ≤ c) ∧ (∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n)) ∧
      (∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n) ≤ c ^ 4) ∧
      (∀ n : ℕ, 0 < n →
        c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) ∧
        (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  Iff.rfl

theorem IsBoundedDesignAndMoment.measurable {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ ε n ω i) := h.1 n i

theorem IsBoundedDesignAndMoment.integral_eq_zero {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    ∫ ω, ε n ω i ∂(P n) = 0 := h.2.1 n i

theorem IsBoundedDesignAndMoment.abs_design_le {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) (j : Fin p) :
    |X n i j| ≤ c := h.2.2.1 n i j

theorem IsBoundedDesignAndMoment.integrable_pow_four {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n) := h.2.2.2.1 n i

theorem IsBoundedDesignAndMoment.integral_pow_four_le {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    ∫ ω, (ε n ω i) ^ 4 ∂(P n) ≤ c ^ 4 := h.2.2.2.2.1 n i

theorem IsBoundedDesignAndMoment.cov_loewner_lower {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) {n : ℕ} (hn : 0 < n) :
    c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
      (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) := (h.2.2.2.2.2 n hn).1

theorem IsBoundedDesignAndMoment.cov_loewner_upper {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (h : IsBoundedDesignAndMoment P X ε c) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) ≤
      c • (1 : Matrix (Fin p) (Fin p) ℝ) := (h.2.2.2.2.2 n hn).2

theorem IsBoundedDesignAndMoment.memLp_four {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ ε n ω i) 4 (P n) := by
  have h1 : MemLp (fun ω ↦ ‖ε n ω i‖ ^ (4 : ℝ≥0∞).toReal) ((4 : ℝ≥0∞) / 4) (P n) := by
    rw [ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top, memLp_one_iff_integrable]
    have hEq : (fun ω ↦ ‖ε n ω i‖ ^ (4 : ℝ≥0∞).toReal) = fun ω ↦ ε n ω i ^ 4 := by
      ext ω
      rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by rfl, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hEq]
    exact hB.integrable_pow_four n i
  exact (memLp_norm_rpow_iff (q := 4) (hB.measurable n i).aestronglyMeasurable
    (by norm_num) ENNReal.ofNat_ne_top).1 h1

theorem IsBoundedDesignAndMoment.memLp_two {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ ε n ω i) 2 (P n) :=
  (hB.memLp_four n i).mono_exponent (by norm_num)

theorem IsBoundedDesignAndMoment.integrable {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ ε n ω i) (P n) :=
  (hB.memLp_two n i).integrable one_le_two

theorem IsBoundedDesignAndMoment.memLp_mul {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i j : Fin n) :
    MemLp (fun ω ↦ ε n ω i * ε n ω j) 2 (P n) := by
  have hAes : AEStronglyMeasurable (fun ω ↦ ε n ω i * ε n ω j) (P n) :=
    ((hB.measurable n i).mul (hB.measurable n j)).aestronglyMeasurable
  have hDom : Integrable (fun ω ↦ ((ε n ω i) ^ 4 + (ε n ω j) ^ 4) / 2) (P n) :=
    ((hB.integrable_pow_four n i).add (hB.integrable_pow_four n j)).div_const 2
  refine (memLp_two_iff_integrable_sq hAes).2 (hDom.mono' (hAes.pow 2) (Filter.Eventually.of_forall
    fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith [sq_nonneg (ε n ω i ^ 2 - ε n ω j ^ 2)]

theorem IsBoundedDesignAndMoment.integrable_mul {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i j : Fin n) :
    Integrable (fun ω ↦ ε n ω i * ε n ω j) (P n) :=
  (hB.memLp_mul n i j).integrable one_le_two

theorem IsBoundedDesignAndMoment.memLp_sq {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ ε n ω i ^ 2) 2 (P n) := by
  have hEq : (fun ω ↦ ε n ω i ^ 2) = fun ω ↦ ε n ω i * ε n ω i := funext fun ω ↦ sq _
  rw [hEq]
  exact hB.memLp_mul n i i

theorem IsBoundedDesignAndMoment.integrable_sq {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ ε n ω i ^ 2) (P n) :=
  (hB.memLp_sq n i).integrable one_le_two

theorem IsBoundedDesignAndMoment.integrable_mul_quad {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (n : ℕ) (i j k l : Fin n) :
    Integrable (fun ω ↦ (ε n ω i * ε n ω j) * (ε n ω k * ε n ω l)) (P n) :=
  (hB.memLp_mul n i j).integrable_mul (hB.memLp_mul n k l)

theorem IsBoundedDesignAndMoment.integral_sq_le {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    (hB : IsBoundedDesignAndMoment P X ε c) (hc : 0 ≤ c) (n : ℕ) (i : Fin n) :
    ∫ ω, ε n ω i ^ 2 ∂(P n) ≤ c ^ 2 := by
  have hVar : 0 ≤ ProbabilityTheory.variance (fun ω ↦ ε n ω i ^ 2) (P n) :=
    ProbabilityTheory.variance_nonneg _ _
  rw [ProbabilityTheory.variance_eq_sub (hB.memLp_sq n i)] at hVar
  simp only [Pi.pow_apply] at hVar
  have hPow : (fun ω ↦ (ε n ω i ^ 2) ^ 2) = fun ω ↦ ε n ω i ^ 4 := funext fun ω ↦ by ring
  rw [hPow] at hVar
  have hSqLe : (∫ ω, ε n ω i ^ 2 ∂(P n)) ^ 2 ≤ (c ^ 2) ^ 2 := by
    calc (∫ ω, ε n ω i ^ 2 ∂(P n)) ^ 2
        ≤ ∫ ω, ε n ω i ^ 4 ∂(P n) := by linarith
      _ ≤ c ^ 4 := hB.integral_pow_four_le n i
      _ = (c ^ 2) ^ 2 := by ring
  have hc2 : 0 ≤ c ^ 2 := by rw [sq]; exact mul_nonneg hc hc
  exact le_of_sq_le_sq hSqLe hc2

/-- Exponential correlation decay with respect to network distance `d`, incorporating test-function
norms `B₀ + B₁`, absolute value `|t|`, and bounded weights `|w j| ≤ M` in the smooth covariance
bound. -/
def IsExpCorrDecay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) : Prop :=
  (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
    |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
  (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
    (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
  (∀ n (i : Fin n) (U : Finset (Fin n)) (w : Fin n → ℝ) (M : ℝ),
    0 ≤ M → (∀ j ∈ U, |w j| ≤ M) →
    ∀ (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
      Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
      |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
        (fun ω ↦ h (t * ∑ j ∈ U, w j * ε n ω j)) (P n)| ≤
        c * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U))

lemma isExpCorrDecay_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) :
    IsExpCorrDecay P d ε ρ c ↔
      (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
        |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
      (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
        (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
      (∀ n (i : Fin n) (U : Finset (Fin n)) (w : Fin n → ℝ) (M : ℝ),
        0 ≤ M → (∀ j ∈ U, |w j| ≤ M) →
        ∀ (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
          Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
          |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
            (fun ω ↦ h (t * ∑ j ∈ U, w j * ε n ω j)) (P n)| ≤
            c * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) :=
  Iff.rfl

/-- Unmodified correlation-decay predicate with `c` fixed outside `h`, factor `1 + t * U.card`,
and unweighted sum `∑ j ∈ U, ε n ω j`. -/
def IsLiteralPaperDecay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) : Prop :=
  (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
    |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
  (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
    (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
  (∀ n (i : Fin n) (U : Finset (Fin n)) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
    Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
    |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
      (fun ω ↦ h (t * ∑ j ∈ U, ε n ω j)) (P n)| ≤
      c * (1 + t * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U))

lemma isLiteralPaperDecay_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) :
    IsLiteralPaperDecay P d ε ρ c ↔
      (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
        |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
      (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
        (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
      (∀ n (i : Fin n) (U : Finset (Fin n)) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
        Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
        |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
           (fun ω ↦ h (t * ∑ j ∈ U, ε n ω j)) (P n)| ≤
          c * (1 + t * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) := Iff.rfl

/-- Unweighted exponential correlation-decay predicate for sums `∑ j ∈ U, ε n ω j` with
test-function norm factor `(B₀ + B₁)` and `1 + |t| * U.card`. -/
def IsUnweightedExpCorrDecay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) : Prop :=
  (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
    |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
  (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
    (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
  (∀ n (i : Fin n) (U : Finset (Fin n)) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
    Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
    |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
      (fun ω ↦ h (t * ∑ j ∈ U, ε n ω j)) (P n)| ≤
      c * (B₀ + B₁) * (1 + |t| * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U))

lemma isUnweightedExpCorrDecay_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c : ℝ) :
    IsUnweightedExpCorrDecay P d ε ρ c ↔
      (∀ n i j, |∫ ω, ε n ω i * ε n ω j ∂(P n)| ≤ c * decayPow ρ (d n i j) ∧
        |∫ ω, ε n ω i * (ε n ω j) ^ 2 ∂(P n)| ≤ c * decayPow ρ (d n i j)) ∧
      (∀ n i j k l, |ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
        (fun ω ↦ ε n ω k * ε n ω l) (P n)| ≤ c * decayPow ρ (pairSetDist (d n) i j k l)) ∧
      (∀ n (i : Fin n) (U : Finset (Fin n)) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ),
        Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
        |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
          (fun ω ↦ h (t * ∑ j ∈ U, ε n ω j)) (P n)| ≤
          c * (B₀ + B₁) * (1 + |t| * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) := Iff.rfl

/-- Weighted exponential correlation decay implies unweighted norm-repaired decay. -/
theorem IsExpCorrDecay.to_isUnweightedExpCorrDecay {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c : ℝ}
    (hD : IsExpCorrDecay P d ε ρ c) :
    IsUnweightedExpCorrDecay P d ε ρ c := by
  refine ⟨hD.1, hD.2.1, fun n i U t h B₀ B₁ hh hB₀ hB₁ ↦ ?_⟩
  simpa using hD.2.2 n i U (fun _ ↦ 1) 1 zero_le_one (fun _ _ ↦ by norm_num) t h B₀ B₁ hh hB₀ hB₁

/-- Sub-exponential growth of the second and third empirical moments of the `m`-step neighborhood
sizes `neighborhoodSize (d n) m i`. -/
def IsSubExpNeighborGrowth (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (c c₁ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℝ≥0,
    ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3) ^ (1 / 2 : ℝ) ≤
      c * Real.exp (c₁ * (m : ℝ)) ∧
    (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2 ≤
      c * Real.exp (c₁ * (m : ℝ))

lemma isSubExpNeighborGrowth_def (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (c c₁ : ℝ) :
    IsSubExpNeighborGrowth d c c₁ ↔
      ∀ n : ℕ, 0 < n → ∀ m : ℝ≥0,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3) ^ (1 / 2 : ℝ) ≤
          c * Real.exp (c₁ * (m : ℝ)) ∧
        (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2 ≤
          c * Real.exp (c₁ * (m : ℝ)) := Iff.rfl

end Assumptions

/-! ### Main Structural Theorems and Degeneracy Counterexample -/

section MainTheorems

/-- Under `IsBoundedDesignAndMoment P X ε c` with `c > 0`, the design Gram matrix
$X_n^{\mathsf{T}} X_n$ is positive definite for every sample size `n > 0`. -/
theorem gramMatrix_posDef_of_isBoundedDesignAndMoment {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Matrix (Fin n) (Fin p) ℝ} {ε : ∀ n, Ω n → Fin n → ℝ} {c : ℝ}
    {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hB : IsBoundedDesignAndMoment P X ε c) :
    (ProbabilityTheory.gramMatrix (X n)).PosDef := by
  rw [ProbabilityTheory.posDef_gramMatrix_iff_injective]
  intro v₁ v₂ huv; by_contra hne
  set v : Fin p → ℝ := v₁ - v₂
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have hv : (X n) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hQuad := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg v
  have hMulZero : ((X n)ᵀ * covMatrix P ε n * X n) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hSub : (((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) -
      c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) = -(c⁻¹ • v) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hMulZero, smul_zero, zero_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hSub, dotProduct_neg, dotProduct_smul, star_trivial, smul_eq_mul] at hQuad
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
  have hvPos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k)) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
  linarith [mul_pos (inv_pos.mpr hc) hvPos]

private lemma decayPow_le_tsum_neighborhoodBall {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (i j : Fin n) :
    decayPow ρ (d i j) ≤
      ∑' k : ℕ, if j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i then ρ ^ k else 0 := by
  have hSumm : Summable fun k : ℕ ↦
      if j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i then ρ ^ k else 0 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ ?_) (summable_geometric_of_lt_one hρ0 hρ1)
    split_ifs
    · exact le_rfl
    · positivity
  by_cases hij : d i j = ⊤
  · rw [hij, decayPow_top]; exact tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  · set r : ℝ := (d i j).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    set k₀ : ℕ := Nat.floor r
    have hk₀_le : (k₀ : ℝ) ≤ r := Nat.floor_le hr0
    have hlt_k₀ : r < (k₀ + 1 : ℝ) := Nat.lt_floor_add_one r
    have hMem : j ∈ neighborhoodBall d ((k₀ + 1 : ℕ) : ℝ≥0) i := by
      rw [mem_neighborhoodBall, ← ENNReal.ofReal_toReal hij]
      have hCast : ENNReal.ofReal ((k₀ : ℝ) + 1) = ((k₀ + 1 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k₀) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
      exact (ENNReal.ofReal_le_ofReal hlt_k₀.le).trans_eq hCast
    have hPow : decayPow ρ (d i j) ≤ ρ ^ k₀ := by
      rw [decayPow_of_ne_top hij, ← Real.rpow_natCast ρ k₀]
      by_cases hρz : ρ = 0
      · subst hρz
        by_cases hk0 : k₀ = 0
        · rw [hk0]; simp only [Nat.cast_zero, Real.rpow_zero]
          exact Real.rpow_le_one le_rfl zero_le_one hr0
        · have hrPos : 0 < r := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hk₀_le
          rw [Real.zero_rpow hrPos.ne', Real.zero_rpow (Nat.cast_ne_zero.mpr hk0)]
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ0 (Ne.symm hρz)) hρ1.le hk₀_le
    refine hPow.trans (le_trans ?_ (hSumm.le_tsum k₀ fun _ _ ↦ by split_ifs <;> positivity))
    by_cases h : j ∈ neighborhoodBall d ((k₀ + 1 : ℕ) : ℝ≥0) i
    · simp only [h, ↓reduceIte, le_rfl]
    · exact False.elim (h hMem)

private lemma sum_abs_mul_neighborhoodBall_le {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) (hd : IsNetworkDistance d) (m : ℝ≥0∞) (u : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, |u i| * |u j| ≤
      ∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d m i : ℝ) := by
  have h1 : 2 * ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, |u i| * |u j| ≤
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, ((u i) ^ 2 + (u j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [sq_abs, mul_assoc] using two_mul_le_add_sq |u i| |u j|
  have hSwap : ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, (u j) ^ 2 =
      ∑ j : Fin n, (u j) ^ 2 * (neighborhoodSize d m j : ℝ) := by
    have hFilter : ∀ i : Fin n, ∑ j ∈ neighborhoodBall d m i, (u j) ^ 2 =
        ∑ j : Fin n, if d i j ≤ m then (u j) ^ 2 else 0 :=
      fun i ↦ by rw [neighborhoodBall_def, Finset.sum_filter]
    simp_rw [hFilter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hComm : ∀ i : Fin n,
        (if d i j ≤ m then (u j) ^ 2 else 0) = if d j i ≤ m then (u j) ^ 2 else 0 :=
      fun i ↦ by rw [hd.symm i j]
    simp_rw [hComm, ← Finset.sum_filter]
    rw [← neighborhoodBall_def, Finset.sum_const, nsmul_eq_mul, mul_comm, neighborhoodSize_def]
  have hLeft : ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, (u i) ^ 2 =
      ∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d m i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, neighborhoodSize_def]
  have hSplit : ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, ((u i) ^ 2 + (u j) ^ 2) =
      2 * ∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d m i : ℝ) := by
    simp_rw [Finset.sum_add_distrib, hLeft, hSwap, two_mul]
  linarith

private lemma sum_decayPow_le_tsum_of_subExp {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) (hd : IsNetworkDistance d) (hn : 0 < n)
    {ρ c c₁ B : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hrLt : Real.exp (c₁ / 2) * ρ < 1)
    (hN : ∀ m : ℝ≥0, (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ^ 2 ≤
      c * Real.exp (c₁ * (m : ℝ)))
    (u : Fin n → ℝ) (hU4 : ∑ i : Fin n, (u i) ^ 4 ≤ B ^ 2 * ∑ i : Fin n, (u i) ^ 2)
    (hBNonneg : 0 ≤ B) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d i j) ≤
      (Real.sqrt c * Real.exp (c₁ / 2) * (1 - Real.exp (c₁ / 2) * ρ)⁻¹) *
        B * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (u i) ^ 2) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Q : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (u i) ^ 2
  have hQNonneg : 0 ≤ Q := by positivity
  let f : Fin n × Fin n → ℕ → ℝ := fun q k ↦
    if q.2 ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) q.1 then |u q.1| * |u q.2| * ρ ^ k else 0
  have hfSumm : ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)), Summable (f q) := by
    intro q _
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (|u q.1| * |u q.2|))
    · by_cases h : q.2 ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) q.1
      · simp only [f, h, ↓reduceIte]; positivity
      · simp only [f, h, ↓reduceIte, le_rfl]
    · by_cases h : q.2 ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) q.1
      · simp only [f, h, ↓reduceIte, le_rfl]
      · simp only [f, h, ↓reduceIte]; positivity
  have hPoint : ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d i j) ≤
      ∑' k : ℕ, ρ ^ k *
        ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j| := by
    calc ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d i j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑' k : ℕ, f (i, j) k := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hDec := decayPow_le_tsum_neighborhoodBall d hρ0.le hρ1 i j
          calc |u i| * |u j| * decayPow ρ (d i j)
              ≤ |u i| * |u j| * ∑' k : ℕ,
                  if j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i then ρ ^ k else 0 :=
                mul_le_mul_of_nonneg_left hDec (by positivity)
            _ = ∑' k : ℕ, |u i| * |u j| *
                  (if j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i then ρ ^ k else 0) :=
                tsum_mul_left.symm
            _ = ∑' k : ℕ, f (i, j) k := by
                congr 1 with k
                by_cases h : j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i <;>
                  simp only [f, h, ↓reduceIte, mul_zero]
      _ = ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)), ∑' k : ℕ, f q k :=
          (Fintype.sum_prod_type fun q ↦ ∑' k : ℕ, f q k).symm
      _ = ∑' k : ℕ, ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)), f q k :=
          (Summable.tsum_finsetSum hfSumm).symm
      _ = ∑' k : ℕ, ρ ^ k *
            ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j| := by
          congr 1 with k; rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, neighborhoodBall_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : d i j ≤ ((k + 1 : ℕ) : ℝ≥0)
          · have hm : j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i :=
              (mem_neighborhoodBall _ _ _ _).mpr h
            simp only [f, h, hm, ↓reduceIte]; ring
          · have hm : j ∉ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i :=
              fun h' ↦ h ((mem_neighborhoodBall _ _ _ _).mp h')
            simp only [f, h, hm, ↓reduceIte]
  have hTermBound : ∀ k : ℕ,
      (n : ℝ)⁻¹ * (ρ ^ k *
        ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j|) ≤
        (Real.sqrt c * Real.exp (c₁ / 2) * B * Real.sqrt Q) * (Real.exp (c₁ / 2) * ρ) ^ k := by
    intro k
    let mk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)
    have hN2 : ∑ i : Fin n, (neighborhoodSize d mk i : ℝ) ^ 2 ≤
        (n : ℝ) * (c * Real.exp (c₁ * (mk : ℝ))) := by
      calc ∑ i : Fin n, (neighborhoodSize d mk i : ℝ) ^ 2
          = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d mk i : ℝ) ^ 2) := by
            field_simp
        _ ≤ (n : ℝ) * (c * Real.exp (c₁ * (mk : ℝ))) :=
            mul_le_mul_of_nonneg_left (hN mk) hnPos.le
    have hSq : (∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d mk i : ℝ)) ^ 2 ≤
        ((n : ℝ) * (Real.sqrt c * B * Real.sqrt Q * Real.exp (c₁ * (mk : ℝ) / 2))) ^ 2 := by
      have hSumEq : ∑ i : Fin n, (u i) ^ 2 = (n : ℝ) * Q := by dsimp [Q]; field_simp
      have h4 : (∑ i : Fin n, ((u i) ^ 2) ^ 2) = ∑ i : Fin n, (u i) ^ 4 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      calc (∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d mk i : ℝ)) ^ 2
          ≤ (∑ i : Fin n, ((u i) ^ 2) ^ 2) * ∑ i : Fin n, (neighborhoodSize d mk i : ℝ) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ i : Fin n, (u i) ^ 4) * ∑ i : Fin n, (neighborhoodSize d mk i : ℝ) ^ 2 := by
            rw [h4]
        _ ≤ (B ^ 2 * ((n : ℝ) * Q)) * ((n : ℝ) * (c * Real.exp (c₁ * (mk : ℝ)))) := by
            rw [← hSumEq]
            exact mul_le_mul hU4 hN2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = ((n : ℝ) * (Real.sqrt c * B * Real.sqrt Q * Real.exp (c₁ * (mk : ℝ) / 2))) ^ 2 := by
            have hSqC : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
            have hSqQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQNonneg
            have hSqE : Real.exp (c₁ * (mk : ℝ) / 2) ^ 2 = Real.exp (c₁ * (mk : ℝ)) := by
              rw [← Real.exp_nat_mul]; ring_nf
            conv_lhs => rw [← hSqC, ← hSqQ, ← hSqE]
            ring
    have hLin : ∑ i : Fin n, (u i) ^ 2 * (neighborhoodSize d mk i : ℝ) ≤
        (n : ℝ) * (Real.sqrt c * B * Real.sqrt Q * Real.exp (c₁ * (mk : ℝ) / 2)) :=
      le_of_sq_le_sq hSq (by positivity)
    have hExpSplit : Real.exp (c₁ * (mk : ℝ) / 2) =
        Real.exp (c₁ / 2) * (Real.exp (c₁ / 2)) ^ k := by
      have hMkReal : (mk : ℝ) = (k : ℝ) + 1 := by simp [mk]
      rw [hMkReal, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc (n : ℝ)⁻¹ * (ρ ^ k * ∑ i : Fin n, ∑ j ∈ neighborhoodBall d mk i, |u i| * |u j|)
        ≤ (n : ℝ)⁻¹ * (ρ ^ k *
            ((n : ℝ) * (Real.sqrt c * B * Real.sqrt Q * Real.exp (c₁ * (mk : ℝ) / 2)))) := by
          gcongr; exact (sum_abs_mul_neighborhoodBall_le d hd mk u).trans hLin
      _ = (Real.sqrt c * Real.exp (c₁ / 2) * B * Real.sqrt Q) * (Real.exp (c₁ / 2) * ρ) ^ k := by
          rw [hExpSplit, mul_pow]; field_simp
  have hrNonneg : 0 ≤ Real.exp (c₁ / 2) * ρ := by positivity
  have hSummLHS : Summable fun k : ℕ ↦
      (n : ℝ)⁻¹ * (ρ ^ k *
        ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j|) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hTermBound
      ((summable_geometric_of_lt_one hrNonneg hrLt).mul_left _)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d i j)
      ≤ (n : ℝ)⁻¹ * ∑' k : ℕ, ρ ^ k *
          ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j| :=
        mul_le_mul_of_nonneg_left hPoint (inv_nonneg.mpr hnPos.le)
    _ = ∑' k : ℕ, (n : ℝ)⁻¹ * (ρ ^ k *
          ∑ i : Fin n, ∑ j ∈ neighborhoodBall d ((k + 1 : ℕ) : ℝ≥0) i, |u i| * |u j|) :=
        tsum_mul_left.symm
    _ ≤ ∑' k : ℕ,
          (Real.sqrt c * Real.exp (c₁ / 2) * B * Real.sqrt Q) * (Real.exp (c₁ / 2) * ρ) ^ k :=
        hSummLHS.tsum_le_tsum hTermBound ((summable_geometric_of_lt_one hrNonneg hrLt).mul_left _)
    _ = (Real.sqrt c * Real.exp (c₁ / 2) * (1 - Real.exp (c₁ / 2) * ρ)⁻¹) * B * Real.sqrt Q := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hrNonneg hrLt]; ring

/-- Under `IsBoundedDesignAndMoment`, `IsExpCorrDecay`, `IsSubExpNeighborGrowth`, and the
growth-decay rate condition $2 c_1 < \log(\rho^{-1})$, the normalized Gram matrix
$n^{-1} X_n^{\mathsf{T}} X_n$ admits a uniform positive lower bound across all `n > 0`. -/
theorem uniform_gram_lower_bound_of_assumptions {p : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁) :
    ∃ lamMin > 0, ∀ n : ℕ, 0 < n → ∀ v : Fin p → ℝ,
      lamMin * (v ⬝ᵥ v) ≤ (n : ℝ)⁻¹ * (v ⬝ᵥ (ProbabilityTheory.gramMatrix (X n) *ᵥ v)) := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2
  have hrLt : Real.exp (c₁ / 2) * ρ < 1 := by
    have hExp : Real.exp (c₁ / 2) < ρ⁻¹ := by
      rw [← Real.exp_log (inv_pos.mpr hρ0)]; exact Real.exp_lt_exp.mpr (by linarith)
    calc Real.exp (c₁ / 2) * ρ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_right hExp hρ0
      _ = 1 := inv_mul_cancel₀ hρ0.ne'
  set geomSum : ℝ := (1 - Real.exp (c₁ / 2) * ρ)⁻¹
  have hGeomPos : 0 < geomSum := inv_pos.mpr (sub_pos.mpr hrLt)
  set C₀ : ℝ := c ^ 2 * Real.sqrt c * Real.sqrt (p : ℝ) * Real.exp (c₁ / 2) * geomSum
  by_cases hp : p = 0
  · refine ⟨1, zero_lt_one, fun n _ v ↦ ?_⟩; subst hp; simp [Subsingleton.elim v 0]
  · have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hC₀Pos : 0 < C₀ := by positivity
    refine ⟨(c⁻¹ / C₀) ^ 2, by positivity, fun n hn v ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set u : Fin n → ℝ := X n *ᵥ v
    rw [ProbabilityTheory.dotProduct_gramMatrix_mulVec (X n) v]
    set Q : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (u i) ^ 2
    have hQNonneg : 0 ≤ Q := by positivity
    have hUEntry : ∀ i : Fin n, (u i) ^ 2 ≤ c ^ 2 * (p : ℝ) * (v ⬝ᵥ v) := by
      intro i
      have hAbs : |u i| ≤ c * ∑ r : Fin p, |v r| := by
        calc |u i| = |∑ r : Fin p, X n i r * v r| := by simp [u, Matrix.mulVec, dotProduct]
          _ ≤ ∑ r : Fin p, |X n i r * v r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin p, |X n i r| * |v r| := by simp_rw [abs_mul]
          _ ≤ ∑ r : Fin p, c * |v r| := Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_right (hB.abs_design_le n i r) (abs_nonneg _)
          _ = c * ∑ r : Fin p, |v r| := (Finset.mul_sum _ _ _).symm
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin p)) (fun _ ↦ (1 : ℝ)) (fun r ↦ |v r|)
      have hSumSq : (∑ r : Fin p, |v r|) ^ 2 ≤ (p : ℝ) * (v ⬝ᵥ v) := by
        simpa [dotProduct, sq_abs, sq] using hCS
      calc (u i) ^ 2 = |u i| ^ 2 := (sq_abs _).symm
        _ ≤ (c * ∑ r : Fin p, |v r|) ^ 2 := by gcongr
        _ = c ^ 2 * (∑ r : Fin p, |v r|) ^ 2 := by ring
        _ ≤ c ^ 2 * ((p : ℝ) * (v ⬝ᵥ v)) := by gcongr
        _ = c ^ 2 * (p : ℝ) * (v ⬝ᵥ v) := by ring
    set B : ℝ := c * Real.sqrt (p : ℝ) * Real.sqrt (v ⬝ᵥ v)
    have hVNonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
    have hBNonneg : 0 ≤ B := by positivity
    have hBSq : B ^ 2 = c ^ 2 * (p : ℝ) * (v ⬝ᵥ v) := by
      dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt hpPos.le, Real.sq_sqrt hVNonneg]
    have hU4 : ∑ i : Fin n, (u i) ^ 4 ≤ B ^ 2 * ∑ i : Fin n, (u i) ^ 2 := by
      rw [hBSq]
      calc ∑ i : Fin n, (u i) ^ 4
          = ∑ i : Fin n, (u i) ^ 2 * (u i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin n, (c ^ 2 * (p : ℝ) * (v ⬝ᵥ v)) * (u i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hUEntry i) (sq_nonneg _)
        _ = c ^ 2 * (p : ℝ) * (v ⬝ᵥ v) * ∑ i : Fin n, (u i) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hLow : c⁻¹ * (v ⬝ᵥ v) ≤
        c * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d n i j) := by
      have hQuad := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg v
      have hSub : (((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n) -
          c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) =
          (n : ℝ)⁻¹ • (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ v) - c⁻¹ • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hSub, dotProduct_sub, dotProduct_smul, dotProduct_smul, star_trivial,
        smul_eq_mul, smul_eq_mul] at hQuad
      have hCovQuad : v ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ v) =
          ∑ i : Fin n, ∑ j : Fin n, u i * (covMatrix P ε n i j * u j) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
        simp only [u, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hCovBound : ∑ i : Fin n, ∑ j : Fin n, u i * (covMatrix P ε n i j * u j) ≤
          c * ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d n i j) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        calc u i * (covMatrix P ε n i j * u j)
            ≤ |u i * (covMatrix P ε n i j * u j)| := le_abs_self _
          _ = |u i| * |u j| * |covMatrix P ε n i j| := by rw [abs_mul, abs_mul]; ring
          _ ≤ |u i| * |u j| * (c * decayPow ρ (d n i j)) := by gcongr; exact (hD.1 n i j).1
          _ = c * (|u i| * |u j| * decayPow ρ (d n i j)) := by ring
      nlinarith [inv_pos.mpr hnPos]
    have hShell := sum_decayPow_le_tsum_of_subExp (d n) (hd n) hn hc hρ0 hρ1 hrLt
      (fun m ↦ (hN n hn m).2) u hU4 hBNonneg
    have hProd : c⁻¹ * (v ⬝ᵥ v) ≤ C₀ * Real.sqrt (v ⬝ᵥ v) * Real.sqrt Q := by
      calc c⁻¹ * (v ⬝ᵥ v)
          ≤ c * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * decayPow ρ (d n i j)) := by
            simpa [mul_assoc] using hLow
        _ ≤ c * ((Real.sqrt c * Real.exp (c₁ / 2) * geomSum) * B * Real.sqrt Q) := by gcongr
        _ = C₀ * Real.sqrt (v ⬝ᵥ v) * Real.sqrt Q := by dsimp [C₀, B]; ring
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
    have hvPos : 0 < v ⬝ᵥ v :=
      Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k)) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
    have hSqrtBound : (c⁻¹ / C₀) * Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt Q := by
      have hMul : (c⁻¹ / C₀) * Real.sqrt (v ⬝ᵥ v) * (C₀ * Real.sqrt (v ⬝ᵥ v)) ≤
          Real.sqrt Q * (C₀ * Real.sqrt (v ⬝ᵥ v)) := by
        calc (c⁻¹ / C₀) * Real.sqrt (v ⬝ᵥ v) * (C₀ * Real.sqrt (v ⬝ᵥ v))
            = c⁻¹ * (Real.sqrt (v ⬝ᵥ v) ^ 2) := by field_simp
          _ = c⁻¹ * (v ⬝ᵥ v) := by rw [Real.sq_sqrt hvPos.le]
          _ ≤ C₀ * Real.sqrt (v ⬝ᵥ v) * Real.sqrt Q := hProd
          _ = Real.sqrt Q * (C₀ * Real.sqrt (v ⬝ᵥ v)) := by ring
      exact le_of_mul_le_mul_right hMul (mul_pos hC₀Pos (Real.sqrt_pos.mpr hvPos))
    have hSqFinal : ((c⁻¹ / C₀) * Real.sqrt (v ⬝ᵥ v)) ^ 2 ≤ Real.sqrt Q ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSqrtBound 2
    rw [mul_pow, Real.sq_sqrt hvPos.le, Real.sq_sqrt hQNonneg] at hSqFinal
    exact hSqFinal

/-- Any centered integrable process satisfying `IsLiteralPaperDecay` (where the smooth covariance
bound omits test-function norms) must vanish almost surely in every coordinate. -/
theorem literalPaperDecay_imp_ae_eq_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {d : ∀ n, Fin n → Fin n → ℝ≥0∞}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c : ℝ}
    (hP : ∀ n, IsProbabilityMeasure (P n))
    (hMeas : ∀ n i, Measurable (fun ω ↦ ε n ω i))
    (hInt : ∀ n i, Integrable (fun ω ↦ ε n ω i) (P n))
    (hMean : ∀ n i, ∫ ω, ε n ω i ∂(P n) = 0)
    (hLit : IsLiteralPaperDecay P d ε ρ c) :
    ∀ n i, (fun ω ↦ ε n ω i) =ᵐ[P n] 0 := by
  intro n i
  have hProb : IsProbabilityMeasure (P n) := hP n
  let C₀ : ℝ := c * (1 + (1 : ℝ) * (({i} : Finset (Fin n)).card : ℝ)) *
    decayPow ρ (setDist (d n) i {i})
  have hCovZero :
      ProbabilityTheory.covariance (fun ω ↦ ε n ω i) (fun ω ↦ Real.arctan (ε n ω i)) (P n) =
        0 := by
    by_contra hNe
    set I : ℝ :=
      ProbabilityTheory.covariance (fun ω ↦ ε n ω i) (fun ω ↦ Real.arctan (ε n ω i)) (P n)
    have hAbsPos : 0 < |I| := abs_pos.mpr hNe
    set M : ℝ := (max C₀ 0 + 1) / |I|
    have hMPos : 0 < M := by positivity
    have hDiff : Differentiable ℝ (fun x : ℝ ↦ M * Real.arctan x) :=
      Real.differentiable_arctan.const_mul M
    have hB0 : ∀ x : ℝ, |M * Real.arctan x| ≤ M * (Real.pi / 2) := by
      intro x; rw [abs_mul, abs_of_pos hMPos]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
        hMPos.le
    have hB1 : ∀ x : ℝ, |deriv (fun y : ℝ ↦ M * Real.arctan y) x| ≤ M := by
      intro x
      have hDeriv : deriv (fun y : ℝ ↦ M * Real.arctan y) x = M * (1 + x ^ 2)⁻¹ := by
        simp [Real.deriv_arctan]
      rw [hDeriv, abs_mul, abs_of_pos hMPos, abs_of_pos (inv_pos.mpr (by positivity))]
      exact mul_le_of_le_one_right hMPos.le
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x)))
    have hLitBound := hLit.2.2 n i {i} 1 (fun x ↦ M * Real.arctan x)
      (M * (Real.pi / 2)) M hDiff hB0 hB1
    have hSumSingle : ∀ ω, (1 : ℝ) * ∑ j ∈ ({i} : Finset (Fin n)), ε n ω j = ε n ω i :=
      fun ω ↦ by simp
    simp_rw [hSumSingle] at hLitBound
    have hCovScale :
        ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
          (fun ω ↦ M * Real.arctan (ε n ω i)) (P n) = M * I :=
      ProbabilityTheory.covariance_const_mul_right M
    rw [hCovScale, abs_mul, abs_of_pos hMPos] at hLitBound
    have hEval : M * |I| = max C₀ 0 + 1 := by dsimp [M]; field_simp
    have hMax : C₀ < max C₀ 0 + 1 := lt_of_le_of_lt (le_max_left C₀ 0) (lt_add_one _)
    linarith
  have hIntProd : Integrable (fun ω ↦ ε n ω i * Real.arctan (ε n ω i)) (P n) := by
    have hAes : AEStronglyMeasurable (fun ω ↦ ε n ω i * Real.arctan (ε n ω i)) (P n) :=
      ((hMeas n i).mul (Real.continuous_arctan.measurable.comp (hMeas n i))).aestronglyMeasurable
    refine ((hInt n i).norm.const_mul (Real.pi / 2)).mono' hAes
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (Real.pi / 2)]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      (abs_nonneg _)
  set μY : ℝ := ∫ ω, Real.arctan (ε n ω i) ∂(P n)
  have hIntEq : ∫ ω, ε n ω i * Real.arctan (ε n ω i) ∂(P n) = 0 := by
    have hExpand :
        ProbabilityTheory.covariance (fun ω ↦ ε n ω i) (fun ω ↦ Real.arctan (ε n ω i)) (P n) =
          ∫ ω, ε n ω i * Real.arctan (ε n ω i) ∂(P n) := by
      rw [ProbabilityTheory.covariance]
      have hSub :
          (fun ω ↦ (ε n ω i - ∫ ω', ε n ω' i ∂(P n)) *
            (Real.arctan (ε n ω i) - ∫ ω', Real.arctan (ε n ω' i) ∂(P n))) =
          (fun ω ↦ ε n ω i * Real.arctan (ε n ω i) - ε n ω i * μY) := by
        ext ω; rw [hMean n i]; ring
      rw [hSub, integral_sub hIntProd ((hInt n i).mul_const μY), integral_mul_const, hMean n i,
        zero_mul, sub_zero]
    linarith
  have hNonneg : ∀ ω, 0 ≤ ε n ω i * Real.arctan (ε n ω i) := by
    intro ω; by_cases hx : 0 ≤ ε n ω i
    · exact mul_nonneg hx (by simpa using Real.arctan_mono hx)
    · have hxLe : ε n ω i ≤ 0 := le_of_not_ge hx
      exact mul_nonneg_of_nonpos_of_nonpos hxLe (by simpa using Real.arctan_mono hxLe)
  have hAeProd : (fun ω ↦ ε n ω i * Real.arctan (ε n ω i)) =ᵐ[P n] 0 :=
    (integral_eq_zero_iff_of_nonneg hNonneg hIntProd).mp hIntEq
  refine hAeProd.mono fun ω hω ↦ ?_
  simp only [Pi.zero_apply, mul_eq_zero, Real.arctan_eq_zero_iff, or_self] at hω ⊢
  exact hω

end MainTheorems

/-! ### Joint Non-Vacuity Witness on a Graph Rademacher Model -/

section NonVacuityWitness

private noncomputable def fairBool : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure fairBool := by
  refine ⟨?_⟩
  simp only [fairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private noncomputable def radPi (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ ↦ fairBool

private instance (n : ℕ) : IsProbabilityMeasure (radPi n) := by dsimp [radPi]; infer_instance

private def radNoise (n : ℕ) (ω : Fin n → Bool) (i : Fin n) : ℝ := if ω i then 1 else -1

private lemma radNoise_measurable (n : ℕ) (i : Fin n) : Measurable (fun ω ↦ radNoise n ω i) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private lemma radNoise_abs_eq_one (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    |radNoise n ω i| = 1 := by dsimp [radNoise]; split_ifs <;> norm_num

private lemma radNoise_sq_eq_one (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    (radNoise n ω i) ^ 2 = 1 := by dsimp [radNoise]; split_ifs <;> norm_num

private lemma radNoise_memLp (n : ℕ) (i : Fin n) : MemLp (fun ω ↦ radNoise n ω i) 2 (radPi n) :=
  MemLp.of_bound (radNoise_measurable n i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, radNoise_abs_eq_one])

private lemma radNoise_mul_memLp (n : ℕ) (i j : Fin n) :
    MemLp (fun ω ↦ radNoise n ω i * radNoise n ω j) 2 (radPi n) :=
  MemLp.of_bound ((radNoise_measurable n i).mul (radNoise_measurable n j)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, radNoise_abs_eq_one, radNoise_abs_eq_one, mul_one])

private lemma radNoise_integral_eq_zero (n : ℕ) (i : Fin n) :
    ∫ ω, radNoise n ω i ∂(radPi n) = 0 := by
  have hMap : Measure.map (fun ω : Fin n → Bool ↦ ω i) (radPi n) = fairBool :=
    (measurePreserving_eval (fun _ : Fin n ↦ fairBool) i).map_eq
  have hMeasBool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hEq : ∫ ω, radNoise n ω i ∂(radPi n) =
      ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂fairBool := by
    rw [← hMap, integral_map (measurable_pi_apply i).aemeasurable hMeasBool.aestronglyMeasurable]
    rfl
  have hIntDirac : ∀ b₀ : Bool,
      Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Measure.dirac b₀) :=
    fun b₀ ↦ integrable_dirac (by norm_num)
  rw [hEq, fairBool, integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp only [integral_dirac, smul_eq_mul]; norm_num
  · exact (hIntDirac true).smul_measure ENNReal.coe_ne_top
  · exact (hIntDirac false).smul_measure ENNReal.coe_ne_top

private lemma radNoise_iIndepFun (n : ℕ) :
    iIndepFun (fun i (ω : Fin n → Bool) ↦ radNoise n ω i) (radPi n) := by
  refine (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
    (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) fun _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private lemma radNoise_integral_mul (n : ℕ) (i j : Fin n) :
    ∫ ω, radNoise n ω i * radNoise n ω j ∂(radPi n) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hSq : (fun ω ↦ radNoise n ω i * radNoise n ω i) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by rw [← sq, radNoise_sq_eq_one]
    simp [hSq]
  · have hInd := (radNoise_iIndepFun n).indepFun hij
    have hZero : ∫ ω, radNoise n ω i * radNoise n ω j ∂(radPi n) = 0 := by
      have hMul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hInd
        (radNoise_measurable n i).aestronglyMeasurable
        (radNoise_measurable n j).aestronglyMeasurable
      simp only [Pi.mul_apply] at hMul; rw [hMul, radNoise_integral_eq_zero, zero_mul]
    simp [hij, hZero]

private lemma radNoise_cov_quad_le (n : ℕ) (i j k l : Fin n) :
    |ProbabilityTheory.covariance (fun ω ↦ radNoise n ω i * radNoise n ω j)
      (fun ω ↦ radNoise n ω k * radNoise n ω l) (radPi n)| ≤
      4 * decayPow (1 / 4) (pairSetDist (graphEdist (⊥ : SimpleGraph (Fin n))) i j k l) := by
  let d := graphEdist (⊥ : SimpleGraph (Fin n))
  by_cases hDisj : Disjoint ({i, j} : Finset (Fin n)) {k, l}
  · have hSets := (radNoise_iIndepFun n).indepFun_finset ({i, j} : Finset (Fin n))
      ({k, l} : Finset (Fin n)) hDisj (fun m ↦ radNoise_measurable n m)
    have hIndep : IndepFun (fun ω ↦ radNoise n ω i * radNoise n ω j)
        (fun ω ↦ radNoise n ω k * radNoise n ω l) (radPi n) := by
      have hComp := hSets.comp
        ((measurable_pi_apply (⟨i, by simp⟩ : ({i, j} : Finset (Fin n)))).mul
          (measurable_pi_apply (⟨j, by simp⟩ : ({i, j} : Finset (Fin n)))))
        ((measurable_pi_apply (⟨k, by simp⟩ : ({k, l} : Finset (Fin n)))).mul
          (measurable_pi_apply (⟨l, by simp⟩ : ({k, l} : Finset (Fin n)))))
      simpa [Function.comp_def] using hComp
    rw [hIndep.covariance_eq_zero (radNoise_mul_memLp n i j) (radNoise_mul_memLp n k l), abs_zero]
    exact mul_nonneg (by norm_num) (decayPow_nonneg (by norm_num) _)
  · rw [Finset.not_disjoint_iff] at hDisj; obtain ⟨m, hm1, hm2⟩ := hDisj
    have hZero : pairSetDist d i j k l = 0 := by
      rw [← ENNReal.bot_eq_zero]; apply le_antisymm _ bot_le
      rcases Finset.mem_insert.mp hm1 with rfl | hm1' <;>
        rcases Finset.mem_insert.mp hm2 with rfl | hm2'
      · simpa [d] using pairSetDist_le_left_left d m j m l
      · rw [Finset.mem_singleton] at hm2'; subst hm2'
        simpa [d] using pairSetDist_le_left_right d m j k m
      · rw [Finset.mem_singleton] at hm1'; subst hm1'
        simpa [d] using pairSetDist_le_right_left d i m m l
      · rw [Finset.mem_singleton] at hm1' hm2'; subst hm1' hm2'
        simpa [d] using pairSetDist_le_right_right d i m k m
    rw [hZero, decayPow_zero, mul_one]
    have hCovSq := ProbabilityTheory.covariance_sq_le_variance_mul
      (radNoise_mul_memLp n i j) (radNoise_mul_memLp n k l)
    have hVarLe : ∀ a b : Fin n, Var[fun ω ↦ radNoise n ω a * radNoise n ω b; radPi n] ≤ 1 := by
      intro a b; rw [ProbabilityTheory.variance_eq_sub (radNoise_mul_memLp n a b)]
      simp only [Pi.pow_apply]
      have hSq1 : (fun ω ↦ (radNoise n ω a * radNoise n ω b) ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ by rw [mul_pow, radNoise_sq_eq_one, radNoise_sq_eq_one, one_mul]
      rw [hSq1, integral_const]; simp
      linarith [sq_nonneg (∫ ω, radNoise n ω a * radNoise n ω b ∂(radPi n))]
    have hProdLe : ProbabilityTheory.covariance (fun ω ↦ radNoise n ω i * radNoise n ω j)
        (fun ω ↦ radNoise n ω k * radNoise n ω l) (radPi n) ^ 2 ≤ 4 ^ 2 := by
      nlinarith [hVarLe i j, hVarLe k l,
        variance_nonneg (fun ω ↦ radNoise n ω i * radNoise n ω j) (radPi n)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hProdLe (by norm_num))

private lemma radNoise_cov_smooth_le (n : ℕ) (i : Fin n) (U : Finset (Fin n)) (w : Fin n → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ)
    (hh : Differentiable ℝ h) (hB₀ : ∀ x, |h x| ≤ B₀) (hB₁ : ∀ x, |deriv h x| ≤ B₁) :
    |ProbabilityTheory.covariance (fun ω ↦ radNoise n ω i)
      (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) (radPi n)| ≤
      4 * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) *
        decayPow (1 / 4) (setDist (graphEdist (⊥ : SimpleGraph (Fin n))) i U) := by
  let d := graphEdist (⊥ : SimpleGraph (Fin n))
  have hB₀Nonneg : 0 ≤ B₀ := (abs_nonneg (h 0)).trans (hB₀ 0)
  have hB₁Nonneg : 0 ≤ B₁ := (abs_nonneg (deriv h 0)).trans (hB₁ 0)
  have hMeasH : Measurable (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) :=
    hh.continuous.measurable.comp (measurable_const.mul
      (Finset.measurable_sum U fun j _ ↦ measurable_const.mul (radNoise_measurable n j)))
  have hMemH : MemLp (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) 2 (radPi n) :=
    MemLp.of_bound hMeasH.aestronglyMeasurable B₀
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB₀ _)
  by_cases hiU : i ∈ U
  · have hDistZero : setDist d i U = 0 := by
      rw [← ENNReal.bot_eq_zero]
      exact le_antisymm (by simpa [d] using setDist_le_of_mem d i hiU) bot_le
    rw [hDistZero, decayPow_zero, mul_one]
    have hCovSq := ProbabilityTheory.covariance_sq_le_variance_mul (radNoise_memLp n i) hMemH
    have hVar1 : Var[fun ω ↦ radNoise n ω i; radPi n] ≤ 1 := by
      rw [ProbabilityTheory.variance_eq_sub (radNoise_memLp n i)]; simp only [Pi.pow_apply]
      have hSq1 : (fun ω ↦ (radNoise n ω i) ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ radNoise_sq_eq_one n ω i
      rw [hSq1, integral_const]; simp [radNoise_integral_eq_zero]
    have hVar2 : Var[fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j); radPi n] ≤ B₀ ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub hMemH]; simp only [Pi.pow_apply]
      have hIntSq : ∫ ω, h (t * ∑ j ∈ U, w j * radNoise n ω j) ^ 2 ∂(radPi n) ≤ B₀ ^ 2 := by
        calc ∫ ω, h (t * ∑ j ∈ U, w j * radNoise n ω j) ^ 2 ∂(radPi n)
            ≤ ∫ _ω, B₀ ^ 2 ∂(radPi n) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (integrable_const (B₀ ^ 2)) (Filter.Eventually.of_forall fun ω ↦ ?_)
              dsimp; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB₀ _) 2
          _ = B₀ ^ 2 := by simp
      linarith [sq_nonneg (∫ ω, h (t * ∑ j ∈ U, w j * radNoise n ω j) ∂(radPi n))]
    have hSqB : ProbabilityTheory.covariance (fun ω ↦ radNoise n ω i)
        (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) (radPi n) ^ 2 ≤ B₀ ^ 2 := by
      nlinarith [variance_nonneg (fun ω ↦ radNoise n ω i) (radPi n),
        variance_nonneg (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) (radPi n)]
    have hAbsB : |ProbabilityTheory.covariance (fun ω ↦ radNoise n ω i)
        (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) (radPi n)| ≤ B₀ :=
      abs_le.mpr (abs_le_of_sq_le_sq' hSqB hB₀Nonneg)
    have hFactor : 1 ≤ 1 + |t| * M * (U.card : ℝ) := le_add_of_nonneg_right (by positivity)
    have hRhs : B₀ ≤ 4 * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) := by nlinarith
    exact hAbsB.trans hRhs
  · have hDisj : Disjoint ({i} : Finset (Fin n)) U := Finset.disjoint_singleton_left.mpr hiU
    have hSets := (radNoise_iIndepFun n).indepFun_finset ({i} : Finset (Fin n)) U hDisj
      (fun m ↦ radNoise_measurable n m)
    have hPhi2 : Measurable (fun f : U → ℝ ↦ h (t * ∑ j : U, w j.1 * f j)) :=
      hh.continuous.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)))
    have hComp := hSets.comp (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Finset (Fin n)))) hPhi2
    have hEqFun : ((fun f : U → ℝ ↦ h (t * ∑ j : U, w j.1 * f j)) ∘
        fun ω (j : U) ↦ radNoise n ω j.1) =
        fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j) := by
      ext ω
      rw [Function.comp_apply, Finset.univ_eq_attach,
        Finset.sum_attach U (fun j ↦ w j * radNoise n ω j)]
    have hIndep : IndepFun (fun ω ↦ radNoise n ω i)
        (fun ω ↦ h (t * ∑ j ∈ U, w j * radNoise n ω j)) (radPi n) := hEqFun ▸ hComp
    rw [hIndep.covariance_eq_zero (radNoise_memLp n i) hMemH, abs_zero]
    exact mul_nonneg (by positivity) (decayPow_nonneg (by norm_num) _)

/-- Joint non-vacuity witness showing that all assumptions of
`uniform_gram_lower_bound_of_assumptions` (`IsNetworkDistance`, `IsBoundedDesignAndMoment`,
`IsExpCorrDecay`, `IsSubExpNeighborGrowth`, and $2 c_1 < \log(\rho^{-1})$) are jointly satisfied
on a genuine non-degenerate graph model. -/
theorem exists_nonvacuous_assumptions_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (X : ∀ n, Matrix (Fin n) (Fin 1) ℝ)
      (ε : ∀ n, Ω n → Fin n → ℝ) (ρ c c₁ : ℝ),
      0 < c ∧ 0 ≤ c₁ ∧ ρ ∈ Set.Ioo 0 1 ∧ 2 * c₁ < Real.log ρ⁻¹ ∧
      (∀ n, IsNetworkDistance (d n)) ∧
      IsBoundedDesignAndMoment P X ε c ∧
      IsExpCorrDecay P d ε ρ c ∧
      IsSubExpNeighborGrowth d c c₁ := by
  let d : ∀ n, Fin n → Fin n → ℝ≥0∞ := fun n ↦ graphEdist (⊥ : SimpleGraph (Fin n))
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, radPi, d,
    fun n ↦ Matrix.of (fun _ _ ↦ 1), radNoise, 1 / 4, 4, 1 / 4, ?_⟩
  have hRate : 2 * (1 / 4 : ℝ) < Real.log (1 / 4 : ℝ)⁻¹ := by
    have hInv : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
    rw [hInv]
    have hExp : Real.exp (1 / 2 : ℝ) < 4 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_one_lt_three]
    have hHalf : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hHalf, ← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hExp
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hRate,
    fun n ↦ isNetworkDistance_graphEdist (⊥ : SimpleGraph (Fin n)), ?_, ?_, ?_⟩
  · refine ⟨radNoise_measurable, radNoise_integral_eq_zero, ?_, ?_, ?_, ?_⟩
    · intro n i j; simp
    · intro n i
      have h4 : (fun ω ↦ (radNoise n ω i) ^ 4) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
        calc (radNoise n ω i) ^ 4 = ((radNoise n ω i) ^ 2) ^ 2 := by ring
          _ = 1 := by rw [radNoise_sq_eq_one]; norm_num
      rw [h4]; exact integrable_const 1
    · intro n i
      have h4 : (fun ω ↦ (radNoise n ω i) ^ 4) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
        calc (radNoise n ω i) ^ 4 = ((radNoise n ω i) ^ 2) ^ 2 := by ring
          _ = 1 := by rw [radNoise_sq_eq_one]; norm_num
      rw [h4, integral_const]; simp; norm_num
    · intro n hn
      have hCovId : covMatrix radPi radNoise n = 1 := by
        ext i j; rw [covMatrix_apply, radNoise_integral_mul, Matrix.one_apply]
      have hScaled : (n : ℝ)⁻¹ •
          ((Matrix.of (fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)))ᵀ *
            covMatrix radPi radNoise n *
            Matrix.of (fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ))) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hCovId, Matrix.mul_one]; ext i j; fin_cases i; fin_cases j
        have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        simp [Matrix.mul_apply, hnPos.ne']
      rw [hScaled]; constructor <;> rw [Matrix.le_iff]
      · have hEq : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (4 : ℝ)⁻¹ • 1 =
            ((3 / 4 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; norm_num
        rw [hEq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      · have hEq : (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 =
            ((3 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; norm_num
        rw [hEq]; exact Matrix.PosSemidef.one.smul (by norm_num)
  · refine ⟨fun n i j ↦ ⟨?_, ?_⟩, fun n i j k l ↦ radNoise_cov_quad_le n i j k l,
      fun n i U w M hM _ t h B₀ B₁ hh hB₀ hB₁ ↦
        radNoise_cov_smooth_le n i U w M hM t h B₀ B₁ hh hB₀ hB₁⟩
    · rw [radNoise_integral_mul]
      split_ifs with hij
      · subst hij; simp [d]
      · norm_num; exact decayPow_nonneg (by norm_num) _
    · have hEq : (fun ω ↦ radNoise n ω i * (radNoise n ω j) ^ 2) = fun ω ↦ radNoise n ω i :=
        funext fun ω ↦ by rw [radNoise_sq_eq_one, mul_one]
      rw [hEq, radNoise_integral_eq_zero, abs_zero]
      exact mul_nonneg (by norm_num) (decayPow_nonneg (by norm_num) _)
  · intro n hn m
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hSizeLe : ∀ i : Fin n, neighborhoodSize (d n) m i ≤ 1 := by
      intro i
      have hSub : neighborhoodBall (d n) m i ⊆ {i} := by
        intro j hj; rw [mem_neighborhoodBall] at hj; by_contra hji
        have hne : j ≠ i := by simpa using hji
        have hTop : (⊥ : SimpleGraph (Fin n)).edist i j = ⊤ :=
          SimpleGraph.edist_bot_of_ne hne.symm
        simp [d, graphEdist_def, hTop] at hj
      simpa [neighborhoodSize_def] using Finset.card_le_card hSub
    have hExpGe : 1 ≤ Real.exp (1 / 4 * (m : ℝ)) := Real.one_le_exp (by positivity)
    have hAvg2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2 ≤ 1 := by
      have hSum : ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2 ≤ (n : ℝ) := by
        calc ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hNat : neighborhoodSize (d n) m i ^ 2 ≤ 1 := by
                calc neighborhoodSize (d n) m i ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (hSizeLe i) 2
                  _ = 1 := one_pow 2
              exact_mod_cast hNat
          _ = (n : ℝ) := by simp
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 2
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hnPos.le)
        _ = 1 := inv_mul_cancel₀ hnPos.ne'
    have hAvg3 : (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3 ≤ 1 := by
      have hSum : ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3 ≤ (n : ℝ) := by
        calc ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3 ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hNat : neighborhoodSize (d n) m i ^ 3 ≤ 1 := by
                calc neighborhoodSize (d n) m i ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (hSizeLe i) 3
                  _ = 1 := one_pow 3
              exact_mod_cast hNat
          _ = (n : ℝ) := by simp
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hnPos.le)
        _ = 1 := inv_mul_cancel₀ hnPos.ne'
    constructor
    · calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) ^ 3) ^ (1 / 2 : ℝ)
          ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hAvg3 (by norm_num)
        _ = 1 := by norm_num
        _ ≤ 4 * Real.exp (1 / 4 * (m : ℝ)) := by linarith
    · linarith

end NonVacuityWitness

end Papers.arxiv_2404_01977
