module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.EdgeFlowHodge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Evolution of Hierarchy Among Similar Competitors

This module defines the mathematical objects from Section 1 (`sec: theory`) and the Supplementary
Analysis of Cebra and Strang (`arXiv:2402.06005v1`):

- Skew-symmetric performance functions `IsSkewSymmetric` and competitive networks
  (`competitiveEdgeFlow`, `competitiveDigraph`, `competitiveStrictDigraph`, `IsTransitiveNetwork`,
  `IsStrictTransitiveNetwork`, `IsStrongTransitiveNetwork`, `IsPerfectlyTransitiveNetwork`).
- Advantage correlation `advantageCorrelation` (`\rho`), HHD marginal rating `hhdMarginalRating`,
  cyclic residual `hhdCyclicResidual`, and moment ratio `momentRatioEpsilon` (`\epsilon`).
- Asymptotic concentration order predicates (`DecaysAtLeastAs`, `DecaysExactRate`,
  `DecaysFasterThan`, `DecaysSlowerThan`), second-order quadratic approximability
  `IsQuadraticallyApproximableAt`, and Definition 1 (`ConcentratesAtRate`).

## Source correspondence (`arXiv:2402.06005v1`)

- `main.tex:144-158` (`\label{sec: intro theory}`): `IsSkewSymmetric`, `competitiveDigraph`,
  `IsTransitiveNetwork`, `IsStrongTransitiveNetwork`, `IsPerfectlyTransitiveNetwork`,
  `advantageCorrelation`.
- `main.tex:166-194` (`\label{sec: convergence}`): `hhdMarginalRating`, `hhdCyclicResidual`,
  `momentRatioEpsilon`, `IsQuadraticallyApproximableAt`.
- `main.tex:226` & `main.tex:285-290` / `main.tex:1146-1151`: `DecaysAtLeastAs`,
  `DecaysExactRate`, `DecaysFasterThan`, `DecaysSlowerThan`, `ConcentratesAtRate`.

## Conventions and clarifications

- `main.tex:146`: defining `G_→` via non-strict `f(x_j, x_i) ≥ 0` creates bidirectional `2`-cycles
  at ties `f(x_j, x_i) = 0`; we provide both literal `competitiveDigraph` and strict
  `competitiveStrictDigraph`.
- `main.tex:152`: prose states `f(x_{i(1)}, x_{i(m)})` is nondecreasing along `i(m+1) ⪰ i(m)`;
  under `j ⪰ i ↔ f(x_j, x_i) ≥ 0`, monotonicity along improving chains makes `f(x_{i(m)}, x_{i(1)})`
  nondecreasing (`IsStrongTransitiveNetwork`).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

section CompetitiveNetworks

/-- A zero-sum (skew-symmetric) performance function `f : Ω → Ω → ℝ` satisfying
`f x y = -f y x` for all traits `x, y : Ω`. -/
def IsSkewSymmetric {Ω : Type*} (f : Ω → Ω → ℝ) : Prop :=
  ∀ x y : Ω, f x y = -f y x

lemma isSkewSymmetric_def {Ω : Type*} (f : Ω → Ω → ℝ) :
    IsSkewSymmetric f = ∀ x y : Ω, f x y = -f y x := by
  unfold IsSkewSymmetric
  rfl

@[simp]
theorem isSkewSymmetric_iff {Ω : Type*} {f : Ω → Ω → ℝ} :
    IsSkewSymmetric f ↔ ∀ x y : Ω, f x y = -f y x := by
  rw [isSkewSymmetric_def]

theorem IsSkewSymmetric.neg_swap {Ω : Type*} {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f)
    (x y : Ω) : f y x = -f x y :=
  hf y x

theorem IsSkewSymmetric.self_eq_zero {Ω : Type*} {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f)
    (x : Ω) : f x x = 0 := by
  have h := hf x x
  linarith

/-- Advantage edge flow `F_{ij} = f(X_i, X_j)` on a simple graph `G` with agent traits
`X : V → Ω`. -/
noncomputable def competitiveEdgeFlow {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    EuclideanSpace ℝ G.Dart :=
  WithLp.toLp 2 fun d : G.Dart ↦ f (X d.fst) (X d.snd)

lemma competitiveEdgeFlow_def {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveEdgeFlow G X f = WithLp.toLp 2 fun d : G.Dart ↦ f (X d.fst) (X d.snd) := by
  unfold competitiveEdgeFlow
  rfl

@[simp]
theorem competitiveEdgeFlow_apply {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) (d : G.Dart) :
    competitiveEdgeFlow G X f d = f (X d.fst) (X d.snd) := by
  rw [competitiveEdgeFlow_def]

theorem competitiveEdgeFlow_mem_edgeFlowSpace {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) :
    competitiveEdgeFlow G X f ∈ G.edgeFlowSpace := by
  rw [mem_edgeFlowSpace_iff]
  intro d
  rw [competitiveEdgeFlow_apply, competitiveEdgeFlow_apply]
  exact hf (X d.snd) (X d.fst)

/-- Directed version `G_→` of a competitive network `(G, X, f)` with arcs `i → j` whenever
`G.Adj i j` and `f(X j, X i) ≥ 0` (`main.tex:146`). -/
def competitiveDigraph {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    Digraph V where
  Adj i j := G.Adj i j ∧ 0 ≤ f (X j) (X i)

lemma competitiveDigraph_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveDigraph G X f = ⟨fun i j ↦ G.Adj i j ∧ 0 ≤ f (X j) (X i)⟩ := by
  unfold competitiveDigraph
  rfl

@[simp]
theorem competitiveDigraph_adj {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ)
    (i j : V) :
    (competitiveDigraph G X f).Adj i j ↔ G.Adj i j ∧ 0 ≤ f (X j) (X i) := by
  rw [competitiveDigraph_def]

/-- Strict directed version of `(G, X, f)` with arcs `i → j` whenever `G.Adj i j` and
`0 < f (X j) (X i)`. -/
def competitiveStrictDigraph {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    Digraph V where
  Adj i j := G.Adj i j ∧ 0 < f (X j) (X i)

lemma competitiveStrictDigraph_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveStrictDigraph G X f = ⟨fun i j ↦ G.Adj i j ∧ 0 < f (X j) (X i)⟩ := by
  unfold competitiveStrictDigraph
  rfl

@[simp]
theorem competitiveStrictDigraph_adj {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ)
    (i j : V) :
    (competitiveStrictDigraph G X f).Adj i j ↔ G.Adj i j ∧ 0 < f (X j) (X i) := by
  rw [competitiveStrictDigraph_def]

theorem competitiveStrictDigraph_le_competitiveDigraph {V Ω : Type*} (G : SimpleGraph V)
    (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveStrictDigraph G X f ≤ competitiveDigraph G X f := by
  intro _ _ h
  rw [competitiveStrictDigraph_adj] at h
  rw [competitiveDigraph_adj]
  exact ⟨h.1, le_of_lt h.2⟩

theorem competitiveDigraph_eq_edgeFlowToDigraph {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveDigraph G X f = edgeFlowToDigraph G (competitiveEdgeFlow G X f) := by
  ext i j
  simp only [competitiveDigraph_adj, edgeFlowToDigraph_adj, competitiveEdgeFlow_apply]
  exact ⟨fun ⟨hG, hf⟩ ↦ ⟨hG.symm, hf⟩, fun ⟨hG, hf⟩ ↦ ⟨hG.symm, hf⟩⟩

theorem competitiveStrictDigraph_eq_edgeFlowToStrictDigraph {V Ω : Type*}
    (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    competitiveStrictDigraph G X f = edgeFlowToStrictDigraph G (competitiveEdgeFlow G X f) := by
  ext i j
  simp only [competitiveStrictDigraph_adj, edgeFlowToStrictDigraph_adj, competitiveEdgeFlow_apply]
  exact ⟨fun ⟨hG, hf⟩ ↦ ⟨hG.symm, hf⟩, fun ⟨hG, hf⟩ ↦ ⟨hG.symm, hf⟩⟩

/-- A competitive network `(G, X, f)` is *transitive* if its directed advantage graph
`competitiveDigraph G X f` is acyclic (`main.tex:148`). -/
def IsTransitiveNetwork {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) : Prop :=
  (competitiveDigraph G X f).IsAcyclic

lemma isTransitiveNetwork_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    IsTransitiveNetwork G X f = (competitiveDigraph G X f).IsAcyclic := by
  unfold IsTransitiveNetwork
  rfl

@[simp]
theorem isTransitiveNetwork_iff {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    IsTransitiveNetwork G X f ↔ (competitiveDigraph G X f).IsAcyclic := by
  rw [isTransitiveNetwork_def]

/-- Strict-tie variant of transitivity (`competitiveStrictDigraph G X f` is acyclic). -/
def IsStrictTransitiveNetwork {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    Prop :=
  (competitiveStrictDigraph G X f).IsAcyclic

lemma isStrictTransitiveNetwork_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    IsStrictTransitiveNetwork G X f = (competitiveStrictDigraph G X f).IsAcyclic := by
  unfold IsStrictTransitiveNetwork
  rfl

@[simp]
theorem isStrictTransitiveNetwork_iff {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω)
    (f : Ω → Ω → ℝ) :
    IsStrictTransitiveNetwork G X f ↔ (competitiveStrictDigraph G X f).IsAcyclic := by
  rw [isStrictTransitiveNetwork_def]

theorem IsTransitiveNetwork.isStrictTransitiveNetwork {V Ω : Type*} {G : SimpleGraph V}
    {X : V → Ω} {f : Ω → Ω → ℝ} (h : IsTransitiveNetwork G X f) :
    IsStrictTransitiveNetwork G X f := by
  rw [isStrictTransitiveNetwork_iff]
  rw [isTransitiveNetwork_iff] at h
  exact h.anti (competitiveStrictDigraph_le_competitiveDigraph G X f)

/-- Strong transitivity of a competitive network: along any finite chain `s : Fin (n + 1) → V`
with `G.Adj (s m) (s (m + 1))` and `0 ≤ f (X (s (m + 1))) (X (s m))`, the advantage over
`s 0` is nondecreasing (`f (X (s m)) (X (s 0)) ≤ f (X (s (m + 1))) (X (s 0))`) (`main.tex:152`). -/
def IsStrongTransitiveNetwork {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → V),
    (∀ m : Fin n, (competitiveDigraph G X f).Adj (s m.castSucc) (s m.succ)) →
      ∀ m : Fin n, f (X (s m.castSucc)) (X (s 0)) ≤ f (X (s m.succ)) (X (s 0))

lemma isStrongTransitiveNetwork_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω)
    (f : Ω → Ω → ℝ) :
    IsStrongTransitiveNetwork G X f =
      ∀ (n : ℕ) (s : Fin (n + 1) → V),
        (∀ m : Fin n, (competitiveDigraph G X f).Adj (s m.castSucc) (s m.succ)) →
          ∀ m : Fin n, f (X (s m.castSucc)) (X (s 0)) ≤ f (X (s m.succ)) (X (s 0)) := by
  unfold IsStrongTransitiveNetwork
  rfl

/-- Perfect transitivity of a competitive network: existence of a rating function `r : Ω → ℝ`
such that `f (X i) (X j) = r (X i) - r (X j)` along every edge of `G` (`main.tex:152`). -/
def IsPerfectlyTransitiveNetwork {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    Prop :=
  ∃ r : Ω → ℝ, ∀ i j : V, G.Adj i j → f (X i) (X j) = r (X i) - r (X j)

lemma isPerfectlyTransitiveNetwork_def {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω)
    (f : Ω → Ω → ℝ) :
    IsPerfectlyTransitiveNetwork G X f =
      ∃ r : Ω → ℝ, ∀ i j : V, G.Adj i j → f (X i) (X j) = r (X i) - r (X j) := by
  unfold IsPerfectlyTransitiveNetwork
  rfl

@[simp]
theorem isPerfectlyTransitiveNetwork_iff {V Ω : Type*} (G : SimpleGraph V) (X : V → Ω)
    (f : Ω → Ω → ℝ) :
    IsPerfectlyTransitiveNetwork G X f ↔
      ∃ r : Ω → ℝ, ∀ i j : V, G.Adj i j → f (X i) (X j) = r (X i) - r (X j) := by
  rw [isPerfectlyTransitiveNetwork_def]

theorem IsPerfectlyTransitiveNetwork.mem_edgeFlowTransitiveSubspace {V Ω : Type*}
    {G : SimpleGraph V} {X : V → Ω} {f : Ω → Ω → ℝ}
    (h : IsPerfectlyTransitiveNetwork G X f) :
    competitiveEdgeFlow G X f ∈ G.edgeFlowTransitiveSubspace := by
  rw [isPerfectlyTransitiveNetwork_iff] at h
  rw [mem_edgeFlowTransitiveSubspace_iff]
  obtain ⟨r, hr⟩ := h
  refine ⟨fun v ↦ -r (X v), ?_⟩
  ext d
  simp only [edgeFlowCoboundary_apply, competitiveEdgeFlow_apply, hr d.fst d.snd d.adj]
  ring

end CompetitiveNetworks

section CorrelationAndMoments

/-- Pairwise advantage correlation `ρ = E[f(X, Y) f(X, W)] / E[f(X, Y)^2]` for i.i.d. draws
`X, Y, W ~ π` (`main.tex:154`). Since `f` is skew-symmetric, `E[f(X, Y)] = 0` when integrable,
so `E[f(X, Y) f(X, W)] = Cov(f(X, Y), f(X, W))` and `E[f(X, Y)^2] = Var(f(X, Y))`. -/
noncomputable def advantageCorrelation {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) : ℝ :=
  (∫ x : Fin 3 → Ω, f (x 0) (x 1) * f (x 0) (x 2) ∂(Measure.pi fun _ ↦ π)) /
    (∫ x : Fin 2 → Ω, f (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ ↦ π))

lemma advantageCorrelation_def {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) :
    advantageCorrelation π f =
      (∫ x : Fin 3 → Ω, f (x 0) (x 1) * f (x 0) (x 2) ∂(Measure.pi fun _ ↦ π)) /
        (∫ x : Fin 2 → Ω, f (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ ↦ π)) := by
  unfold advantageCorrelation
  rfl

/-- HHD marginal rating function `r(x) = E_Y[f(x, Y)]` with respect to trait distribution `π`. -/
noncomputable def hhdMarginalRating {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y : Ω, f x y ∂π

lemma hhdMarginalRating_def {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) (x : Ω) :
    hhdMarginalRating π f x = ∫ y : Ω, f x y ∂π := by
  unfold hhdMarginalRating
  rfl

/-- Cyclic residual `h(x, y) = f(x, y) - (r(x) - r(y))` in the continuous HHD of `f` under `π`. -/
noncomputable def hhdCyclicResidual {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  f x y - (hhdMarginalRating π f x - hhdMarginalRating π f y)

lemma hhdCyclicResidual_def {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) (x y : Ω) :
    hhdCyclicResidual π f x y = f x y - (hhdMarginalRating π f x - hhdMarginalRating π f y) := by
  unfold hhdCyclicResidual
  rfl

/-- Ratio of cyclic to transitive moments `ε = E[h(X, Y)^2] / (2 Var[r(X)])` (`main.tex:176`). -/
noncomputable def momentRatioEpsilon {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) : ℝ :=
  (∫ x : Fin 2 → Ω, hhdCyclicResidual π f (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ ↦ π)) /
    (2 * variance (hhdMarginalRating π f) π)

lemma momentRatioEpsilon_def {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (f : Ω → Ω → ℝ) :
    momentRatioEpsilon π f =
      (∫ x : Fin 2 → Ω, hhdCyclicResidual π f (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ ↦ π)) /
        (2 * variance (hhdMarginalRating π f) π) := by
  unfold momentRatioEpsilon
  rfl

end CorrelationAndMoments

section AsymptoticRates

/-- Rate order `g = O_≤(h)` as `κ → 0+`: `h` decays to `0` through positive values and
`|g κ| ≤ C * h κ` eventually on `𝓝[>] 0` (`main.tex:226`). -/
def DecaysAtLeastAs (g h : ℝ → ℝ) : Prop :=
  Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ κ in 𝓝[>] 0, |g κ| ≤ C * h κ

lemma decaysAtLeastAs_def (g h : ℝ → ℝ) :
    DecaysAtLeastAs g h =
      (Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ κ in 𝓝[>] 0, |g κ| ≤ C * h κ) := by
  unfold DecaysAtLeastAs
  rfl

/-- Exact decay rate `g = O_=(h)` as `κ → 0+`: `c * h κ ≤ |g κ| ≤ C * h κ` eventually on
`𝓝[>] 0` (`main.tex:226`). -/
def DecaysExactRate (g h : ℝ → ℝ) : Prop :=
  Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ κ in 𝓝[>] 0, c * h κ ≤ |g κ| ∧ |g κ| ≤ C * h κ

lemma decaysExactRate_def (g h : ℝ → ℝ) :
    DecaysExactRate g h =
      (Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ κ in 𝓝[>] 0, c * h κ ≤ |g κ| ∧ |g κ| ≤ C * h κ) := by
  unfold DecaysExactRate
  rfl

/-- Faster decay `g = O_<(h)` as `κ → 0+`: `|g κ| / h κ → 0` as `κ → 0+` (`main.tex:226`). -/
def DecaysFasterThan (g h : ℝ → ℝ) : Prop :=
  Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
    Tendsto (fun κ ↦ |g κ| / h κ) (𝓝[>] 0) (𝓝 0)

lemma decaysFasterThan_def (g h : ℝ → ℝ) :
    DecaysFasterThan g h =
      (Tendsto h (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
        Tendsto (fun κ ↦ |g κ| / h κ) (𝓝[>] 0) (𝓝 0)) := by
  unfold DecaysFasterThan
  rfl

/-- Slower decay `α = O_>(h)` as `κ → 0+`: `α κ → 0+` and `h = O_<(α)` (`main.tex:226, 267`). -/
def DecaysSlowerThan (α h : ℝ → ℝ) : Prop :=
  Tendsto α (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < α κ) ∧ DecaysFasterThan h α

lemma decaysSlowerThan_def (α h : ℝ → ℝ) :
    DecaysSlowerThan α h =
      (Tendsto α (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ κ in 𝓝[>] 0, 0 < α κ) ∧ DecaysFasterThan h α) := by
  unfold DecaysSlowerThan
  rfl

theorem DecaysExactRate.decaysAtLeastAs {g h : ℝ → ℝ} (hg : DecaysExactRate g h) :
    DecaysAtLeastAs g h := by
  rw [decaysExactRate_def] at hg
  rw [decaysAtLeastAs_def]
  exact ⟨hg.1, hg.2.1, let ⟨c, C, hc, hle, hb⟩ := hg.2.2;
    ⟨C, lt_of_lt_of_le hc hle, hb.mono fun _ hκ ↦ hκ.2⟩⟩

theorem DecaysFasterThan.decaysAtLeastAs {g h : ℝ → ℝ} (hg : DecaysFasterThan g h) :
    DecaysAtLeastAs g h := by
  rw [decaysFasterThan_def] at hg
  rw [decaysAtLeastAs_def]
  refine ⟨hg.1, hg.2.1, 1, one_pos, ?_⟩
  have h1 : ∀ᶠ κ in 𝓝[>] 0, |g κ| / h κ ≤ 1 :=
    (hg.2.2.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx ↦ le_of_lt hx
  filter_upwards [hg.2.1, h1] with κ hpos hdiv
  calc
    |g κ| = (|g κ| / h κ) * h κ := (div_mul_cancel₀ _ (ne_of_gt hpos)).symm
    _ ≤ 1 * h κ := mul_le_mul_of_nonneg_right hdiv (le_of_lt hpos)

theorem DecaysFasterThan.tendsto_zero {g h : ℝ → ℝ} (hg : DecaysFasterThan g h) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [decaysFasterThan_def] at hg
  have hprod : Tendsto (fun κ ↦ (|g κ| / h κ) * h κ) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    hg.2.2.mul hg.1
  rw [mul_zero] at hprod
  have heq : (fun κ ↦ (|g κ| / h κ) * h κ) =ᶠ[𝓝[>] 0] (fun κ ↦ ‖g κ‖) := by
    filter_upwards [hg.2.1] with κ hpos
    rw [Real.norm_eq_abs]
    exact div_mul_cancel₀ _ (ne_of_gt hpos)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hprod.congr' heq)

end AsymptoticRates

section SmoothnessAndConcentration

/-- Local quadratic model `g^T (x - y) + (1/2)(x - z)^T H_xx (x - z) -
(1/2)(y - z)^T H_xx (y - z) + (x - z)^T H_xy (y - z)` around `z` (`main.tex:186-190`). -/
noncomputable def localQuadraticModel {T : ℕ} (z g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ⟪g, x - y⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
    (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
    ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ

lemma localQuadraticModel_def {T : ℕ} (z g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) :
    localQuadraticModel z g Hxx Hxy x y =
      ⟪g, x - y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
        ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ := by
  unfold localQuadraticModel
  rfl

/-- Local linear model `g^T (x - y)` around `z` (`main.tex:1180`). -/
noncomputable def localLinearModel {T : ℕ} (g x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ⟪g, x - y⟫_ℝ

lemma localLinearModel_def {T : ℕ} (g x y : EuclideanSpace ℝ (Fin T)) :
    localLinearModel g x y = ⟪g, x - y⟫_ℝ := by
  unfold localLinearModel
  rfl

/-- Quadratic approximability of a performance function `f` at `z` (`main.tex:194, 1063`):
`Hxx` is symmetric, `Hxy` is skew-symmetric, and on some ball `B_r(z)` (`r > 0`) the second-order
Taylor remainder of `f` relative to `localQuadraticModel z g Hxx Hxy` is bounded by
`M * (‖x - z‖ + ‖y - z‖)^3`. -/
def IsQuadraticallyApproximableAt {T : ℕ}
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (z g : EuclideanSpace ℝ (Fin T)) (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  Hxx.IsSymm ∧ Hxyᵀ = -Hxy ∧
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
        |f x y - localQuadraticModel z g Hxx Hxy x y| ≤ M * (‖x - z‖ + ‖y - z‖) ^ 3

lemma isQuadraticallyApproximableAt_def {T : ℕ}
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (z g : EuclideanSpace ℝ (Fin T)) (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) :
    IsQuadraticallyApproximableAt f z g Hxx Hxy =
      (Hxx.IsSymm ∧ Hxyᵀ = -Hxy ∧
        ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
          ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
            |f x y - localQuadraticModel z g Hxx Hxy x y| ≤ M * (‖x - z‖ + ‖y - z‖) ^ 3) := by
  unfold IsQuadraticallyApproximableAt
  rfl

/-- On any bounded ball `B_r(z)`, quadratic approximability implies the quadratic error bound
`|f(x, y) - ⟪g, x - y⟫| ≤ M' * (‖x - z‖ + ‖y - z‖)^2` (`main.tex:1179-1183`). -/
theorem IsQuadraticallyApproximableAt.linear_error_bound {T : ℕ}
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hf : IsQuadraticallyApproximableAt f z g Hxx Hxy) :
    ∃ r M' : ℝ, 0 < r ∧ 0 ≤ M' ∧
      ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
        |f x y - localLinearModel g x y| ≤ M' * (‖x - z‖ + ‖y - z‖) ^ 2 := by
  rw [isQuadraticallyApproximableAt_def] at hf
  rcases hf with ⟨_, _, r, M, hr, hM, hbound⟩
  let Cxx := ‖LinearMap.toContinuousLinearMap Hxx.toEuclideanLin‖
  let Cxy := ‖LinearMap.toContinuousLinearMap Hxy.toEuclideanLin‖
  let M' := (1 / 2 : ℝ) * Cxx + Cxy + M * (2 * r)
  refine ⟨r, M', hr, ?_, ?_⟩
  · positivity
  · intro x hx y hy
    have hrem := hbound x hx y hy
    have hdiff : f x y - localLinearModel g x y =
        (f x y - localQuadraticModel z g Hxx Hxy x y) +
          ((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
           (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
           ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ) := by
      simp only [localLinearModel_def, localQuadraticModel_def]
      ring
    have hxx1 : |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ| ≤ Cxx * ‖x - z‖ ^ 2 := by
      calc
        |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ|
            ≤ ‖x - z‖ * ‖Hxx.toEuclideanLin (x - z)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - z‖ * (Cxx * ‖x - z‖) := by
            gcongr
            exact (LinearMap.toContinuousLinearMap Hxx.toEuclideanLin).le_opNorm (x - z)
        _ = Cxx * ‖x - z‖ ^ 2 := by ring
    have hxx2 : |⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| ≤ Cxx * ‖y - z‖ ^ 2 := by
      calc
        |⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ|
            ≤ ‖y - z‖ * ‖Hxx.toEuclideanLin (y - z)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y - z‖ * (Cxx * ‖y - z‖) := by
            gcongr
            exact (LinearMap.toContinuousLinearMap Hxx.toEuclideanLin).le_opNorm (y - z)
        _ = Cxx * ‖y - z‖ ^ 2 := by ring
    have hxy : |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ| ≤ Cxy * (‖x - z‖ * ‖y - z‖) := by
      calc
        |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ|
            ≤ ‖x - z‖ * ‖Hxy.toEuclideanLin (y - z)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - z‖ * (Cxy * ‖y - z‖) := by
            gcongr
            exact (LinearMap.toContinuousLinearMap Hxy.toEuclideanLin).le_opNorm (y - z)
        _ = Cxy * (‖x - z‖ * ‖y - z‖) := by ring
    have hnx : ‖x - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hny : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hsum : ‖x - z‖ + ‖y - z‖ ≤ 2 * r := by linarith
    have hnx0 : 0 ≤ ‖x - z‖ := norm_nonneg _
    have hny0 : 0 ≤ ‖y - z‖ := norm_nonneg _
    have hsq_le : ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 ≤ (‖x - z‖ + ‖y - z‖) ^ 2 := by
      nlinarith
    have hprod_le : ‖x - z‖ * ‖y - z‖ ≤ (‖x - z‖ + ‖y - z‖) ^ 2 := by
      nlinarith
    have hcube : M * (‖x - z‖ + ‖y - z‖) ^ 3 ≤ M * (2 * r) * (‖x - z‖ + ‖y - z‖) ^ 2 := by
      have hsq0 : 0 ≤ (‖x - z‖ + ‖y - z‖) ^ 2 := sq_nonneg _
      have : (‖x - z‖ + ‖y - z‖) ^ 3 = (‖x - z‖ + ‖y - z‖) * (‖x - z‖ + ‖y - z‖) ^ 2 := by ring
      rw [this]
      calc
        M * ((‖x - z‖ + ‖y - z‖) * (‖x - z‖ + ‖y - z‖) ^ 2)
            ≤ M * ((2 * r) * (‖x - z‖ + ‖y - z‖) ^ 2) := by gcongr
        _ = M * (2 * r) * (‖x - z‖ + ‖y - z‖) ^ 2 := by ring
    rw [hdiff]
    calc
      |(f x y - localQuadraticModel z g Hxx Hxy x y) +
          ((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
           (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
           ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ)|
          ≤ |f x y - localQuadraticModel z g Hxx Hxy x y| +
              |(1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
               (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
               ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ| := abs_add_le _ _
      _ ≤ M * (‖x - z‖ + ‖y - z‖) ^ 3 +
            ((1 / 2 : ℝ) * |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ| +
             (1 / 2 : ℝ) * |⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| +
             |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ|) := by
          gcongr
          calc
            |(1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
               (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ +
               ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ|
                ≤ |(1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ -
                    (1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| +
                  |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ| := abs_add_le _ _
            _ ≤ |(1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ| +
                  |(1 / 2 : ℝ) * ⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| +
                  |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ| := by
                gcongr
                exact abs_sub _ _
            _ = (1 / 2 : ℝ) * |⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ| +
                  (1 / 2 : ℝ) * |⟪y - z, Hxx.toEuclideanLin (y - z)⟫_ℝ| +
                  |⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ| := by
                simp [abs_mul]
      _ ≤ M * (2 * r) * (‖x - z‖ + ‖y - z‖) ^ 2 +
            ((1 / 2 : ℝ) * (Cxx * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2)) +
              Cxy * (‖x - z‖ * ‖y - z‖)) := by
          linarith
      _ ≤ M * (2 * r) * (‖x - z‖ + ‖y - z‖) ^ 2 +
            ((1 / 2 : ℝ) * (Cxx * (‖x - z‖ + ‖y - z‖) ^ 2) +
              Cxy * (‖x - z‖ + ‖y - z‖) ^ 2) := by
          gcongr
      _ = M' * (‖x - z‖ + ‖y - z‖) ^ 2 := by
          simp only [M']
          ring

/-- Tail concentration condition of Theorem 1 (`main.tex:197, 1063`): `π κ` has centroid `z`,
finite `2`-nd moments, and tail probability `p(κ) = π κ {x | R(κ) < ‖x - z‖}` decaying as
`O_<(κ^4)` for some `R(κ) = O_<(κ^(4/5))`. Note `p(κ)` uses strict `>` (`R κ < ‖x - z‖`) matching
"outside a ball `B_{R(κ)}(z)`" in `main.tex:197`. -/
def HasTailConcentration {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (z : EuclideanSpace ℝ (Fin T)) : Prop :=
  (∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) ∧
  (∀ κ, 0 < κ → MemLp id 2 (π κ)) ∧
  (∀ κ, 0 < κ → ∫ x, x ∂(π κ) = z) ∧
  ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
    DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ))

lemma hasTailConcentration_def {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (z : EuclideanSpace ℝ (Fin T)) :
    HasTailConcentration π z =
      ((∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) ∧
       (∀ κ, 0 < κ → MemLp id 2 (π κ)) ∧
       (∀ κ, 0 < κ → ∫ x, x ∂(π κ) = z) ∧
       ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
         DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ))) := by
  unfold HasTailConcentration
  rfl

/-- Covariance scaling hypothesis `‖covMatrix (π κ)‖ = O_≤(κ^2)` implicit in Theorem 1
(`main.tex:1154, 1330, 1333`). -/
def HasQuadraticCovBound {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T))) : Prop :=
  DecaysAtLeastAs (fun κ ↦ ‖TauCeti.covMatrix (π κ)‖) (fun κ ↦ κ ^ (2 : ℕ))

lemma hasQuadraticCovBound_def {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T))) :
    HasQuadraticCovBound π =
      DecaysAtLeastAs (fun κ ↦ ‖TauCeti.covMatrix (π κ)‖) (fun κ ↦ κ ^ (2 : ℕ)) := by
  unfold HasQuadraticCovBound
  rfl

/-- Concentration of `π_x(κ)` to `z` at rate `O_=(h(κ))` (`Definition 1`, `main.tex:285-290`,
`main.tex:1146-1151`): (1) for every `R(κ) = O_>(h(κ))`, `Pr{|X - z| > R(κ)} → 0`; (2) for every
nested measurable family `S(κ) ⊆ ℝ^T` (`κ' ≤ κ → S(κ') ⊆ S(κ)`) with finite Lebesgue volume
satisfying `Vol(S(κ)) / h(κ)^T → 0`, `Pr{X ∈ S(κ)} → 0`. -/
def ConcentratesAtRate {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (z : EuclideanSpace ℝ (Fin T)) (h : ℝ → ℝ) : Prop :=
  (∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) ∧
  Tendsto h (𝓝[>] 0) (𝓝 0) ∧
  (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
  (∀ R : ℝ → ℝ, DecaysSlowerThan R h →
    Tendsto (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ S : ℝ → Set (EuclideanSpace ℝ (Fin T)),
    (∀ κ, 0 < κ → MeasurableSet (S κ)) →
    (∀ ⦃κ' κ : ℝ⦄, 0 < κ' → κ' ≤ κ → S κ' ⊆ S κ) →
    (∀ᶠ κ in 𝓝[>] 0, volume (S κ) ≠ ⊤) →
    DecaysFasterThan (fun κ ↦ (volume (S κ)).toReal) (fun κ ↦ h κ ^ T) →
    Tendsto (fun κ ↦ (π κ (S κ)).toReal) (𝓝[>] 0) (𝓝 0))

lemma concentratesAtRate_def {T : ℕ} (π : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (z : EuclideanSpace ℝ (Fin T)) (h : ℝ → ℝ) :
    ConcentratesAtRate π z h =
      ((∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) ∧
       Tendsto h (𝓝[>] 0) (𝓝 0) ∧
       (∀ᶠ κ in 𝓝[>] 0, 0 < h κ) ∧
       (∀ R : ℝ → ℝ, DecaysSlowerThan R h →
         Tendsto (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (𝓝[>] 0) (𝓝 0)) ∧
       (∀ S : ℝ → Set (EuclideanSpace ℝ (Fin T)),
         (∀ κ, 0 < κ → MeasurableSet (S κ)) →
         (∀ ⦃κ' κ : ℝ⦄, 0 < κ' → κ' ≤ κ → S κ' ⊆ S κ) →
         (∀ᶠ κ in 𝓝[>] 0, volume (S κ) ≠ ⊤) →
         DecaysFasterThan (fun κ ↦ (volume (S κ)).toReal) (fun κ ↦ h κ ^ T) →
         Tendsto (fun κ ↦ (π κ (S κ)).toReal) (𝓝[>] 0) (𝓝 0))) := by
  unfold ConcentratesAtRate
  rfl

end SmoothnessAndConcentration

end Papers.arxiv_2402_06005
