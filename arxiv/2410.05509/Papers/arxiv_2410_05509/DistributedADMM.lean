module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, Emmanuel Moulay,
   Patrick Coirault, and Jérôme Le Ny, "An ADMM-Based Approach to Quadratically-Regularized
   Distributed Optimal Transport on Graphs", arXiv:2410.05509 (IEEE.tex, 2025-07-06),
   https://arxiv.org/abs/2410.05509. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2410_05509.DistributedOT
public import Papers.arxiv_2410_05509.TwoBlockADMM

import Mathlib.Analysis.Convex.Continuous

/-!
# Distributed ADMM Algorithm and Two-Block ADMM Reformulation

This module formalizes the distributed Alternating Direction Method of Multipliers (ADMM)
updates, stopping residual, iterate existence, two-block ADMM edge-consensus reformulation, and
polyhedral saddle-point existence for Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, and
Jérôme Le Ny, *"An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport
on Graphs"*, `arXiv:2410.05509` (`IEEE.tex`, 2025-07-06), Section III-A and Section III-B
(Steps 1–2, Remark 3.4, and Remark 3.5).

## Main declarations

- **Distributed ADMM updates and stopping criterion (`(7a)`–`(7c)`, `(8)`)**:
  `Papers.arxiv_2410_05509.localPrimalSubprobObj`,
  `Papers.arxiv_2410_05509.localConsensusSubprobObj`,
  `Papers.arxiv_2410_05509.IsDistributedOTADMMSeq`,
  `Papers.arxiv_2410_05509.IsDistributedOTADMMSeqUncap`,
  `Papers.arxiv_2410_05509.IsDistributedConsensusADMMSeq`,
  `Papers.arxiv_2410_05509.exists_isDistributedOTADMMSeq`,
  `Papers.arxiv_2410_05509.exists_isDistributedOTADMMSeqUncap`,
  `Papers.arxiv_2410_05509.exists_isDistributedConsensusADMMSeq`,
  `Papers.arxiv_2410_05509.admmStoppingError`.
- **Two-block ADMM reformulation and saddle-point existence (`(9)`–`(19)`)**:
  `Papers.arxiv_2410_05509.UndirArc`, `Papers.arxiv_2410_05509.sum_undirNeighbors_eq`,
  `Papers.arxiv_2410_05509.OTBlockOne`, `Papers.arxiv_2410_05509.OTBlockTwo`,
  `Papers.arxiv_2410_05509.OTDualSpace`, `Papers.arxiv_2410_05509.otCouplingB₁`,
  `Papers.arxiv_2410_05509.otCouplingB₂`, `Papers.arxiv_2410_05509.otCouplingRhs`,
  `Papers.arxiv_2410_05509.toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`,
  `Papers.arxiv_2410_05509.toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap`,
  `Papers.arxiv_2410_05509.toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq`,
  `Papers.arxiv_2410_05509.exists_ot_saddlePoint`,
  `Papers.arxiv_2410_05509.exists_ot_saddlePoint_uncap`,
  `Papers.arxiv_2410_05509.exists_consensus_saddlePoint`.

## Source correspondence

- `IEEE.tex` Section III-A, Eqs. `(7a)`–`(7c)` and `(8)` (`iterate1`–`iterate3`, `error`,
  lines 521–570): `localPrimalSubprobObj`, `IsDistributedOTADMMSeq`,
  `exists_isDistributedOTADMMSeq`, and `admmStoppingError`.
- `IEEE.tex` Section III-B, Steps 1–2, Eqs. `(9)`–`(19)` (`D.OT`–`ss`, lines 624–846):
  `UndirArc`, `sum_undirNeighbors_eq`, `OTBlockOne`, `OTBlockTwo`, `OTDualSpace`,
  `otCouplingB₁`, `otCouplingB₂`, `otCouplingRhs`,
  `toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`, and `exists_ot_saddlePoint`.
- `IEEE.tex` Remark 3.4 (lines 888–895): `IsDistributedOTADMMSeqUncap`,
  `exists_isDistributedOTADMMSeqUncap`, `toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap`, and
  `exists_ot_saddlePoint_uncap`.
- `IEEE.tex` Remark 3.5 (lines 897–899) and Eq. `(1)` (lines 159–162):
  `localConsensusSubprobObj`, `IsDistributedConsensusADMMSeq`,
  `exists_isDistributedConsensusADMMSeq`, `toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq`,
  and `exists_consensus_saddlePoint`.

## Formalization Notes

- `sum_undirNeighbors_eq`, `toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`,
  `toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap`, and
  `toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq` include an explicit looplessness
  hypothesis `[Std.Irrefl D.Adj]` matching the implicit self-loop-free convention of the paper.
- `instFintypeUndirArc` is declared as a `scoped instance` inside
  `namespace Papers.arxiv_2410_05509` to keep typeclass resolution clean.
-/

public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_05509

/-! ### 1. Distributed ADMM Algorithm, Existence of Iterates, and Stopping Criterion -/

section DistributedAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local quadratic primal subproblem objective for general local objective functions
$f_i : \mathbb{R}^{|\mathcal{A}|} \to \mathbb{R}$ (`Remark 3.5`, `IEEE.tex` lines 897–899):
$\delta^{-1} f_i(\boldsymbol{\pi}^i) + \frac{\delta^{-1}\gamma}{2}\|\boldsymbol{\pi}^i\|^2
+ \alpha_k^i \mathrm{div}(\boldsymbol{\pi}^i)_i
+ \frac{1}{2}(\mathrm{div}(\boldsymbol{\pi}^i)_i - \rho_i)^2
+ (\boldsymbol{s}_k^i)^T \boldsymbol{\pi}^i
+ \frac{1}{2}\sum_{j \in N^+(i) \cup N^-(i)}
\left\|\boldsymbol{\pi}^i - \frac{\boldsymbol{\pi}_k^i + \boldsymbol{\pi}_k^j}{2}\right\|^2$. -/
noncomputable def localConsensusSubprobObj (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ)
    (i : V) (π : GraphArc D → ℝ) : ℝ :=
  δ⁻¹ * f i π +
    (δ⁻¹ * γ / 2) * ∑ e : GraphArc D, (π e) ^ 2 +
    αk i * negDiv D π i +
    (1 / 2 : ℝ) * (negDiv D π i - netDemand ρ0 ρInf i) ^ 2 +
    (∑ e : GraphArc D, sk i e * π e) +
    (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
      (π e - (πk i e + πk j e) / 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2410_05509.localConsensusSubprobObj`. -/
theorem localConsensusSubprobObj_def (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ)
    (i : V) (π : GraphArc D → ℝ) :
    localConsensusSubprobObj D f ρ0 ρInf γ δ αk sk πk i π =
      δ⁻¹ * f i π +
        (δ⁻¹ * γ / 2) * ∑ e : GraphArc D, (π e) ^ 2 +
        αk i * negDiv D π i +
        (1 / 2 : ℝ) * (negDiv D π i - netDemand ρ0 ρInf i) ^ 2 +
        (∑ e : GraphArc D, sk i e * π e) +
        (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
          (π e - (πk i e + πk j e) / 2) ^ 2 := by
  delta localConsensusSubprobObj; rfl

/-- Local quadratic primal subproblem objective minimized by agent $i \in V$ at iteration
$k + 1$ in Eq. `(7a)`:
$\delta^{-1} f_i(\boldsymbol{\pi}^i) + \frac{\delta^{-1}\gamma}{2}\|\boldsymbol{\pi}^i\|^2
+ \alpha_k^i \mathrm{div}(\boldsymbol{\pi}^i)_i
+ \frac{1}{2}(\mathrm{div}(\boldsymbol{\pi}^i)_i - \rho_i)^2
+ (\boldsymbol{s}_k^i)^T \boldsymbol{\pi}^i
+ \frac{1}{2}\sum_{j \in N^+(i) \cup N^-(i)}
\left\|\boldsymbol{\pi}^i - \frac{\boldsymbol{\pi}_k^i + \boldsymbol{\pi}_k^j}{2}\right\|^2$. -/
noncomputable def localPrimalSubprobObj (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ)
    (i : V) (π : GraphArc D → ℝ) : ℝ :=
  δ⁻¹ * localArcCost D c i π +
    (δ⁻¹ * γ / 2) * ∑ e : GraphArc D, (π e) ^ 2 +
    αk i * negDiv D π i +
    (1 / 2 : ℝ) * (negDiv D π i - netDemand ρ0 ρInf i) ^ 2 +
    (∑ e : GraphArc D, sk i e * π e) +
    (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
      (π e - (πk i e + πk j e) / 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2410_05509.localPrimalSubprobObj`. -/
theorem localPrimalSubprobObj_def (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ)
    (i : V) (π : GraphArc D → ℝ) :
    localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i π =
      δ⁻¹ * localArcCost D c i π +
        (δ⁻¹ * γ / 2) * ∑ e : GraphArc D, (π e) ^ 2 +
        αk i * negDiv D π i +
        (1 / 2 : ℝ) * (negDiv D π i - netDemand ρ0 ρInf i) ^ 2 +
        (∑ e : GraphArc D, sk i e * π e) +
        (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
          (π e - (πk i e + πk j e) / 2) ^ 2 := by
  exact (by delta localPrimalSubprobObj; rfl :
    localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i π = _)

/-- Distributed ADMM sequence predicate for Eqs. `(7a)`–`(7c)` initialized
at $\boldsymbol{\pi}_0^i = \boldsymbol{s}_0^i = \boldsymbol{0}$, $\alpha_0^i = 0$ on the
capacitated box $[\boldsymbol{0}, \boldsymbol{\pi}^c]$. -/
def IsDistributedOTADMMSeq (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ δ : ℝ)
    (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ) : Prop :=
  π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
    ∀ k : ℕ,
      (∀ i : V, InCapBox πCap (π (k + 1) i)) ∧
      (∀ i : V, ∀ u : GraphArc D → ℝ, InCapBox πCap u →
        localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
          localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i u) ∧
      (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
      (∀ i : V, ∀ e : GraphArc D,
        s (k + 1) i e =
          s k i e + (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e))

/-- Characterization of `Papers.arxiv_2410_05509.IsDistributedOTADMMSeq`. -/
theorem isDistributedOTADMMSeq_iff (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ δ : ℝ)
    (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ) :
    IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s ↔
      π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
        ∀ k : ℕ,
          (∀ i : V, InCapBox πCap (π (k + 1) i)) ∧
          (∀ i : V, ∀ u : GraphArc D → ℝ, InCapBox πCap u →
            localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
              localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i u) ∧
          (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
          (∀ i : V, ∀ e : GraphArc D,
            s (k + 1) i e =
              s k i e +
                (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e)) := by
  exact (by delta IsDistributedOTADMMSeq; rfl :
    IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s ↔ _)

/-- Distributed ADMM sequence predicate for general convex local objectives $f_i$ (`Remark 3.5`,
`IEEE.tex` lines 897–899) initialized at $\boldsymbol{\pi}_0^i = \boldsymbol{s}_0^i =
\boldsymbol{0}$, $\alpha_0^i = 0$ on the capacitated box $[\boldsymbol{0}, \boldsymbol{\pi}^c]$. -/
def IsDistributedConsensusADMMSeq (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ δ : ℝ)
    (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ) : Prop :=
  π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
    ∀ k : ℕ,
      (∀ i : V, InCapBox πCap (π (k + 1) i)) ∧
      (∀ i : V, ∀ u : GraphArc D → ℝ, InCapBox πCap u →
        localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
          localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i u) ∧
      (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
      (∀ i : V, ∀ e : GraphArc D,
        s (k + 1) i e =
          s k i e + (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e))

/-- Characterization of `Papers.arxiv_2410_05509.IsDistributedConsensusADMMSeq`. -/
theorem isDistributedConsensusADMMSeq_iff (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ δ : ℝ)
    (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ) :
    IsDistributedConsensusADMMSeq D f ρ0 ρInf πCap γ δ π α s ↔
      π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
        ∀ k : ℕ,
          (∀ i : V, InCapBox πCap (π (k + 1) i)) ∧
          (∀ i : V, ∀ u : GraphArc D → ℝ, InCapBox πCap u →
            localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
              localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i u) ∧
          (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
          (∀ i : V, ∀ e : GraphArc D,
            s (k + 1) i e =
              s k i e +
                (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e)) := by
  delta IsDistributedConsensusADMMSeq; rfl

/-- Uncapacitated distributed ADMM sequence predicate ($\boldsymbol{\pi}^c = +\infty$,
Remark 3.4). -/
def IsDistributedOTADMMSeqUncap (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ) : Prop :=
  π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
    ∀ k : ℕ,
      (∀ i : V, InNonnegBox (π (k + 1) i)) ∧
      (∀ i : V, ∀ u : GraphArc D → ℝ, InNonnegBox u →
        localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
          localPrimalSubprobObj D c ρ0 ρInf γ δ (α k) (s k) (π k) i u) ∧
      (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
      (∀ i : V, ∀ e : GraphArc D,
        s (k + 1) i e =
          s k i e + (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e))

/-- Centralized stopping residual $\mathsf{Error}_k$ of Eq. `(8)`:
$\sum_{i \in V} \left(\|\boldsymbol{s}_{k+1}^i - \boldsymbol{s}_k^i\| +
\|\boldsymbol{\pi}_{k+1}^i - \boldsymbol{\pi}_k^i\| +
|\alpha_{k+1}^i - \alpha_k^i|\right)$. -/
noncomputable def admmStoppingError (D : Digraph V) [DecidableRel D.Adj]
    (π : ℕ → V → GraphArc D → ℝ) (s : ℕ → V → GraphArc D → ℝ)
    (α : ℕ → V → ℝ) (k : ℕ) : ℝ :=
  ∑ i : V,
    (Real.sqrt (∑ e : GraphArc D, (s (k + 1) i e - s k i e) ^ 2) +
      Real.sqrt (∑ e : GraphArc D, (π (k + 1) i e - π k i e) ^ 2) +
      |α (k + 1) i - α k i|)

omit [DecidableEq V] in
/-- Definitional formula for `Papers.arxiv_2410_05509.admmStoppingError`. -/
theorem admmStoppingError_def (D : Digraph V) [DecidableRel D.Adj]
    (π : ℕ → V → GraphArc D → ℝ) (s : ℕ → V → GraphArc D → ℝ)
    (α : ℕ → V → ℝ) (k : ℕ) :
    admmStoppingError D π s α k =
      ∑ i : V,
        (Real.sqrt (∑ e : GraphArc D, (s (k + 1) i e - s k i e) ^ 2) +
          Real.sqrt (∑ e : GraphArc D, (π (k + 1) i e - π k i e) ^ 2) +
          |α (k + 1) i - α k i|) := by
  delta admmStoppingError; rfl

omit [Fintype V] [DecidableEq V] in
private lemma continuous_sum_arc {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg : ∀ e : ι, Continuous (g e)) :
    Continuous (fun π : ι → ℝ ↦ ∑ e : ι, g e (π e)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert e s he ih =>
    simp only [Finset.sum_insert he]
    exact ((hg e).comp (continuous_apply e)).add ih

private lemma continuous_localConsensusSubprobObj (D : Digraph V) [DecidableRel D.Adj]
    {f : V → (GraphArc D → ℝ) → ℝ} (hf : ∀ i : V, Continuous (f i))
    (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ) (i : V) :
    Continuous (localConsensusSubprobObj D f ρ0 ρInf γ δ αk sk πk i) := by
  have hdef : localConsensusSubprobObj D f ρ0 ρInf γ δ αk sk πk i = fun π : GraphArc D → ℝ ↦
      δ⁻¹ * f i π +
        (δ⁻¹ * γ / 2) * ∑ e : GraphArc D, (π e) ^ 2 +
        αk i * ((∑ e : GraphArc D, if e.src = i then π e else 0) -
          (∑ e : GraphArc D, if e.dst = i then π e else 0)) +
        (1 / 2 : ℝ) * (((∑ e : GraphArc D, if e.src = i then π e else 0) -
          (∑ e : GraphArc D, if e.dst = i then π e else 0)) - netDemand ρ0 ρInf i) ^ 2 +
        (∑ e : GraphArc D, sk i e * π e) +
        (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
          (π e - (πk i e + πk j e) / 2) ^ 2 := by
    ext π; simp only [localConsensusSubprobObj_def, negDiv_def]
  rw [hdef]
  have h1 : Continuous (f i) := hf i
  have hsum (P : GraphArc D → Prop) [DecidablePred P] :
      Continuous (fun π : GraphArc D → ℝ ↦ ∑ e : GraphArc D, if P e then π e else 0) :=
    continuous_sum_arc (fun e x ↦ if P e then x else 0) fun _ ↦ by split_ifs <;> fun_prop
  have h2 : Continuous (fun π : GraphArc D → ℝ ↦
      (∑ e : GraphArc D, if e.src = i then π e else 0) -
        (∑ e : GraphArc D, if e.dst = i then π e else 0)) := (hsum _).sub (hsum _)
  fun_prop

private lemma continuous_localPrimalSubprobObj (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (γ δ : ℝ)
    (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ) (i : V) :
    Continuous (localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i) := by
  have h1 : ∀ j : V, Continuous (localArcCost D c j) := fun j ↦ by
    have hdef : localArcCost D c j = fun π : GraphArc D → ℝ ↦
        ∑ e : GraphArc D, if e.src = j then c e * π e else 0 := by
      ext π; exact localArcCost_def D c j π
    rw [hdef]
    exact continuous_sum_arc (fun e x ↦ if e.src = j then c e * x else 0) fun _ ↦ by
      split_ifs <;> fun_prop
  change Continuous (localConsensusSubprobObj D (localArcCost D c) ρ0 ρInf γ δ αk sk πk i)
  exact continuous_localConsensusSubprobObj D h1 ρ0 ρInf γ δ αk sk πk i

omit [Fintype V] [DecidableEq V] in
private lemma isCompact_capBox (D : Digraph V) (πCap : GraphArc D → ℝ) :
    IsCompact {u : GraphArc D → ℝ | InCapBox πCap u} := by
  have heq : {u : GraphArc D → ℝ | InCapBox πCap u} =
      Set.pi Set.univ fun e ↦ Icc 0 (πCap e) := by
    ext u
    simp only [Set.mem_ofPred_eq, inCapBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma exists_isDistributedADMMSeq_of_step (D : Digraph V) [DecidableRel D.Adj]
    (ρ0 ρInf : V → ℝ) (P : (GraphArc D → ℝ) → Prop)
    (subprob : (V → ℝ) → (V → GraphArc D → ℝ) → (V → GraphArc D → ℝ) → V → (GraphArc D → ℝ) → ℝ)
    (hex_step : ∀ (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ) (i : V),
      ∃ uStar : GraphArc D → ℝ, P uStar ∧
        ∀ u : GraphArc D → ℝ, P u → subprob αk sk πk i uStar ≤ subprob αk sk πk i u) :
    ∃ (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ),
      π 0 = 0 ∧ α 0 = 0 ∧ s 0 = 0 ∧
        ∀ k : ℕ,
          (∀ i : V, P (π (k + 1) i)) ∧
          (∀ i : V, ∀ u : GraphArc D → ℝ, P u →
            subprob (α k) (s k) (π k) i (π (k + 1) i) ≤ subprob (α k) (s k) (π k) i u) ∧
          (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
          (∀ i : V, ∀ e : GraphArc D,
            s (k + 1) i e = s k i e +
              (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e)) := by
  let step : (V → GraphArc D → ℝ) × (V → ℝ) × (V → GraphArc D → ℝ) →
      (V → GraphArc D → ℝ) × (V → ℝ) × (V → GraphArc D → ℝ) := fun st ↦
    let πNext : V → GraphArc D → ℝ := fun i ↦
      Classical.choose (hex_step st.2.1 st.2.2 st.1 i)
    let αNext : V → ℝ := fun i ↦ st.2.1 i + (negDiv D (πNext i) i - netDemand ρ0 ρInf i)
    let sNext : V → GraphArc D → ℝ := fun i e ↦
      st.2.2 i e + (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (πNext i e - πNext j e)
    (πNext, αNext, sNext)
  let seq : ℕ → (V → GraphArc D → ℝ) × (V → ℝ) × (V → GraphArc D → ℝ) :=
    Nat.rec (0, 0, 0) (fun _ st ↦ step st)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, rfl, rfl, rfl, fun k ↦ ?_⟩
  refine ⟨fun i ↦ (Classical.choose_spec (hex_step (seq k).2.1 (seq k).2.2 (seq k).1 i)).1,
    fun i u hu ↦ (Classical.choose_spec (hex_step (seq k).2.1 (seq k).2.2 (seq k).1 i)).2 u hu,
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Existence of a distributed ADMM iterate sequence under feasibility (`Assumption 1`) when
$\delta > 0$ and $\gamma \ge 0$. -/
theorem exists_isDistributedOTADMMSeq {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} (γ δ : ℝ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ),
      IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  rw [mem_minCostFlowFeasible_iff] at hπ₀
  exact exists_isDistributedADMMSeq_of_step D ρ0 ρInf (InCapBox πCap)
    (localPrimalSubprobObj D c ρ0 ρInf γ δ) fun αk sk πk i ↦
      (isCompact_capBox D πCap).exists_isMinOn ⟨π₀, hπ₀.1⟩
        (continuous_localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i).continuousOn

/-- Existence of a distributed ADMM iterate sequence for general convex local objectives $f_i$
(`Remark 3.5`) under feasibility (`Assumption 1`). -/
theorem exists_isDistributedConsensusADMMSeq {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} (γ δ : ℝ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ),
      IsDistributedConsensusADMMSeq D f ρ0 ρInf πCap γ δ π α s := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  rw [mem_minCostFlowFeasible_iff] at hπ₀
  have hcont : ∀ i : V, Continuous (f i) := fun i ↦ (hf i).locallyLipschitz.continuous
  exact exists_isDistributedADMMSeq_of_step D ρ0 ρInf (InCapBox πCap)
    (localConsensusSubprobObj D f ρ0 ρInf γ δ) fun αk sk πk i ↦
      (isCompact_capBox D πCap).exists_isMinOn ⟨π₀, hπ₀.1⟩
        (continuous_localConsensusSubprobObj D hcont ρ0 ρInf γ δ αk sk πk i).continuousOn

/-- Existence of an uncapacitated distributed ADMM iterate sequence when $\delta > 0$, $\gamma > 0$,
and the uncapacitated flow problem is feasible (`Remark 3.4`). -/
theorem exists_isDistributedOTADMMSeqUncap {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {ρ0 ρInf : V → ℝ} {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasibleUncap D ρ0 ρInf).Nonempty) :
    ∃ (π : ℕ → V → GraphArc D → ℝ) (α : ℕ → V → ℝ) (s : ℕ → V → GraphArc D → ℝ),
      IsDistributedOTADMMSeqUncap D c ρ0 ρInf γ δ π α s := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  rw [mem_minCostFlowFeasibleUncap_iff] at hπ₀
  have hπ₀_nn : ∀ e : GraphArc D, 0 ≤ π₀ e := inNonnegBox_iff.mp hπ₀.1
  have hclosed_box : IsClosed {u : GraphArc D → ℝ | InNonnegBox u} := by
    have heq : {u : GraphArc D → ℝ | InNonnegBox u} = {u | ∀ e : GraphArc D, 0 ≤ u e} := by
      ext u; exact inNonnegBox_iff
    rw [heq, Set.ofPred_forall]
    exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
  have hex_step : ∀ (αk : V → ℝ) (sk : V → GraphArc D → ℝ) (πk : V → GraphArc D → ℝ) (i : V),
      ∃ uStar : GraphArc D → ℝ, InNonnegBox uStar ∧
        ∀ u : GraphArc D → ℝ, InNonnegBox u →
          localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i uStar ≤
            localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i u := by
    intro αk sk πk i
    let f := localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i
    let M : ℝ := f π₀
    let σ : ℝ := δ⁻¹ * γ / 2
    have hσ : 0 < σ := by positivity
    let L : ℝ := (∑ e : GraphArc D, |δ⁻¹ * (if e.src = i then c e else 0) + sk i e|) +
      |αk i| * (2 * (Fintype.card (GraphArc D) : ℝ))
    let R : ℝ := (L + Real.sqrt (L ^ 2 + 4 * σ * max 0 M)) / (2 * σ) + 1
    let S : Set (GraphArc D → ℝ) :=
      {u | InNonnegBox u} ∩ (Set.pi Set.univ fun _ : GraphArc D ↦ Icc 0 R)
    have hS_comp : IsCompact S :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left hclosed_box
    have hquad_lb : ∀ u : GraphArc D → ℝ,
        σ * (∑ e : GraphArc D, (u e) ^ 2) - L * Real.sqrt (∑ e : GraphArc D, (u e) ^ 2) ≤ f u := by
      intro u
      let N : ℝ := Real.sqrt (∑ e : GraphArc D, (u e) ^ 2)
      have hN_sq : N ^ 2 = ∑ e : GraphArc D, (u e) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hu_le_N : ∀ e : GraphArc D, |u e| ≤ N := fun e ↦ by
        have h1 : (u e) ^ 2 ≤ ∑ e' : GraphArc D, (u e') ^ 2 :=
          Finset.single_le_sum (f := fun e' : GraphArc D ↦ (u e') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
        simpa [N, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
      have hlin_bound : -(L * N) ≤
          δ⁻¹ * localArcCost D c i u + αk i * negDiv D u i + (∑ e : GraphArc D, sk i e * u e) := by
        have h1 : δ⁻¹ * localArcCost D c i u + (∑ e : GraphArc D, sk i e * u e) =
            ∑ e : GraphArc D, (δ⁻¹ * (if e.src = i then c e else 0) + sk i e) * u e := by
          simp only [localArcCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
        have h1_abs : |δ⁻¹ * localArcCost D c i u + (∑ e : GraphArc D, sk i e * u e)| ≤
            (∑ e : GraphArc D, |δ⁻¹ * (if e.src = i then c e else 0) + sk i e|) * N := by
          rw [h1]
          calc |∑ e : GraphArc D, (δ⁻¹ * (if e.src = i then c e else 0) + sk i e) * u e|
              ≤ ∑ e : GraphArc D, |(δ⁻¹ * (if e.src = i then c e else 0) + sk i e) * u e| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ e : GraphArc D, |δ⁻¹ * (if e.src = i then c e else 0) + sk i e| * N :=
                Finset.sum_le_sum fun e _ ↦ by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_le_N e) (abs_nonneg _)
            _ = (∑ e : GraphArc D, |δ⁻¹ * (if e.src = i then c e else 0) + sk i e|) * N :=
                (Finset.sum_mul _ _ _).symm
        have hdiv_abs : |negDiv D u i| ≤ 2 * (Fintype.card (GraphArc D) : ℝ) * N := by
          rw [negDiv_def]
          have hsum_abs (P : GraphArc D → Prop) [DecidablePred P] :
              |∑ e : GraphArc D, if P e then u e else 0| ≤
                (Fintype.card (GraphArc D) : ℝ) * N := by
            have h1 : |∑ e : GraphArc D, if P e then u e else 0| ≤ ∑ _ : GraphArc D, N :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ by
                split_ifs <;> [exact hu_le_N e; simp [N, Real.sqrt_nonneg]])
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
          have ha := hsum_abs (fun e ↦ e.src = i)
          have hb := hsum_abs (fun e ↦ e.dst = i)
          have htri := abs_sub (∑ e : GraphArc D, if e.src = i then u e else 0)
            (∑ e : GraphArc D, if e.dst = i then u e else 0)
          linarith
        have h2_abs : |αk i * negDiv D u i| ≤
            |αk i| * (2 * (Fintype.card (GraphArc D) : ℝ)) * N := by
          rw [abs_mul]
          calc |αk i| * |negDiv D u i| ≤ |αk i| * (2 * (Fintype.card (GraphArc D) : ℝ) * N) :=
                mul_le_mul_of_nonneg_left hdiv_abs (abs_nonneg _)
            _ = |αk i| * (2 * (Fintype.card (GraphArc D) : ℝ)) * N := by ring
        have htot_abs : |δ⁻¹ * localArcCost D c i u + αk i * negDiv D u i +
            (∑ e : GraphArc D, sk i e * u e)| ≤ L * N := by
          have htri := abs_add_le
            (δ⁻¹ * localArcCost D c i u + (∑ e : GraphArc D, sk i e * u e)) (αk i * negDiv D u i)
          rw [show δ⁻¹ * localArcCost D c i u + αk i * negDiv D u i +
              (∑ e : GraphArc D, sk i e * u e) =
            (δ⁻¹ * localArcCost D c i u + (∑ e : GraphArc D, sk i e * u e)) +
              αk i * negDiv D u i by ring]
          dsimp only [L]
          nlinarith [htri, h1_abs, h2_abs]
        exact (abs_le.mp htot_abs).1
      have hsq1 : 0 ≤ (1 / 2 : ℝ) * (negDiv D u i - netDemand ρ0 ρInf i) ^ 2 := by positivity
      have hsq2 : 0 ≤ (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
          (u e - (πk i e + πk j e) / 2) ^ 2 :=
        mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp only [f, localPrimalSubprobObj, σ]
      linarith
    have hnorm_le_R : ∀ u : GraphArc D → ℝ, f u ≤ M → ∀ e : GraphArc D, |u e| ≤ R := by
      intro u hfu e
      let N : ℝ := Real.sqrt (∑ e' : GraphArc D, (u e') ^ 2)
      have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
      have hN_sq : N ^ 2 = ∑ e' : GraphArc D, (u e') ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hquad : σ * N ^ 2 - L * N ≤ max 0 M := by
        have hlb : σ * N ^ 2 - L * N ≤ f u := by
          simpa [N, hN_sq] using hquad_lb u
        exact hlb.trans (hfu.trans (le_max_right 0 M))
      have hN_le : N ≤ R := by
        by_contra hgt
        push Not at hgt
        have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
        have hdisc_nn : 0 ≤ L ^ 2 + 4 * σ * max 0 M := by positivity
        have hroot_ge : (L + Real.sqrt (L ^ 2 + 4 * σ * max 0 M)) / (2 * σ) < N := by
          dsimp only [R] at hgt; linarith
        have hmul : L + Real.sqrt (L ^ 2 + 4 * σ * max 0 M) < 2 * σ * N := by
          have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * σ)).mp hroot_ge
          linarith
        have hsq_ineq : (Real.sqrt (L ^ 2 + 4 * σ * max 0 M)) ^ 2 < (2 * σ * N - L) ^ 2 := by
          have hnonneg : 0 ≤ Real.sqrt (L ^ 2 + 4 * σ * max 0 M) := Real.sqrt_nonneg _
          nlinarith
        rw [Real.sq_sqrt hdisc_nn] at hsq_ineq
        nlinarith [hquad, hσ]
      have hu_le_N : |u e| ≤ N := by
        have h1 : (u e) ^ 2 ≤ ∑ e' : GraphArc D, (u e') ^ 2 :=
          Finset.single_le_sum (f := fun e' : GraphArc D ↦ (u e') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
        simpa [N, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
      exact hu_le_N.trans hN_le
    have hπ₀_S : π₀ ∈ S := by
      refine ⟨hπ₀.1, fun e _ ↦ ⟨hπ₀_nn e, ?_⟩⟩
      simpa [abs_of_nonneg (hπ₀_nn e)] using hnorm_le_R π₀ le_rfl e
    obtain ⟨uStar, huStar_S, huStar_min⟩ := hS_comp.exists_isMinOn ⟨π₀, hπ₀_S⟩
      (Continuous.continuousOn
        (continuous_localPrimalSubprobObj D c ρ0 ρInf γ δ αk sk πk i))
    refine ⟨uStar, huStar_S.1, fun u hu ↦ ?_⟩
    have hu_nn : ∀ e : GraphArc D, 0 ≤ u e := inNonnegBox_iff.mp hu
    by_cases hfu : f u ≤ M
    · refine huStar_min ⟨hu, fun e _ ↦ ⟨hu_nn e, ?_⟩⟩
      simpa [abs_of_nonneg (hu_nn e)] using hnorm_le_R u hfu e
    · push Not at hfu
      exact (huStar_min hπ₀_S).trans hfu.le
  exact exists_isDistributedADMMSeq_of_step D ρ0 ρInf InNonnegBox
    (localPrimalSubprobObj D c ρ0 ρInf γ δ) hex_step

end DistributedAlgorithm

/-! ### 2. Two-Block ADMM Reformulation (Eqs. `(9)`–`(19)`) -/

section TwoBlockReformulation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical orientation of undirected neighbor pairs $\{i, j\}$ ($i \ne j$,
$(i, j) \in \mathcal{A}$ or $(j, i) \in \mathcal{A}$) indexing the consensus auxiliary variables
$\boldsymbol{z}^{ij}$ in Eq. `(9)`. -/
@[ext]
structure UndirArc (D : Digraph V) where
  /-- First endpoint $i$ of the canonical undirected pair $\{i, j\}$. -/
  fst : V
  /-- Second endpoint $j$ of the canonical undirected pair $\{i, j\}$. -/
  snd : V
  /-- Canonical vertex-ordering witness `Fintype.equivFin V fst < Fintype.equivFin V snd`. -/
  lt : Fintype.equivFin V fst < Fintype.equivFin V snd
  /-- Symmetric adjacency proof `D.Adj fst snd ∨ D.Adj snd fst`. -/
  adj : D.Adj fst snd ∨ D.Adj snd fst

/-- Decidable equality on canonical undirected neighbor pairs `UndirArc D`. -/
instance instDecidableEqUndirArc (D : Digraph V) : DecidableEq (UndirArc D) :=
  fun a b ↦
    if h1 : a.fst = b.fst then
      if h2 : a.snd = b.snd then
        isTrue (UndirArc.ext h1 h2)
      else isFalse (fun h ↦ h2 (congrArg UndirArc.snd h))
    else isFalse (fun h ↦ h1 (congrArg UndirArc.fst h))

/-- Scoped `Fintype` instance on canonical undirected neighbor pairs `UndirArc D`. -/
noncomputable scoped instance instFintypeUndirArc (D : Digraph V) : Fintype (UndirArc D) := by
  classical
  exact Fintype.ofEquiv
    {p : V × V //
      Fintype.equivFin V p.1 < Fintype.equivFin V p.2 ∧ (D.Adj p.1 p.2 ∨ D.Adj p.2 p.1)}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt, p.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

open scoped Papers.arxiv_2410_05509

/-- Splitting a sum over $j \in N^+(i) \cup N^-(i)$ into outgoing and incoming incidences of
`UndirArc D` on any loopless digraph (`Std.Irrefl D.Adj`). -/
theorem sum_undirNeighbors_eq (D : Digraph V) [DecidableRel D.Adj] [Std.Irrefl D.Adj]
    (i : V) (f : V → ℝ) :
    ∑ j ∈ undirNeighbors D i, f j =
      (∑ p : UndirArc D, if p.fst = i then f p.snd else 0) +
        (∑ p : UndirArc D, if p.snd = i then f p.fst else 0) := by
  classical
  let eV := Fintype.equivFin V
  have hdisj : Disjoint
      ((undirNeighbors D i).filter (fun j ↦ eV i < eV j))
      ((undirNeighbors D i).filter (fun j ↦ eV j < eV i)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact lt_asymm h1 h2
  have hunion : undirNeighbors D i =
      ((undirNeighbors D i).filter (fun j ↦ eV i < eV j)) ∪
        ((undirNeighbors D i).filter (fun j ↦ eV j < eV i)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      have hne : i ≠ j := by
        rintro rfl
        rcases (mem_undirNeighbors_iff D).mp hj with h | h <;> exact irrefl i h
      rcases lt_trichotomy (eV i) (eV j) with hlt | heq | hgt
      · exact Or.inl ⟨hj, hlt⟩
      · exact False.elim (hne (eV.injective heq))
      · exact Or.inr ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have h1 : (∑ p : UndirArc D, if p.fst = i then f p.snd else 0) =
      ∑ j ∈ (undirNeighbors D i).filter (fun j ↦ eV i < eV j), f j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.snd) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp_eq⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_filter, mem_undirNeighbors_iff]
      exact ⟨hp_eq ▸ p.adj, hp_eq ▸ p.lt⟩
    · intro p₁ hp₁ p₂ hp₂ h12
      obtain ⟨_, hp₁_eq⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hp₂_eq⟩ := Finset.mem_filter.mp hp₂
      exact UndirArc.ext (hp₁_eq.trans hp₂_eq.symm) h12
    · intro j hj
      rw [Finset.mem_filter, mem_undirNeighbors_iff] at hj
      refine ⟨⟨i, j, hj.2, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro _ _; rfl
  have h2 : (∑ p : UndirArc D, if p.snd = i then f p.fst else 0) =
      ∑ j ∈ (undirNeighbors D i).filter (fun j ↦ eV j < eV i), f j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.fst) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp_eq⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_filter, mem_undirNeighbors_iff]
      exact ⟨Or.symm (hp_eq ▸ p.adj), hp_eq ▸ p.lt⟩
    · intro p₁ hp₁ p₂ hp₂ h12
      obtain ⟨_, hp₁_eq⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hp₂_eq⟩ := Finset.mem_filter.mp hp₂
      exact UndirArc.ext h12 (hp₁_eq.trans hp₂_eq.symm)
    · intro j hj
      rw [Finset.mem_filter, mem_undirNeighbors_iff] at hj
      refine ⟨⟨j, i, hj.2, Or.symm hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro _ _; rfl
  rw [hunion, Finset.sum_union hdisj, h1, h2]

/-- First-block Euclidean carrier $E_1 = \mathbb{R}^{V \times \mathcal{A}}$ for local primal
variables $(\boldsymbol{\pi}^i)_{i \in V}$. -/
abbrev OTBlockOne (D : Digraph V) :=
  EuclideanSpace ℝ (V × GraphArc D)

/-- Second-block Euclidean carrier $E_2 = \mathbb{R}^{E_{\mathrm{undir}} \times \mathcal{A}}$ for
edge-consensus auxiliary variables $(\boldsymbol{z}^p)$. -/
abbrev OTBlockTwo (D : Digraph V) :=
  EuclideanSpace ℝ (UndirArc D × GraphArc D)

/-- Coupling Euclidean space $F = \mathbb{R}^{V \oplus
((E_{\mathrm{undir}} \times \mathcal{A}) \oplus (E_{\mathrm{undir}} \times \mathcal{A}))}$
carrying node divergence residuals and endpoint consensus residuals. -/
abbrev OTDualSpace (D : Digraph V) :=
  EuclideanSpace ℝ (V ⊕ ((UndirArc D × GraphArc D) ⊕ (UndirArc D × GraphArc D)))

/-- Continuous linear coupling map $B_1 : E_1 \to F$ sending $(\boldsymbol{\pi}^i)_{i \in V}$
to $(\mathrm{div}(\boldsymbol{\pi}^i)_i, (\boldsymbol{\pi}^{p_1})_p,
(\boldsymbol{\pi}^{p_2})_p)$. -/
noncomputable def otCouplingB₁ (D : Digraph V) [DecidableRel D.Adj] :
    OTBlockOne D →L[ℝ] OTDualSpace D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun r ↦
        match r with
        | Sum.inl i => negDiv D (fun e ↦ x.ofLp (i, e)) i
        | Sum.inr (Sum.inl pe) => x.ofLp (pe.1.fst, pe.2)
        | Sum.inr (Sum.inr pe) => x.ofLp (pe.1.snd, pe.2)
      map_add' := fun x y ↦ by
        ext r
        rcases r with i | (pe | pe)
        · exact negDiv_add D (fun e ↦ x.ofLp (i, e)) (fun e ↦ y.ofLp (i, e)) i
        · simp
        · simp
      map_smul' := fun c x ↦ by
        ext r
        rcases r with i | (pe | pe)
        · exact negDiv_smul D c (fun e ↦ x.ofLp (i, e)) i
        · simp
        · simp }

@[simp]
theorem otCouplingB₁_apply_inl (D : Digraph V) [DecidableRel D.Adj]
    (x : OTBlockOne D) (i : V) :
    (otCouplingB₁ D x).ofLp (Sum.inl i) = negDiv D (fun e ↦ x.ofLp (i, e)) i := by
  delta otCouplingB₁; rfl

@[simp]
theorem otCouplingB₁_apply_inr_inl (D : Digraph V) [DecidableRel D.Adj]
    (x : OTBlockOne D) (pe : UndirArc D × GraphArc D) :
    (otCouplingB₁ D x).ofLp (Sum.inr (Sum.inl pe)) = x.ofLp (pe.1.fst, pe.2) := by
  delta otCouplingB₁; rfl

@[simp]
theorem otCouplingB₁_apply_inr_inr (D : Digraph V) [DecidableRel D.Adj]
    (x : OTBlockOne D) (pe : UndirArc D × GraphArc D) :
    (otCouplingB₁ D x).ofLp (Sum.inr (Sum.inr pe)) = x.ofLp (pe.1.snd, pe.2) := by
  delta otCouplingB₁; rfl

/-- Continuous linear coupling map $B_2 : E_2 \to F$ sending $(\boldsymbol{z}^p)$ to
$(0, (-\boldsymbol{z}^p)_p, (-\boldsymbol{z}^p)_p)$. -/
noncomputable def otCouplingB₂ (D : Digraph V) [DecidableRel D.Adj] :
    OTBlockTwo D →L[ℝ] OTDualSpace D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun r ↦
        match r with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl pe) => -z.ofLp pe
        | Sum.inr (Sum.inr pe) => -z.ofLp pe
      map_add' := fun z₁ z₂ ↦ by
        ext r
        rcases r with _ | (pe | pe)
        · simp
        · simp only [PiLp.add_apply]; ring
        · simp only [PiLp.add_apply]; ring
      map_smul' := fun c z ↦ by
        ext r
        rcases r with _ | (pe | pe) <;> simp }

omit [DecidableEq V] in
@[simp]
theorem otCouplingB₂_apply_inl (D : Digraph V) [DecidableRel D.Adj]
    (z : OTBlockTwo D) (i : V) :
    (otCouplingB₂ D z).ofLp (Sum.inl i) = 0 := by delta otCouplingB₂; rfl

omit [DecidableEq V] in
@[simp]
theorem otCouplingB₂_apply_inr_inl (D : Digraph V) [DecidableRel D.Adj]
    (z : OTBlockTwo D) (pe : UndirArc D × GraphArc D) :
    (otCouplingB₂ D z).ofLp (Sum.inr (Sum.inl pe)) = -z.ofLp pe := by
  delta otCouplingB₂; rfl

omit [DecidableEq V] in
@[simp]
theorem otCouplingB₂_apply_inr_inr (D : Digraph V) [DecidableRel D.Adj]
    (z : OTBlockTwo D) (pe : UndirArc D × GraphArc D) :
    (otCouplingB₂ D z).ofLp (Sum.inr (Sum.inr pe)) = -z.ofLp pe := by
  delta otCouplingB₂; rfl

/-- Right-hand side vector $b = (\boldsymbol{\rho}^0 - \boldsymbol{\rho}^\infty, 0, 0) \in F$
of the linear coupling constraint $B_1 \boldsymbol{\pi} + B_2 \boldsymbol{z} = b$. -/
noncomputable def otCouplingRhs (D : Digraph V) (ρ0 ρInf : V → ℝ) :
    OTDualSpace D :=
  WithLp.toLp 2 fun r ↦
    match r with
    | Sum.inl i => netDemand ρ0 ρInf i
    | Sum.inr _ => 0

omit [DecidableEq V] in
@[simp]
theorem otCouplingRhs_apply_inl (D : Digraph V)
    (ρ0 ρInf : V → ℝ) (i : V) :
    (otCouplingRhs D ρ0 ρInf).ofLp (Sum.inl i) = netDemand ρ0 ρInf i := by
  delta otCouplingRhs; rfl

omit [DecidableEq V] in
@[simp]
theorem otCouplingRhs_apply_inr (D : Digraph V)
    (ρ0 ρInf : V → ℝ) (r : (UndirArc D × GraphArc D) ⊕ (UndirArc D × GraphArc D)) :
    (otCouplingRhs D ρ0 ρInf).ofLp (Sum.inr r) = 0 := by
  delta otCouplingRhs; rfl

/-- Convert a local primal family $(\boldsymbol{\pi}^i)_{i \in V}$ into `OTBlockOne D`. -/
noncomputable def toOTBlockOne {D : Digraph V}
    (π : V → GraphArc D → ℝ) : OTBlockOne D :=
  WithLp.toLp 2 fun ie : V × GraphArc D ↦ π ie.1 ie.2

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem toOTBlockOne_apply {D : Digraph V}
    (π : V → GraphArc D → ℝ) (ie : V × GraphArc D) :
    (toOTBlockOne π).ofLp ie = π ie.1 ie.2 := by delta toOTBlockOne; rfl

/-- Convert an `OTBlockOne D` vector back to a local primal family
$(\boldsymbol{\pi}^i)_{i \in V}$. -/
def ofOTBlockOne {D : Digraph V}
    (x : OTBlockOne D) : V → GraphArc D → ℝ :=
  fun i e ↦ x.ofLp (i, e)

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem ofOTBlockOne_apply {D : Digraph V}
    (x : OTBlockOne D) (i : V) (e : GraphArc D) :
    ofOTBlockOne x i e = x.ofLp (i, e) := by
  delta ofOTBlockOne
  exact (rfl : x.ofLp (i, e) = _)

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem ofOTBlockOne_toOTBlockOne {D : Digraph V}
    (π : V → GraphArc D → ℝ) : ofOTBlockOne (toOTBlockOne π) = π := by
  delta ofOTBlockOne toOTBlockOne; rfl

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem toOTBlockOne_ofOTBlockOne {D : Digraph V}
    (x : OTBlockOne D) : toOTBlockOne (ofOTBlockOne x) = x := by
  delta toOTBlockOne ofOTBlockOne; rfl

omit [DecidableEq V] in
private lemma inner_otDualSpace {D : Digraph V} [DecidableRel D.Adj]
    (u v : OTDualSpace D) :
    ⟪u, v⟫_ℝ =
      (∑ i : V, u.ofLp (Sum.inl i) * v.ofLp (Sum.inl i)) +
        (∑ p : UndirArc D, ∑ e : GraphArc D,
          u.ofLp (Sum.inr (Sum.inl (p, e))) * v.ofLp (Sum.inr (Sum.inl (p, e)))) +
        (∑ p : UndirArc D, ∑ e : GraphArc D,
          u.ofLp (Sum.inr (Sum.inr (p, e))) * v.ofLp (Sum.inr (Sum.inr (p, e)))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Fintype.sum_prod_type, mul_comm]
  ring

omit [DecidableEq V] in
private lemma norm_sq_otDualSpace {D : Digraph V} [DecidableRel D.Adj]
    (u : OTDualSpace D) :
    ‖u‖ ^ 2 =
      (∑ i : V, (u.ofLp (Sum.inl i)) ^ 2) +
        (∑ p : UndirArc D, ∑ e : GraphArc D, (u.ofLp (Sum.inr (Sum.inl (p, e)))) ^ 2) +
        (∑ p : UndirArc D, ∑ e : GraphArc D, (u.ofLp (Sum.inr (Sum.inr (p, e)))) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_otDualSpace]
  simp only [sq]

private lemma twoBlockADMM_of_local_steps {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] (f : V → (GraphArc D → ℝ) → ℝ) {ρ0 ρInf : V → ℝ} {γ δ : ℝ} (hδ : 0 < δ)
    {Ω₁ : Set (OTBlockOne D)}
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hs0 : s 0 = 0)
    (hstep : ∀ k : ℕ,
      toOTBlockOne (π (k + 1)) ∈ Ω₁ ∧
      (∀ u ∈ Ω₁, ∀ i : V,
        localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i) ≤
          localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (ofOTBlockOne u i)) ∧
      (∀ i : V, α (k + 1) i = α k i + (negDiv D (π (k + 1) i) i - netDemand ρ0 ρInf i)) ∧
      (∀ i : V, ∀ e : GraphArc D,
        s (k + 1) i e =
          s k i e + (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (k + 1) i e - π (k + 1) j e))) :
    ∃ (z : ℕ → OTBlockTwo D) (lam : ℕ → OTDualSpace D),
      (∀ k : ℕ, ∀ i : V, (lam k).ofLp (Sum.inl i) = δ * α k i) ∧
      (∀ k : ℕ, ∀ i : V, ∀ e : GraphArc D,
        δ * s k i e =
          (∑ p : UndirArc D, if p.fst = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0) +
            (∑ p : UndirArc D, if p.snd = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)) ∧
      IsTwoBlockADMMSeq
        Ω₁ Set.univ
        (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
        (fun k ↦ toOTBlockOne (π k)) z lam := by
  let z : ℕ → OTBlockTwo D := fun k ↦
    WithLp.toLp 2 fun pe : UndirArc D × GraphArc D ↦
      (1 / 2 : ℝ) * (π k pe.1.fst pe.2 + π k pe.1.snd pe.2)
  let β : ℕ → UndirArc D → GraphArc D → ℝ :=
    Nat.rec 0 fun k βk p e ↦ βk p e + (δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e)
  let θ : ℕ → UndirArc D → GraphArc D → ℝ :=
    Nat.rec 0 fun k θk p e ↦ θk p e - (δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e)
  let lam : ℕ → OTDualSpace D := fun k ↦
    WithLp.toLp 2 fun r ↦
      match r with
      | Sum.inl i => δ * α k i
      | Sum.inr (Sum.inl pe) => β k pe.1 pe.2
      | Sum.inr (Sum.inr pe) => θ k pe.1 pe.2
  have hβθ : ∀ k : ℕ, ∀ p : UndirArc D, ∀ e : GraphArc D, β k p e + θ k p e = 0 := by
    intro k
    induction k with
    | zero => intro p e; simp [β, θ]
    | succ k ih =>
      intro p e
      dsimp only [β, θ]
      linarith [ih p e]
  have hs_rel : ∀ k : ℕ, ∀ i : V, ∀ e : GraphArc D,
      δ * s k i e =
        (∑ p : UndirArc D, if p.fst = i then β k p e else 0) +
          (∑ p : UndirArc D, if p.snd = i then θ k p e else 0) := by
    intro k
    induction k with
    | zero => intro i e; simp [hs0, β, θ]
    | succ k ih =>
      intro i e
      obtain ⟨_, _, _, hs_succ⟩ := hstep k
      rw [hs_succ i e, mul_add]
      have hsum_nb : δ * ((1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i,
            (π (k + 1) i e - π (k + 1) j e)) =
          (∑ p : UndirArc D, if p.fst = i then
              (δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e) else 0) +
            (∑ p : UndirArc D, if p.snd = i then
              -((δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e)) else 0) := by
        rw [sum_undirNeighbors_eq D i (fun j ↦ π (k + 1) i e - π (k + 1) j e)]
        have ha : (δ / 2) * (∑ p : UndirArc D, if p.fst = i then
              (π (k + 1) i e - π (k + 1) p.snd e) else 0) =
            ∑ p : UndirArc D, if p.fst = i then
              (δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with hp <;> [rw [hp]; simp]
        have hb : (δ / 2) * (∑ p : UndirArc D, if p.snd = i then
              (π (k + 1) i e - π (k + 1) p.fst e) else 0) =
            ∑ p : UndirArc D, if p.snd = i then
              -((δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e)) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with hp
          · rw [hp]; ring
          · simp
        linarith
      have hsum_θ :
          (∑ p : UndirArc D, if p.snd = i then
            θ k p e - (δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e) else 0) =
          (∑ p : UndirArc D, if p.snd = i then θ k p e else 0) +
            (∑ p : UndirArc D, if p.snd = i then
              -((δ / 2) * (π (k + 1) p.fst e - π (k + 1) p.snd e)) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      simp only [β, θ, ite_add_zero, Finset.sum_add_distrib, hsum_θ]
      linarith [ih i e, hsum_nb]
  refine ⟨z, lam, fun _ _ ↦ rfl, hs_rel, isTwoBlockADMMSeq_iff.mpr fun k ↦ ?_⟩
  obtain ⟨hbox_k1, hmin_k1, hα_k1, _⟩ := hstep k
  refine ⟨hbox_k1, fun u hu ↦ ?_, trivial, fun v _ ↦ ?_, ?_⟩
  · have hlin_split : ∀ (x : V → GraphArc D → ℝ),
        twoBlockAugLagrangian
          (fun w : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne w))
          (fun _ : OTBlockTwo D ↦ 0)
          (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
          (toOTBlockOne x) (z k) (lam k) -
        δ * ∑ i : V, localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (x i) =
        -(δ * ∑ i : V, α k i * netDemand ρ0 ρInf i) := by
      intro x
      simp only [twoBlockAugLagrangian_apply, inner_otDualSpace, norm_sq_otDualSpace,
        PiLp.add_apply, PiLp.sub_apply, otCouplingB₁_apply_inl, otCouplingB₁_apply_inr_inl,
        otCouplingB₁_apply_inr_inr, otCouplingB₂_apply_inl, otCouplingB₂_apply_inr_inl,
        otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inl, otCouplingRhs_apply_inr,
        toOTBlockOne_apply, add_zero, sub_zero, ofOTBlockOne_toOTBlockOne,
        regConsensusObj_def, localConsensusSubprobObj, lam, z]
      have hsx : ∑ i : V, ∑ e : GraphArc D, (δ * s k i e) * x i e =
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            β k p e * (x p.fst e + -(1 / 2 * (π k p.fst e + π k p.snd e)))) +
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            θ k p e * (x p.snd e + -(1 / 2 * (π k p.fst e + π k p.snd e)))) := by
        have hstep_sum : ∑ i : V, ∑ e : GraphArc D, (δ * s k i e) * x i e =
            (∑ p : UndirArc D, ∑ e : GraphArc D, β k p e * x p.fst e) +
              (∑ p : UndirArc D, ∑ e : GraphArc D, θ k p e * x p.snd e) := by
          simp_rw [hs_rel k]
          have h1 : (∑ i : V, ∑ e : GraphArc D,
              ((∑ p : UndirArc D, if p.fst = i then β k p e else 0) +
                (∑ p : UndirArc D, if p.snd = i then θ k p e else 0)) * x i e) =
              (∑ p : UndirArc D, ∑ e : GraphArc D, ∑ i : V,
                if p.fst = i then β k p e * x i e else 0) +
              (∑ p : UndirArc D, ∑ e : GraphArc D, ∑ i : V,
                if p.snd = i then θ k p e * x i e else 0) := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
            exact congrArg₂ (· + ·)
              ((Finset.sum_comm).trans
                ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))
              ((Finset.sum_comm).trans
                ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))
          rw [h1]
          have ha : (∑ p : UndirArc D, ∑ e : GraphArc D, ∑ i : V,
                if p.fst = i then β k p e * x i e else 0) =
              ∑ p : UndirArc D, ∑ e : GraphArc D, β k p e * x p.fst e :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ by
              rw [Finset.sum_ite_eq]; simp
          have hb : (∑ p : UndirArc D, ∑ e : GraphArc D, ∑ i : V,
                if p.snd = i then θ k p e * x i e else 0) =
              ∑ p : UndirArc D, ∑ e : GraphArc D, θ k p e * x p.snd e :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ by
              rw [Finset.sum_ite_eq]; simp
          exact congrArg₂ (· + ·) ha hb
        rw [hstep_sum]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        have hθ : θ k p e = -β k p e := by linarith [hβθ k p e]
        rw [hθ]; ring
      have hnbx : ∑ i : V, ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
            (x i e - (π k i e + π k j e) / 2) ^ 2 =
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            (x p.fst e + -(1 / 2 * (π k p.fst e + π k p.snd e))) ^ 2) +
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            (x p.snd e + -(1 / 2 * (π k p.fst e + π k p.snd e))) ^ 2) := by
        have h1 : ∀ i : V, ∑ j ∈ undirNeighbors D i, ∑ e : GraphArc D,
              (x i e - (π k i e + π k j e) / 2) ^ 2 =
            (∑ p : UndirArc D, if p.fst = i then ∑ e : GraphArc D,
              (x p.fst e + -(1 / 2 * (π k p.fst e + π k p.snd e))) ^ 2 else 0) +
            (∑ p : UndirArc D, if p.snd = i then ∑ e : GraphArc D,
              (x p.snd e + -(1 / 2 * (π k p.fst e + π k p.snd e))) ^ 2 else 0) := by
          intro i
          rw [sum_undirNeighbors_eq D i]
          congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_
          · split_ifs with hp
            · rw [hp]; exact Finset.sum_congr rfl fun e _ ↦ by ring
            · rfl
          · split_ifs with hp
            · rw [hp]; exact Finset.sum_congr rfl fun e _ ↦ by ring
            · rfl
        simp_rw [h1, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          ((Finset.sum_comm).trans (Finset.sum_congr rfl fun p _ ↦ by simp))
          ((Finset.sum_comm).trans (Finset.sum_congr rfl fun p _ ↦ by simp))
      rw [add_assoc (∑ i : V, δ * α k i * _), ← hsx,
        add_assoc (∑ i : V, (negDiv D (fun e ↦ x i e) i - netDemand ρ0 ρInf i) ^ 2), ← hnbx,
        mul_add (δ / 2), Finset.mul_sum (a := δ / 2), Finset.mul_sum (a := δ / 2),
        Finset.mul_sum (a := δ), Finset.mul_sum (a := δ)]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs_inner : δ * (∑ e : GraphArc D, s k i e * x i e) =
          ∑ e : GraphArc D, (δ * s k i e) * x i e := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [mul_add]; rw [← hs_inner]; field_simp [hδ.ne']; ring
    have hw_u := hlin_split (ofOTBlockOne u)
    rw [toOTBlockOne_ofOTBlockOne] at hw_u
    have hw_π := hlin_split (π (k + 1))
    have hdiff_nn : 0 ≤ δ * ∑ i : V,
        (localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (ofOTBlockOne u i) -
          localConsensusSubprobObj D f ρ0 ρInf γ δ (α k) (s k) (π k) i (π (k + 1) i)) :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hmin_k1 u hu i))
    rw [Finset.sum_sub_distrib, mul_sub] at hdiff_nn
    linarith
  · simp only [twoBlockAugLagrangian_apply, inner_otDualSpace, norm_sq_otDualSpace,
      PiLp.add_apply, PiLp.sub_apply, otCouplingB₁_apply_inl, otCouplingB₁_apply_inr_inl,
      otCouplingB₁_apply_inr_inr, otCouplingB₂_apply_inl, otCouplingB₂_apply_inr_inl,
      otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inl, otCouplingRhs_apply_inr,
      toOTBlockOne_apply, add_zero, sub_zero, lam, z]
    have hz_diff : (∑ p : UndirArc D, ∑ e : GraphArc D,
          β k p e * (π (k + 1) p.fst e + -v.ofLp (p, e))) +
        (∑ p : UndirArc D, ∑ e : GraphArc D,
          θ k p e * (π (k + 1) p.snd e + -v.ofLp (p, e))) +
        (δ / 2) * ((∑ p : UndirArc D, ∑ e : GraphArc D,
            (π (k + 1) p.fst e + -v.ofLp (p, e)) ^ 2) +
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            (π (k + 1) p.snd e + -v.ofLp (p, e)) ^ 2)) -
        ((∑ p : UndirArc D, ∑ e : GraphArc D,
            β k p e *
              (π (k + 1) p.fst e + -(1 / 2 * (π (k + 1) p.fst e + π (k + 1) p.snd e)))) +
          (∑ p : UndirArc D, ∑ e : GraphArc D,
            θ k p e *
              (π (k + 1) p.snd e + -(1 / 2 * (π (k + 1) p.fst e + π (k + 1) p.snd e)))) +
          (δ / 2) * ((∑ p : UndirArc D, ∑ e : GraphArc D,
              (π (k + 1) p.fst e + -(1 / 2 * (π (k + 1) p.fst e + π (k + 1) p.snd e))) ^ 2) +
            (∑ p : UndirArc D, ∑ e : GraphArc D,
              (π (k + 1) p.snd e + -(1 / 2 * (π (k + 1) p.fst e + π (k + 1) p.snd e))) ^ 2))) =
        δ * ∑ p : UndirArc D, ∑ e : GraphArc D,
          (v.ofLp (p, e) - (1 / 2) * (π (k + 1) p.fst e + π (k + 1) p.snd e)) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show θ k p e = -β k p e by linarith [hβθ k p e]]; ring
    have hz_nn : 0 ≤ δ * ∑ p : UndirArc D, ∑ e : GraphArc D,
        (v.ofLp (p, e) - (1 / 2) * (π (k + 1) p.fst e + π (k + 1) p.snd e)) ^ 2 :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  · ext r
    rcases r with i | (pe | pe)
    · simp only [lam, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        otCouplingB₁_apply_inl, otCouplingB₂_apply_inl, otCouplingRhs_apply_inl,
        toOTBlockOne_apply, add_zero, hα_k1 i]; ring
    · simp only [lam, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, β, z,
        otCouplingB₁_apply_inr_inl, otCouplingB₂_apply_inr_inl, otCouplingRhs_apply_inr,
        toOTBlockOne_apply, sub_zero]; ring
    · simp only [lam, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, θ, z,
        otCouplingB₁_apply_inr_inr, otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inr,
        toOTBlockOne_apply, sub_zero]; ring

private lemma regDecentralizedObj_eq_regConsensusObj {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (γ : ℝ) :
    regDecentralizedObj D c γ = regConsensusObj D (localArcCost D c) γ := by
  ext π
  rw [regDecentralizedObj_def, regConsensusObj_def]

/-- Exact equivalence between the capacitated distributed ADMM sequence `(π, α, s)` of
Eqs. `(7a)`–`(7c)` and `IsTwoBlockADMMSeq` on
`(OTBlockOne D, OTBlockTwo D, OTDualSpace D)`. -/
theorem toTwoBlockADMMSeq_of_isDistributedOTADMMSeq {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ δ : ℝ} (hδ : 0 < δ)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    ∃ (z : ℕ → OTBlockTwo D) (lam : ℕ → OTDualSpace D),
      (∀ k : ℕ, ∀ i : V, (lam k).ofLp (Sum.inl i) = δ * α k i) ∧
      (∀ k : ℕ, ∀ i : V, ∀ e : GraphArc D,
        δ * s k i e =
          (∑ p : UndirArc D, if p.fst = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0) +
            (∑ p : UndirArc D, if p.snd = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)) ∧
      IsTwoBlockADMMSeq
        {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
        (fun k ↦ toOTBlockOne (π k)) z lam := by
  rw [regDecentralizedObj_eq_regConsensusObj]
  exact twoBlockADMM_of_local_steps (localArcCost D c) hδ hSeq.2.2.1 fun k ↦
    ⟨(hSeq.2.2.2 k).1, fun u hu i ↦ (hSeq.2.2.2 k).2.1 i (ofOTBlockOne u i) (hu i),
      (hSeq.2.2.2 k).2.2.1, (hSeq.2.2.2 k).2.2.2⟩

/-- Exact equivalence between the uncapacitated distributed ADMM sequence `(π, α, s)` and
`IsTwoBlockADMMSeq` (`Remark 3.4`). -/
theorem toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ}
    {γ δ : ℝ} (hδ : 0 < δ)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeqUncap D c ρ0 ρInf γ δ π α s) :
    ∃ (z : ℕ → OTBlockTwo D) (lam : ℕ → OTDualSpace D),
      (∀ k : ℕ, ∀ i : V, (lam k).ofLp (Sum.inl i) = δ * α k i) ∧
      (∀ k : ℕ, ∀ i : V, ∀ e : GraphArc D,
        δ * s k i e =
          (∑ p : UndirArc D, if p.fst = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0) +
            (∑ p : UndirArc D, if p.snd = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)) ∧
      IsTwoBlockADMMSeq
        {x : OTBlockOne D | ∀ i : V, InNonnegBox (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
        (fun k ↦ toOTBlockOne (π k)) z lam := by
  rw [regDecentralizedObj_eq_regConsensusObj]
  exact twoBlockADMM_of_local_steps (localArcCost D c) hδ hSeq.2.2.1 fun k ↦
    ⟨(hSeq.2.2.2 k).1, fun u hu i ↦ (hSeq.2.2.2 k).2.1 i (ofOTBlockOne u i) (hu i),
      (hSeq.2.2.2 k).2.2.1, (hSeq.2.2.2 k).2.2.2⟩

/-- Exact equivalence between a distributed consensus ADMM sequence for general local objectives
$f_i$ (`Remark 3.5`) and `IsTwoBlockADMMSeq`. -/
theorem toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] (f : V → (GraphArc D → ℝ) → ℝ) {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} {γ δ : ℝ} (hδ : 0 < δ)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedConsensusADMMSeq D f ρ0 ρInf πCap γ δ π α s) :
    ∃ (z : ℕ → OTBlockTwo D) (lam : ℕ → OTDualSpace D),
      (∀ k : ℕ, ∀ i : V, (lam k).ofLp (Sum.inl i) = δ * α k i) ∧
      (∀ k : ℕ, ∀ i : V, ∀ e : GraphArc D,
        δ * s k i e =
          (∑ p : UndirArc D, if p.fst = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0) +
            (∑ p : UndirArc D, if p.snd = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)) ∧
      IsTwoBlockADMMSeq
        {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
        (fun k ↦ toOTBlockOne (π k)) z lam :=
  twoBlockADMM_of_local_steps f hδ hSeq.2.2.1 fun k ↦
    ⟨(hSeq.2.2.2 k).1, fun u hu i ↦ (hSeq.2.2.2 k).2.1 i (ofOTBlockOne u i) (hu i),
      (hSeq.2.2.2 k).2.2.1, (hSeq.2.2.2 k).2.2.2⟩

omit [DecidableEq V] in
private lemma convexOn_regConsensusObj_blockOne {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [regConsensusObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have harg : ofOTBlockOne (a • x + b • y) i = a • ofOTBlockOne x i + b • ofOTBlockOne y i := by
    ext e
    simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply]
  have hfi : f i (ofOTBlockOne (a • x + b • y) i) ≤
      a * f i (ofOTBlockOne x i) + b * f i (ofOTBlockOne y i) := by
    rw [harg]
    simpa only [smul_eq_mul] using
      (hf i).2 (mem_univ (ofOTBlockOne x i)) (mem_univ (ofOTBlockOne y i)) ha hb hab
  have hquad_le : (γ / 2) * ∑ e : GraphArc D, (ofOTBlockOne (a • x + b • y) i e) ^ 2 ≤
      a * ((γ / 2) * ∑ e : GraphArc D, (ofOTBlockOne x i e) ^ 2) +
        b * ((γ / 2) * ∑ e : GraphArc D, (ofOTBlockOne y i e) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : 0 ≤ a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by positivity
    have hab_id : a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
        (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 =
        a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
      calc a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
            (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2
          = (a + b) * (a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2) -
              (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by ring
    nlinarith [hγ, hsq, hab_id]
  simp only [← Finset.mul_sum]
  linarith

private lemma convexOn_localArcCost {D : Digraph V} [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (i : V) : ConvexOn ℝ Set.univ (localArcCost D c i) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [localArcCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs <;> nlinarith

private lemma mem_decentralizedOTFeasible_of_coupling_eq {D : Digraph V} [DecidableRel D.Adj]
    {ρ0 ρInf : V → ℝ} {y₁ : OTBlockOne D} {y₂ : OTBlockTwo D}
    (heq : otCouplingB₁ D y₁ + otCouplingB₂ D y₂ = otCouplingRhs D ρ0 ρInf) :
    (∀ i : V, negDiv D (ofOTBlockOne y₁ i) i = netDemand ρ0 ρInf i) ∧
      (∀ i j : V, D.Adj i j → ofOTBlockOne y₁ i = ofOTBlockOne y₁ j) := by
  refine ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩
  · have hi := congrFun (congrArg WithLp.ofLp heq) (Sum.inl i)
    simp only [PiLp.add_apply, otCouplingB₁_apply_inl, otCouplingB₂_apply_inl,
      otCouplingRhs_apply_inl, add_zero] at hi
    exact hi
  · by_cases hij_eq : i = j
    · subst hij_eq; rfl
    · let eV := Fintype.equivFin V
      have hpair (p : UndirArc D) : ofOTBlockOne y₁ p.fst = ofOTBlockOne y₁ p.snd := by
        ext e
        have h1 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inl (p, e)))
        have h2 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inr (p, e)))
        simp only [PiLp.add_apply, otCouplingB₁_apply_inr_inl, otCouplingB₁_apply_inr_inr,
          otCouplingB₂_apply_inr_inl, otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inr]
          at h1 h2
        change ofOTBlockOne y₁ p.fst e + -y₂.ofLp (p, e) = 0 at h1
        change ofOTBlockOne y₁ p.snd e + -y₂.ofLp (p, e) = 0 at h2
        linarith
      rcases lt_or_gt_of_ne (fun h ↦ hij_eq (eV.injective h)) with hlt | hgt
      · exact hpair ⟨i, j, hlt, Or.inl hadj⟩
      · exact (hpair ⟨j, i, hgt, Or.inr hadj⟩).symm

private lemma saddlePoint_of_polyhedral_primal {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {Ω₁ : Set (OTBlockOne D)} {κ_ineq : Type*} [Finite κ_ineq]
    (A_ineq : Matrix κ_ineq (V × GraphArc D) ℝ) (b_ineq : κ_ineq → ℝ)
    (hΩ₁_iff : ∀ x : OTBlockOne D, x ∈ Ω₁ ↔ A_ineq *ᵥ x.ofLp ≤ b_ineq)
    {πStar : V → GraphArc D → ℝ} (hx₁_mem : toOTBlockOne πStar ∈ Ω₁)
    (hdivStar : ∀ i : V, negDiv D (πStar i) i = netDemand ρ0 ρInf i)
    (hadjStar : ∀ i j : V, D.Adj i j → πStar i = πStar j)
    (hminStar : ∀ x ∈ Ω₁,
      (∀ i : V, negDiv D (ofOTBlockOne x i) i = netDemand ρ0 ρInf i) →
      (∀ i j : V, D.Adj i j → ofOTBlockOne x i = ofOTBlockOne x j) →
      regConsensusObj D f γ πStar ≤ regConsensusObj D f γ (ofOTBlockOne x)) :
    ∃ (x₁Star : OTBlockOne D) (x₂Star : OTBlockTwo D) (lamStar : OTDualSpace D),
      IsTwoBlockSaddlePoint Ω₁ Set.univ
        (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
        x₁Star x₂Star lamStar := by
  classical
  let x₁Star : OTBlockOne D := toOTBlockOne πStar
  let x₂Star : OTBlockTwo D := WithLp.toLp 2 fun pe : UndirArc D × GraphArc D ↦ πStar pe.1.fst pe.2
  have hfeasStar : otCouplingB₁ D x₁Star + otCouplingB₂ D x₂Star = otCouplingRhs D ρ0 ρInf := by
    ext r
    rcases r with i | (pe | pe)
    · simp [x₁Star, hdivStar i]
    · simp [x₁Star, x₂Star]
    · have hadj : πStar pe.1.fst = πStar pe.1.snd := by
        rcases pe.1.adj with h12 | h21
        · exact hadjStar pe.1.fst pe.1.snd h12
        · exact (hadjStar pe.1.snd pe.1.fst h21).symm
      simp [x₁Star, x₂Star, hadj]
  let ι := (V × GraphArc D) ⊕ (UndirArc D × GraphArc D)
  let κ_eq := V ⊕ ((UndirArc D × GraphArc D) ⊕ (UndirArc D × GraphArc D))
  let toBlockOne : (ι → ℝ) → OTBlockOne D := fun z ↦ WithLp.toLp 2 fun ie ↦ z (Sum.inl ie)
  let toBlockTwo : (ι → ℝ) → OTBlockTwo D := fun z ↦ WithLp.toLp 2 fun pe ↦ z (Sum.inr pe)
  let F_obj : (ι → ℝ) → ℝ := fun z ↦ regConsensusObj D f γ (ofOTBlockOne (toBlockOne z))
  have hconv₁ := convexOn_regConsensusObj_blockOne f hf hγ
  have hF_conv : ConvexOn ℝ Set.univ F_obj := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : toBlockOne (a • z₁ + b • z₂) = a • toBlockOne z₁ + b • toBlockOne z₂ := by
      ext ie; simp [toBlockOne]
    change regConsensusObj D f γ (ofOTBlockOne (toBlockOne (a • z₁ + b • z₂))) ≤ _
    rw [hlin]
    exact hconv₁.2 (mem_univ _) (mem_univ _) ha hb hab
  let A_eq : Matrix κ_eq ι ℝ := Matrix.of fun r ↦
    match r with
    | Sum.inl i => fun col ↦
        match col with
        | Sum.inl ie =>
            if ie.1 = i then (if ie.2.src = i then 1 else 0) - (if ie.2.dst = i then 1 else 0)
            else 0
        | Sum.inr _ => 0
    | Sum.inr (Sum.inl pe) => fun col ↦
        match col with
        | Sum.inl ie => if ie = (pe.1.fst, pe.2) then 1 else 0
        | Sum.inr pe' => if pe' = pe then -1 else 0
    | Sum.inr (Sum.inr pe) => fun col ↦
        match col with
        | Sum.inl ie => if ie = (pe.1.snd, pe.2) then 1 else 0
        | Sum.inr pe' => if pe' = pe then -1 else 0
  let b_eq : κ_eq → ℝ := fun r ↦
    match r with
    | Sum.inl i => netDemand ρ0 ρInf i
    | Sum.inr _ => 0
  let A_in : Matrix κ_ineq ι ℝ := Matrix.of fun r col ↦
    match col with
    | Sum.inl ie => A_ineq r ie
    | Sum.inr _ => 0
  have hA_eq_apply : ∀ (z : ι → ℝ) (r : κ_eq),
      (A_eq *ᵥ z) r - b_eq r =
        (otCouplingB₁ D (toBlockOne z) + otCouplingB₂ D (toBlockTwo z) -
          otCouplingRhs D ρ0 ρInf).ofLp r := by
    intro z r
    rcases r with i | (pe | pe)
    · simp only [A_eq, b_eq, Matrix.mulVec, dotProduct, Matrix.of_apply,
        PiLp.sub_apply, PiLp.add_apply, otCouplingB₁_apply_inl, otCouplingB₂_apply_inl,
        otCouplingRhs_apply_inl, toBlockOne, negDiv_def]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, netDemand_apply, sub_left_inj]
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> (refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring)
    · simp only [A_eq, b_eq, Matrix.mulVec, dotProduct, Matrix.of_apply,
        PiLp.sub_apply, PiLp.add_apply, otCouplingB₁_apply_inr_inl, otCouplingB₂_apply_inr_inl,
        otCouplingRhs_apply_inr, toBlockOne, toBlockTwo]
      rw [Fintype.sum_sum_type]
      simp
    · simp only [A_eq, b_eq, Matrix.mulVec, dotProduct, Matrix.of_apply,
        PiLp.sub_apply, PiLp.add_apply, otCouplingB₁_apply_inr_inr, otCouplingB₂_apply_inr_inr,
        otCouplingRhs_apply_inr, toBlockOne, toBlockTwo]
      rw [Fintype.sum_sum_type]
      simp
  have hA_eq_iff : ∀ z : ι → ℝ, A_eq *ᵥ z = b_eq ↔
      otCouplingB₁ D (toBlockOne z) + otCouplingB₂ D (toBlockTwo z) = otCouplingRhs D ρ0 ρInf := by
    intro z
    constructor
    · intro hz
      ext r
      have hr := hA_eq_apply z r
      rw [congrFun hz r, sub_self, PiLp.sub_apply] at hr
      linarith
    · intro hcoup
      ext r
      have hr := hA_eq_apply z r
      rw [hcoup, sub_self] at hr
      simp at hr
      linarith
  have hA_in_iff : ∀ z : ι → ℝ, A_in *ᵥ z ≤ b_ineq ↔ toBlockOne z ∈ Ω₁ := by
    intro z
    rw [hΩ₁_iff]
    refine forall_congr' fun r ↦ ?_
    simp only [A_in, Matrix.mulVec, dotProduct, Matrix.of_apply, toBlockOne]
    rw [Fintype.sum_sum_type]
    simp
  let zStar : ι → ℝ := fun col ↦
    match col with
    | Sum.inl ie => πStar ie.1 ie.2
    | Sum.inr pe => πStar pe.1.fst pe.2
  have hzStar_b1 : toBlockOne zStar = x₁Star := by ext ie; rfl
  have hzStar_b2 : toBlockTwo zStar = x₂Star := by ext pe; rfl
  have hzStar_eq : A_eq *ᵥ zStar = b_eq :=
    (hA_eq_iff zStar).mpr (by rw [hzStar_b1, hzStar_b2]; exact hfeasStar)
  have hzStar_in : A_in *ᵥ zStar ≤ b_ineq :=
    (hA_in_iff zStar).mpr (by rw [hzStar_b1]; exact hx₁_mem)
  obtain ⟨lam, hlam⟩ := exists_polyhedral_eq_lagrange_multiplier hF_conv A_eq b_eq A_in b_ineq
    hzStar_eq hzStar_in fun z hzeq hzineq ↦ by
      obtain ⟨hdiv, hadj⟩ := mem_decentralizedOTFeasible_of_coupling_eq ((hA_eq_iff z).mp hzeq)
      have hmin := hminStar (toBlockOne z) ((hA_in_iff z).mp hzineq) hdiv hadj
      simpa [F_obj, hzStar_b1, x₁Star] using hmin
  let lamStar : OTDualSpace D := WithLp.toLp 2 lam
  refine ⟨x₁Star, x₂Star, lamStar, isTwoBlockSaddlePoint_iff.mpr
    ⟨hx₁_mem, trivial, fun _ ↦ ?_, fun y₁ hy₁ y₂ _ ↦ ?_⟩⟩
  · rw [twoBlockLagrangian_apply, twoBlockLagrangian_apply, hfeasStar, sub_self,
      inner_zero_right, inner_zero_right]
  · rw [twoBlockLagrangian_apply, twoBlockLagrangian_apply, hfeasStar, sub_self,
      inner_zero_right, add_zero]
    let z : ι → ℝ := fun col ↦
      match col with
      | Sum.inl ie => y₁.ofLp ie
      | Sum.inr pe => y₂.ofLp pe
    have hz_b1 : toBlockOne z = y₁ := by ext ie; rfl
    have hz_b2 : toBlockTwo z = y₂ := by ext pe; rfl
    have hbound := hlam z ((hA_in_iff z).mpr (by rw [hz_b1]; exact hy₁))
    have hdot : dotProduct lam (A_eq *ᵥ z - b_eq) =
        ⟪lamStar, otCouplingB₁ D y₁ + otCouplingB₂ D y₂ - otCouplingRhs D ρ0 ρInf⟫_ℝ := by
      have hres : A_eq *ᵥ z - b_eq =
          (otCouplingB₁ D y₁ + otCouplingB₂ D y₂ - otCouplingRhs D ρ0 ρInf).ofLp := by
        ext r
        simpa [hz_b1, hz_b2] using hA_eq_apply z r
      rw [hres]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, lamStar]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simpa [F_obj, hzStar_b1, hz_b1, add_zero, hdot] using hbound

private lemma saddlePoint_of_capBox_opt {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    {πStar : V → GraphArc D → ℝ}
    (hmem : πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap)
    (hmin : ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
      regConsensusObj D f γ πStar ≤ regConsensusObj D f γ π) :
    ∃ (x₁Star : OTBlockOne D) (x₂Star : OTBlockTwo D) (lamStar : OTDualSpace D),
      IsTwoBlockSaddlePoint
        {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
        x₁Star x₂Star lamStar := by
  rw [mem_decentralizedOTFeasible_iff] at hmem
  let κ_ineq := (V × GraphArc D) ⊕ (V × GraphArc D)
  let A_ineq : Matrix κ_ineq (V × GraphArc D) ℝ := Matrix.of fun r ie ↦
    match r with
    | Sum.inl ie' => if ie' = ie then -1 else 0
    | Sum.inr ie' => if ie' = ie then 1 else 0
  let b_ineq : κ_ineq → ℝ := fun r ↦
    match r with
    | Sum.inl _ => 0
    | Sum.inr (_, e) => πCap e
  refine saddlePoint_of_polyhedral_primal f hf hγ A_ineq b_ineq (fun x ↦ ?_) hmem.1 hmem.2.1
    hmem.2.2 fun x hx hdiv hadj ↦
      hmin (ofOTBlockOne x) (mem_decentralizedOTFeasible_iff.mpr ⟨hx, hdiv, hadj⟩)
  constructor
  · intro hx r
    rcases r with ie | ie
    · simp only [A_ineq, b_ineq, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith [(inCapBox_iff.mp (hx ie.1) ie.2).1, ofOTBlockOne_apply x ie.1 ie.2]
    · simp only [A_ineq, b_ineq, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (inCapBox_iff.mp (hx ie.1) ie.2).2
  · intro hAx i
    refine inCapBox_iff.mpr fun e ↦ ?_
    have h1 := hAx (Sum.inl (i, e))
    have h2 := hAx (Sum.inr (i, e))
    simp only [A_ineq, b_ineq, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1 h2
    exact ⟨by linarith [ofOTBlockOne_apply x i e], h2⟩

/-- Existence of a saddle point for the capacitated two-block OT augmented Lagrangian formulation
Eq. `(9)` without a Slater condition (`Remark 2.2` and Step 3). -/
theorem exists_ot_saddlePoint {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ (x₁Star : OTBlockOne D) (x₂Star : OTBlockTwo D) (lamStar : OTDualSpace D),
      IsTwoBlockSaddlePoint
        {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
        x₁Star x₂Star lamStar := by
  obtain ⟨πStar, hOpt, _⟩ := exists_isRegDecentralizedOTOptimal c γ hFeas
  rw [isRegDecentralizedOTOptimal_iff] at hOpt
  rw [regDecentralizedObj_eq_regConsensusObj]
  refine saddlePoint_of_capBox_opt (localArcCost D c) (convexOn_localArcCost c)
    hγ hOpt.1 fun π hπ ↦ ?_
  simpa only [regDecentralizedObj_eq_regConsensusObj] using hOpt.2 π hπ

/-- Existence of a saddle point for the capacitated two-block consensus augmented Lagrangian
formulation with arbitrary convex local objectives $f_i$ (`Remark 3.5`) without a Slater
condition. -/
theorem exists_consensus_saddlePoint {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ (x₁Star : OTBlockOne D) (x₂Star : OTBlockTwo D) (lamStar : OTDualSpace D),
      IsTwoBlockSaddlePoint
        {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regConsensusObj D f γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
        x₁Star x₂Star lamStar := by
  obtain ⟨πStar, hOpt, _⟩ := exists_isRegConsensusOptimal hf γ hFeas
  rw [isRegConsensusOptimal_iff] at hOpt
  exact saddlePoint_of_capBox_opt f hf hγ hOpt.1 hOpt.2

/-- Existence of a saddle point for the uncapacitated two-block OT augmented Lagrangian formulation
when $\gamma > 0$ and $c \ge 0$ (`Remark 3.4`). -/
theorem exists_ot_saddlePoint_uncap {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {γ : ℝ} (hc : ∀ e : GraphArc D, 0 ≤ c e) (hγ : 0 < γ)
    (hFeas : (minCostFlowFeasibleUncap D ρ0 ρInf).Nonempty) :
    ∃ (x₁Star : OTBlockOne D) (x₂Star : OTBlockTwo D) (lamStar : OTDualSpace D),
      IsTwoBlockSaddlePoint
        {x : OTBlockOne D | ∀ i : V, InNonnegBox (ofOTBlockOne x i)}
        Set.univ
        (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
        (fun _ : OTBlockTwo D ↦ 0)
        (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
        x₁Star x₂Star lamStar := by
  obtain ⟨πStar, hOpt⟩ := exists_isRegDecentralizedOTOptimalUncap hc hγ hFeas
  rw [isRegDecentralizedOTOptimalUncap_iff, mem_decentralizedOTFeasibleUncap_iff] at hOpt
  rw [regDecentralizedObj_eq_regConsensusObj]
  let A_ineq : Matrix (V × GraphArc D) (V × GraphArc D) ℝ := Matrix.of fun r ie ↦
    if r = ie then -1 else 0
  let b_ineq : V × GraphArc D → ℝ := fun _ ↦ 0
  refine saddlePoint_of_polyhedral_primal (localArcCost D c) (convexOn_localArcCost c)
    hγ.le A_ineq b_ineq (fun x ↦ ?_) hOpt.1.1 hOpt.1.2.1
    hOpt.1.2.2 fun x hx hdiv hadj ↦ by
      simpa only [regDecentralizedObj_eq_regConsensusObj] using
        hOpt.2 (ofOTBlockOne x) (mem_decentralizedOTFeasibleUncap_iff.mpr ⟨hx, hdiv, hadj⟩)
  constructor
  · intro hx ie
    simp only [A_ineq, b_ineq, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith [inNonnegBox_iff.mp (hx ie.1) ie.2, ofOTBlockOne_apply x ie.1 ie.2]
  · intro hAx i
    refine inNonnegBox_iff.mpr fun e ↦ ?_
    have h1 := hAx (i, e)
    simp only [A_ineq, b_ineq, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    linarith [ofOTBlockOne_apply x i e]

end TwoBlockReformulation

end Papers.arxiv_2410_05509
