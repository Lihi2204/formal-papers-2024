module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2407_11667.LimitTheorems

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Section 8: Free-Energy Asymptotics, Critical Couplings, and Compound Poisson Upper Bounds

This module formalizes Section 8 (`(8.1)–(8.17)`) of `arXiv:2407.11667` under standard Lean
axioms:
- **Gibbs Partition Functions and Specific Free Energy (`(8.1)–(8.5)`)**:
  `gibbsEdgeActivity`, `gibbsPartitionFunction`, `gibbsFreeEnergy`, `logisticEdgeMeasure`, and
  `erdosRenyiGibbsPartition`; exact finite-`N` CGF decompositions
  (`cgf_openWalkCount_logisticEdgeMeasure`, `cgf_openWalkCount_erdosRenyiRadiusMeasure`), the
  `g = 0` factorization (`log_gibbsPartitionFunction_zero`), the repaired `(8.5)` asymptotic
  `tendsto_gibbsFreeEnergy_zero_div` (`→ (1 / 2) * V_0`), and discrepancy witness
  `not_tendsto_gibbsFreeEnergy_zero_div_printed`.
- **Section 8.1 (`(8.6)–(8.9)`): Phase-Transition Regimes of Homogeneous `Y^{(0, q)}`-Models**:
  sharp critical-coupling equivalence `summable_denseFreeEnergyTerm_iff` (`|g| ≤ criticalCoupling`),
  repaired dilute lower bound `denseWalkCumulantLimitZero_mul_le_dilute`, supercritical divergence
  `not_summable_diluteFreeEnergyTerm_of_lt`, counterexamples to literal line 3956/3958
  (`diluteWalkCumulantLimitZero_lt_printed_bound`, `summable_diluteFreeEnergyTerm_zero_right`), and
  closed-form sparse sum `hasSum_sparseFreeEnergyTerm_zero`.
- **Section 8.2 (`(8.11)–(8.17)`): Inhomogeneous `Y^{(1, q)}`-Models in the Dense Regime**:
  Bernoulli moment expansion `(8.11)` (`integral_pow_bernoulliSumMeasure`), repaired `(8.12)` and
  `(8.13)` bounds (`denseWalkCumulantLimitZero_le_bernoulliMoment`,
  `denseWalkCumulantLimitOne_le_walkJumpSumMoment`), counterexample to literal `(8.13)` without
  `2^{k - 1}` (`printed_walkJumpSumBound_lt_denseWalkCumulantLimitOne`), compound Poisson weak
  convergence `(8.14)` (`tendsto_walkJumpSumMeasure_compoundPoisson`), and uniform `(8.17)`
  summability (`summable_normalizedDenseOneFreeEnergy_of_expIntegrable`).

## Source correspondence

`LTWT-06-26.tex`, Section 8 (`(8.1)–(8.17)`).
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Gibbs Partition Functions, CGF Decompositions, and Free Energy `(8.1)–(8.5)` -/

/-- Unclamped Gibbs edge activity `z_e = (c / N) \exp(-\psi^2(|u - v| / R))` of `(8.4)` on
unordered vertex pairs `Sym2 (Vertex n)`. -/
noncomputable def gibbsEdgeActivity (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) (e : Sym2 (Vertex n)) : ℝ :=
  Sym2.lift ⟨fun (u v : Vertex n) ↦ (c / (Fintype.card (Vertex n) : ℝ)) *
      Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2),
    fun u v ↦ by simp only [abs_sub_comm]⟩ e

/-- Evaluation of `gibbsEdgeActivity` on an ordered pair `s(u, v)`. -/
@[simp]
theorem gibbsEdgeActivity_mk (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) (u v : Vertex n) :
    gibbsEdgeActivity n c R ψ s(u, v) = (c / (Fintype.card (Vertex n) : ℝ)) *
      Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) := rfl

/-- Nonnegativity of `gibbsEdgeActivity` for `0 ≤ c`. -/
theorem gibbsEdgeActivity_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (ψ : ℝ → ℝ)
    (e : Sym2 (Vertex n)) : 0 ≤ gibbsEdgeActivity n c R ψ e := by
  rcases e with ⟨u, v⟩
  rw [gibbsEdgeActivity_mk]
  positivity

/-- Upper bound `gibbsEdgeActivity n c R ψ e ≤ c / N` for `0 ≤ c`. -/
theorem gibbsEdgeActivity_le_div {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (ψ : ℝ → ℝ)
    (e : Sym2 (Vertex n)) :
    gibbsEdgeActivity n c R ψ e ≤ c / (Fintype.card (Vertex n) : ℝ) := by
  rcases e with ⟨u, v⟩
  rw [gibbsEdgeActivity_mk]
  have hexp : Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

/-- Finite off-diagonal edge set of a graph `G : SimpleGraph V`
(`e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet`), defined without classical decidability binders on
`G.Adj`. -/
noncomputable def graphEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Sym2 V) :=
  (SimpleGraph.nonDiagSym2Finset V).filter fun e ↦ edgeBool e G

/-- Membership in `graphEdgeFinset G` is equivalent to membership in `G.edgeSet`. -/
@[simp]
theorem mem_graphEdgeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  simp only [graphEdgeFinset, Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff,
    edgeBool_eq_true_iff]
  exact ⟨And.right, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

/-- On the empty graph `⊥`, `graphEdgeFinset ⊥ = ∅`. -/
@[simp]
theorem graphEdgeFinset_bot {V : Type*} [Fintype V] [DecidableEq V] :
    graphEdgeFinset (⊥ : SimpleGraph V) = ∅ := by
  ext e; simp

/-- Partition function `\CC_{N,c,R}^{(\alpha, q)}(g)` of the exponential random graph model
`(8.4)`. -/
noncomputable def gibbsPartitionFunction (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (g : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Vertex n),
    (∏ e ∈ graphEdgeFinset G, gibbsEdgeActivity n c R ψ e) *
      Real.exp (g * openWalkCount n q α R ψ G)

/-- Definitional unfolding of `gibbsPartitionFunction`. -/
theorem gibbsPartitionFunction_def (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) :
    gibbsPartitionFunction n c α q R ψ g =
      ∑ G : SimpleGraph (Vertex n),
        (∏ e ∈ graphEdgeFinset G, gibbsEdgeActivity n c R ψ e) *
          Real.exp (g * openWalkCount n q α R ψ G) := rfl

/-- Specific free energy `\CF_{N,c,R}^{(\alpha, q)}(g) = \frac{1}{N} \log \CC_{N,c,R}(g)` of
`(8.5)`. -/
noncomputable def gibbsFreeEnergy (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) : ℝ :=
  (1 / (Fintype.card (Vertex n) : ℝ)) * Real.log (gibbsPartitionFunction n c α q R ψ g)

/-- Definitional unfolding of `gibbsFreeEnergy`. -/
theorem gibbsFreeEnergy_def (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) :
    gibbsFreeEnergy n c α q R ψ g =
      (1 / (Fintype.card (Vertex n) : ℝ)) * Real.log (gibbsPartitionFunction n c α q R ψ g) := rfl

/-- Exact Erdős–Rényi odds partition function with edge weights `p_e / (1 - p_e)`. -/
noncomputable def erdosRenyiGibbsPartition (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (g : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Vertex n),
    (∏ e ∈ graphEdgeFinset G, (edgeProb n c R ψ e : ℝ) / (1 - (edgeProb n c R ψ e : ℝ))) *
      Real.exp (g * openWalkCount n q α R ψ G)

/-- Definitional unfolding of `erdosRenyiGibbsPartition`. -/
theorem erdosRenyiGibbsPartition_def (n : ℕ) (c α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) :
    erdosRenyiGibbsPartition n c α q R ψ g =
      ∑ G : SimpleGraph (Vertex n),
        (∏ e ∈ graphEdgeFinset G, (edgeProb n c R ψ e : ℝ) / (1 - (edgeProb n c R ψ e : ℝ))) *
          Real.exp (g * openWalkCount n q α R ψ G) := rfl

/-- Logistic edge-probability random graph measure with `p_e = z_e / (1 + z_e)` matching `(8.4)`. -/
noncomputable def logisticEdgeMeasure (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    Measure (SimpleGraph (Vertex n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Vertex n) fun e ↦
    unitClamp (gibbsEdgeActivity n c R ψ e / (1 + gibbsEdgeActivity n c R ψ e))

instance instIsProbabilityMeasureLogisticEdgeMeasure (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    IsProbabilityMeasure (logisticEdgeMeasure n c R ψ) :=
  SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure _ _

private lemma sum_simpleGraph_prod_mul_exp_pos {V : Type*} [Fintype V] [DecidableEq V]
    {z : Sym2 V → ℝ} (hz : ∀ e, 0 ≤ z e) (Y : SimpleGraph V → ℝ) (g : ℝ) :
    0 < ∑ G : SimpleGraph V, (∏ e ∈ graphEdgeFinset G, z e) * Real.exp (g * Y G) := by
  let term : SimpleGraph V → ℝ := fun G ↦ (∏ e ∈ graphEdgeFinset G, z e) * Real.exp (g * Y G)
  have hbot : 0 < term ⊥ := by simp [term, Real.exp_pos]
  exact hbot.trans_le <| Finset.single_le_sum (f := term)
    (fun G _ ↦ mul_nonneg (Finset.prod_nonneg fun e _ ↦ hz e) (Real.exp_pos _).le)
    (Finset.mem_univ ⊥)

private lemma cgf_inhomogeneousRandomMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (hp : ∀ e, (p e : ℝ) < 1) (Y : SimpleGraph V → ℝ) (g : ℝ) :
    cgf Y (SimpleGraph.inhomogeneousRandomMeasure V p) g =
      Real.log (∑ G : SimpleGraph V,
        (∏ e ∈ graphEdgeFinset G, ((p e : ℝ) / (1 - (p e : ℝ)))) * Real.exp (g * Y G)) +
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, Real.log (1 - (p e : ℝ)) := by
  have h1p_pos : ∀ e, 0 < 1 - (p e : ℝ) := fun e ↦ sub_pos.mpr (hp e)
  have hwt : ∀ G : SimpleGraph V,
      SimpleGraph.inhomogeneousWeight p G =
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset V, (1 - (p e : ℝ))) *
          ∏ e ∈ graphEdgeFinset G, ((p e : ℝ) / (1 - (p e : ℝ))) := fun G ↦ by
    classical
    have hsub : graphEdgeFinset G ⊆ SimpleGraph.nonDiagSym2Finset V :=
      Finset.filter_subset _ _
    rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_sdiff hsub,
      ← Finset.prod_sdiff hsub (f := fun e ↦ 1 - (p e : ℝ))]
    have hrest : (∏ e ∈ SimpleGraph.nonDiagSym2Finset V \ graphEdgeFinset G,
        if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)) =
        ∏ e ∈ SimpleGraph.nonDiagSym2Finset V \ graphEdgeFinset G, (1 - (p e : ℝ)) :=
      Finset.prod_congr rfl fun e he ↦ by
        have hnot : e ∉ G.edgeSet := by
          simpa [mem_graphEdgeFinset_iff] using (Finset.mem_sdiff.mp he).2
        simp [hnot]
    have hedge : (∏ e ∈ graphEdgeFinset G, if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)) =
        (∏ e ∈ graphEdgeFinset G, (1 - (p e : ℝ))) *
          ∏ e ∈ graphEdgeFinset G, ((p e : ℝ) / (1 - (p e : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hmem : e ∈ G.edgeSet := mem_graphEdgeFinset_iff.mp he
      simp only [hmem, ↓reduceIte]
      exact (mul_div_cancel₀ _ (h1p_pos e).ne').symm
    rw [hrest, hedge]; ring
  have hmgf : mgf Y (SimpleGraph.inhomogeneousRandomMeasure V p) g =
      (∏ e ∈ SimpleGraph.nonDiagSym2Finset V, (1 - (p e : ℝ))) *
        ∑ G : SimpleGraph V,
          (∏ e ∈ graphEdgeFinset G, ((p e : ℝ) / (1 - (p e : ℝ)))) * Real.exp (g * Y G) := by
    rw [mgf, SimpleGraph.integral_inhomogeneousRandomMeasure, Finset.mul_sum]
    exact Finset.sum_congr rfl fun G _ ↦ by rw [hwt G, mul_assoc]
  have hP_pos : 0 < ∏ e ∈ SimpleGraph.nonDiagSym2Finset V, (1 - (p e : ℝ)) :=
    Finset.prod_pos fun e _ ↦ h1p_pos e
  have hZ_pos := sum_simpleGraph_prod_mul_exp_pos
    (fun e ↦ div_nonneg (unitInterval.nonneg (p e)) (h1p_pos e).le) Y g
  rw [cgf, hmgf, Real.log_mul hP_pos.ne' hZ_pos.ne',
    Real.log_prod (fun e _ ↦ (h1p_pos e).ne')]; ring

private lemma cgf_logistic_inhomogeneous_eq {V : Type*} [Fintype V] [DecidableEq V]
    {z : Sym2 V → ℝ} (hz : ∀ e, 0 ≤ z e) (Y : SimpleGraph V → ℝ) (g : ℝ) :
    cgf Y (SimpleGraph.inhomogeneousRandomMeasure V
      (fun e ↦ unitClamp (z e / (1 + z e)))) g =
      Real.log (∑ G : SimpleGraph V, (∏ e ∈ graphEdgeFinset G, z e) * Real.exp (g * Y G)) -
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, Real.log (1 + z e) := by
  let p : Sym2 V → unitInterval := fun e ↦ unitClamp (z e / (1 + z e))
  have h1z_pos : ∀ e, 0 < 1 + z e := fun e ↦ by linarith [hz e]
  have hp_eq : ∀ e, (p e : ℝ) = z e / (1 + z e) := fun e ↦
    coe_unitClamp_eq_self (div_nonneg (hz e) (h1z_pos e).le)
      ((div_le_one (h1z_pos e)).mpr (by linarith [hz e]))
  have h1p_eq : ∀ e, 1 - (p e : ℝ) = 1 / (1 + z e) := fun e ↦ by
    rw [hp_eq e]; field_simp [(h1z_pos e).ne']; ring
  have hp_lt1 : ∀ e, (p e : ℝ) < 1 := fun e ↦ by
    rw [hp_eq e, div_lt_one (h1z_pos e)]; linarith
  have hodds : ∀ e, (p e : ℝ) / (1 - (p e : ℝ)) = z e := fun e ↦ by
    rw [h1p_eq e, hp_eq e]; field_simp [(h1z_pos e).ne']
  rw [cgf_inhomogeneousRandomMeasure_eq p hp_lt1 Y g]
  simp_rw [hodds, h1p_eq, one_div, Real.log_inv, Finset.sum_neg_distrib]
  ring

/-- Strict positivity of `gibbsPartitionFunction` for `0 ≤ c`. -/
theorem gibbsPartitionFunction_pos {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (α : ℝ) (q : ℕ) (R : ℝ)
    (ψ : ℝ → ℝ) (g : ℝ) : 0 < gibbsPartitionFunction n c α q R ψ g := by
  rw [gibbsPartitionFunction_def]
  exact sum_simpleGraph_prod_mul_exp_pos (gibbsEdgeActivity_nonneg hc R ψ) _ g

/-- **Exact Logistic CGF Decomposition (`(8.3)–(8.4)`)**: for `0 ≤ c`, the cumulant-generating
function of `openWalkCount` under `logisticEdgeMeasure` equals
`log (gibbsPartitionFunction ...) - ∑_{i < j} log (1 + z_{ij})`. -/
theorem cgf_openWalkCount_logisticEdgeMeasure {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (α : ℝ) (q : ℕ)
    (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) :
    cgf (openWalkCount n q α R ψ) (logisticEdgeMeasure n c R ψ) g =
      Real.log (gibbsPartitionFunction n c α q R ψ g) -
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n),
          Real.log (1 + gibbsEdgeActivity n c R ψ e) := by
  rw [logisticEdgeMeasure, gibbsPartitionFunction_def]
  exact cgf_logistic_inhomogeneous_eq (gibbsEdgeActivity_nonneg hc R ψ) _ g

/-- **Exact Erdős–Rényi CGF Decomposition**: for `c < 2 * n + 1`, the cumulant-generating
function of `openWalkCount` under `erdosRenyiRadiusMeasure` equals
`log (erdosRenyiGibbsPartition ...) + ∑_{i < j} log (1 - p_{ij})`. -/
theorem cgf_openWalkCount_erdosRenyiRadiusMeasure {n : ℕ} {c : ℝ}
    (hcN : c < 2 * (n : ℝ) + 1) (α : ℝ) (q : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (g : ℝ) :
    cgf (openWalkCount n q α R ψ) (erdosRenyiRadiusMeasure n c R ψ) g =
      Real.log (erdosRenyiGibbsPartition n c α q R ψ g) +
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n),
          Real.log (1 - (edgeProb n c R ψ e : ℝ)) := by
  rw [erdosRenyiRadiusMeasure_def, erdosRenyiGibbsPartition_def]
  exact cgf_inhomogeneousRandomMeasure_eq (edgeProb n c R ψ) (edgeProb_coe_lt_one hcN R ψ) _ g

/-- At `g = 0`, `log (gibbsPartitionFunction n c α q R ψ 0)` equals
`∑_{e ∈ nonDiagSym2Finset} log (1 + gibbsEdgeActivity n c R ψ e)` (`0 ≤ c`). -/
theorem log_gibbsPartitionFunction_zero {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (α : ℝ) (q : ℕ) (R : ℝ)
    (ψ : ℝ → ℝ) :
    Real.log (gibbsPartitionFunction n c α q R ψ 0) =
      ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n),
        Real.log (1 + gibbsEdgeActivity n c R ψ e) := by
  have h := cgf_openWalkCount_logisticEdgeMeasure (n := n) hc α q R ψ 0
  rw [cgf_zero] at h
  linarith

private lemma two_mul_sum_gibbsEdgeActivity (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    2 * (∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n), gibbsEdgeActivity n c R ψ e) =
      (c / (Fintype.card (Vertex n) : ℝ)) *
        ∑ s : (Fin 2 ↪ Vertex n),
          ∏ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
            sym2EdgeKernel 0 ψ 0 R (fun v ↦ (s v : ℤ)) e := by
  have htop : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide
  simp_rw [htop, Finset.prod_singleton, sym2EdgeKernel_mk, edgeKernel_def, zero_mul, add_zero,
    one_pow, one_mul]
  let proj : (Fin 2 ↪ Vertex n) → Sym2 (Vertex n) := fun s ↦ s(s 0, s 1)
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin 2 ↪ Vertex n)),
      proj s ∈ SimpleGraph.nonDiagSym2Finset (Vertex n) := fun s _ ↦ by
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]
    exact s.injective.ne (by decide)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [SimpleGraph.mem_nonDiagSym2Finset_iff] at he
  have hmk : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
  have hne : e.out.1 ≠ e.out.2 := by
    intro h; apply he; rw [← hmk, Sym2.mk_isDiag_iff]; exact h
  let s₁ : Fin 2 ↪ Vertex n := ⟨fun j ↦ if j = 0 then e.out.1 else e.out.2, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij
    exacts [rfl, (hne hij).elim, (hne hij.symm).elim, rfl]⟩
  let s₂ : Fin 2 ↪ Vertex n := ⟨fun j ↦ if j = 0 then e.out.2 else e.out.1, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij
    exacts [rfl, (hne hij.symm).elim, (hne hij).elim, rfl]⟩
  have hs12 : s₁ ≠ s₂ := fun h ↦ hne (congrArg (fun f : Fin 2 ↪ Vertex n ↦ f 0) h)
  have hfib : Finset.univ.filter (fun s : Fin 2 ↪ Vertex n ↦ proj s = e) = {s₁, s₂} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, proj]
    constructor
    · intro hs
      rw [← hmk, Sym2.eq_iff] at hs
      rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; exact Function.Embedding.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
      · right; exact Function.Embedding.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
    · rintro (rfl | rfl)
      · exact hmk
      · rw [Sym2.eq_swap]; exact hmk
  rw [hfib, Finset.sum_pair hs12]
  conv_lhs => rw [← hmk]
  rw [gibbsEdgeActivity_mk]
  change 2 * ((c / (Fintype.card (Vertex n) : ℝ)) *
      Real.exp (-(ψ (|((e.out.1 : ℝ) - (e.out.2 : ℝ))| / R)) ^ 2)) =
    (c / (Fintype.card (Vertex n) : ℝ)) *
      (Real.exp (-(ψ (|((e.out.1 : ℝ) - (e.out.2 : ℝ))| / R)) ^ 2) +
        Real.exp (-(ψ (|((e.out.2 : ℝ) - (e.out.1 : ℝ))| / R)) ^ 2))
  rw [abs_sub_comm (e.out.2 : ℝ) (e.out.1 : ℝ)]
  ring

/-- **Repaired Equation `(8.5)` Background Free-Energy Asymptotic**: in
`IsLargeRadiusLimit l n c R`, `(c R / N)⁻¹ * gibbsFreeEnergy n c α q R ψ 0` converges to
`(1 / 2) * profileIntegral ψ`. -/
theorem tendsto_gibbsFreeEnergy_zero_div (α : ℝ) (q : ℕ) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hlim : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦
      (c i * R i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
        gibbsFreeEnergy (n i) (c i) α q (R i) ψ 0)
      l (𝓝 ((1 / 2 : ℝ) * profileIntegral ψ)) := by
  have htop_conn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    { preconnected := fun u v ↦ by
        fin_cases u <;> fin_cases v <;>
          first | exact SimpleGraph.Reachable.rfl | exact SimpleGraph.Adj.reachable (by decide)
      nonempty := ⟨0⟩ }
  have hriem := tendsto_connectedGraph_embedding_sum_div (⊤ : SimpleGraph (Fin 2)) htop_conn hψ
    (fun _ ↦ 0) (fun _ _ ↦ Or.inl rfl) hlim.1 hlim.2.2.1 hlim.tendsto_div_nat
  rw [graphSpatialIntegral_singleEdge 0 hψ.even 0, profileMomentAlpha_zero_left]
    at hriem
  have hS1 : Tendsto (fun i ↦
      (c i * R i)⁻¹ *
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex (n i)),
          gibbsEdgeActivity (n i) (c i) (R i) ψ e)
      l (𝓝 ((1 / 2 : ℝ) * profileIntegral ψ)) := by
    refine ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hriem).congr' ?_
    filter_upwards [hlim.2.1 (eventually_gt_atTop 0), hlim.2.2.1 (eventually_ge_atTop 1)]
      with i hci hRi
    have hci0 : (c i : ℝ) ≠ 0 := (hci : 0 < c i).ne'
    have hRi0 : (R i : ℝ) ≠ 0 := (zero_lt_one.trans_le hRi).ne'
    have hN : (Fintype.card (Vertex (n i)) : ℝ) = 2 * (n i : ℝ) + 1 := vertexCard_real (n i)
    have hN0 : (2 * (n i : ℝ) + 1) ≠ 0 := by positivity
    have h2 := two_mul_sum_gibbsEdgeActivity (n i) (c i) (R i) ψ
    rw [hN] at h2
    have hsum : (∑ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex (n i)),
        gibbsEdgeActivity (n i) (c i) (R i) ψ e) =
        (1 / 2 : ℝ) * ((c i / (2 * (n i : ℝ) + 1)) *
          ∑ s : (Fin 2 ↪ Vertex (n i)),
            ∏ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
              sym2EdgeKernel 0 ψ 0 (R i) (fun v ↦ (s v : ℤ)) e) := by linarith
    rw [pow_one, hsum]
    field_simp [hci0, hRi0, hN0]
  have hinv_tend : Tendsto (fun i ↦ (1 + c i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹)
      l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hlim.2.2.2.2).inv₀ (by norm_num)
  have hlow := hinv_tend.mul hS1
  rw [one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hS1 ?_ ?_
  · filter_upwards [hlim.2.1 (eventually_gt_atTop 0), hlim.2.2.1 (eventually_ge_atTop 1)]
      with i hci hRi
    have hc_nn : 0 ≤ c i := (hci : 0 < c i).le
    have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
    have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
    rw [gibbsFreeEnergy_def, log_gibbsPartitionFunction_zero hc_nn]
    have hcoeff : (c i * R i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
        (1 / (Fintype.card (Vertex (n i)) : ℝ)) = (c i * R i)⁻¹ := by
      field_simp [(hci : 0 < c i).ne', hR_pos.ne', hN_pos.ne']
    conv_rhs => rw [← mul_assoc, hcoeff]
    rw [mul_left_comm ((1 + c i / _)⁻¹), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
    set x := gibbsEdgeActivity (n i) (c i) (R i) ψ e
    have hx_nn : 0 ≤ x := gibbsEdgeActivity_nonneg hc_nn (R i) ψ e
    have hx_le : x ≤ c i / (Fintype.card (Vertex (n i)) : ℝ) :=
      gibbsEdgeActivity_le_div hc_nn (R i) ψ e
    have hx1_pos : 0 < 1 + x := by linarith
    have hlog_low : x / (1 + x) ≤ Real.log (1 + x) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1_pos)
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hx1_pos.ne']; ring
      linarith
    have hmon : (1 + c i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹ * x ≤ x / (1 + x) := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hx_nn hx1_pos (by linarith)
    exact hmon.trans hlog_low
  · filter_upwards [hlim.2.1 (eventually_gt_atTop 0), hlim.2.2.1 (eventually_ge_atTop 1)]
      with i hci hRi
    have hc_nn : 0 ≤ c i := (hci : 0 < c i).le
    have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
    have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
    rw [gibbsFreeEnergy_def, log_gibbsPartitionFunction_zero hc_nn]
    have hcoeff : (c i * R i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
        (1 / (Fintype.card (Vertex (n i)) : ℝ)) = (c i * R i)⁻¹ := by
      field_simp [(hci : 0 < c i).ne', hR_pos.ne', hN_pos.ne']
    rw [← mul_assoc, hcoeff]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
    have hx_nn : 0 ≤ gibbsEdgeActivity (n i) (c i) (R i) ψ e :=
      gibbsEdgeActivity_nonneg hc_nn (R i) ψ e
    linarith [Real.log_le_sub_one_of_pos (by linarith :
      0 < 1 + gibbsEdgeActivity (n i) (c i) (R i) ψ e)]

/-- **Discrepancy Witness for Equation `(8.5)`**: along any non-trivial filter `[NeBot l]`
satisfying `IsLargeRadiusLimit l n c R`, `(c R / N)⁻¹ * gibbsFreeEnergy n c α q R ψ 0` does *not*
converge to `profileIntegral ψ` (missing factor `1 / 2`). -/
theorem not_tendsto_gibbsFreeEnergy_zero_div_printed (α : ℝ) (q : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) {ι : Type*} {l : Filter ι} [NeBot l] {n : ι → ℕ}
    {c R : ι → ℝ} (hlim : IsLargeRadiusLimit l n c R) :
    ¬ Tendsto (fun i ↦
      (c i * R i / (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
        gibbsFreeEnergy (n i) (c i) α q (R i) ψ 0)
      l (𝓝 (profileIntegral ψ)) := by
  intro hbad
  have heq := tendsto_nhds_unique (tendsto_gibbsFreeEnergy_zero_div α q hψ hlim) hbad
  linarith [profileIntegral_pos hψ.continuous hψ.integrable_exp_neg_sq]

/-! ### 2. Section 8.1 (`(8.6)–(8.9)`): Phase-Transition Regimes of `Y^{(0, q)}`-Models -/

/-- **Sharp Critical-Coupling Characterization (`(8.7)–(8.9)`)**: for `V₀ > 0` and `q ≥ 2`, the
formal dense `Y^{(0, q)}` cumulant series `∑_{k ≥ 1} (g^k / k!) Φ_k^{(q, 1)}` is summable if and
only if `|g| ≤ criticalCoupling V₀ q`. -/
theorem summable_denseFreeEnergyTerm_iff {V₀ g : ℝ} {q : ℕ} (hV : 0 < V₀) (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q) ↔
      |g| ≤ criticalCoupling V₀ q := by
  refine ⟨fun hs ↦ ?_, summable_denseFreeEnergyTerm_of_le_criticalCoupling hV hq⟩
  by_contra hlt
  exact not_summable_denseFreeEnergyTerm_of_criticalCoupling_lt hV hq (lt_of_not_ge hlt) hs

/-- General dilute-vs-dense lower bound (`1 ≤ k`, `1 ≤ q`): for nonnegative moments `V m ≥ 0` and
`0 ≤ s`, `s^{k (q - 1)} Ξ_k^{(q, 1)} ≤ Ξ_k^{(q, 2)}(s)`. -/
theorem denseWalkCumulantLimitOne_mul_le_dilute {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {V : ℕ → ℝ} (hV : ∀ m, 0 ≤ V m) {s : ℝ} (hs : 0 ≤ s) :
    s ^ (k * (q - 1)) * denseWalkCumulantLimitOne V k q ≤ diluteWalkCumulantLimit V k q s := by
  classical
  rw [← sum_maxWalkTreeDiagrams_prod_mult hk hq V, Finset.mul_sum, diluteWalkCumulantLimit_def]
  have hsub : Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)) ⊆
      Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)) := fun D hD ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ D, (Finset.mem_filter.mp hD).2.isTreeDiagram⟩
  have hcongr : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)),
      s ^ (k * (q - 1)) * (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) =
        s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e) :=
    fun D hD ↦ by
      have h := (Finset.mem_filter.mp hD).2
      rw [WalkDiagram.isMaxTreeDiagram_def] at h
      rw [h.2.2, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun D _ _ ↦
    mul_nonneg (pow_nonneg hs _) (Finset.prod_nonneg fun _ _ ↦ hV _)

/-- **Repaired Dilute Lower Bound (`Section 8.1`, line 3956)**: for `1 ≤ k`, `1 ≤ q`, `0 ≤ V₀`,
and `0 ≤ s`, `s^{k (q - 1)} Φ_k^{(q, 1)} ≤ Φ_k^{(q, 2)}(s)`. -/
theorem denseWalkCumulantLimitZero_mul_le_dilute {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {V₀ s : ℝ} (hV₀ : 0 ≤ V₀) (hs : 0 ≤ s) :
    s ^ (k * (q - 1)) * denseWalkCumulantLimitZero V₀ k q ≤
      diluteWalkCumulantLimitZero V₀ k q s := by
  rw [← denseWalkCumulantLimitOne_const hk q (V := fun _ ↦ V₀) (fun _ _ ↦ rfl),
    diluteWalkCumulantLimitZero_def]
  exact denseWalkCumulantLimitOne_mul_le_dilute hk hq (fun _ ↦ hV₀) hs

/-- **Counterexample to Literal Line 3956 (`s^{k (q - 1) + 1} Φ_k^{(q, 1)}`)**: at
`(k, q, V₀, s) = (1, 2, 1, 3)`, `Φ_1^{(2, 2)}(3) = 4 < 9 = 3^{1 (2 - 1) + 1} Φ_1^{(2, 1)}`. -/
theorem diluteWalkCumulantLimitZero_lt_printed_bound :
    diluteWalkCumulantLimitZero 1 1 2 3 <
      (3 : ℝ) ^ (1 * (2 - 1) + 1) * denseWalkCumulantLimitZero 1 1 2 := by
  rw [diluteWalkCumulantLimitZero_def, diluteWalkCumulantLimit_one_two,
    denseWalkCumulantLimitZero_def, maxTreeDiagramCount_one_left (by omega)]
  norm_num

/-- **Supercritical Divergence of the Dilute Free-Energy Series**: for `0 < V₀`, `2 ≤ q`, `0 < s`,
and `criticalCoupling V₀ q < g * s^{q - 1}`, the dilute cumulant series diverges. In particular,
for `1 ≤ s` and `criticalCoupling V₀ q < g`, it diverges. -/
theorem not_summable_diluteFreeEnergyTerm_of_lt {V₀ g s : ℝ} {q : ℕ} (hV : 0 < V₀) (hq : 2 ≤ q)
    (hs : 0 < s) (hg : criticalCoupling V₀ q < g * s ^ (q - 1)) :
    ¬ Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * diluteWalkCumulantLimitZero V₀ k q s) := by
  intro hsum
  have hcrit_pos : 0 < criticalCoupling V₀ q := by
    rw [criticalCoupling_def]
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    positivity
  have hgs_pos : 0 < g * s ^ (q - 1) := hcrit_pos.trans hg
  have hg_pos : 0 < g := pos_of_mul_pos_left hgs_pos (pow_nonneg hs.le _)
  have hcomp : Summable (fun k : ℕ ↦
      if k = 0 then 0 else
        (g * s ^ (q - 1)) ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [hk.ne', ↓reduceIte, denseWalkCumulantLimitZero_def, maxTreeDiagramCount_def]
        positivity
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [hk.ne', ↓reduceIte]
        have hq1 : 1 ≤ q := by omega
        have hle := denseWalkCumulantLimitZero_mul_le_dilute hk hq1 hV.le hs.le
        have hrew : (g * s ^ (q - 1)) ^ k / (k.factorial : ℝ) * denseWalkCumulantLimitZero V₀ k q =
            g ^ k / (k.factorial : ℝ) *
              (s ^ (k * (q - 1)) * denseWalkCumulantLimitZero V₀ k q) := by
          rw [mul_pow, ← pow_mul, mul_comm (q - 1) k]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact not_summable_denseFreeEnergyTerm_of_criticalCoupling_lt hV hq
    (hg.trans_le (le_abs_self _)) hcomp

/-- **Entire Analyticity & Exact Closed-Form Sum in the Sparse Regime (`Section 8.1`)**: for every
`V₀ : ℝ` and *every* `g : ℝ`, the sparse `Y^{(0, q)}` cumulant series converges to
`(V₀ / 2) * (Real.exp (2 * g) - 1)` (showing simultaneously that at `s = 0` the dilute series is
summable for all `g > g_0`, refuting unguarded `s ∈ ℝ` on line 3958). -/
theorem hasSum_sparseFreeEnergyTerm_zero (V₀ g : ℝ) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * ((2 : ℝ) ^ (k - 1) * V₀))
      ((V₀ / 2) * (Real.exp (2 * g) - 1)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (2 * g)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  let f₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hf₀ : HasSum f₀ 1 := hasSum_ite_eq 0 1
  have hsub := (hexp.sub hf₀).mul_left (V₀ / 2)
  refine hsub.congr_fun fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [f₀]
  · simp only [hk.ne', ↓reduceIte, f₀, sub_zero]
    have h2g : (2 * g) ^ k = 2 * (2 : ℝ) ^ (k - 1) * g ^ k := by
      rw [mul_pow]
      conv_lhs => rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) by congr 1; omega, pow_succ']
    rw [h2g]; ring

/-- At `s = 0` (`1 ≤ q`), `diluteWalkCumulantLimitZero V₀ k q 0` coincides for all `k ≥ 1` with the
sparse series, hence is summable for *every* coupling `g ∈ ℝ`. -/
theorem summable_diluteFreeEnergyTerm_zero_right (V₀ g : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun k : ℕ ↦
      if k = 0 then 0 else g ^ k / (k.factorial : ℝ) * diluteWalkCumulantLimitZero V₀ k q 0) := by
  refine (hasSum_sparseFreeEnergyTerm_zero V₀ g).summable.congr fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [hk.ne', ↓reduceIte, diluteWalkCumulantLimitZero_def,
      diluteWalkCumulantLimit_zero_right hk hq]

/-! ### 3. Section 8.2 (`(8.11)–(8.17)`): Bernoulli, Thinned Jump, and Compound Poisson Bounds -/

private lemma multCountVecs_zero_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    multCountVecs n n 0 = ∅ := by
  ext s
  simp only [mem_multCountVecs, isMultCountVec_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h0, htot⟩
  have hz : ∀ i : Fin n, s i = 0 := fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
  simp [hz] at htot
  omega

private lemma sum_pow_eq_sum_pi {α : Type*} [Fintype α] (x : α → ℝ) :
    ∀ n : ℕ, (∑ j : α, x j) ^ n = ∑ w : Fin n → α, ∏ r : Fin n, x (w r)
  | 0 => by
    rw [pow_zero, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1 => by
    classical
    rw [pow_succ, sum_pow_eq_sum_pi x n, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun _ ↦ by simp }
    refine Fintype.sum_equiv e _ _ fun ⟨w, a⟩ ↦ ?_
    dsimp [e]
    rw [Fin.prod_univ_castSucc]
    simp

private lemma prod_apply_eq_prod_fiber_pow {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ)
    {n : ℕ} (w : Fin n → α) :
    (∏ r : Fin n, x (w r)) =
      ∏ a : α, (x a) ^ ((Finset.univ.filter (fun r : Fin n ↦ w r = a)).card) := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := w) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ w r = a), x (w r) = x a :=
    fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]

/-- Pushforward of the `M`-fold product measure `Measure.pi (fun _ : Fin M ↦ ν)` under coordinate
summation equals `ν.convolutionPower M` for every finite measure `ν` on `ℝ`. -/
theorem map_sum_pi_eq_convolutionPower (ν : Measure ℝ) [IsFiniteMeasure ν] (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ ν).map (fun x : Fin M → ℝ ↦ ∑ j : Fin M, x j) =
      ν.convolutionPower M := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [Measure.charFun_convolutionPower, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun x : Fin M → ℝ ↦ Complex.exp ((t : ℂ) * ((∑ j : Fin M, x j : ℝ) : ℂ) *
      Complex.I)) =
      fun x : Fin M → ℝ ↦ ∏ j : Fin M, Complex.exp ((t : ℂ) * (x j : ℂ) * Complex.I) := by
    ext x; push_cast; rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hrew, integral_fintype_prod_eq_pow (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)),
    Fintype.card_fin, ← charFun_apply_real]

/-- **Master Convolution-Power Polynomial Moment Identity**: for any probability measure `ν` on `ℝ`
with integrable polynomial moments, `∫ s^n ∂(ν.convolutionPower M)` decomposes over multiplicity
vectors `s ∈ multCountVecs n n u`. -/
theorem integral_pow_convolutionPower_eq_sum_multVec (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν) (M n : ℕ) :
    (∫ s : ℝ, s ^ n ∂(ν.convolutionPower M)) =
      ∑ u ∈ Finset.range (n + 1),
        (n.factorial : ℝ) * (u.factorial : ℝ) * ((M.choose u : ℕ) : ℝ) *
          ∑ s ∈ multCountVecs n n u,
            ∏ i : Fin n, (∫ x : ℝ, x ^ (i.1 + 1) ∂ν) ^ (s i) /
              (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  rw [← map_sum_pi_eq_convolutionPower ν M,
    integral_map (by fun_prop) (continuous_pow n).aestronglyMeasurable]
  simp_rw [sum_pow_eq_sum_pi, prod_apply_eq_prod_fiber_pow]
  rw [integral_finsetSum _ (fun w _ ↦ Integrable.fintype_prod fun a ↦ hint _)]
  have hprod_int : ∀ w : Fin n → Fin M,
      (∫ x : Fin M → ℝ, ∏ a : Fin M, x a ^ (Finset.univ.filter (fun r ↦ w r = a)).card
        ∂(Measure.pi fun _ : Fin M ↦ ν)) =
      ∏ a : Fin M, ∫ y : ℝ, y ^ (Finset.univ.filter (fun r ↦ w r = a)).card ∂ν :=
    fun w ↦ integral_fintype_prod_eq_prod
      (fun (a : Fin M) (y : ℝ) ↦ y ^ (Finset.univ.filter (fun r ↦ w r = a)).card)
  simp_rw [hprod_int]
  rw [sum_prod_fiber_eq_sum_multVec (Fin M) n (fun m ↦ ∫ x : ℝ, x ^ m ∂ν)]
  have hg0 : (∫ x : ℝ, x ^ 0 ∂ν) = 1 := by simp [probReal_univ]
  rw [Fintype.card_fin, hg0]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_multCountVecs] at hs
  rw [card_seqsOfMultVec_real (Fin M) hs, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hprod : (∏ i : Fin n, 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) *
      (∏ i : Fin n, (∫ x : ℝ, x ^ (i.1 + 1) ∂ν) ^ (s i)) =
      ∏ i : Fin n, (∫ x : ℝ, x ^ (i.1 + 1) ∂ν) ^ (s i) /
        (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [one_pow, mul_one, ← hprod]; ring

/-- Real-valued `Bernoulli(p)` probability measure `(1 - p) δ_0 + p δ_1` (`0 ≤ p ≤ 1`). -/
noncomputable def bernoulliRealMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- For `0 ≤ p ≤ 1`, `bernoulliRealMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliRealMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliRealMeasure p) := by
  refine ⟨?_⟩
  simp only [bernoulliRealMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- **Equation `(8.11)` Bernoulli Sum `(k - 1)`-th Moment Expansion**: for `2 ≤ k`, `0 ≤ p ≤ 1`,
and `M = k (q - 1) + 1`, the `(k - 1)`-th moment of the sum of `M` i.i.d. `Bernoulli(p)` random
variables equals `(8.11)`. -/
theorem integral_pow_bernoulliSumMeasure {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∫ s : ℝ, s ^ (k - 1) ∂((bernoulliRealMeasure p).convolutionPower (k * (q - 1) + 1))) =
      ∑ u ∈ Finset.Icc 1 (k - 1),
        ((k - 1).factorial : ℝ) * (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
          ∑ s ∈ multCountVecs (k - 1) (k - 1) u,
            ∏ i : Fin (k - 1), p ^ (s i) /
              (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
  have : IsProbabilityMeasure (bernoulliRealMeasure p) :=
    isProbabilityMeasure_bernoulliRealMeasure hp0 hp1
  have hint0 : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (Measure.dirac (0 : ℝ)) :=
    fun m ↦ integrable_dirac (f := fun x : ℝ ↦ x ^ m) (a := 0) (by simp)
  have hint1 : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (Measure.dirac (1 : ℝ)) :=
    fun m ↦ integrable_dirac (f := fun x : ℝ ↦ x ^ m) (a := 1) (by simp)
  have hint : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (bernoulliRealMeasure p) := fun m ↦ by
    unfold bernoulliRealMeasure
    exact Integrable.add_measure
      ((hint0 m).smul_measure ENNReal.ofReal_ne_top)
      ((hint1 m).smul_measure ENNReal.ofReal_ne_top)
  have hmom : ∀ m : ℕ, 1 ≤ m → (∫ x : ℝ, x ^ m ∂(bernoulliRealMeasure p)) = p := fun m hm ↦ by
    unfold bernoulliRealMeasure
    rw [integral_add_measure
      ((hint0 m).smul_measure ENNReal.ofReal_ne_top)
      ((hint1 m).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      zero_pow (by omega), one_pow, smul_zero, zero_add, ENNReal.toReal_ofReal hp0, smul_eq_mul,
      mul_one]
  rw [integral_pow_convolutionPower_eq_sum_multVec (bernoulliRealMeasure p) hint,
    show k - 1 + 1 = k by omega]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), multCountVecs_zero_eq_empty (by omega : 1 ≤ k - 1),
    Finset.sum_empty, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hmom (i.1 + 1) (by omega)]

/-- **Repaired Homogeneous Bernoulli Moment Bound (`(8.12)`)**: for `2 ≤ k`, `2 ≤ q`, and `0 ≤ V₀`,
including the `2^{k - 1}` orientation factor from `(2.18)` gives
`Φ_k^{(q, 1)} ≤ 2^{k - 1} q^{2 k - 1} V₀^{k (q - 1) + 1} / (k (q - 1) + 1) *
  ∫ s^{k - 1} d((bernoulliRealMeasure (1 / (q - 1))).convolutionPower (k (q - 1) + 1))`. -/
theorem denseWalkCumulantLimitZero_le_bernoulliMoment {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    {V₀ : ℝ} (hV₀ : 0 ≤ V₀) :
    denseWalkCumulantLimitZero V₀ k q ≤
      ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) * V₀ ^ (k * (q - 1) + 1) /
        ((k * (q - 1) + 1 : ℕ) : ℝ)) *
        ∫ s : ℝ, s ^ (k - 1) ∂((bernoulliRealMeasure (1 / ((q : ℝ) - 1))).convolutionPower
          (k * (q - 1) + 1)) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  have hp0 : 0 ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one hq1_pos.le
  have hp1 : 1 / ((q : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hq1_pos.le
  rw [← denseWalkCumulantLimitOne_const (by omega : 1 ≤ k) q (V := fun _ ↦ V₀) (fun _ _ ↦ rfl),
    denseWalkCumulantLimitOne_eq_sum_Icc _ hk q, integral_pow_bernoulliSumMeasure hk q hp0 hp1,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have huk1 : u ≤ k - 1 := (Finset.mem_Icc.mp hu).2
  rw [← mul_assoc _ (_ * _), Finset.mul_sum, ← mul_assoc _ (_ * _), Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hsum_s : ∑ i : Fin (k - 1), s i = u := (mem_multCountVecs.mp hs).1
  have hlhs_p : V₀ ^ (k * (q - 1) + 1 - u) *
      (∏ i : Fin (k - 1), (V₀ / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ)) =
      V₀ ^ (k * (q - 1) + 1) *
        ∏ i : Fin (k - 1), 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
    have h1 : ∀ i : Fin (k - 1),
        (V₀ / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ) =
        V₀ ^ (s i) * (1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) :=
      fun i ↦ by rw [div_pow]; ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_s, ← mul_assoc, ← pow_add]
    have hu_le : u ≤ k * (q - 1) + 1 :=
      (huk1.trans ((Nat.sub_le k 1).trans
        (Nat.le_mul_of_pos_right k (by omega : 0 < q - 1)))).trans (Nat.le_succ _)
    rw [Nat.sub_add_cancel hu_le]
  have hrhs_p : (∏ i : Fin (k - 1), (1 / ((q : ℝ) - 1)) ^ (s i) /
        (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) =
      (1 / ((q : ℝ) - 1)) ^ u *
        ∏ i : Fin (k - 1), 1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) := by
    have h1 : ∀ i : Fin (k - 1),
        (1 / ((q : ℝ) - 1)) ^ (s i) /
          (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) =
        (1 / ((q : ℝ) - 1)) ^ (s i) *
          (1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) :=
      fun _ ↦ by ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_s]
  rw [hlhs_p, hrhs_p]
  set P₀ : ℝ := ∏ i : Fin (k - 1),
    1 / (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))
  have hq_ineq : (q : ℝ) ^ k ≤ (q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1)) ^ u := by
    have hle : ((q : ℝ) - 1) ^ u ≤ (q : ℝ) ^ (k - 1) :=
      (pow_le_pow_right₀ (by linarith) huk1).trans (pow_le_pow_left₀ hq1_pos.le (by linarith) _)
    have hpos_qu : 0 < ((q : ℝ) - 1) ^ u := pow_pos hq1_pos u
    rw [one_div_pow]
    calc (q : ℝ) ^ k
        = (q : ℝ) ^ k * (((q : ℝ) - 1) ^ u * (((q : ℝ) - 1) ^ u)⁻¹) := by
          rw [mul_inv_cancel₀ hpos_qu.ne', mul_one]
      _ ≤ (q : ℝ) ^ k * ((q : ℝ) ^ (k - 1) * (((q : ℝ) - 1) ^ u)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1) ^ u) := by
          rw [← mul_assoc, ← pow_add, show k + (k - 1) = 2 * k - 1 by omega, one_div]
  set C₀ : ℝ := ((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
    (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) * V₀ ^ (k * (q - 1) + 1) * P₀
  have hC₀_nn : 0 ≤ C₀ := by
    have hP₀_nn : 0 ≤ P₀ := Finset.prod_nonneg fun _ _ ↦ by positivity
    dsimp [C₀]; positivity
  calc ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ((k - 1).factorial : ℝ) /
          ((k * (q - 1) + 1 : ℕ) : ℝ)) *
          ((u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
          (V₀ ^ (k * (q - 1) + 1) * P₀)
      = (q : ℝ) ^ k * C₀ := by dsimp [C₀]; ring
    _ ≤ ((q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1)) ^ u) * C₀ :=
        mul_le_mul_of_nonneg_right hq_ineq hC₀_nn
    _ = ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) * V₀ ^ (k * (q - 1) + 1) /
          ((k * (q - 1) + 1 : ℕ) : ℝ)) *
          (((k - 1).factorial : ℝ) * (u.factorial : ℝ) *
            (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
          ((1 / ((q : ℝ) - 1)) ^ u * P₀) := by dsimp [C₀]; ring

/-- Jump weight `κ(x) = 1 + ψ(x)^2` of Section 8.2 (line 4105). -/
noncomputable def walkJumpWeight (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 + (ψ x) ^ 2

/-- Density `f(x) = (V_1)⁻¹ * (1 + ψ(x)^2) e^{-ψ(x)^2}` of `ζ` in Section 8.2 (line 4107). -/
noncomputable def walkBaseDensity (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (profileMoment ψ 1)⁻¹ * edgeKernel 1 ψ 1 x

/-- **Walk Jump Probability Measure `P_κ` (`Section 8.2`, lines 4098–4108)**: pushforward of
`(walkBaseDensity ψ) dx` on `ℝ` under `walkJumpWeight ψ`. -/
noncomputable def walkJumpMeasure (ψ : ℝ → ℝ) : Measure ℝ :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (walkBaseDensity ψ x))).map (walkJumpWeight ψ)

/-- Definitional unfolding of `walkJumpMeasure`. -/
theorem walkJumpMeasure_def (ψ : ℝ → ℝ) :
    walkJumpMeasure ψ =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (walkBaseDensity ψ x))).map
        (walkJumpWeight ψ) := rfl

/-- When `IsInteractionProfile ψ` and `HasAllProfileMoments ψ`, `walkJumpMeasure ψ` is a probability
measure. -/
theorem isProbabilityMeasure_walkJumpMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) :
    IsProbabilityMeasure (walkJumpMeasure ψ) := by
  have hV1_pos : 0 < profileMoment ψ 1 := profileMoment_pos hψ.continuous hmom 1
  have hbase_nn : ∀ x : ℝ, 0 ≤ walkBaseDensity ψ x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hV1_pos.le) (edgeKernel_nonneg zero_le_one ψ 1 x)
  have hbase_int : Integrable (walkBaseDensity ψ) volume :=
    (integrable_edgeKernel hψ.continuous hmom 1 1).const_mul _
  have hbase_prob : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (walkBaseDensity ψ x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hbase_int (ae_of_all _ hbase_nn)]
    unfold walkBaseDensity
    rw [integral_const_mul, ← profileMomentAlpha_def, profileMomentAlpha_one_left,
      inv_mul_cancel₀ hV1_pos.ne', ENNReal.ofReal_one]
  have hw_cont : Continuous (walkJumpWeight ψ) :=
    continuous_const.add (hψ.continuous.pow 2)
  rw [walkJumpMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply_of_aemeasurable hw_cont.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Polynomial moments of `walkJumpMeasure ψ` (`lines 4100–4103`):
`∫ κ^m ∂(walkJumpMeasure ψ) = profileMoment ψ (m + 1) / profileMoment ψ 1`. -/
theorem integrable_and_integral_pow_walkJumpMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) :
    (∀ m : ℕ, Integrable (fun s : ℝ ↦ s ^ m) (walkJumpMeasure ψ)) ∧
    (∀ m : ℕ, (∫ s : ℝ, s ^ m ∂(walkJumpMeasure ψ)) =
      profileMoment ψ (m + 1) / profileMoment ψ 1) := by
  have hV1_pos : 0 < profileMoment ψ 1 := profileMoment_pos hψ.continuous hmom 1
  have hbase_nn : ∀ x : ℝ, 0 ≤ walkBaseDensity ψ x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hV1_pos.le) (edgeKernel_nonneg zero_le_one ψ 1 x)
  have hw_cont : Continuous (walkJumpWeight ψ) := continuous_const.add (hψ.continuous.pow 2)
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (walkBaseDensity ψ x)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (continuous_edgeKernel hψ.continuous 1 1)).measurable
  have hpt : ∀ (m : ℕ) (x : ℝ), walkBaseDensity ψ x * (walkJumpWeight ψ x) ^ m =
      (profileMoment ψ 1)⁻¹ * edgeKernel 1 ψ (m + 1) x := fun m x ↦ by
    unfold walkBaseDensity walkJumpWeight
    simp only [edgeKernel_def, one_mul, pow_succ]; ring
  have hint_all : ∀ m : ℕ, Integrable (fun s : ℝ ↦ s ^ m) (walkJumpMeasure ψ) := fun m ↦ by
    rw [walkJumpMeasure_def,
      integrable_map_measure (continuous_pow m).aestronglyMeasurable hw_cont.aemeasurable,
      integrable_withDensity_iff hf_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ((integrable_edgeKernel hψ.continuous hmom 1 (m + 1)).const_mul
      (profileMoment ψ 1)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    dsimp [Function.comp]
    rw [ENNReal.toReal_ofReal (hbase_nn x), mul_comm ((walkJumpWeight ψ x) ^ m), hpt m x]
  refine ⟨hint_all, fun m ↦ ?_⟩
  rw [walkJumpMeasure_def,
    integral_map hw_cont.aemeasurable (continuous_pow m).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (walkBaseDensity ψ x)).toReal •
      (walkJumpWeight ψ x) ^ m) =
      fun x : ℝ ↦ (profileMoment ψ 1)⁻¹ * edgeKernel 1 ψ (m + 1) x := by
    ext x; rw [ENNReal.toReal_ofReal (hbase_nn x), smul_eq_mul, hpt m x]
  rw [hcongr, integral_const_mul, ← profileMomentAlpha_def,
    profileMomentAlpha_one_left, div_eq_inv_mul]

/-- Thinned single-step law of `κ_i \hat ξ_i` (`(8.12)–(8.13)`): with probability `1 / (q - 1)`
(`q ≥ 2`, else `1`) draws from `walkJumpMeasure ψ`, and equals `0` otherwise. -/
noncomputable def thinnedWalkJumpMeasure (ψ : ℝ → ℝ) (q : ℕ) : Measure ℝ :=
  let p : ℝ := if 2 ≤ q then 1 / ((q : ℝ) - 1) else 1
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • walkJumpMeasure ψ

/-- Law of `Λ_k^{(q)} = ∑_{i = 1}^{k (q - 1) + 1} κ_i \hat ξ_i` (`lines 4125–4128`). -/
noncomputable def walkJumpSumMeasure (ψ : ℝ → ℝ) (k q : ℕ) : Measure ℝ :=
  (thinnedWalkJumpMeasure ψ q).convolutionPower (k * (q - 1) + 1)

/-- For `IsInteractionProfile ψ` and `HasAllProfileMoments ψ`, `thinnedWalkJumpMeasure ψ q` is a
probability measure. -/
theorem isProbabilityMeasure_thinnedWalkJumpMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) (q : ℕ) :
    IsProbabilityMeasure (thinnedWalkJumpMeasure ψ q) := by
  have : IsProbabilityMeasure (walkJumpMeasure ψ) := isProbabilityMeasure_walkJumpMeasure hψ hmom
  refine ⟨?_⟩
  unfold thinnedWalkJumpMeasure
  set p : ℝ := if 2 ≤ q then 1 / ((q : ℝ) - 1) else 1
  have hp0 : 0 ≤ p := by
    dsimp [p]; split_ifs with hq
    · have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      exact div_nonneg zero_le_one (by linarith)
    · exact zero_le_one
  have hp1 : p ≤ 1 := by
    dsimp [p]; split_ifs with hq
    · have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · exact le_rfl
  simp only [add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- For `IsInteractionProfile ψ` and `HasAllProfileMoments ψ`, `walkJumpSumMeasure ψ k q` is a
probability measure. -/
theorem isProbabilityMeasure_walkJumpSumMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) (k q : ℕ) :
    IsProbabilityMeasure (walkJumpSumMeasure ψ k q) := by
  have := isProbabilityMeasure_thinnedWalkJumpMeasure hψ hmom q
  unfold walkJumpSumMeasure
  infer_instance

/-- Positive-order moments of `thinnedWalkJumpMeasure ψ q` (`2 ≤ q`, `1 ≤ m`):
`∫ x^m ∂(thinnedWalkJumpMeasure ψ q) = (1 / (q - 1)) * (V_{m + 1} / V_1)`. -/
theorem integrable_and_integral_pow_thinnedWalkJumpMeasure {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ) {q : ℕ} (hq : 2 ≤ q) :
    (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (thinnedWalkJumpMeasure ψ q)) ∧
    (∀ m : ℕ, 1 ≤ m → (∫ x : ℝ, x ^ m ∂(thinnedWalkJumpMeasure ψ q)) =
      (1 / ((q : ℝ) - 1)) * (profileMoment ψ (m + 1) / profileMoment ψ 1)) := by
  obtain ⟨hintJ, hmomJ⟩ := integrable_and_integral_pow_walkJumpMeasure hψ hmom
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hp_nn : 0 ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hint0 : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) (Measure.dirac (0 : ℝ)) :=
    fun m ↦ integrable_dirac (f := fun x : ℝ ↦ x ^ m) (a := 0) (by simp)
  refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
  · unfold thinnedWalkJumpMeasure
    exact Integrable.add_measure
      ((hint0 m).smul_measure ENNReal.ofReal_ne_top)
      ((hintJ m).smul_measure ENNReal.ofReal_ne_top)
  · unfold thinnedWalkJumpMeasure
    simp only [hq, ↓reduceIte]
    rw [integral_add_measure
      ((hint0 m).smul_measure ENNReal.ofReal_ne_top)
      ((hintJ m).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, zero_pow (by omega),
      smul_zero, zero_add, ENNReal.toReal_ofReal hp_nn, smul_eq_mul, hmomJ m]

/-- **Repaired Equation `(8.13)` Upper Bound**: for `2 ≤ k`, `2 ≤ q`, `IsInteractionProfile ψ`,
and `HasAllProfileMoments ψ`, including the `2^{k - 1}` orientation factor from `(2.18)` gives
`Ξ_k^{(q, 1)} ≤ 2^{k - 1} q^{2 k - 1} V_1^{k (q - 1) + 1} / (k (q - 1) + 1) *
  E[(Λ_k^{(q)})^{k - 1}]`. -/
theorem denseWalkCumulantLimitOne_le_walkJumpSumMoment {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ) :
    denseWalkCumulantLimitOne (profileMoment ψ) k q ≤
      ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) * (profileMoment ψ 1) ^ (k * (q - 1) + 1) /
        ((k * (q - 1) + 1 : ℕ) : ℝ)) *
        ∫ s : ℝ, s ^ (k - 1) ∂(walkJumpSumMeasure ψ k q) := by
  have := isProbabilityMeasure_thinnedWalkJumpMeasure hψ hmom q
  obtain ⟨hintT, hmomT⟩ := integrable_and_integral_pow_thinnedWalkJumpMeasure hψ hmom hq
  have hV_pos : ∀ m : ℕ, 0 < profileMoment ψ m := fun m ↦ profileMoment_pos hψ.continuous hmom m
  have hV1_pos : 0 < profileMoment ψ 1 := hV_pos 1
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  rw [walkJumpSumMeasure, integral_pow_convolutionPower_eq_sum_multVec _ hintT,
    show k - 1 + 1 = k by omega]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), multCountVecs_zero_eq_empty (by omega : 1 ≤ k - 1),
    Finset.sum_empty, mul_zero, zero_add, denseWalkCumulantLimitOne_eq_sum_Icc _ hk q,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have huk1 : u ≤ k - 1 := (Finset.mem_Icc.mp hu).2
  rw [← mul_assoc _ (_ * _), Finset.mul_sum, ← mul_assoc _ (_ * _), Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hsum_s : ∑ i : Fin (k - 1), s i = u := (mem_multCountVecs.mp hs).1
  have hprod_eq : (∏ i : Fin (k - 1),
      (∫ x : ℝ, x ^ (i.1 + 1) ∂thinnedWalkJumpMeasure ψ q) ^ (s i) /
        (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i)))) =
      ((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) *
        ∏ i : Fin (k - 1),
          (profileMoment ψ (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) /
            ((s i).factorial : ℝ) := by
    have h1 : ∀ i : Fin (k - 1),
        (∫ x : ℝ, x ^ (i.1 + 1) ∂thinnedWalkJumpMeasure ψ q) ^ (s i) /
          (((s i).factorial : ℝ) * (((i.1 + 1).factorial : ℝ) ^ (s i))) =
        ((1 / ((q : ℝ) - 1)) ^ (s i) * ((profileMoment ψ 1)⁻¹) ^ (s i)) *
          ((profileMoment ψ (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) /
            ((s i).factorial : ℝ)) := fun i ↦ by
      rw [hmomT (i.1 + 1) (by omega), mul_pow, div_pow, div_pow]; ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, hsum_s]
  rw [hprod_eq]
  set P : ℝ := ∏ i : Fin (k - 1),
    (profileMoment ψ (i.1 + 2) / ((i.1 + 1).factorial : ℝ)) ^ (s i) / ((s i).factorial : ℝ)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ by have := hV_pos (i.1 + 2); positivity
  have hV1_cancel : (profileMoment ψ 1) ^ (k * (q - 1) + 1) * ((profileMoment ψ 1)⁻¹) ^ u =
      (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) := by
    have hu_le : u ≤ k * (q - 1) + 1 :=
      (huk1.trans ((Nat.sub_le k 1).trans
        (Nat.le_mul_of_pos_right k (by omega : 0 < q - 1)))).trans (Nat.le_succ _)
    conv_lhs => rw [show k * (q - 1) + 1 = (k * (q - 1) + 1 - u) + u by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hV1_pos.ne', one_pow, mul_one]
  have hq_ineq : (q : ℝ) ^ k ≤ (q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1)) ^ u := by
    have hstep1 : ((q : ℝ) - 1) ^ u ≤ ((q : ℝ) - 1) ^ (k - 1) :=
      pow_le_pow_right₀ (by linarith) huk1
    have hstep2 : ((q : ℝ) - 1) ^ (k - 1) ≤ (q : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ hq1_pos.le (by linarith) _
    have hle : ((q : ℝ) - 1) ^ u ≤ (q : ℝ) ^ (k - 1) := hstep1.trans hstep2
    have hpos_qu : 0 < ((q : ℝ) - 1) ^ u := pow_pos hq1_pos u
    rw [one_div_pow]
    calc (q : ℝ) ^ k
        = (q : ℝ) ^ k * (((q : ℝ) - 1) ^ u * (((q : ℝ) - 1) ^ u)⁻¹) := by
          rw [mul_inv_cancel₀ hpos_qu.ne', mul_one]
      _ ≤ (q : ℝ) ^ k * ((q : ℝ) ^ (k - 1) * (((q : ℝ) - 1) ^ u)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1) ^ u) := by
          rw [← mul_assoc, ← pow_add, show k + (k - 1) = 2 * k - 1 by omega, one_div]
  set C : ℝ := ((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
    (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
    (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hlhs : ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ k * ((k - 1).factorial : ℝ) /
      ((k * (q - 1) + 1 : ℕ) : ℝ)) *
      ((u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
      ((profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P) = (q : ℝ) ^ k * C := by
    dsimp [C]; ring
  have hrhs : ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) *
      (profileMoment ψ 1) ^ (k * (q - 1) + 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
      (((k - 1).factorial : ℝ) * (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
      (((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) * P) =
      ((q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1)) ^ u) * C := by
    have h1 : (profileMoment ψ 1) ^ (k * (q - 1) + 1) *
        (((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) * P) =
        (1 / ((q : ℝ) - 1)) ^ u * (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P := by
      calc (profileMoment ψ 1) ^ (k * (q - 1) + 1) *
              (((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) * P)
          = (1 / ((q : ℝ) - 1)) ^ u *
              ((profileMoment ψ 1) ^ (k * (q - 1) + 1) * ((profileMoment ψ 1)⁻¹) ^ u) * P := by ring
        _ = (1 / ((q : ℝ) - 1)) ^ u * (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P := by
            rw [hV1_cancel]
    dsimp [C]
    calc ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) *
            (profileMoment ψ 1) ^ (k * (q - 1) + 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
            (((k - 1).factorial : ℝ) * (u.factorial : ℝ) *
              (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
            (((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) * P)
        = ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
            (((k - 1).factorial : ℝ) * (u.factorial : ℝ) *
              (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
            ((profileMoment ψ 1) ^ (k * (q - 1) + 1) *
              (((1 / ((q : ℝ) - 1)) ^ u * ((profileMoment ψ 1)⁻¹) ^ u) * P)) := by ring
      _ = ((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
            (((k - 1).factorial : ℝ) * (u.factorial : ℝ) *
              (((k * (q - 1) + 1).choose u : ℕ) : ℝ)) *
            ((1 / ((q : ℝ) - 1)) ^ u * (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P) := by
          rw [h1]
      _ = ((q : ℝ) ^ (2 * k - 1) * (1 / ((q : ℝ) - 1)) ^ u) *
            (((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
              (u.factorial : ℝ) * (((k * (q - 1) + 1).choose u : ℕ) : ℝ) *
              (profileMoment ψ 1) ^ (k * (q - 1) + 1 - u) * P) := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right hq_ineq hC_nn

/-- **Discrepancy Witness for Literal Equation `(8.13)` (Missing `2^{k - 1}`)**: at `(k, q) =
(2, 3)`, for every `IsInteractionProfile ψ` with `HasAllProfileMoments ψ`, the literal right-hand
side of `(8.13)` equals `(27 / 2) V_1^4 V_2`, strictly smaller than
`Ξ_2^{(3, 1)} = 18 V_1^4 V_2`. -/
theorem printed_walkJumpSumBound_lt_denseWalkCumulantLimitOne {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ) :
    (((3 : ℝ) ^ (2 * 2 - 1) * (profileMoment ψ 1) ^ (2 * (3 - 1) + 1) /
      ((2 * (3 - 1) + 1 : ℕ) : ℝ)) *
      ∫ s : ℝ, s ^ (2 - 1) ∂(walkJumpSumMeasure ψ 2 3)) <
      denseWalkCumulantLimitOne (profileMoment ψ) 2 3 := by
  have := isProbabilityMeasure_thinnedWalkJumpMeasure hψ hmom 3
  obtain ⟨hintT, hmomT⟩ :=
    integrable_and_integral_pow_thinnedWalkJumpMeasure hψ hmom (q := 3) (by omega)
  have hV1 : 0 < profileMoment ψ 1 := profileMoment_pos hψ.continuous hmom 1
  have hV2 : 0 < profileMoment ψ 2 := profileMoment_pos hψ.continuous hmom 2
  have hm1 : multCountVecs 1 1 1 = {fun _ ↦ 1} := by
    ext s; simp only [mem_multCountVecs, isMultCountVec_iff, Fin.sum_univ_one, Fin.val_zero,
      zero_add, one_mul, and_self, Finset.mem_singleton]
    exact ⟨fun hs ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hs, fun h ↦ by rw [h]⟩
  have hint_eval : (∫ s : ℝ, s ^ 1 ∂(walkJumpSumMeasure ψ 2 3)) =
      (5 / 2 : ℝ) * (profileMoment ψ 2 / profileMoment ψ 1) := by
    rw [walkJumpSumMeasure, integral_pow_convolutionPower_eq_sum_multVec _ hintT]
    have hr2 : Finset.range 2 = {0, 1} := by decide
    rw [hr2, Finset.sum_pair (by decide), multCountVecs_zero_eq_empty le_rfl, Finset.sum_empty,
      hm1, Finset.sum_singleton, Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add]
    rw [hmomT 1 le_rfl]
    norm_num; ring
  rw [show (2 - 1 : ℕ) = 1 from rfl, hint_eval, denseWalkCumulantLimitOne_two (by omega)]
  have halg : (((3 : ℝ) ^ (2 * 2 - 1) * (profileMoment ψ 1) ^ (2 * (3 - 1) + 1) /
      ((2 * (3 - 1) + 1 : ℕ) : ℝ)) *
      ((5 / 2 : ℝ) * (profileMoment ψ 2 / profileMoment ψ 1))) =
      (27 / 2 : ℝ) * (profileMoment ψ 1) ^ 4 * profileMoment ψ 2 := by
    norm_num; field_simp [hV1.ne']
  rw [halg]
  have hrhs : 2 * ((3 : ℕ) : ℝ) ^ 2 * (profileMoment ψ 1) ^ (2 * 3 - 2) * profileMoment ψ 2 =
      18 * (profileMoment ψ 1) ^ 4 * profileMoment ψ 2 := by norm_num
  rw [hrhs]
  have hpos4 : 0 < (profileMoment ψ 1) ^ 4 * profileMoment ψ 2 := by positivity
  linarith

private lemma tendsto_one_add_div_pow_walkJump (w : ℂ) (k : ℕ) :
    Tendsto (fun q : ℕ ↦ (1 + w / (((q : ℝ) - 1 : ℝ) : ℂ)) ^ (k * (q - 1) + 1))
      atTop (𝓝 (Complex.exp ((k : ℂ) * w))) := by
  let f : ℝ → ℂ := fun x ↦ 1 + (x : ℂ) * w
  have hf0 : f 0 = 1 := by simp [f]
  have hf_slit : f 0 ∈ Complex.slitPlane := by
    rw [hf0, Complex.mem_slitPlane_iff]; left; norm_num
  have hf_deriv : HasDerivAt f w 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const w).const_add (1 : ℂ)
    simpa only [f, Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using h
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Complex.log (f x)) w 0 := by
    simpa [hf0, div_one] using hf_deriv.clog_real hf_slit
  have hslope := hlog_deriv.tendsto_slope_zero
  simp only [zero_add, hf0, Complex.log_one, sub_zero] at hslope
  have hxq_0 : Tendsto (fun q : ℕ ↦ ((q : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      tendsto_natCast_atTop_atTop |>.congr fun q ↦ by ring)
  have hxq_nhdsNE : Tendsto (fun q : ℕ ↦ ((q : ℝ) - 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxq_0 (by
      filter_upwards [eventually_ge_atTop 2] with q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      exact inv_ne_zero (by linarith))
  have hq_log := hslope.comp hxq_nhdsNE
  have hlog_cont : Tendsto (fun q : ℕ ↦ Complex.log (f (((q : ℝ) - 1)⁻¹))) atTop (𝓝 0) := by
    have h := hlog_deriv.continuousAt.tendsto.comp hxq_0
    rwa [hf0, Complex.log_one] at h
  have hexp_arg : Tendsto (fun q : ℕ ↦
      ((k * (q - 1) + 1 : ℕ) : ℂ) * Complex.log (f (((q : ℝ) - 1)⁻¹)))
      atTop (𝓝 ((k : ℂ) * w)) := by
    have hlin := ((tendsto_const_nhds (x := (k : ℂ))).mul hq_log).add hlog_cont
    rw [add_zero] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    dsimp [Function.comp]
    rw [inv_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    push_cast; ring
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
  have hball : ∀ᶠ q : ℕ in atTop, ‖((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w‖ < 1 := by
    have h0 : Tendsto (fun q : ℕ ↦ ‖((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w‖) atTop (𝓝 0) := by
      simpa [Function.comp] using
        ((Complex.continuous_ofReal.tendsto 0).comp hxq_0 |>.mul_const w).norm
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 2, hball] with q hq hnorm
  dsimp [Function.comp, f]
  have hne : (1 : ℂ) + ((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = ‖((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w‖ := by
      have : ((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  have hdiv : (1 : ℂ) + w / (((q : ℝ) - 1 : ℝ) : ℂ) =
      1 + ((((q : ℝ) - 1)⁻¹ : ℝ) : ℂ) * w := by
    push_cast; rw [div_eq_inv_mul]
  conv_rhs => rw [hdiv, ← Complex.exp_log hne, ← Complex.exp_nat_mul]

/-- `walkJumpSumMeasure ψ k q` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def walkJumpSumProbMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) (k q : ℕ) : ProbabilityMeasure ℝ :=
  ⟨walkJumpSumMeasure ψ k q, isProbabilityMeasure_walkJumpSumMeasure hψ hmom k q⟩

/-- Limiting `compoundPoissonMeasure k (walkJumpMeasure ψ)` packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def walkCompoundPoissonProbMeasure {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) (k : ℕ) : ProbabilityMeasure ℝ :=
  have : IsProbabilityMeasure (walkJumpMeasure ψ) := isProbabilityMeasure_walkJumpMeasure hψ hmom
  ⟨compoundPoissonMeasure (k : ℝ≥0) (walkJumpMeasure ψ), inferInstance⟩

/-- **Equation `(8.14)` Compound Poisson Weak Convergence**: for every `k : ℕ`,
`IsInteractionProfile ψ`, and `HasAllProfileMoments ψ`, as `q → ∞`, the law
`walkJumpSumProbMeasure hψ hmom k q` of `Λ_k^{(q)}` converges weakly in `ProbabilityMeasure ℝ` to
`walkCompoundPoissonProbMeasure hψ hmom k` (whose mean is `k * (V_2 / V_1)`). -/
theorem tendsto_walkJumpSumMeasure_compoundPoisson (k : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ) :
    Tendsto (fun q : ℕ ↦ walkJumpSumProbMeasure hψ hmom k q) atTop
      (𝓝 (walkCompoundPoissonProbMeasure hψ hmom k)) ∧
    ((∫ s : ℝ, s ∂(compoundPoissonMeasure (k : ℝ≥0) (walkJumpMeasure ψ))) =
      (k : ℝ) * (profileMoment ψ 2 / profileMoment ψ 1)) := by
  have : IsProbabilityMeasure (walkJumpMeasure ψ) := isProbabilityMeasure_walkJumpMeasure hψ hmom
  obtain ⟨hintJ, hmomJ⟩ := integrable_and_integral_pow_walkJumpMeasure hψ hmom
  refine ⟨ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_, ?_⟩
  · simp only [walkJumpSumProbMeasure, walkCompoundPoissonProbMeasure, ProbabilityMeasure.coe_mk,
      charFun_compoundPoissonMeasure, NNReal.coe_natCast, Complex.ofReal_natCast]
    have hlim := tendsto_one_add_div_pow_walkJump (charFun (walkJumpMeasure ψ) t - 1) k
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have := isProbabilityMeasure_thinnedWalkJumpMeasure hψ hmom q
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    have hp0 : 0 ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have hp1 : 1 / ((q : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    rw [walkJumpSumMeasure, Measure.charFun_convolutionPower]
    congr 1
    have hcf : charFun (thinnedWalkJumpMeasure ψ q) t =
        1 + (charFun (walkJumpMeasure ψ) t - 1) / (((q : ℝ) - 1 : ℝ) : ℂ) := by
      rw [charFun_apply_real, thinnedWalkJumpMeasure]
      simp only [hq, ↓reduceIte]
      have hint_exp : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] →
          Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := fun μ _ ↦ by
        simpa using TauCeti.integrable_exp_inner_mul_I (μ := μ) t
      rw [integral_add_measure
        ((hint_exp _).smul_measure ENNReal.ofReal_ne_top)
        ((hint_exp _).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, Complex.ofReal_zero,
        mul_zero, zero_mul, Complex.exp_zero, ← charFun_apply_real,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
        Complex.real_smul, Complex.real_smul]
      push_cast; ring
    exact hcf.symm
  · have hcp := (integral_pow_compoundPoissonMeasure_eq_bellMoment
      (fun j _ ↦ hintJ j) (k : ℝ≥0) 1).2
    rw [bellMoment_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, bellMoment_zero, mul_one, one_mul, zero_add] at hcp
    simp only [one_ne_zero, ↓reduceIte, NNReal.coe_natCast, pow_one] at hcp
    have h1 : (∫ x : ℝ, x ∂walkJumpMeasure ψ) = profileMoment ψ 2 / profileMoment ψ 1 := by
      simpa only [pow_one] using hmomJ 1
    rwa [h1] at hcp

/-- **Non-Asymptotic Saddle-Point / Chernoff Summability for Normalized `Y^{(1, q)}` (`(8.17)`)**:
for any `IsInteractionProfile ψ` with `HasAllProfileMoments ψ` and any `u > 0` such that
`Integrable (fun s ↦ Real.exp (u * s)) (walkJumpMeasure ψ)` (with `S_u := ∫ exp (u s) dP_κ`), the
normalized dense cumulant series `∑_{k ≥ 1} (t^k / k!) (Ξ_k^{(q, 1)} / (q^2 V_1^{q - 1})^k)` of
`(8.17)` is summable uniformly for every `2 ≤ q` whenever `|t| ≤ u / (2 * exp (S_u - 1))`. -/
theorem summable_normalizedDenseOneFreeEnergy_of_expIntegrable {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ) {u : ℝ} (hu : 0 < u)
    (hexp_int : Integrable (fun s : ℝ ↦ Real.exp (u * s)) (walkJumpMeasure ψ))
    {q : ℕ} (hq : 2 ≤ q) {t : ℝ}
    (ht : |t| ≤ u / (2 * Real.exp ((∫ s : ℝ, Real.exp (u * s) ∂walkJumpMeasure ψ) - 1))) :
    Summable (fun k : ℕ ↦ if k = 0 then 0 else
      t ^ k / (k.factorial : ℝ) *
        (denseWalkCumulantLimitOne (profileMoment ψ) k q /
          ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1)) ^ k)) := by
  have : IsProbabilityMeasure (walkJumpMeasure ψ) := isProbabilityMeasure_walkJumpMeasure hψ hmom
  have : IsProbabilityMeasure (thinnedWalkJumpMeasure ψ q) :=
    isProbabilityMeasure_thinnedWalkJumpMeasure hψ hmom q
  obtain ⟨hintT, _⟩ := integrable_and_integral_pow_thinnedWalkJumpMeasure hψ hmom hq
  have hV1_pos : 0 < profileMoment ψ 1 := profileMoment_pos hψ.continuous hmom 1
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  set Su : ℝ := ∫ s : ℝ, Real.exp (u * s) ∂walkJumpMeasure ψ
  have hint_exp0 : Integrable (fun x : ℝ ↦ Real.exp (u * x)) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (f := fun x : ℝ ↦ Real.exp (u * x)) (a := 0) (by simp)
  have hexpT_int : Integrable (fun x : ℝ ↦ Real.exp (u * x)) (thinnedWalkJumpMeasure ψ q) := by
    unfold thinnedWalkJumpMeasure
    exact Integrable.add_measure
      (hint_exp0.smul_measure ENNReal.ofReal_ne_top)
      (hexp_int.smul_measure ENNReal.ofReal_ne_top)
  have hmgf_T : (∫ x : ℝ, Real.exp (u * x) ∂thinnedWalkJumpMeasure ψ q) ≤
      Real.exp ((Su - 1) / ((q : ℝ) - 1)) := by
    have hp0 : 0 ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one hq1_pos.le
    have hp1 : 1 / ((q : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hq1_pos.le
    have heval : (∫ x : ℝ, Real.exp (u * x) ∂thinnedWalkJumpMeasure ψ q) =
        1 + (Su - 1) / ((q : ℝ) - 1) := by
      unfold thinnedWalkJumpMeasure
      simp only [hq, ↓reduceIte]
      rw [integral_add_measure
        (hint_exp0.smul_measure ENNReal.ofReal_ne_top)
        (hexp_int.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, mul_zero, Real.exp_zero,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul,
        smul_eq_mul]
      dsimp [Su]; ring
    rw [heval]
    linarith [Real.add_one_le_exp ((Su - 1) / ((q : ℝ) - 1))]
  have hT_nonneg : ∀ᵐ x ∂thinnedWalkJumpMeasure ψ q, 0 ≤ x := by
    have hmeas : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = {x : ℝ | x < 0} by ext x; simp]
    unfold thinnedWalkJumpMeasure walkJumpMeasure
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' 0 hmeas, Set.mem_ofPred_eq, lt_irrefl, Set.indicator_of_notMem,
      not_false_eq_true, smul_zero, zero_add]
    have hw_cont : Continuous (walkJumpWeight ψ) := continuous_const.add (hψ.continuous.pow 2)
    rw [Measure.map_apply hw_cont.measurable hmeas]
    have hemp : walkJumpWeight ψ ⁻¹' {x : ℝ | x < 0} = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_lt, walkJumpWeight]
      positivity
    rw [hemp, measure_empty, smul_zero]
  set C_top : ℝ := (u * profileMoment ψ 1 / 2) * Real.exp ((Su - 1) / ((q : ℝ) - 1))
  have hsum_dom : Summable (fun k : ℕ ↦ if k = 1 then |t| * profileMoment ψ 1 / (q : ℝ) ^ 2
      else C_top * (1 / (k : ℝ) ^ 2)) := by
    refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C_top).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with k hk
    have : k ≠ 1 := by omega
    simp [this]
  refine Summable.of_norm_bounded hsum_dom fun k ↦ ?_
  rcases k with _ | _ | k'
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs,
      denseWalkCumulantLimitOne_one (by omega : 1 ≤ q)]
    rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      abs_mul, abs_div, abs_of_pos (pow_pos hV1_pos q),
      abs_of_pos (mul_pos (by positivity) (pow_pos hV1_pos (q - 1)))]
    have hpow : (profileMoment ψ 1) ^ q = profileMoment ψ 1 * (profileMoment ψ 1) ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hcancel : |t| * (profileMoment ψ 1 * (profileMoment ψ 1) ^ (q - 1) /
        ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1))) =
        |t| * profileMoment ψ 1 / (q : ℝ) ^ 2 := by
      field_simp [(pow_pos hV1_pos (q - 1)).ne', (by positivity : (q : ℝ) ≠ 0)]
    rw [hcancel]
  · set k := k' + 2
    have hk2 : 2 ≤ k := by dsimp [k]; omega
    have hk_ne1 : k ≠ 1 := by omega
    have hk_ne0 : k ≠ 0 := by omega
    simp only [hk_ne0, hk_ne1, ↓reduceIte, Real.norm_eq_abs]
    have hmom_bound : (∫ s : ℝ, s ^ (k - 1) ∂(walkJumpSumMeasure ψ k q)) ≤
        (((k - 1).factorial : ℝ) / u ^ (k - 1)) *
          Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)) := by
      set M : ℕ := k * (q - 1) + 1
      rw [walkJumpSumMeasure, ← map_sum_pi_eq_convolutionPower _ M,
        integral_map (by fun_prop) (continuous_pow (k - 1)).aestronglyMeasurable]
      have hsum_int : Integrable (fun x : Fin M → ℝ ↦ (∑ j : Fin M, x j) ^ (k - 1))
          (Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q) := by
        have hrew : (fun x : Fin M → ℝ ↦ (∑ j : Fin M, x j) ^ (k - 1)) =
            fun x ↦ ∑ w ∈ (Finset.univ : Finset (Fin (k - 1) → Fin M)),
              ∏ a : Fin M, x a ^ (Finset.univ.filter (fun r : Fin (k - 1) ↦ w r = a)).card := by
          ext x; rw [sum_pow_eq_sum_pi]; simp_rw [prod_apply_eq_prod_fiber_pow]
        rw [hrew]
        exact integrable_finsetSum _ fun w _ ↦ Integrable.fintype_prod
          (f := fun (a : Fin M) (y : ℝ) ↦
            y ^ (Finset.univ.filter (fun r : Fin (k - 1) ↦ w r = a)).card)
          fun a ↦ hintT _
      have hexp_pi_int : Integrable (fun x : Fin M → ℝ ↦ Real.exp (u * ∑ j : Fin M, x j))
          (Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q) := by
        have hrew : (fun x : Fin M → ℝ ↦ Real.exp (u * ∑ j : Fin M, x j)) =
            fun x : Fin M → ℝ ↦ ∏ j : Fin M, Real.exp (u * x j) := by
          ext x; rw [Finset.mul_sum, Real.exp_sum]
        rw [hrew]
        exact Integrable.fintype_prod (μ := fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q)
          (f := fun (_ : Fin M) (y : ℝ) ↦ Real.exp (u * y)) fun _ ↦ hexpT_int
      have hae_pi_nn : ∀ᵐ x : Fin M → ℝ ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q),
          0 ≤ ∑ j : Fin M, x j := by
        have hall : ∀ᵐ x : Fin M → ℝ ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q),
            ∀ j : Fin M, 0 ≤ x j :=
          eventually_all.mpr fun j ↦ Measure.tendsto_eval_ae_ae.eventually hT_nonneg
        exact hall.mono fun x hx ↦ Finset.sum_nonneg fun j _ ↦ hx j
      have hmarkov : (u ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (∫ x : Fin M → ℝ, (∑ j : Fin M, x j) ^ (k - 1)
            ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q)) ≤
          ∫ x : Fin M → ℝ, Real.exp (u * ∑ j : Fin M, x j)
            ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q) := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hsum_int.const_mul _) hexp_pi_int (hae_pi_nn.mono fun x hx ↦ ?_)
        dsimp only
        have h1 : (u ^ (k - 1) / ((k - 1).factorial : ℝ)) * (∑ j : Fin M, x j) ^ (k - 1) =
            (u * ∑ j : Fin M, x j) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
          rw [mul_pow]; ring
        rw [h1]
        exact Real.pow_div_factorial_le_exp _ (mul_nonneg hu.le hx) (k - 1)
      have hpi_eval : (∫ x : Fin M → ℝ, Real.exp (u * ∑ j : Fin M, x j)
          ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q)) ≤
          Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)) := by
        have hprod : (∫ x : Fin M → ℝ, Real.exp (u * ∑ j : Fin M, x j)
            ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q)) =
            (∫ y : ℝ, Real.exp (u * y) ∂thinnedWalkJumpMeasure ψ q) ^ M := by
          have hrew : (fun x : Fin M → ℝ ↦ Real.exp (u * ∑ j : Fin M, x j)) =
              fun x : Fin M → ℝ ↦ ∏ j : Fin M, Real.exp (u * x j) := by
            ext x; rw [Finset.mul_sum, Real.exp_sum]
          rw [hrew, integral_fintype_prod_eq_pow (fun y : ℝ ↦ Real.exp (u * y)), Fintype.card_fin]
        rw [hprod]
        have hmgf_nn : 0 ≤ ∫ y : ℝ, Real.exp (u * y) ∂thinnedWalkJumpMeasure ψ q :=
          integral_nonneg fun _ ↦ (Real.exp_pos _).le
        calc (∫ y : ℝ, Real.exp (u * y) ∂thinnedWalkJumpMeasure ψ q) ^ M
            ≤ (Real.exp ((Su - 1) / ((q : ℝ) - 1))) ^ M :=
              pow_le_pow_left₀ hmgf_nn hmgf_T M
          _ = Real.exp ((M : ℝ) * ((Su - 1) / ((q : ℝ) - 1))) := (Real.exp_nat_mul _ M).symm
          _ = Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)) := by
              congr 1; dsimp [M]
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
              field_simp [hq1_pos.ne']
      have hcomb := hmarkov.trans hpi_eval
      have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hu_pow_pos : 0 < u ^ (k - 1) := pow_pos hu _
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hfac_pos.le hu_pow_pos.le)
      have hlhs_c : (((k - 1).factorial : ℝ) / u ^ (k - 1)) *
          ((u ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            ∫ x : Fin M → ℝ, (∑ j : Fin M, x j) ^ (k - 1)
              ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q)) =
          ∫ x : Fin M → ℝ, (∑ j : Fin M, x j) ^ (k - 1)
            ∂(Measure.pi fun _ : Fin M ↦ thinnedWalkJumpMeasure ψ q) := by
        field_simp [hfac_pos.ne', hu_pow_pos.ne']
      linarith
    have hxi_nn : 0 ≤ denseWalkCumulantLimitOne (profileMoment ψ) k q := by
      rw [← sum_maxWalkTreeDiagrams_prod_mult (by omega) (by omega)]
      exact Finset.sum_nonneg fun D _ ↦ Finset.prod_nonneg fun e _ ↦
        (profileMoment_pos hψ.continuous hmom _).le
    have hden_pos : 0 < ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1)) ^ k := by positivity
    rw [abs_mul, abs_div, abs_pow,
      abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos k)),
      abs_div, abs_of_nonneg hxi_nn, abs_of_pos hden_pos]
    have h813 := denseWalkCumulantLimitOne_le_walkJumpSumMoment hk2 hq hψ hmom
    have hstep := le_trans h813 (mul_le_mul_of_nonneg_left hmom_bound (by positivity))
    have ht_le : |t| * (2 * Real.exp (Su - 1) / u) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right ht
        (by positivity : 0 ≤ 2 * Real.exp (Su - 1) / u)
      have h2 : (u / (2 * Real.exp (Su - 1))) * (2 * Real.exp (Su - 1) / u) = 1 := by
        field_simp [hu.ne', (Real.exp_pos _).ne']
      linarith
    have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)]
    have hM_ge_k : (k : ℝ) ≤ ((k * (q - 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast ((Nat.le_mul_of_pos_right k (by omega : 0 < q - 1)).trans (Nat.le_succ _))
    have hq_le1 : (q : ℝ) ^ (2 * k - 1) / ((q : ℝ) ^ 2) ^ k ≤ 1 := by
      rw [← pow_mul, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hexp_split : Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)) =
        (Real.exp (Su - 1)) ^ k * Real.exp ((Su - 1) / ((q : ℝ) - 1)) := by
      rw [add_mul, Real.exp_add, Real.exp_nat_mul, one_div_mul_eq_div]
    have hmain : |t| ^ k / (k.factorial : ℝ) *
        ((((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) *
          (profileMoment ψ 1) ^ (k * (q - 1) + 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
          ((((k - 1).factorial : ℝ) / u ^ (k - 1)) *
            Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)))) /
          ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1)) ^ k) =
        (|t| * (2 * Real.exp (Su - 1) / u)) ^ k *
          ((q : ℝ) ^ (2 * k - 1) / ((q : ℝ) ^ 2) ^ k) *
          (1 / ((k : ℝ) * ((k * (q - 1) + 1 : ℕ) : ℝ))) * C_top := by
      dsimp [C_top]
      rw [hk_fac, hexp_split, mul_pow ((q : ℝ) ^ 2)]
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have huk : u ^ k = u * u ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hVk : (profileMoment ψ 1) ^ (k * (q - 1) + 1) =
          ((profileMoment ψ 1) ^ (q - 1)) ^ k * profileMoment ψ 1 := by
        rw [← pow_mul, mul_comm (q - 1) k, pow_succ]
      rw [mul_pow |t|, div_pow (2 * Real.exp (Su - 1)) u, mul_pow 2, h2k, huk, hVk]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hfac1_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hM_ne : ((k * (q - 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hq_ne : ((q : ℝ) ^ 2) ^ k ≠ 0 := by positivity
      have hVp_ne : ((profileMoment ψ 1) ^ (q - 1)) ^ k ≠ 0 := by positivity
      have hu_ne : u ^ (k - 1) ≠ 0 := by positivity
      field_simp [hk_pos.ne', hfac1_ne, hM_ne, hq_ne, hVp_ne, hu_ne, hu.ne']
    calc |t| ^ k / (k.factorial : ℝ) *
            (denseWalkCumulantLimitOne (profileMoment ψ) k q /
              ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1)) ^ k)
        ≤ |t| ^ k / (k.factorial : ℝ) *
            ((((2 : ℝ) ^ (k - 1) * (q : ℝ) ^ (2 * k - 1) *
              (profileMoment ψ 1) ^ (k * (q - 1) + 1) / ((k * (q - 1) + 1 : ℕ) : ℝ)) *
              ((((k - 1).factorial : ℝ) / u ^ (k - 1)) *
                Real.exp (((k : ℝ) + 1 / ((q : ℝ) - 1)) * (Su - 1)))) /
              ((q : ℝ) ^ 2 * (profileMoment ψ 1) ^ (q - 1)) ^ k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep hden_pos.le) (by positivity)
      _ = (|t| * (2 * Real.exp (Su - 1) / u)) ^ k *
            ((q : ℝ) ^ (2 * k - 1) / ((q : ℝ) ^ 2) ^ k) *
            (1 / ((k : ℝ) * ((k * (q - 1) + 1 : ℕ) : ℝ))) * C_top := hmain
      _ ≤ 1 * 1 * (1 / (k : ℝ) ^ 2) * C_top := by
          have hp1 : (|t| * (2 * Real.exp (Su - 1) / u)) ^ k ≤ 1 :=
            pow_le_one₀ (by positivity) ht_le
          have hp3 : 1 / ((k : ℝ) * ((k * (q - 1) + 1 : ℕ) : ℝ)) ≤ 1 / (k : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            rw [sq]; exact mul_le_mul_of_nonneg_left hM_ge_k (by positivity)
          have hC_nn : 0 ≤ C_top := by dsimp [C_top]; positivity
          have h12 : (|t| * (2 * Real.exp (Su - 1) / u)) ^ k *
              ((q : ℝ) ^ (2 * k - 1) / ((q : ℝ) ^ 2) ^ k) ≤ 1 * 1 :=
            mul_le_mul hp1 hq_le1 (by positivity) zero_le_one
          have h123 : (|t| * (2 * Real.exp (Su - 1) / u)) ^ k *
              ((q : ℝ) ^ (2 * k - 1) / ((q : ℝ) ^ 2) ^ k) *
              (1 / ((k : ℝ) * ((k * (q - 1) + 1 : ℕ) : ℝ))) ≤ 1 * 1 * (1 / (k : ℝ) ^ 2) :=
            mul_le_mul h12 hp3 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h123 hC_nn
      _ = C_top * (1 / (k : ℝ) ^ 2) := by ring

end Papers.arxiv_2407_11667
