module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.VanishingCoeffs
public import Papers.arxiv_2404_09409.ExplorationProcess

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disorder Chaos for the Diluted Mixed p-Spin Glass

This module completes the proof of site disorder chaos for the diluted mixed $p$-spin model
under both continuous Gaussian perturbations and discrete Bernoulli resampling perturbations at
arbitrary temperature $\beta \in [0, \infty]$ in `arXiv:2404.09409`, under standard Lean axioms.

## Main declarations

- `dilutedContPerturbedOverlapSq`, `dilutedDiscPerturbedOverlapSq`: annealed squared site overlaps
  averaged over the diluted random hypergraph `dilutedGraphMeasure` and the disorder.
- `contPairCorr`, `discPairCorr`, `dilutedContPairCorr`, `dilutedDiscPairCorr`: quenched and
  annealed pairwise spin correlations under continuous and discrete perturbations.
- `truncEdistExp`, `succ_le_card_edgeSupport_of_isHypertree_of_lt_edist`,
  `lem_upperbound_hypertree_cont`, `lem_upperbound_hypertree_disc`: local hypertree upper
  bound for annealed two-spin correlations at logarithmic depth.
- `dilutedContPairCorr_perm`, `dilutedDiscPairCorr_perm`,
  `dilutedContPerturbedOverlapSq_eq_inv_mul_sum`, `dilutedDiscPerturbedOverlapSq_eq_inv_mul_sum`:
  vertex-permutation invariance of the diluted model and reduction to site `0`.
- `dilutedContPerturbedOverlapSq_le`, `dilutedDiscPerturbedOverlapSq_le`: disorder chaos upper
  bound $C N^{-t / (t + 2 \log \lambda)}$ for $\lambda > 1$, $t \ge 0$, and $\beta \in [0, \infty]$.
- `exists_nontrivial_dilutedChaos_witness`: joint non-vacuity witness for the mixed odd-and-even
  diluted $p$-spin hypotheses.

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 1.2 (`\label{thm: diluted mixed p spin}`, lines 302–317):
  `dilutedContPerturbedOverlapSq_le`, `dilutedDiscPerturbedOverlapSq_le`.
- Section 4 (`\label{lem: upperbound: hypertree}` and proof of
  `\label{thm: diluted mixed p spin}`, lines 1168–1217): `lem_upperbound_hypertree_cont`,
  `lem_upperbound_hypertree_disc`, vertex-permutation symmetry, and the main chaos bound.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal Hypergraph NNReal Topology

section AnnealedDilutedOverlaps

/-- Quenched-graph, disorder-averaged pairwise two-spin correlation under `contPerturb`. -/
noncomputable def contPairCorr {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) : ℝ :=
  ∫ p : (E → ℝ) × (E → ℝ),
    twoSpinCorr β (mixedSpinHamiltonian E ρ p.1) i j *
      twoSpinCorr β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j
    ∂((gaussianPi E).prod (gaussianPi E))

/-- Definitional expansion of `contPairCorr`. -/
lemma contPairCorr_def {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) :
    contPairCorr E ρ β t i j = ∫ p : (E → ℝ) × (E → ℝ),
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.1) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j
      ∂((gaussianPi E).prod (gaussianPi E)) := rfl

/-- Quenched-graph, disorder-averaged pairwise two-spin correlation under `discPerturb` (clamped
at `t = 0` via `max t 0` when `t < 0`). -/
noncomputable def discPairCorr {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) : ℝ :=
  ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
    twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
      twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
    ∂((bernoulliHomMeasure E (expNegUnitInterval (max t 0) (le_max_right t 0))).prod
      ((gaussianPi E).prod (gaussianPi E)))

/-- Definitional expansion of `discPairCorr`. -/
lemma discPairCorr_def {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) :
    discPairCorr E ρ β t i j = ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
      ∂((bernoulliHomMeasure E (expNegUnitInterval (max t 0) (le_max_right t 0))).prod
        ((gaussianPi E).prod (gaussianPi E))) := rfl

/-- Evaluation of `discPairCorr` for `0 ≤ t` using `expNegUnitInterval t ht`. -/
theorem discPairCorr_of_nonneg {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    discPairCorr E ρ β t i j = ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
      ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
        ((gaussianPi E).prod (gaussianPi E))) := by
  have heq : expNegUnitInterval (max t 0) (le_max_right t 0) = expNegUnitInterval t ht := by
    ext; simp [max_eq_left ht]
  rw [discPairCorr_def, heq]

private lemma integral_le_one_of_forall_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ x, f x ≤ 1) : ∫ x, f x ∂μ ≤ 1 := by
  by_cases hint : Integrable f μ
  · exact (integral_mono hint (integrable_const 1) hf).trans (by simp)
  · rw [integral_undef hint]; exact zero_le_one

private lemma abs_integral_le_one_of_forall_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ 1 := by
  by_cases hint : Integrable f μ
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const 1) hf).trans (by simp))
  · rw [integral_undef hint, abs_zero]; exact zero_le_one

private lemma abs_mul_twoSpinCorr_le_one {N : ℕ} (β : ℝ≥0∞) (H₁ H₂ : (Fin N → Bool) → ℝ)
    (i j : Fin N) : |twoSpinCorr β H₁ i j * twoSpinCorr β H₂ i j| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _) (abs_twoSpinCorr_le_one _ _ _ _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Upper bound `|contPairCorr E ρ β t i j| ≤ 1`. -/
theorem abs_contPairCorr_le_one {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) : |contPairCorr E ρ β t i j| ≤ 1 :=
  abs_integral_le_one_of_forall_abs_le_one _ fun _ ↦ abs_mul_twoSpinCorr_le_one _ _ _ _ _

/-- Upper bound `|discPairCorr E ρ β t i j| ≤ 1`. -/
theorem abs_discPairCorr_le_one {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) : |discPairCorr E ρ β t i j| ≤ 1 :=
  abs_integral_le_one_of_forall_abs_le_one _ fun _ ↦ abs_mul_twoSpinCorr_le_one _ _ _ _ _

/-- Annealed pairwise spin correlation under `dilutedGraphMeasure` and `contPerturb`. -/
noncomputable def dilutedContPairCorr (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) : ℝ :=
  ∫ ω : DilutedEdge N Δ → Bool, contPairCorr (chosenEdges ω) ρ β t i j
    ∂(dilutedGraphMeasure N Δ α)

/-- Definitional expansion of `dilutedContPairCorr`. -/
lemma dilutedContPairCorr_def (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ)
    (i j : Fin N) :
    dilutedContPairCorr N Δ α ρ β t i j = ∫ ω : DilutedEdge N Δ → Bool,
      contPairCorr (chosenEdges ω) ρ β t i j ∂(dilutedGraphMeasure N Δ α) := rfl

/-- Annealed pairwise spin correlation under `dilutedGraphMeasure` and `discPerturb`. -/
noncomputable def dilutedDiscPairCorr (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) : ℝ :=
  ∫ ω : DilutedEdge N Δ → Bool, discPairCorr (chosenEdges ω) ρ β t i j
    ∂(dilutedGraphMeasure N Δ α)

/-- Definitional expansion of `dilutedDiscPairCorr`. -/
lemma dilutedDiscPairCorr_def (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ)
    (i j : Fin N) :
    dilutedDiscPairCorr N Δ α ρ β t i j = ∫ ω : DilutedEdge N Δ → Bool,
      discPairCorr (chosenEdges ω) ρ β t i j ∂(dilutedGraphMeasure N Δ α) := rfl

/-- Upper bound `|dilutedContPairCorr N Δ α ρ β t i j| ≤ 1`. -/
theorem abs_dilutedContPairCorr_le_one (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) : |dilutedContPairCorr N Δ α ρ β t i j| ≤ 1 :=
  abs_integral_le_one_of_forall_abs_le_one _ fun ω ↦
    abs_contPairCorr_le_one (chosenEdges ω) ρ β t i j

/-- Upper bound `|dilutedDiscPairCorr N Δ α ρ β t i j| ≤ 1`. -/
theorem abs_dilutedDiscPairCorr_le_one (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (i j : Fin N) : |dilutedDiscPairCorr N Δ α ρ β t i j| ≤ 1 :=
  abs_integral_le_one_of_forall_abs_le_one _ fun ω ↦
    abs_discPairCorr_le_one (chosenEdges ω) ρ β t i j

/-- Annealed squared site overlap `E⟨R(σ, τ)^2⟩_t` over the diluted mixed `p`-spin random
hypergraph under the continuous Gaussian disorder perturbation. -/
noncomputable def dilutedContPerturbedOverlapSq (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : ℝ :=
  ∫ ω : DilutedEdge N Δ → Bool, contPerturbedOverlapSq (chosenEdges ω) ρ β t
    ∂(dilutedGraphMeasure N Δ α)

/-- Definitional expansion of `dilutedContPerturbedOverlapSq`. -/
lemma dilutedContPerturbedOverlapSq_def (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) :
    dilutedContPerturbedOverlapSq N Δ α ρ β t = ∫ ω : DilutedEdge N Δ → Bool,
      contPerturbedOverlapSq (chosenEdges ω) ρ β t ∂(dilutedGraphMeasure N Δ α) := rfl

/-- Annealed squared site overlap `E⟨R(σ, τ)^2⟩_t` over the diluted mixed `p`-spin random
hypergraph under the discrete Bernoulli disorder resampling perturbation. -/
noncomputable def dilutedDiscPerturbedOverlapSq (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : ℝ :=
  ∫ ω : DilutedEdge N Δ → Bool, discPerturbedOverlapSq (chosenEdges ω) ρ β t
    ∂(dilutedGraphMeasure N Δ α)

/-- Definitional expansion of `dilutedDiscPerturbedOverlapSq`. -/
lemma dilutedDiscPerturbedOverlapSq_def (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) :
    dilutedDiscPerturbedOverlapSq N Δ α ρ β t = ∫ ω : DilutedEdge N Δ → Bool,
      discPerturbedOverlapSq (chosenEdges ω) ρ β t ∂(dilutedGraphMeasure N Δ α) := rfl

/-- Nonnegativity of `dilutedContPerturbedOverlapSq`. -/
theorem dilutedContPerturbedOverlapSq_nonneg (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : 0 ≤ dilutedContPerturbedOverlapSq N Δ α ρ β t :=
  integral_nonneg fun ω ↦ contPerturbedOverlapSq_nonneg (chosenEdges ω) ρ β t

/-- Upper bound `dilutedContPerturbedOverlapSq ≤ 1`. -/
theorem dilutedContPerturbedOverlapSq_le_one (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : dilutedContPerturbedOverlapSq N Δ α ρ β t ≤ 1 :=
  integral_le_one_of_forall_le_one _ fun ω ↦ contPerturbedOverlapSq_le_one (chosenEdges ω) ρ β t

/-- Nonnegativity of `dilutedDiscPerturbedOverlapSq`. -/
theorem dilutedDiscPerturbedOverlapSq_nonneg (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : 0 ≤ dilutedDiscPerturbedOverlapSq N Δ α ρ β t :=
  integral_nonneg fun ω ↦ discPerturbedOverlapSq_nonneg (chosenEdges ω) ρ β t

/-- Upper bound `dilutedDiscPerturbedOverlapSq ≤ 1`. -/
theorem dilutedDiscPerturbedOverlapSq_le_one (N Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) : dilutedDiscPerturbedOverlapSq N Δ α ρ β t ≤ 1 :=
  integral_le_one_of_forall_le_one _ fun ω ↦ discPerturbedOverlapSq_le_one (chosenEdges ω) ρ β t

/-- Double-sum decomposition of `dilutedContPerturbedOverlapSq` over site pairs `(i, j)`. -/
theorem dilutedContPerturbedOverlapSq_eq_sum_pairCorr (N Δ : ℕ) (α : ℕ → ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (t : ℝ) :
    dilutedContPerturbedOverlapSq N Δ α ρ β t =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, dilutedContPairCorr N Δ α ρ β t i j := by
  rw [dilutedContPerturbedOverlapSq_def]; simp_rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr _ hρ]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]; rfl

/-- Double-sum decomposition of `dilutedDiscPerturbedOverlapSq` over `(i, j)` for `0 ≤ t`. -/
theorem dilutedDiscPerturbedOverlapSq_eq_sum_pairCorr (N Δ : ℕ) (α : ℕ → ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    dilutedDiscPerturbedOverlapSq N Δ α ρ β t =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, dilutedDiscPairCorr N Δ α ρ β t i j := by
  rw [dilutedDiscPerturbedOverlapSq_def]
  simp_rw [discPerturbedOverlapSq_eq_sum_twoSpinCorr _ hρ β ht, ← discPairCorr_of_nonneg _ ρ β ht]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]; rfl

end AnnealedDilutedOverlaps

section HypertreeUpperBound

/-- Truncated distance exponential `exp (-t * min (d(i, j)) r_real)`, defaulting to
`exp (-t * r_real)` when `i` and `j` are disconnected in `toHypergraph E`. -/
noncomputable def truncEdistExp {N : ℕ} (E : Finset (Finset (Fin N))) (t r_real : ℝ)
    (i j : Fin N) : ℝ :=
  @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
    (Real.exp (-t * min ((toHypergraph E).dist i j : ℝ) r_real))
    (Real.exp (-t * r_real))

/-- Definitional expansion of `truncEdistExp`. -/
lemma truncEdistExp_def {N : ℕ} (E : Finset (Finset (Fin N))) (t r_real : ℝ) (i j : Fin N) :
    truncEdistExp E t r_real i j =
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * min ((toHypergraph E).dist i j : ℝ) r_real))
        (Real.exp (-t * r_real)) := rfl

/-- Positivity of `truncEdistExp`. -/
theorem truncEdistExp_pos {N : ℕ} (E : Finset (Finset (Fin N))) (t r_real : ℝ) (i j : Fin N) :
    0 < truncEdistExp E t r_real i j := by
  classical rw [truncEdistExp_def]; split_ifs <;> exact Real.exp_pos _

/-- When `0 ≤ t` and `0 ≤ r_real`, `truncEdistExp E t r_real i j ≤ 1`. -/
theorem truncEdistExp_le_one {N : ℕ} (E : Finset (Finset (Fin N))) {t r_real : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r_real) (i j : Fin N) : truncEdistExp E t r_real i j ≤ 1 := by
  classical rw [truncEdistExp_def]; split_ifs
  · rw [Real.exp_le_one_iff]
    linarith [mul_nonneg ht (le_min (Nat.cast_nonneg ((toHypergraph E).dist i j)) hr)]
  · rw [Real.exp_le_one_iff]; linarith [mul_nonneg ht hr]

/-- Outside the closed Berge ball of radius `Nat.floor r_real`, `truncEdistExp` equals
`Real.exp (-t * r_real)`. -/
theorem truncEdistExp_eq_of_not_mem_ball {N : ℕ} (E : Finset (Finset (Fin N))) (t : ℝ)
    {r_real : ℝ} {i j : Fin N} (hj : j ∉ ball (toHypergraph E) i (Nat.floor r_real)) :
    truncEdistExp E t r_real i j = Real.exp (-t * r_real) := by
  classical rw [truncEdistExp_def]; split_ifs with hreach
  · rw [mem_ball_iff, mem_ballSet_iff, toHypergraph_vertexSet] at hj
    have hnot : ¬ (toHypergraph E).edist i j ≤ (Nat.floor r_real : ℕ∞) :=
      fun hle ↦ hj ⟨Set.mem_univ j, hle⟩
    have hcoe := (toHypergraph E).edist_eq_coe_dist hreach
    have hlt_nat : Nat.floor r_real < (toHypergraph E).dist i j := by
      by_contra hle; exact hnot (hcoe ▸ Nat.cast_le.mpr (not_lt.mp hle))
    have hlt_real : r_real < ((toHypergraph E).dist i j : ℝ) :=
      (Nat.lt_floor_add_one r_real).trans_le (by exact_mod_cast hlt_nat)
    rw [min_eq_right hlt_real.le]
  · rfl

private lemma isPath_length_le_card_toHypergraph {N : ℕ} {E' : Finset (Finset (Fin N))}
    {u v : Fin N} {p : (toHypergraph E').Walk u v} (hp : p.IsPath) : p.length ≤ E'.card := by
  have hsub : p.edges.toFinset ⊆ E'.image (fun e : Finset (Fin N) ↦ (e : Set (Fin N))) := by
    intro s hs; obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp
      (p.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp hs)); exact Finset.mem_image_of_mem _ he
  exact (p.length_edges.symm.trans (List.toFinset_card_of_nodup hp.2).symm).trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_image_of_injective _ Finset.coe_injective))

private lemma toHypergraph_isSubhypergraph_of_subset {N : ℕ} {E₁ E₂ : Finset (Finset (Fin N))}
    (hsub : E₁ ⊆ E₂) : (toHypergraph E₁).IsSubhypergraph (toHypergraph E₂) := by
  rw [isSubhypergraph_iff]; refine ⟨by simp, fun s hs ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp hs
  exact coe_mem_toHypergraph_edgeSet_iff.mpr (hsub he)

private lemma vertReachable_deleteEdge_of_notMem_edges {V : Type*} {H : Hypergraph V} {e₀ : Set V} :
    ∀ {a b z : V} (r : H.Walk a b), e₀ ∉ r.edges → z ∈ r.vertices →
      (H.deleteEdge e₀).VertReachable a z
  | a, _, z, .nil ha, _, hz => by
    rw [Walk.vertices_nil, List.mem_singleton] at hz; subst hz; exact vertReachable_self_iff.mpr ha
  | a, _, z, .cons (v := x) g hg ha hx _ r', he₀, hz => by
    have hg' : g ∈ E(H.deleteEdge e₀) :=
      mem_deleteEdge_edgeSet_iff.mpr ⟨hg, fun h ↦ he₀ (by simp [h])⟩
    simp only [Walk.vertices_cons, List.mem_cons] at hz; rcases hz with rfl | hzr
    · exact vertReachable_self_iff.mpr (H.mem_vertexSet_of_mem_edgeSet hg ha)
    · exact (VertReachable.of_mem_edgeSet hg' ha hx).trans
        (vertReachable_deleteEdge_of_notMem_edges r' (fun h ↦ he₀ (by simp [h])) hzr)

private lemma exists_hyperleaf_ne_of_isAcyclic {N : ℕ} {C : Hypergraph (Fin N)}
    (hA : C.IsAcyclic) {i : Fin N} (hiE : ∃ e ∈ E(C), i ∈ e)
    (hcard2 : ∀ e ∈ E(C), ∃ x ∈ e, ∃ y ∈ e, x ≠ y) :
    ∃ v ∈ V(C), v ≠ i ∧ ∃! e : Set (Fin N), e ∈ E(C) ∧ v ∈ e := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (v : Fin N) (p : C.Walk v i), p.IsPath ∧ p.length = k
  have hP1 : P 1 := by
    obtain ⟨e, he, hie⟩ := hiE; obtain ⟨x, hxe, y, hye, hxy⟩ := hcard2 e he
    exact if hxi : x = i then
      ⟨y, Walk.single e he hye (hxi ▸ hxe) (hxi ▸ hxy.symm),
        Walk.isPath_single e he hye (hxi ▸ hxe) (hxi ▸ hxy.symm), rfl⟩
    else ⟨x, Walk.single e he hxe hie hxi, Walk.isPath_single e he hxe hie hxi, rfl⟩
  have hPbound : ∀ k, P k → k ≤ N := by
    rintro k ⟨_, p, hp, rfl⟩; have hle := hp.length_add_one_le_order (Set.toFinite V(C))
    have hord : C.order ≤ N :=
      order_def C ▸ (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
    omega
  let S : Finset ℕ := (Finset.range (N + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hPbound 1 hP1; omega), hP1⟩⟩
  set kMax := S.max' hS_ne
  have hkMax_ge : ∀ k, P k → k ≤ kMax := fun k hk ↦ Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbound k hk)), hk⟩)
  have hk1 : 1 ≤ kMax := hkMax_ge 1 hP1
  obtain ⟨v, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  cases hp_eq : p with
  | nil _ => rw [hp_eq, Walk.length_nil] at hplen; omega
  | @cons _ w _ e₀ he₀ hv₀ hw₀ hvw p_tail =>
    have hp' : (Walk.cons e₀ he₀ hv₀ hw₀ hvw p_tail).IsPath := hp_eq ▸ hp
    rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons, List.nodup_cons,
      List.nodup_cons] at hp'
    refine ⟨v, C.mem_vertexSet_of_mem_edgeSet he₀ hv₀,
      fun h ↦ hp'.1.1 (h ▸ p_tail.end_mem_vertices), e₀, ⟨he₀, hv₀⟩, ?_⟩
    rintro f ⟨hfE, hvf⟩; by_contra hfe
    have hf' : f ∈ E(C.deleteEdge e₀) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfE, hfe⟩
    have hno_wv := hA.not_vertReachable_deleteEdge_of_mem he₀ hw₀ hv₀ hvw.symm
    have hz_not : ∀ z ∈ f, z ∉ p_tail.vertices := fun z hzf hzv ↦
      hno_wv ((vertReachable_deleteEdge_of_notMem_edges p_tail hp'.2.1 hzv).trans
        (VertReachable.of_mem_edgeSet hf' hzf hvf))
    have hf_not : f ∉ p_tail.edges := fun hfp ↦ by
      obtain ⟨z, hzv, _, -, -, hzf, -⟩ := p_tail.exists_mem_vertices_of_mem_edges hfp
      exact hz_not z hzf hzv
    obtain ⟨x, hxf, y, hyf, hxy⟩ := hcard2 f hfE
    have ⟨u, huf, huv⟩ : ∃ u ∈ f, u ≠ v :=
      if hxv : x = v then ⟨y, hyf, fun h ↦ hxy (hxv.trans h.symm)⟩ else ⟨x, hxf, hxv⟩
    let pExt : C.Walk u i := Walk.cons f hfE huf hvf huv (Walk.cons e₀ he₀ hv₀ hw₀ hvw p_tail)
    have hpExt : pExt.IsPath := by
      rw [Walk.isPath_iff]
      simp only [pExt, Walk.vertices_cons, Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨⟨huv, hz_not u huf⟩, hp'.1.1, hp'.1.2⟩, ⟨hfe, hf_not⟩, hp'.2.1, hp'.2.2⟩
    rw [hp_eq] at hplen
    have := hkMax_ge (kMax + 1) ⟨u, pExt, hpExt, by simp [pExt, hplen, kMax]⟩; omega

/-- Sharpened hypertree vanishing bound: when `ballSubhypergraph (toHypergraph E) i r` is a
hypertree, `r < (toHypergraph E).edist i j`, and `hermiteCoeff (twoSpinCorr β · i j) n ≠ 0`
(`i ≠ j`), the active edge support strictly exceeds `r`, i.e., `r + 1 ≤ (edgeSupport n).card`. -/
theorem succ_le_card_edgeSupport_of_isHypertree_of_lt_edist {N : ℕ}
    {E : Finset (Finset (Fin N))} {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hE : ∀ e ∈ E, 2 ≤ e.card) {β : ℝ≥0∞}
    {i j : Fin N} (hij : i ≠ j) {r : ℕ}
    (hTree : (ballSubhypergraph (toHypergraph E) i r).IsHypertree)
    (hlt_edist : (r : ℕ∞) < (toHypergraph E).edist i j) {n : E → ℕ}
    (hne : hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0) :
    r + 1 ≤ (edgeSupport n).card := by
  have ⟨hi_odd, _, _, _, _⟩ := hypertree_vanish_of_lt_min hρ_odd hρ_meas hE hij hTree hne
  by_contra hle; push Not at hle; have hle_nat : (edgeSupport n).card ≤ r := Nat.le_of_lt_succ hle
  let G := toHypergraph E; let Eodd := oddEdgeFinsetSupport n
  let Godd := toHypergraph Eodd; let Ci := Godd.induce (Godd.componentOf i)
  have hodd_sub_E : Eodd ⊆ E := oddEdgeFinsetSupport_subset n
  have hGodd_sub : Godd.IsSubhypergraph G := toHypergraph_isSubhypergraph_of_subset hodd_sub_E
  have hcard_odd_le : Eodd.card ≤ (edgeSupport n).card := by
    rw [card_oddEdgeFinsetSupport]; exact Finset.card_le_card (oddEdgeSupport_subset_edgeSupport n)
  have hed_le : ∀ u ∈ Godd.componentOf i, G.edist i u ≤ (r : ℕ∞) := fun u hu ↦ by
    obtain ⟨p, hp⟩ := vertReachable_iff_exists_isPath.mp (mem_componentOf_iff.mp hu)
    refine (G.edist_le_walk_length (p.ofSubhypergraph hGodd_sub)).trans ?_
    rw [Walk.length_ofSubhypergraph]
    exact Nat.cast_le.mpr
      (((isPath_length_le_card_toHypergraph hp).trans hcard_odd_le).trans hle_nat)
  have hCi_ball : Godd.componentOf i ⊆ ballSet G i r := fun u hu ↦ ⟨Set.mem_univ u, hed_le u hu⟩
  have hCi_sub_ball : Ci.IsSubhypergraph (ballSubhypergraph G i r) := isSubhypergraph_iff.mpr
    ⟨by rw [induce_vertexSet, toHypergraph_vertexSet, Set.univ_inter, ballSubhypergraph_vertexSet]
        exact hCi_ball, fun e he ↦ mem_ballSubhypergraph_edgeSet_iff.mpr
        ⟨hGodd_sub.2 (mem_induce_edgeSet_iff.mp he).1,
          (mem_induce_edgeSet_iff.mp he).2.trans hCi_ball⟩⟩
  have hj_not_Ci : j ∉ Godd.componentOf i := fun hjC ↦ not_lt_of_ge (hed_le j hjC) hlt_edist
  have hiE_Ci : ∃ e ∈ E(Ci), i ∈ e := by
    obtain ⟨e, heOdd, hie⟩ := mem_vertexSupport_iff.mp hi_odd
    have heGodd : (e : Set (Fin N)) ∈ E(Godd) := coe_mem_toHypergraph_edgeSet_iff.mpr heOdd
    exact ⟨(e : Set (Fin N)),
      mem_induce_edgeSet_iff.mpr ⟨heGodd, Godd.subset_componentOf_of_mem_edgeSet heGodd hie⟩, hie⟩
  have hcard2_Ci : ∀ e ∈ E(Ci), ∃ x ∈ e, ∃ y ∈ e, x ≠ y := fun s hs ↦ by
    obtain ⟨e, heOdd, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp (mem_induce_edgeSet_iff.mp hs).1
    have h1lt : 1 < e.card := by have := hE e (hodd_sub_E heOdd); omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt; exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨v, hv_Ci, hv_ne_i, e₀, ⟨he₀_Ci, hv_e₀⟩, huniq_Ci⟩ := exists_hyperleaf_ne_of_isAcyclic
    (isAcyclic_of_isSubhypergraph hTree.isAcyclic hCi_sub_ball) hiE_Ci hcard2_Ci
  have hv_comp : v ∈ Godd.componentOf i := (Set.mem_inter_iff _ _ _).mp hv_Ci |>.2
  have hv_ne_j : v ≠ j := fun h ↦ hj_not_Ci (h ▸ hv_comp)
  obtain ⟨e₀F, he₀F_odd, he₀F_eq⟩ :=
    mem_toHypergraph_edgeSet_iff.mp (mem_induce_edgeSet_iff.mp he₀_Ci).1
  have he₀F_E : e₀F ∈ E := hodd_sub_E he₀F_odd
  have hv_e₀F : v ∈ e₀F := by rw [← Finset.mem_coe, he₀F_eq]; exact hv_e₀
  have huniq_odd : ∀ e ∈ oddEdgeSupport n, v ∈ e.1 → e = ⟨e₀F, he₀F_E⟩ := fun e he hve ↦ by
    have he_Godd : (e.1 : Set (Fin N)) ∈ E(Godd) := coe_mem_toHypergraph_edgeSet_iff.mpr
      (mem_oddEdgeFinsetSupport_iff.mpr ⟨e.2, mem_oddEdgeSupport_iff.mp he⟩)
    have he_sub : (e.1 : Set (Fin N)) ⊆ Godd.componentOf i := by
      rw [← Godd.componentOf_eq_of_mem_components
        (Godd.componentOf_mem_components (Set.mem_univ i)) hv_comp]
      exact Godd.subset_componentOf_of_mem_edgeSet he_Godd hve
    exact Subtype.ext (Finset.coe_injective ((huniq_Ci (e.1 : Set (Fin N))
      ⟨mem_induce_edgeSet_iff.mpr ⟨he_Godd, he_sub⟩, hve⟩).trans he₀F_eq.symm))
  apply hne; let a : Fin N → Bool := fun l ↦ !decide (l = v)
  refine hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one E hρ_odd hρ_meas
    β i j n ⟨a, ?_⟩
  rw [spinFlipIndexCoeff_eq_prod_oddEdgeSupport]
  have he₀_mem : (⟨e₀F, he₀F_E⟩ : E) ∈ oddEdgeSupport n :=
    mem_oddEdgeSupport_iff.mpr (mem_oddEdgeFinsetSupport_iff.mp he₀F_odd).2
  have hprod : (∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a) = -1 := by
    rw [Finset.prod_eq_single ⟨e₀F, he₀F_E⟩]
    · rw [isingSpinProd_def, ← Finset.mul_prod_erase e₀F _ hv_e₀F,
        show isingSpin (a v) = -1 by simp [a], Finset.prod_eq_one fun l hl ↦ by
          simp [a, Finset.ne_of_mem_erase hl], mul_one]
    · exact fun e he hne_e ↦ Finset.prod_eq_one fun l hl ↦ by
        simp [a, show l ≠ v from fun h ↦ hne_e (huniq_odd e he (h ▸ hl))]
    · exact fun hnot ↦ absurd he₀_mem hnot
  simp [a, hv_ne_i.symm, hv_ne_j.symm, hprod]

/-- Under the local hypertree assumption on `B_{⌊r_real⌋}(i)`, every nonzero Fourier–Hermite
frequency `n` satisfies `exp (-t * |E(n)|) ≤ truncEdistExp E t r_real i j`. -/
theorem exp_neg_mul_card_le_truncEdistExp {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hE : ∀ e ∈ E, 2 ≤ e.card) {β : ℝ≥0∞} {t r_real : ℝ} (ht : 0 ≤ t)
    {i j : Fin N} (hij : i ≠ j)
    (hTree : (ballSubhypergraph (toHypergraph E) i (Nat.floor r_real)).IsHypertree)
    {n : E → ℕ}
    (hne : hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0) :
    Real.exp (-t * ((edgeSupport n).card : ℝ)) ≤ truncEdistExp E t r_real i j := by
  classical
  let r := Nat.floor r_real
  by_cases hlt : (r : ℕ∞) < (toHypergraph E).edist i j
  · have hsucc := succ_le_card_edgeSupport_of_isHypertree_of_lt_edist hρ_odd hρ_meas hE hij
      hTree hlt hne
    have hreal : r_real ≤ ((edgeSupport n).card : ℝ) :=
      (Nat.lt_floor_add_one r_real).le.trans (by exact_mod_cast hsucc)
    rw [truncEdistExp_def]; split_ifs
    · exact Real.exp_le_exp.mpr (by nlinarith [min_le_right ((toHypergraph E).dist i j : ℝ) r_real])
    · exact Real.exp_le_exp.mpr (by nlinarith)
  · have hle : (toHypergraph E).edist i j ≤ (r : ℕ∞) := not_lt.mp hlt
    have hreach : (toHypergraph E).VertReachable i j :=
      (toHypergraph E).edist_ne_top_iff_vertReachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle)
    have hmin := (hypertree_vanish_of_lt_min hρ_odd hρ_meas hE hij hTree hne).2.2.2.2
    rw [min_eq_right hle, (toHypergraph E).edist_eq_coe_dist hreach] at hmin
    have hdist_le : ((toHypergraph E).dist i j : ℝ) ≤ ((edgeSupport n).card : ℝ) := by
      exact_mod_cast Nat.cast_le.mp hmin
    rw [truncEdistExp_def, ite_eq_left_iff.mpr fun h ↦ absurd hreach h]
    exact Real.exp_le_exp.mpr (by nlinarith [min_le_left ((toHypergraph E).dist i j : ℝ) r_real])

private lemma pairCorr_le_truncEdistExp_of_tsum {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_meas : ∀ p, Measurable (ρ p)) {β : ℝ≥0∞} {t r_real : ℝ}
    {i j : Fin N} {f : (E → ℕ) → ℝ}
    (hf_le : ∀ n : E → ℕ, hermiteCoeff
      (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0 →
      f n ≤ truncEdistExp E t r_real i j)
    (hf_nn : ∀ n : E → ℕ, 0 ≤ f n) :
    (∑' n : E → ℕ, f n * hermiteCoeff
        (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ^ 2) ≤
      truncEdistExp E t r_real i j := by
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ_g : MemLp φ 2 (Measure.pi fun _ : E ↦ gaussianReal 0 1) := by
    simpa only [gaussianPi_def] using memLp_two_twoSpinCorr E hρ_meas β i j
  let M : ℝ := truncEdistExp E t r_real i j
  have hterm : ∀ n : E → ℕ, f n * hermiteCoeff φ n ^ 2 ≤ M * hermiteCoeff φ n ^ 2 := fun n ↦ by
    by_cases hn : hermiteCoeff φ n = 0
    · simp [hn]
    · exact mul_le_mul_of_nonneg_right (hf_le n hn) (sq_nonneg _)
  have hsumm_rhs : Summable (fun n : E → ℕ ↦ M * hermiteCoeff φ n ^ 2) :=
    (summable_hermiteCoeff_sq hφ_g).mul_left M
  have hsumm_lhs : Summable (fun n : E → ℕ ↦ f n * hermiteCoeff φ n ^ 2) :=
    hsumm_rhs.of_nonneg_of_le (fun n ↦ mul_nonneg (hf_nn n) (sq_nonneg _)) hterm
  have htsum_le : (∑' n : E → ℕ, f n * hermiteCoeff φ n ^ 2) ≤
      M * ∑' n : E → ℕ, hermiteCoeff φ n ^ 2 :=
    (hsumm_lhs.tsum_le_tsum hterm hsumm_rhs).trans_eq tsum_mul_left
  have hint_sq : ∫ J : E → ℝ, φ J ^ 2 ∂(gaussianPi E) ≤ 1 :=
    integral_le_one_of_forall_le_one _ fun J ↦ by
      rw [← sq_abs]
      exact (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_abs]; exact abs_twoSpinCorr_le_one _ _ _ _)
  calc (∑' n : E → ℕ, f n * hermiteCoeff φ n ^ 2)
      ≤ M * ∑' n : E → ℕ, hermiteCoeff φ n ^ 2 := htsum_le
    _ = M * ∫ J : E → ℝ, φ J ^ 2 ∂(gaussianPi E) := by
        rw [tsum_hermiteCoeff_sq_eq_integral_sq hφ_g, gaussianPi_def]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hint_sq (truncEdistExp_pos E t r_real i j).le
    _ = M := mul_one M

/-- Deterministic local-hypertree bound on `contPairCorr`. -/
theorem contPairCorr_le_truncEdistExp_of_isHypertree {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hE : ∀ e ∈ E, 2 ≤ e.card) (β : ℝ≥0∞) {t r_real : ℝ} (ht : 0 ≤ t)
    {i j : Fin N} (hij : i ≠ j)
    (hTree : (ballSubhypergraph (toHypergraph E) i (Nat.floor r_real)).IsHypertree) :
    contPairCorr E ρ β t i j ≤ truncEdistExp E t r_real i j := by
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ : MemLp φ 2 (Measure.pi fun _ : E ↦ gaussianReal 0 1) := by
    simpa only [gaussianPi_def] using memLp_two_twoSpinCorr E hρ_meas β i j
  rw [contPairCorr_def, gaussianPi_def]
  change ∫ p : (E → ℝ) × (E → ℝ), φ p.1 * φ (fun e ↦ Real.exp (-t) * p.1 e +
      Real.sqrt (1 - Real.exp (-2 * t)) * p.2 e) ∂((Measure.pi _).prod (Measure.pi _)) ≤ _
  rw [integral_mul_contPerturb_eq_tsum ht hφ]
  refine pairCorr_le_truncEdistExp_of_tsum hρ_meas (fun n hne ↦ ?_) (fun n ↦ (Real.exp_pos _).le)
  have hle_deg : ((edgeSupport n).card : ℝ) ≤ (multiDeg n : ℝ) := by
    exact_mod_cast card_edgeSupport_le_multiDeg n
  have hexp : Real.exp (-(∑ e : E, (n e : ℝ)) * t) ≤
      Real.exp (-t * ((edgeSupport n).card : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show (∑ e : E, (n e : ℝ)) = (multiDeg n : ℝ) by rw [multiDeg_def]; push_cast; rfl]
    nlinarith
  exact hexp.trans (exp_neg_mul_card_le_truncEdistExp hρ_odd hρ_meas hE ht hij hTree hne)

/-- Deterministic local-hypertree bound on `discPairCorr`. -/
theorem discPairCorr_le_truncEdistExp_of_isHypertree {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hE : ∀ e ∈ E, 2 ≤ e.card) (β : ℝ≥0∞) {t r_real : ℝ} (ht : 0 ≤ t)
    {i j : Fin N} (hij : i ≠ j)
    (hTree : (ballSubhypergraph (toHypergraph E) i (Nat.floor r_real)).IsHypertree) :
    discPairCorr E ρ β t i j ≤ truncEdistExp E t r_real i j := by
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ : MemLp φ 2 (Measure.pi fun _ : E ↦ gaussianReal 0 1) := by
    simpa only [gaussianPi_def] using memLp_two_twoSpinCorr E hρ_meas β i j
  have hint : Integrable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦
      φ p.2.1 * φ (discPerturb p.1 p.2.1 p.2.2))
      ((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
        ((gaussianPi E).prod (gaussianPi E))) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
    · exact (((measurable_twoSpinCorr E hρ_meas β i j).comp
        (measurable_fst.comp measurable_snd)).mul
        ((measurable_twoSpinCorr E hρ_meas β i j).comp measurable_discPerturb)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact abs_mul_twoSpinCorr_le_one _ _ _ _ _
  rw [discPairCorr_of_nonneg E ρ β ht, integral_prod _ hint, gaussianPi_def]
  change ∫ b : E → Bool, ∫ p : (E → ℝ) × (E → ℝ),
      φ p.1 * φ (fun e ↦ if b e then p.1 e else p.2 e) ∂((Measure.pi _).prod (Measure.pi _))
      ∂(bernoulliHomMeasure E ⟨Real.exp (-t), _⟩) ≤ _
  rw [integral_mul_discPerturb_eq_tsum ht hφ]
  refine pairCorr_le_truncEdistExp_of_tsum hρ_meas (fun n hne ↦ ?_) (fun n ↦ (Real.exp_pos _).le)
  rw [show -((Finset.univ.filter (fun e : E ↦ 0 < n e)).card : ℝ) * t =
      -t * ((edgeSupport n).card : ℝ) by rw [edgeSupport_def]; ring]
  exact exp_neg_mul_card_le_truncEdistExp hρ_odd hρ_meas hE ht hij hTree hne

private lemma annealed_upperbound_hypertree_of_det {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α)
    (pairCorr : ∀ {N : ℕ}, Finset (Finset (Fin N)) → (ℕ → ℝ → ℝ) → ℝ≥0∞ → ℝ → Fin N → Fin N → ℝ)
    (habs : ∀ {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
      (t : ℝ) (i j : Fin N), |pairCorr E ρ β t i j| ≤ 1)
    (hdet : ∀ {N : ℕ} {E : Finset (Finset (Fin N))} {ρ : ℕ → ℝ → ℝ},
      (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → (∀ e ∈ E, 2 ≤ e.card) →
      ∀ (β : ℝ≥0∞) {t r_real : ℝ}, 0 ≤ t → ∀ {i j : Fin N}, i ≠ j →
      (ballSubhypergraph (toHypergraph E) i (Nat.floor r_real)).IsHypertree →
      pairCorr E ρ β t i j ≤ truncEdistExp E t r_real i j) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t ε : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 ≤ t → 0 < ε → ε < 1 → ∀ (i j : Fin N),
        ∫ ω : DilutedEdge N Δ → Bool, pairCorr (chosenEdges ω) ρ β t i j
            ∂(dilutedGraphMeasure N Δ α) ≤
          C * (N : ℝ) ^ (-ε) +
            ∫ ω : DilutedEdge N Δ → Bool,
              truncEdistExp (chosenEdges ω) t
                ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N) i j
              ∂(dilutedGraphMeasure N Δ α) := by
  classical
  obtain ⟨C, hC_pos, hC_bound⟩ := prob_not_isHypertree_ballSubhypergraph_le hα hlam
  refine ⟨C, hC_pos, fun N ρ t ε β hN hρ_odd hρ_meas ht hε0 hε1 i j ↦ ?_⟩
  let r_real : ℝ := (2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N
  have hr_nn : 0 ≤ r_real := mul_nonneg (mul_nonneg (inv_nonneg.mpr
    (by linarith [Real.log_pos hlam])) (sub_pos.mpr hε1).le)
    (Real.log_nonneg (by exact_mod_cast hN))
  let bad : Set (DilutedEdge N Δ → Bool) :=
    {ω | ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i (Nat.floor r_real)).IsHypertree}
  have hpt : ∀ ω : DilutedEdge N Δ → Bool, pairCorr (chosenEdges ω) ρ β t i j ≤
      bad.indicator 1 ω + truncEdistExp (chosenEdges ω) t r_real i j := fun ω ↦ by
    have h1 := (le_abs_self _).trans (habs (chosenEdges ω) ρ β t i j)
    by_cases hbad : ω ∈ bad
    · rw [Set.indicator_of_mem hbad, Pi.one_apply]
      linarith [(truncEdistExp_pos (chosenEdges ω) t r_real i j).le]
    · rw [Set.indicator_of_notMem hbad, zero_add]
      by_cases hij : i = j
      · subst hij
        have hself : truncEdistExp (chosenEdges ω) t r_real i i = 1 := by
          have hrr : (toHypergraph (chosenEdges ω)).VertReachable i i :=
            vertReachable_self_iff.mpr (by simp)
          rw [truncEdistExp_def, ite_eq_left_iff.mpr fun h ↦ absurd hrr h,
            dist_self, Nat.cast_zero, min_eq_left hr_nn, mul_zero, Real.exp_zero]
        exact h1.trans_eq hself.symm
      · exact hdet hρ_odd hρ_meas (fun _ ↦ two_le_card_of_mem_chosenEdges) β ht hij
          (not_not.mp hbad)
  have hbad_meas : MeasurableSet bad := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hint_bad : Integrable (bad.indicator (1 : (DilutedEdge N Δ → Bool) → ℝ))
      (dilutedGraphMeasure N Δ α) := Integrable.of_finite
  have hint_exp : Integrable
      (fun ω : DilutedEdge N Δ → Bool ↦ truncEdistExp (chosenEdges ω) t r_real i j)
      (dilutedGraphMeasure N Δ α) := Integrable.of_finite
  calc ∫ ω, pairCorr (chosenEdges ω) ρ β t i j ∂(dilutedGraphMeasure N Δ α)
      ≤ ∫ ω, (bad.indicator 1 ω + truncEdistExp (chosenEdges ω) t r_real i j)
          ∂(dilutedGraphMeasure N Δ α) :=
        integral_mono Integrable.of_finite (hint_bad.add hint_exp) hpt
    _ = (dilutedGraphMeasure N Δ α).real bad +
          ∫ ω, truncEdistExp (chosenEdges ω) t r_real i j ∂(dilutedGraphMeasure N Δ α) := by
        rw [integral_add hint_bad hint_exp, integral_indicator_one hbad_meas]
    _ ≤ C * (N : ℝ) ^ (-ε) +
          ∫ ω, truncEdistExp (chosenEdges ω) t r_real i j ∂(dilutedGraphMeasure N Δ α) :=
        add_le_add (hC_bound N i ε hε0 hε1) le_rfl

/-- Local hypertree upper bound for the annealed two-spin correlation under the continuous
Gaussian perturbation. -/
theorem lem_upperbound_hypertree_cont {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t ε : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 ≤ t → 0 < ε → ε < 1 → ∀ (i j : Fin N),
        dilutedContPairCorr N Δ α ρ β t i j ≤
          C * (N : ℝ) ^ (-ε) +
            ∫ ω : DilutedEdge N Δ → Bool,
              truncEdistExp (chosenEdges ω) t
                ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N) i j
              ∂(dilutedGraphMeasure N Δ α) :=
  annealed_upperbound_hypertree_of_det hα hlam contPairCorr abs_contPairCorr_le_one
    contPairCorr_le_truncEdistExp_of_isHypertree

/-- Local hypertree upper bound for the annealed two-spin correlation under the discrete
Bernoulli resampling perturbation. -/
theorem lem_upperbound_hypertree_disc {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t ε : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 ≤ t → 0 < ε → ε < 1 → ∀ (i j : Fin N),
        dilutedDiscPairCorr N Δ α ρ β t i j ≤
          C * (N : ℝ) ^ (-ε) +
            ∫ ω : DilutedEdge N Δ → Bool,
              truncEdistExp (chosenEdges ω) t
                ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N) i j
              ∂(dilutedGraphMeasure N Δ α) :=
  annealed_upperbound_hypertree_of_det hα hlam discPairCorr abs_discPairCorr_le_one
    discPairCorr_le_truncEdistExp_of_isHypertree

end HypertreeUpperBound

section VertexPermutationSymmetry

/-- Image of a hyperedge family `E` under a vertex permutation `τ : Equiv.Perm (Fin N)`. -/
def permEdges {N : ℕ} (τ : Equiv.Perm (Fin N)) (E : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N)) :=
  E.image (fun e ↦ e.map τ.toEmbedding)

/-- Definitional expansion of `permEdges`. -/
lemma permEdges_def {N : ℕ} (τ : Equiv.Perm (Fin N)) (E : Finset (Finset (Fin N))) :
    permEdges τ E = E.image (fun e ↦ e.map τ.toEmbedding) := rfl

/-- Equivalence on candidate hyperedges `DilutedEdge N Δ` induced by a vertex permutation `τ`. -/
def permDilutedEdge {N Δ : ℕ} (τ : Equiv.Perm (Fin N)) :
    DilutedEdge N Δ ≃ DilutedEdge N Δ where
  toFun e := ⟨e.1.map τ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩
  invFun e := ⟨e.1.map τ.symm.toEmbedding, by rw [Finset.card_map]; exact e.2⟩
  left_inv e := Subtype.ext (by
    dsimp only; rw [Finset.map_map,
      show τ.toEmbedding.trans τ.symm.toEmbedding = Function.Embedding.refl (Fin N) from by
        ext x; simp,
      Finset.map_refl])
  right_inv e := Subtype.ext (by
    dsimp only; rw [Finset.map_map,
      show τ.symm.toEmbedding.trans τ.toEmbedding = Function.Embedding.refl (Fin N) from by
        ext x; simp,
      Finset.map_refl])

private lemma finsetMap_perm_symm {N : ℕ} (τ : Equiv.Perm (Fin N)) (e : Finset (Fin N)) :
    (e.map τ.toEmbedding).map τ.symm.toEmbedding = e := by
  rw [Finset.map_map,
    show τ.toEmbedding.trans τ.symm.toEmbedding = Function.Embedding.refl (Fin N) from by
      ext x; simp,
    Finset.map_refl]

/-- Underlying finset of `permDilutedEdge τ e`. -/
@[simp] theorem permDilutedEdge_apply_fst {N Δ : ℕ} (τ : Equiv.Perm (Fin N))
    (e : DilutedEdge N Δ) : (permDilutedEdge τ e).1 = e.1.map τ.toEmbedding := rfl

/-- Underlying finset of `(permDilutedEdge τ).symm e`. -/
@[simp] theorem permDilutedEdge_symm_apply_fst {N Δ : ℕ} (τ : Equiv.Perm (Fin N))
    (e : DilutedEdge N Δ) : ((permDilutedEdge τ).symm e).1 = e.1.map τ.symm.toEmbedding := rfl

private def permEdgeEquiv {N : ℕ} (τ : Equiv.Perm (Fin N)) (E : Finset (Finset (Fin N))) :
    E ≃ permEdges τ E where
  toFun e := ⟨e.1.map τ.toEmbedding, Finset.mem_image_of_mem _ e.2⟩
  invFun f := ⟨f.1.map τ.symm.toEmbedding, by
    obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp f.2
    rw [← hfe, finsetMap_perm_symm]; exact he⟩
  left_inv e := Subtype.ext (finsetMap_perm_symm τ e.1)
  right_inv f := Subtype.ext (finsetMap_perm_symm τ.symm f.1)

private lemma piCongrLeft_const_apply' {α β γ : Type*} [MeasurableSpace γ]
    (e : α ≃ β) (f : α → γ) (b : β) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ γ) e f b = f (e.symm b) := by
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ γ) e f (e.symm b)

private lemma mixedSpinHamiltonian_perm {N : ℕ} (τ : Equiv.Perm (Fin N))
    (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (J : E → ℝ) (σ : Fin N → Bool) :
    mixedSpinHamiltonian (permEdges τ E) ρ
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (permEdgeEquiv τ E) J)
        (fun v ↦ σ (τ.symm v)) =
      mixedSpinHamiltonian E ρ J σ := by
  let eE := permEdgeEquiv τ E
  rw [mixedSpinHamiltonian_def, mixedSpinHamiltonian_def]
  refine (Fintype.sum_equiv eE _ _ fun e ↦ ?_).symm
  have hJ : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eE J (eE e) = J e := by
    rw [piCongrLeft_const_apply', Equiv.symm_apply_apply]
  have hspin : isingSpinProd (eE e).1 (fun v ↦ σ (τ.symm v)) = isingSpinProd e.1 σ := by
    simp only [isingSpinProd_def, eE, permEdgeEquiv, Equiv.coe_fn_mk, Finset.prod_map]
    exact Finset.prod_congr rfl fun u _ ↦ by simp
  rw [hJ, show (eE e).1.card = e.1.card from Finset.card_map _, hspin]

private lemma twoSpinCorr_perm_hamiltonian {N : ℕ} (τ : Equiv.Perm (Fin N)) (β : ℝ≥0∞)
    (H H' : (Fin N → Bool) → ℝ)
    (hH : ∀ σ : Fin N → Bool, H' (fun v ↦ σ (τ.symm v)) = H σ) (i j : Fin N) :
    twoSpinCorr β H' (τ i) (τ j) = twoSpinCorr β H i j := by
  let φ : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun σ v ↦ σ (τ.symm v), invFun := fun σ' v ↦ σ' (τ v),
      left_inv := fun σ ↦ funext fun v ↦ by simp, right_inv := fun σ' ↦ funext fun v ↦ by simp }
  have hH_phi : ∀ σ : Fin N → Bool, H' (φ σ) = H σ := hH
  have hgs : ∀ σ, φ σ ∈ groundStates H' ↔ σ ∈ groundStates H := fun σ ↦ by
    simp only [mem_groundStates_iff]
    exact ⟨fun h σ' ↦ hH_phi σ' ▸ hH_phi σ ▸ h (φ σ'), fun h σ' ↦ by
      have := h (φ.symm σ'); rw [← hH_phi (φ.symm σ'), ← hH_phi σ] at this; simpa [φ] using this⟩
  have hcard : (groundStates H').card = (groundStates H).card :=
    Finset.card_bij (fun σ _ ↦ φ.symm σ)
      (fun σ hσ ↦ (hgs (φ.symm σ)).mp (by simpa using hσ))
      (fun _ _ _ _ h ↦ φ.symm.injective h)
      (fun σ hσ ↦ ⟨φ σ, (hgs σ).mpr hσ, φ.symm_apply_apply σ⟩)
  rw [twoSpinCorr_def, twoSpinCorr_def, integral_mixedGibbsMeasure, integral_mixedGibbsMeasure]
  refine (Fintype.sum_equiv φ _ _ fun σ ↦ ?_).symm
  have hspin : isingSpin (φ σ (τ i)) * isingSpin (φ σ (τ j)) =
      isingSpin (σ i) * isingSpin (σ j) := by simp [φ]
  have hw : (mixedGibbsMeasure β H').real {φ σ} = (mixedGibbsMeasure β H).real {σ} := by
    by_cases hβ : β = ⊤
    · subst hβ
      rw [mixedGibbsMeasure_real_singleton_top, mixedGibbsMeasure_real_singleton_top, hcard]
      by_cases hσ : σ ∈ groundStates H
      · simp [hσ, (hgs σ).mpr hσ]
      · simp [hσ, mt (hgs σ).mp hσ]
    · have hZ : mixedPartition β.toReal H' = mixedPartition β.toReal H := by
        rw [mixedPartition_def, mixedPartition_def]
        exact (Fintype.sum_equiv φ _ _ fun s ↦ by
          simp only [mixedBoltzmannWeight_def, hH_phi s]).symm
      rw [mixedGibbsMeasure_real_singleton_of_ne_top hβ,
        mixedGibbsMeasure_real_singleton_of_ne_top hβ, mixedBoltzmannWeight_def,
        mixedBoltzmannWeight_def, hH_phi σ, hZ]
  rw [hw, hspin]

private lemma contPairCorr_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) :
    contPairCorr (permEdges τ E) ρ β t (τ i) (τ j) = contPairCorr E ρ β t i j := by
  let eE := permEdgeEquiv τ E
  let Φ : (E → ℝ) ≃ᵐ (permEdges τ E → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eE
  have hmp₁ : MeasurePreserving Φ (gaussianPi E) (gaussianPi (permEdges τ E)) := by
    rw [gaussianPi_def, gaussianPi_def]
    exact measurePreserving_piCongrLeft (μ := fun _ ↦ gaussianReal 0 1) eE
  have hmp : MeasurePreserving (Φ.prodCongr Φ) ((gaussianPi E).prod (gaussianPi E))
      ((gaussianPi (permEdges τ E)).prod (gaussianPi (permEdges τ E))) := hmp₁.prod hmp₁
  rw [contPairCorr_def, contPairCorr_def, ← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (Φ p.1)) (τ i) (τ j) *
      twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (contPerturb t (Φ p.1) (Φ p.2)))
        (τ i) (τ j) = _
  have h1 : twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (Φ p.1)) (τ i) (τ j) =
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.1) i j :=
    twoSpinCorr_perm_hamiltonian τ β _ _ (fun σ ↦ mixedSpinHamiltonian_perm τ E ρ p.1 σ) i j
  have hpert : contPerturb t (Φ p.1) (Φ p.2) = Φ (contPerturb t p.1 p.2) := by
    ext f; simp only [contPerturb_def, Φ, piCongrLeft_const_apply']
  have h2 : twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (contPerturb t (Φ p.1) (Φ p.2)))
      (τ i) (τ j) = twoSpinCorr β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j := by
    rw [hpert]; exact twoSpinCorr_perm_hamiltonian τ β _ _
      (fun σ ↦ mixedSpinHamiltonian_perm τ E ρ (contPerturb t p.1 p.2) σ) i j
  rw [h1, h2]

private lemma discPairCorr_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) (i j : Fin N) :
    discPairCorr (permEdges τ E) ρ β t (τ i) (τ j) = discPairCorr E ρ β t i j := by
  let eE := permEdgeEquiv τ E
  let ΦR : (E → ℝ) ≃ᵐ (permEdges τ E → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eE
  let ΦB : (E → Bool) ≃ᵐ (permEdges τ E → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eE
  let pBer := expNegUnitInterval (max t 0) (le_max_right t 0)
  have hmpB : MeasurePreserving ΦB (bernoulliHomMeasure E pBer)
      (bernoulliHomMeasure (permEdges τ E) pBer) := by
    refine ⟨ΦB.measurable, ?_⟩
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ pBer) eE
  have hmpR : MeasurePreserving ΦR (gaussianPi E) (gaussianPi (permEdges τ E)) := by
    rw [gaussianPi_def, gaussianPi_def]
    exact measurePreserving_piCongrLeft (μ := fun _ ↦ gaussianReal 0 1) eE
  have hmp : MeasurePreserving (ΦB.prodCongr (ΦR.prodCongr ΦR))
      ((bernoulliHomMeasure E pBer).prod ((gaussianPi E).prod (gaussianPi E)))
      ((bernoulliHomMeasure (permEdges τ E) pBer).prod
        ((gaussianPi (permEdges τ E)).prod (gaussianPi (permEdges τ E)))) :=
    hmpB.prod (hmpR.prod hmpR)
  rw [discPairCorr_def, discPairCorr_def, ← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (ΦR p.2.1)) (τ i) (τ j) *
      twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ
        (discPerturb (ΦB p.1) (ΦR p.2.1) (ΦR p.2.2))) (τ i) (τ j) = _
  have h1 : twoSpinCorr β (mixedSpinHamiltonian (permEdges τ E) ρ (ΦR p.2.1)) (τ i) (τ j) =
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j :=
    twoSpinCorr_perm_hamiltonian τ β _ _ (fun σ ↦ mixedSpinHamiltonian_perm τ E ρ p.2.1 σ) i j
  have hpert : discPerturb (ΦB p.1) (ΦR p.2.1) (ΦR p.2.2) =
      ΦR (discPerturb p.1 p.2.1 p.2.2) := by
    ext f; simp only [discPerturb_def, ΦB, ΦR, piCongrLeft_const_apply']
  have h2 : twoSpinCorr β
      (mixedSpinHamiltonian (permEdges τ E) ρ (discPerturb (ΦB p.1) (ΦR p.2.1) (ΦR p.2.2)))
      (τ i) (τ j) =
      twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j := by
    rw [hpert]; exact twoSpinCorr_perm_hamiltonian τ β _ _
      (fun σ ↦ mixedSpinHamiltonian_perm τ E ρ (discPerturb p.1 p.2.1 p.2.2) σ) i j
  rw [h1, h2]

private lemma measurePreserving_permDiluted {N Δ : ℕ} (α : ℕ → ℝ) (τ : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (permDilutedEdge (Δ := Δ) τ))
      (dilutedGraphMeasure N Δ α) (dilutedGraphMeasure N Δ α) := by
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (permDilutedEdge (Δ := Δ) τ)).measurable,
    ?_⟩
  rw [dilutedGraphMeasure_def]
  have hprob : (fun a : DilutedEdge N Δ ↦ dilutedEdgeProb N Δ α (permDilutedEdge τ a)) =
      dilutedEdgeProb N Δ α := funext fun a ↦ by
    ext; simp only [dilutedEdgeProb_def, permDilutedEdge_apply_fst, Finset.card_map]
  have hmap := map_piCongrLeft_bernoulliProdMeasure (dilutedEdgeProb N Δ α)
    (permDilutedEdge (Δ := Δ) τ)
  rw [hprob] at hmap; exact hmap

private lemma chosenEdges_piCongrLeft_perm {N Δ : ℕ} (τ : Equiv.Perm (Fin N))
    (ω : DilutedEdge N Δ → Bool) :
    chosenEdges (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (permDilutedEdge (Δ := Δ) τ) ω) =
      permEdges τ (chosenEdges ω) := by
  let e := permDilutedEdge (N := N) (Δ := Δ) τ
  ext f; rw [permEdges_def, Finset.mem_image]; constructor
  · intro hf; obtain ⟨hc, ht⟩ := mem_chosenEdges_iff'.mp hf
    let f₀ : DilutedEdge N Δ := ⟨f, hc⟩; rw [piCongrLeft_const_apply'] at ht
    refine ⟨(e.symm f₀).1, mem_chosenEdges_iff.mpr ht, ?_⟩
    dsimp only [e]; rw [permDilutedEdge_symm_apply_fst]
    simpa [Equiv.symm_symm] using finsetMap_perm_symm τ.symm f
  · rintro ⟨g, hg, rfl⟩; obtain ⟨hc, ht⟩ := mem_chosenEdges_iff'.mp hg
    let g₀ : DilutedEdge N Δ := ⟨g, hc⟩
    rw [← permDilutedEdge_apply_fst τ g₀]
    refine mem_chosenEdges_iff.mpr ?_
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e ω) (e g₀) = true
    rw [piCongrLeft_const_apply', Equiv.symm_apply_apply]
    exact ht

/-- Vertex-permutation invariance of `dilutedContPairCorr`. -/
theorem dilutedContPairCorr_perm {N Δ : ℕ} (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (τ : Equiv.Perm (Fin N)) (i j : Fin N) :
    dilutedContPairCorr N Δ α ρ β t (τ i) (τ j) = dilutedContPairCorr N Δ α ρ β t i j := by
  rw [dilutedContPairCorr_def, dilutedContPairCorr_def,
    ← (measurePreserving_permDiluted (Δ := Δ) α τ).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change contPairCorr (chosenEdges (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool)
      (permDilutedEdge (Δ := Δ) τ) ω)) ρ β t (τ i) (τ j) = _
  rw [chosenEdges_piCongrLeft_perm, contPairCorr_perm]

/-- Vertex-permutation invariance of `dilutedDiscPairCorr`. -/
theorem dilutedDiscPairCorr_perm {N Δ : ℕ} (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞)
    (t : ℝ) (τ : Equiv.Perm (Fin N)) (i j : Fin N) :
    dilutedDiscPairCorr N Δ α ρ β t (τ i) (τ j) = dilutedDiscPairCorr N Δ α ρ β t i j := by
  rw [dilutedDiscPairCorr_def, dilutedDiscPairCorr_def,
    ← (measurePreserving_permDiluted (Δ := Δ) α τ).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change discPairCorr (chosenEdges (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool)
      (permDilutedEdge (Δ := Δ) τ) ω)) ρ β t (τ i) (τ j) = _
  rw [chosenEdges_piCongrLeft_perm, discPairCorr_perm]

/-- Row-sum invariance of `dilutedContPairCorr` under swapping any vertex `i` with `⟨0, hN⟩`. -/
theorem sum_dilutedContPairCorr_eq {N Δ : ℕ} (hN : 1 ≤ N) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i : Fin N) :
    ∑ j : Fin N, dilutedContPairCorr N Δ α ρ β t i j =
      ∑ j : Fin N, dilutedContPairCorr N Δ α ρ β t ⟨0, hN⟩ j := by
  let i₀ : Fin N := ⟨0, hN⟩; let τ : Equiv.Perm (Fin N) := Equiv.swap i₀ i
  refine (Fintype.sum_equiv τ _ _ fun j ↦ ?_).symm
  rw [← dilutedContPairCorr_perm α ρ β t τ i₀ j, show τ i₀ = i by simp [τ]]

/-- Row-sum invariance of `dilutedDiscPairCorr` under swapping any vertex `i` with `⟨0, hN⟩`. -/
theorem sum_dilutedDiscPairCorr_eq {N Δ : ℕ} (hN : 1 ≤ N) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ)
    (β : ℝ≥0∞) (t : ℝ) (i : Fin N) :
    ∑ j : Fin N, dilutedDiscPairCorr N Δ α ρ β t i j =
      ∑ j : Fin N, dilutedDiscPairCorr N Δ α ρ β t ⟨0, hN⟩ j := by
  let i₀ : Fin N := ⟨0, hN⟩; let τ : Equiv.Perm (Fin N) := Equiv.swap i₀ i
  refine (Fintype.sum_equiv τ _ _ fun j ↦ ?_).symm
  rw [← dilutedDiscPairCorr_perm α ρ β t τ i₀ j, show τ i₀ = i by simp [τ]]

/-- Single-site reduction of `dilutedContPerturbedOverlapSq` via vertex-permutation symmetry. -/
theorem dilutedContPerturbedOverlapSq_eq_inv_mul_sum {N Δ : ℕ} (hN : 1 ≤ N) (α : ℕ → ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (t : ℝ) :
    dilutedContPerturbedOverlapSq N Δ α ρ β t =
      (N : ℝ)⁻¹ * ∑ j : Fin N, dilutedContPairCorr N Δ α ρ β t ⟨0, hN⟩ j := by
  rw [dilutedContPerturbedOverlapSq_eq_sum_pairCorr N Δ α hρ β t]
  simp_rw [sum_dilutedContPairCorr_eq hN α ρ β t]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp [hN_ne]

/-- Single-site reduction of `dilutedDiscPerturbedOverlapSq` via vertex-permutation symmetry for
`0 ≤ t`. -/
theorem dilutedDiscPerturbedOverlapSq_eq_inv_mul_sum {N Δ : ℕ} (hN : 1 ≤ N) (α : ℕ → ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    dilutedDiscPerturbedOverlapSq N Δ α ρ β t =
      (N : ℝ)⁻¹ * ∑ j : Fin N, dilutedDiscPairCorr N Δ α ρ β t ⟨0, hN⟩ j := by
  rw [dilutedDiscPerturbedOverlapSq_eq_sum_pairCorr N Δ α hρ β ht]
  simp_rw [sum_dilutedDiscPairCorr_eq hN α ρ β t]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp [hN_ne]

end VertexPermutationSymmetry

section DilutedMixedPSpinChaos

private lemma dilutedOverlapSq_le_of_pairCorr_bound {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α)
    (overlapSq : ℕ → (ℕ → ℝ → ℝ) → ℝ≥0∞ → ℝ → ℝ)
    (pairCorr : ∀ {N : ℕ}, (ℕ → ℝ → ℝ) → ℝ≥0∞ → ℝ → Fin N → Fin N → ℝ)
    (hle1 : ∀ N ρ β t, overlapSq N ρ β t ≤ 1)
    (hsym : ∀ (N : ℕ) (hN : 1 ≤ N) (ρ : ℕ → ℝ → ℝ), (∀ p, Measurable (ρ p)) →
      ∀ (β : ℝ≥0∞) {t : ℝ}, 0 ≤ t →
      overlapSq N ρ β t = (N : ℝ)⁻¹ * ∑ j : Fin N, pairCorr ρ β t ⟨0, hN⟩ j)
    (hupper : ∃ C₁ > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t ε : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 ≤ t → 0 < ε → ε < 1 → ∀ (i j : Fin N),
        pairCorr ρ β t i j ≤
          C₁ * (N : ℝ) ^ (-ε) +
            ∫ ω : DilutedEdge N Δ → Bool,
              truncEdistExp (chosenEdges ω) t
                ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N) i j
              ∂(dilutedGraphMeasure N Δ α)) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → 0 ≤ t →
        overlapSq N ρ β t ≤ C / (N : ℝ) ^ (t / (t + 2 * Real.log (dilutedLambda Δ α))) := by
  classical
  let lam := dilutedLambda Δ α; have hlog_lam_pos : 0 < Real.log lam := Real.log_pos hlam
  obtain ⟨C₁, hC₁, hupper_bd⟩ := hupper
  obtain ⟨C₂, hC₂, hvol_bd⟩ := integral_card_ball_le hα hlam
  refine ⟨C₁ + C₂ + 1, by linarith, fun N ρ t β hN hρ_odd hρ_meas ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, Real.rpow_zero, div_one]; exact (hle1 N ρ β 0).trans (by linarith)
  · let ε : ℝ := t / (t + 2 * Real.log lam)
    have hden_pos : 0 < t + 2 * Real.log lam := by linarith
    have hε_pos : 0 < ε := div_pos ht_pos hden_pos
    have hε_lt : ε < 1 := (div_lt_one hden_pos).mpr (by linarith)
    let δ : ℝ := (2 * Real.log lam)⁻¹ * (1 - ε)
    let r_real : ℝ := δ * Real.log N; let r : ℕ := Nat.floor r_real
    have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr (by linarith)) (sub_pos.mpr hε_lt)
    have hr_nn : 0 ≤ r_real := mul_nonneg hδ_pos.le (Real.log_nonneg hN1)
    let i₀ : Fin N := ⟨0, hN⟩
    have hδ_eq : δ = (t + 2 * Real.log lam)⁻¹ := by
      dsimp only [δ, ε]; have hne1 : 2 * Real.log lam ≠ 0 := by linarith
      field_simp [hne1, hden_pos.ne']; ring
    have hδt : δ * t = ε := by rw [hδ_eq]; dsimp only [ε]; ring
    have hδ_lam : δ * Real.log lam = (1 - ε) / 2 := by
      dsimp only [δ]; field_simp [hlog_lam_pos.ne']
    have hball_sum_le : ∀ ω : DilutedEdge N Δ → Bool,
        ∑ j : Fin N, truncEdistExp (chosenEdges ω) t r_real i₀ j ≤
          ((ball (toHypergraph (chosenEdges ω)) i₀ r).card : ℝ) + (N : ℝ) * (N : ℝ) ^ (-ε) := by
      intro ω; let B := ball (toHypergraph (chosenEdges ω)) i₀ r
      rw [← Finset.sum_sdiff (Finset.subset_univ B)]
      have hB : ∑ j ∈ B, truncEdistExp (chosenEdges ω) t r_real i₀ j ≤ (B.card : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦
          truncEdistExp_le_one (chosenEdges ω) ht_pos.le hr_nn i₀ j).trans_eq (by simp)
      have hexp_eq : Real.exp (-t * r_real) = (N : ℝ) ^ (-ε) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1
        calc -t * r_real = -(δ * t) * Real.log (N : ℝ) := by dsimp only [r_real]; ring
          _ = Real.log (N : ℝ) * (-ε) := by rw [hδt]; ring
      have hBc : ∑ j ∈ Finset.univ \ B, truncEdistExp (chosenEdges ω) t r_real i₀ j ≤
          (N : ℝ) * (N : ℝ) ^ (-ε) := by
        rw [Finset.sum_congr rfl fun j hj ↦ truncEdistExp_eq_of_not_mem_ball (chosenEdges ω) t
          (Finset.mem_sdiff.mp hj).2, Finset.sum_const, nsmul_eq_mul, hexp_eq]
        have hcard_le : ((Finset.univ \ B).card : ℝ) ≤ N := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ \ B)).trans_eq (Fintype.card_fin N)
        exact mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hN_pos.le _)
      linarith
    have hint_trunc : (N : ℝ)⁻¹ * ∑ j : Fin N,
        ∫ ω : DilutedEdge N Δ → Bool, truncEdistExp (chosenEdges ω) t r_real i₀ j
          ∂(dilutedGraphMeasure N Δ α) ≤ (C₂ + 1) * (N : ℝ) ^ (-ε) := by
      rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hint_mono := integral_mono (μ := dilutedGraphMeasure N Δ α)
        Integrable.of_finite Integrable.of_finite hball_sum_le
      have hint_split : ∫ ω : DilutedEdge N Δ → Bool,
            (((ball (toHypergraph (chosenEdges ω)) i₀ r).card : ℝ) + (N : ℝ) * (N : ℝ) ^ (-ε))
            ∂(dilutedGraphMeasure N Δ α) =
          (∫ ω : DilutedEdge N Δ → Bool,
              ((ball (toHypergraph (chosenEdges ω)) i₀ r).card : ℝ) ∂(dilutedGraphMeasure N Δ α)) +
            (N : ℝ) * (N : ℝ) ^ (-ε) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite]; simp [integral_const]
      have hlam_r : lam ^ r ≤ (N : ℝ) ^ ((1 - ε) / 2) := calc
        lam ^ r = Real.exp (Real.log lam * (r : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          _ ≤ Real.exp (Real.log lam * r_real) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le hr_nn) hlog_lam_pos.le)
          _ = (N : ℝ) ^ ((1 - ε) / 2) := by
              rw [Real.rpow_def_of_pos hN_pos]; congr 1
              calc Real.log lam * r_real = Real.log (N : ℝ) * (δ * Real.log lam) := by
                    dsimp only [r_real]; ring
                _ = Real.log (N : ℝ) * ((1 - ε) / 2) := by rw [hδ_lam]
      have hvol_N : (N : ℝ)⁻¹ * (C₂ * lam ^ r) ≤ C₂ * (N : ℝ) ^ (-ε) := by
        calc
          (N : ℝ)⁻¹ * (C₂ * lam ^ r)
            ≤ (N : ℝ)⁻¹ * (C₂ * (N : ℝ) ^ ((1 - ε) / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_r hC₂.le)
                  (inv_nonneg.mpr hN_pos.le)
          _ = C₂ * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ ((1 - ε) / 2)) := by
                rw [Real.rpow_neg_one]; ring
          _ = C₂ * (N : ℝ) ^ (-1 + (1 - ε) / 2) := by rw [← Real.rpow_add hN_pos]
          _ ≤ C₂ * (N : ℝ) ^ (-ε) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hC₂.le
      calc (N : ℝ)⁻¹ * ∫ ω : DilutedEdge N Δ → Bool,
              ∑ j : Fin N, truncEdistExp (chosenEdges ω) t r_real i₀ j ∂(dilutedGraphMeasure N Δ α)
          ≤ (N : ℝ)⁻¹ * ((∫ ω : DilutedEdge N Δ → Bool,
                ((ball (toHypergraph (chosenEdges ω)) i₀ r).card : ℝ)
                ∂(dilutedGraphMeasure N Δ α)) + (N : ℝ) * (N : ℝ) ^ (-ε)) :=
            mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_split) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * (C₂ * lam ^ r + (N : ℝ) * (N : ℝ) ^ (-ε)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hvol_bd N i₀ r) le_rfl)
              (inv_nonneg.mpr hN_pos.le)
        _ = (N : ℝ)⁻¹ * (C₂ * lam ^ r) + ((N : ℝ)⁻¹ * (N : ℝ)) * (N : ℝ) ^ (-ε) := by ring
        _ = (N : ℝ)⁻¹ * (C₂ * lam ^ r) + (N : ℝ) ^ (-ε) := by
            rw [inv_mul_cancel₀ hN_pos.ne', one_mul]
        _ ≤ (C₂ + 1) * (N : ℝ) ^ (-ε) := by linarith [hvol_N]
    have hconst : (N : ℝ)⁻¹ * ∑ _j : Fin N, (C₁ * (N : ℝ) ^ (-ε)) = C₁ * (N : ℝ) ^ (-ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [hsym N hN ρ hρ_meas β ht_pos.le]
    calc (N : ℝ)⁻¹ * ∑ j : Fin N, pairCorr ρ β t i₀ j
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (C₁ * (N : ℝ) ^ (-ε) +
            ∫ ω : DilutedEdge N Δ → Bool, truncEdistExp (chosenEdges ω) t r_real i₀ j
              ∂(dilutedGraphMeasure N Δ α)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            hupper_bd N ρ t ε β hN hρ_odd hρ_meas ht_pos.le hε_pos hε_lt i₀ j)
            (inv_nonneg.mpr hN_pos.le)
      _ = C₁ * (N : ℝ) ^ (-ε) + (N : ℝ)⁻¹ * ∑ j : Fin N,
            ∫ ω : DilutedEdge N Δ → Bool, truncEdistExp (chosenEdges ω) t r_real i₀ j
              ∂(dilutedGraphMeasure N Δ α) := by
          rw [Finset.sum_add_distrib, mul_add, hconst]
      _ ≤ C₁ * (N : ℝ) ^ (-ε) + (C₂ + 1) * (N : ℝ) ^ (-ε) := add_le_add le_rfl hint_trunc
      _ = (C₁ + C₂ + 1) / (N : ℝ) ^ ε := by rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv]; ring

/-- **Disorder chaos for the diluted mixed p-spin model under continuous Gaussian perturbation**:
when `λ > 1`, there exists `C > 0` depending only on `(Δ, α)` such that for all `N ≥ 1`, all odd
measurable disorder functions `ρ`, all `t ≥ 0`, and all `β ∈ [0, ∞]`,
`dilutedContPerturbedOverlapSq N Δ α ρ β t ≤ C / N ^ (t / (t + 2 * Real.log (dilutedLambda Δ α)))`.
-/
theorem dilutedContPerturbedOverlapSq_le {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → 0 ≤ t →
        dilutedContPerturbedOverlapSq N Δ α ρ β t ≤
          C / (N : ℝ) ^ (t / (t + 2 * Real.log (dilutedLambda Δ α))) :=
  dilutedOverlapSq_le_of_pairCorr_bound hα hlam
    (fun N ρ β t ↦ dilutedContPerturbedOverlapSq N Δ α ρ β t)
    (fun {N} ρ β t i j ↦ dilutedContPairCorr N Δ α ρ β t i j)
    (fun N ρ β t ↦ dilutedContPerturbedOverlapSq_le_one N Δ α ρ β t)
    (fun N hN ρ hρ β {_} _ ↦ @dilutedContPerturbedOverlapSq_eq_inv_mul_sum N Δ hN α ρ hρ β _)
    (lem_upperbound_hypertree_cont hα hlam)

/-- **Disorder chaos for the diluted mixed p-spin model under discrete Bernoulli resampling**:
when `λ > 1`, there exists `C > 0` depending only on `(Δ, α)` such that for all `N ≥ 1`, all odd
measurable disorder functions `ρ`, all `t ≥ 0`, and all `β ∈ [0, ∞]`,
`dilutedDiscPerturbedOverlapSq N Δ α ρ β t ≤ C / N ^ (t / (t + 2 * Real.log (dilutedLambda Δ α)))`.
-/
theorem dilutedDiscPerturbedOverlapSq_le {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → 0 ≤ t →
        dilutedDiscPerturbedOverlapSq N Δ α ρ β t ≤
          C / (N : ℝ) ^ (t / (t + 2 * Real.log (dilutedLambda Δ α))) :=
  dilutedOverlapSq_le_of_pairCorr_bound hα hlam
    (fun N ρ β t ↦ dilutedDiscPerturbedOverlapSq N Δ α ρ β t)
    (fun {N} ρ β t i j ↦ dilutedDiscPairCorr N Δ α ρ β t i j)
    (fun N ρ β t ↦ dilutedDiscPerturbedOverlapSq_le_one N Δ α ρ β t)
    (fun N hN ρ hρ β {_} ht ↦ @dilutedDiscPerturbedOverlapSq_eq_inv_mul_sum N Δ hN α ρ hρ β _ ht)
    (lem_upperbound_hypertree_disc hα hlam)

/-- Joint non-vacuity witness showing that the supercritical diluted mixed `p`-spin hypotheses
(`Δ = 3`, `α_2 = α_3 = 1/2`, so `λ = 4 > 1`, with both even and odd spin interactions, `ρ p = id`,
`β = ⊤`, and `t = 1`) are jointly inhabited. -/
theorem exists_nontrivial_dilutedChaos_witness :
    ∃ (Δ : ℕ) (α : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ),
      2 ≤ Δ ∧ (∀ p ∈ Finset.Icc 2 Δ, 0 < α p) ∧ 1 < dilutedLambda Δ α ∧
      (∀ p, Function.Odd (ρ p)) ∧ (∀ p, Measurable (ρ p)) ∧
      (∀ (N : ℕ) (t : ℝ) (β : ℝ≥0∞), 1 ≤ N → 0 ≤ t →
        0 ≤ dilutedContPerturbedOverlapSq N Δ α ρ β t ∧
        0 ≤ dilutedDiscPerturbedOverlapSq N Δ α ρ β t) := by
  refine ⟨3, fun _ ↦ (1 / 2 : ℝ), fun _ x ↦ x, by norm_num, fun _ _ ↦ by norm_num, ?_,
    fun _ _ ↦ rfl, fun _ ↦ measurable_id, fun N t β _ _ ↦
      ⟨dilutedContPerturbedOverlapSq_nonneg N 3 _ _ β t,
       dilutedDiscPerturbedOverlapSq_nonneg N 3 _ _ β t⟩⟩
  rw [dilutedLambda_def, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

end DilutedMixedPSpinChaos

end Papers.arxiv_2404_09409
