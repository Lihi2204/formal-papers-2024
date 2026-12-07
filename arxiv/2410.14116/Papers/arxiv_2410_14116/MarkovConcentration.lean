module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.Quantization

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2410_14116.EmpiricalProcess

/-!
# Empirical Model Learning Concentration for Single-Trajectory Simulators

Formalizes `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`),
Section 3.2.1 (`\label{def:kappa_pi_M_init}`, Appendix B.2
`\label{subapp:proof_Markov_con}`).

Source erratum note: in `\label{lemma:Markov_con}` (L1474–1479), $\sqrt{\log(M |\mathbb{U}|) / N}$
vanishes at $M = |\mathbb{U}| = 1$; `lemma_markov_con_cost` proves the bound for all
$M, |\mathbb{U}| \ge 1$ with $\log(1 + M |\mathbb{U}|)$ and `lemma_markov_con_cost_of_two_le`
recovers exact $\log(M |\mathbb{U}|)$ for $2 \le M |\mathbb{U}|$. `lemma_markov_con_kernel` holds
with exact $\log(M |\mathbb{U}|)$ for all $M, |\mathbb{U}| \ge 1$.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Minimum Occupancy and Positive Transition Constants -/
section KappaConstants
variable {X U : Type*} [MeasurableSpace X] {M : ℕ}

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  measureReal_def (μ := μ) s ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := μ) (s := s))

/-- Minimum state-action exploration-occupancy constant $\kappa_{\pi, M}$. -/
def kappaPi (P : StatePartition X M) (π : Measure X) (φ : U → ℝ) : ℝ :=
  sInf (Set.range fun q : Fin M × U ↦ φ q.2 * π.real (P.bins q.1))
/-- Definitional unfolding of `kappaPi`. -/
theorem kappaPi_def (P : StatePartition X M) (π : Measure X) (φ : U → ℝ) :
    kappaPi P π φ = sInf (Set.range fun q : Fin M × U ↦ φ q.2 * π.real (P.bins q.1)) := by rfl
/-- Pointwise lower bound $\kappa_{\pi, M} \le \phi(u) \pi(B_i)$. -/
theorem kappaPi_le [Finite U] (P : StatePartition X M) (π : Measure X) (φ : U → ℝ)
    (i : Fin M) (u : U) : kappaPi P π φ ≤ φ u * π.real (P.bins i) :=
  (kappaPi_def P π φ).symm ▸ csInf_le (Set.finite_range _).bddBelow ⟨(i, u), rfl⟩
/-- Finite-infimum characterization of `kappaPi` when `Fin M × U` is nonempty. -/
theorem kappaPi_eq_inf' [Fintype U] (P : StatePartition X M) (π : Measure X) (φ : U → ℝ)
    (hne : (Finset.univ : Finset (Fin M × U)).Nonempty) :
    kappaPi P π φ =
      (Finset.univ : Finset (Fin M × U)).inf' hne (fun q ↦ φ q.2 * π.real (P.bins q.1)) := by
  obtain ⟨q₀, -⟩ := hne; have : Nonempty (Fin M × U) := ⟨q₀⟩
  refine le_antisymm (Finset.le_inf' _ _ fun q _ ↦ kappaPi_le P π φ q.1 q.2) ?_
  rw [kappaPi_def]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨q, rfl⟩
  exact Finset.inf'_le (fun p : Fin M × U ↦ φ p.2 * π.real (P.bins p.1)) (Finset.mem_univ q)
/-- Strict positivity $\kappa_{\pi, M} > 0$. -/
theorem kappaPi_pos [Finite U] [Nonempty U] (P : StatePartition X M) {π : Measure X}
    [IsFiniteMeasure π] {φ : U → ℝ} (hM : 0 < M) (hπ : ∀ i, 0 < π (P.bins i))
    (hφ : ∀ u, 0 < φ u) : 0 < kappaPi P π φ := by
  have : Nonempty (Fin M × U) := ⟨(⟨0, hM⟩, Classical.arbitrary U)⟩
  obtain ⟨⟨i, u⟩, hiu⟩ := (Set.finite_range fun q : Fin M × U ↦
    φ q.2 * π.real (P.bins q.1)).isCompact.sInf_mem (Set.range_nonempty _)
  rw [kappaPi_def, ← hiu]
  exact mul_pos (hφ u) (ENNReal.toReal_pos (hπ i).ne' (measure_ne_top π _))
/-- Nonnegativity $\kappa_{\pi, M} \ge 0$ when $\phi \ge 0$. -/
theorem kappaPi_nonneg (P : StatePartition X M) (π : Measure X) {φ : U → ℝ}
    (hφ : ∀ u, 0 ≤ φ u) : 0 ≤ kappaPi P π φ :=
  (kappaPi_def P π φ).symm ▸ Real.sInf_nonneg fun _ ⟨q, hq⟩ ↦
    hq ▸ mul_nonneg (hφ q.2) measureReal_nonneg
/-- Upper bound $\kappa_{\pi, M} \le 1$. -/
theorem kappaPi_le_one [Fintype U] [Nonempty U] (P : StatePartition X M) {π : Measure X}
    [IsProbabilityMeasure π] {φ : U → ℝ} (hM : 0 < M) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_sum : ∑ u : U, φ u = 1) : kappaPi P π φ ≤ 1 := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact (kappaPi_le P π φ ⟨0, hM⟩ u₀).trans <| (mul_le_mul
    (hφ_sum ▸ Finset.single_le_sum (fun u _ ↦ hφ_nn u) (Finset.mem_univ u₀))
    (measureReal_le_one_of_prob π _) measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
/-- Minimum positive entry $\kappa_{\mathcal{T}, M}$ of $\mathcal{T}^{\pi, M}$. -/
def kappaT [MeasurableSpace U] (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) : ℝ :=
  sInf {r : ℝ | ∃ (i j : Fin M) (u : U), r = (quantizedKernel P π T (i, u)).real {j} ∧ 0 < r}
/-- Definitional unfolding of `kappaT`. -/
theorem kappaT_def [MeasurableSpace U] (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) : kappaT P π T = sInf {r : ℝ | ∃ (i j : Fin M) (u : U),
      r = (quantizedKernel P π T (i, u)).real {j} ∧ 0 < r} := by rfl

private lemma finite_kappaT_set [Finite U] [MeasurableSpace U] (P : StatePartition X M)
    (π : Measure X) (T : Kernel (X × U) X) : Set.Finite {r : ℝ | ∃ (i j : Fin M) (u : U),
      r = (quantizedKernel P π T (i, u)).real {j} ∧ 0 < r} :=
  (Set.finite_range fun q : Fin M × Fin M × U ↦
    (quantizedKernel P π T (q.1, q.2.2)).real {q.2.1}).subset fun _ ⟨i, j, u, h, _⟩ ↦
      ⟨(i, j, u), h.symm⟩

/-- Lower bound $\kappa_{\mathcal{T}, M} \le \mathcal{T}^{\pi, M}(\{j\} \mid i, u)$. -/
theorem kappaT_le_of_pos [Finite U] [MeasurableSpace U] (P : StatePartition X M) (π : Measure X)
    (T : Kernel (X × U) X) {i j : Fin M} {u : U}
    (hpos : 0 < (quantizedKernel P π T (i, u)).real {j}) :
    kappaT P π T ≤ (quantizedKernel P π T (i, u)).real {j} :=
  (kappaT_def P π T).symm ▸ csInf_le (finite_kappaT_set P π T).bddBelow ⟨i, j, u, rfl, hpos⟩
/-- Strict positivity and unit upper bound $0 < \kappa_{\mathcal{T}, M} \le 1$. -/
theorem kappaT_pos_and_le_one [Finite U] [Nonempty U] [MeasurableSpace U]
    (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π] (T : Kernel (X × U) X)
    [IsMarkovKernel T] (hM : 0 < M) (hπ : ∀ i, 0 < π (P.bins i)) :
    0 < kappaT P π T ∧ kappaT P π T ≤ 1 := by
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hπ
  obtain ⟨u₀⟩ := ‹Nonempty U›; let i₀ : Fin M := ⟨0, hM⟩
  have hsum : ∑ j : Fin M, (quantizedKernel P π T (i₀, u₀)).real {j} = 1 := by
    have h1 : (1 : ℝ≥0∞) = ∑ j : Fin M, quantizedKernel P π T (i₀, u₀) {j} := by
      rw [← measure_univ (μ := quantizedKernel P π T (i₀, u₀)),
        show (Set.univ : Set (Fin M)) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), {j} by ext j; simp]
      exact measure_biUnion_finset (fun j _ k _ hjk ↦ Set.disjoint_singleton.2 hjk)
        (fun _ _ ↦ MeasurableSet.singleton _)
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _, ← h1, ENNReal.toReal_one]
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ (Finset.univ : Finset (Fin M)),
      0 < (quantizedKernel P π T (i₀, u₀)).real {j} := by
    by_contra! hle; linarith [Finset.sum_nonpos hle]
  refine ⟨(kappaT_def P π T).symm ▸ ((finite_kappaT_set P π T).isCompact.sInf_mem
    ⟨_, i₀, j₀, u₀, rfl, hj₀⟩).choose_spec.choose_spec.choose_spec.2,
    (kappaT_le_of_pos P π T hj₀).trans
      (measureReal_le_one_of_prob (quantizedKernel P π T (i₀, u₀)) _)⟩
/-- Strict positivity $0 < \kappa_{\mathcal{T}, M}$. -/
theorem kappaT_pos [Finite U] [Nonempty U] [MeasurableSpace U] (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hM : 0 < M) (hπ : ∀ i, 0 < π (P.bins i)) : 0 < kappaT P π T :=
  (kappaT_pos_and_le_one P T hM hπ).1
/-- Upper bound $\kappa_{\mathcal{T}, M} \le 1$. -/
theorem kappaT_le_one [Finite U] [Nonempty U] [MeasurableSpace U] (P : StatePartition X M)
    {π : Measure X} [IsFiniteMeasure π] (T : Kernel (X × U) X) [IsMarkovKernel T]
    (hM : 0 < M) (hπ : ∀ i, 0 < π (P.bins i)) : kappaT P π T ≤ 1 :=
  (kappaT_pos_and_le_one P T hM hπ).2
end KappaConstants

/-! ### 2. Single-Trajectory Empirical Estimators and Markov Concentration Assumption -/
section SingleTrajectoryDefs

private lemma mem_bins_iff_eq_binIndex {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : StatePartition X M) (x : X) (j : Fin M) : x ∈ P.bins j ↔ j = P.binIndex x :=
  ⟨fun hj ↦ (P.binIndex_of_mem hj).symm, fun hj ↦ hj ▸ P.mem_bins_binIndex x⟩

section PureDefs
variable {Ω X U : Type*} [MeasurableSpace X] {M : ℕ} (P : StatePartition X M)

/-- Single-trajectory empirical state-action occupancy frequency $A_{i, u}$. -/
def empOccFreq (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M) (u : U) (ω : Ω) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if Xseq n ω ∈ P.bins i ∧ Useq n ω = u then (1 : ℝ) else 0
/-- Definitional unfolding of `empOccFreq`. -/
theorem empOccFreq_def [DecidableEq U] [∀ i, DecidablePred (· ∈ P.bins i)] (Xseq : ℕ → Ω → X)
    (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M) (u : U) (ω : Ω) :
    empOccFreq P Xseq Useq N i u ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      if Xseq n ω ∈ P.bins i ∧ Useq n ω = u then (1 : ℝ) else 0 := by
  dsimp only [empOccFreq]; congr 2; ext n
  by_cases h : Xseq n ω ∈ P.bins i ∧ Useq n ω = u <;> simp [h]
/-- Nonnegativity of `empOccFreq`. -/
theorem empOccFreq_nonneg (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M) (u : U)
    (ω : Ω) : 0 ≤ empOccFreq P Xseq Useq N i u ω := by
  classical
  exact (empOccFreq_def P Xseq Useq N i u ω).symm ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
/-- Single-trajectory empirical weighted cost frequency $\Xi_{i, u}$. -/
def empCostFreq (c : X × U → ℝ) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M)
    (u : U) (ω : Ω) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    if Xseq n ω ∈ P.bins i ∧ Useq n ω = u then c (Xseq n ω, Useq n ω) else 0
/-- Definitional unfolding of `empCostFreq`. -/
theorem empCostFreq_def [DecidableEq U] [∀ i, DecidablePred (· ∈ P.bins i)] (c : X × U → ℝ)
    (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M) (u : U) (ω : Ω) :
    empCostFreq P c Xseq Useq N i u ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      if Xseq n ω ∈ P.bins i ∧ Useq n ω = u then c (Xseq n ω, Useq n ω) else 0 := by
  dsimp only [empCostFreq]; congr 2; ext n
  by_cases h : Xseq n ω ∈ P.bins i ∧ Useq n ω = u <;> simp [h]
/-- Single-trajectory empirical transition frequency $\widetilde{\Xi}_{i,j,u}$. -/
def empTransFreq (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i j : Fin M) (u : U) (ω : Ω) :
    ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    if Xseq (n + 1) ω ∈ P.bins j ∧ Xseq n ω ∈ P.bins i ∧ Useq n ω = u then (1 : ℝ) else 0
/-- Definitional unfolding of `empTransFreq`. -/
theorem empTransFreq_def [DecidableEq U] [∀ k, DecidablePred (· ∈ P.bins k)] (Xseq : ℕ → Ω → X)
    (Useq : ℕ → Ω → U) (N : ℕ) (i j : Fin M) (u : U) (ω : Ω) :
    empTransFreq P Xseq Useq N i j u ω = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      if Xseq (n + 1) ω ∈ P.bins j ∧ Xseq n ω ∈ P.bins i ∧ Useq n ω = u then (1 : ℝ) else 0 := by
  dsimp only [empTransFreq]; congr 2; ext n
  by_cases h : Xseq (n + 1) ω ∈ P.bins j ∧ Xseq n ω ∈ P.bins i ∧ Useq n ω = u <;> simp [h]
/-- Nonnegativity of `empTransFreq`. -/
theorem empTransFreq_nonneg (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i j : Fin M) (u : U)
    (ω : Ω) : 0 ≤ empTransFreq P Xseq Useq N i j u ω := by
  classical
  exact (empTransFreq_def P Xseq Useq N i j u ω).symm ▸ mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
/-- Summing `empTransFreq` over destination bins $j \in [M]$ recovers `empOccFreq`. -/
theorem sum_empTransFreq_eq_empOccFreq (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M)
    (u : U) (ω : Ω) : ∑ j : Fin M, empTransFreq P Xseq Useq N i j u ω =
      empOccFreq P Xseq Useq N i u ω := by
  classical
  simp_rw [empTransFreq_def, empOccFreq_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  by_cases h : Xseq n ω ∈ P.bins i ∧ Useq n ω = u
  · simp [h, mem_bins_iff_eq_binIndex]
  · simp [h]
/-- Single-trajectory empirical quantized cost estimator $\hat{c}_N(y_i, u)$. -/
def empCostEst (c : X × U → ℝ) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω)
    (p : Fin M × U) : ℝ :=
  if 0 < empOccFreq P Xseq Useq N p.1 p.2 ω then
    empCostFreq P c Xseq Useq N p.1 p.2 ω / empOccFreq P Xseq Useq N p.1 p.2 ω else 0
/-- Definitional unfolding of `empCostEst`. -/
theorem empCostEst_def (c : X × U → ℝ) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω)
    (p : Fin M × U) : empCostEst P c Xseq Useq N ω p =
      if 0 < empOccFreq P Xseq Useq N p.1 p.2 ω then
        empCostFreq P c Xseq Useq N p.1 p.2 ω / empOccFreq P Xseq Useq N p.1 p.2 ω else 0 := by rfl
/-- Nonnegativity of `empCostEst` when `c` is nonnegative. -/
theorem empCostEst_nonneg {c : X × U → ℝ} (hc : ∀ z, 0 ≤ c z) (Xseq : ℕ → Ω → X)
    (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (p : Fin M × U) : 0 ≤ empCostEst P c Xseq Useq N ω p := by
  classical
  rw [empCostEst_def]; split_ifs with hpos
  · exact div_nonneg ((empCostFreq_def P c Xseq Useq N p.1 p.2 ω).symm ▸ mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [hc _, le_rfl])) hpos.le
  · exact le_rfl
/-- Pointwise bound $|\Xi_{i, u}| \le B \cdot A_{i, u}$ when $|c| \le B$. -/
theorem abs_empCostFreq_le_mul_empOccFreq {c : X × U → ℝ} {B : ℝ} (hc : ∀ z, |c z| ≤ B)
    (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (i : Fin M) (u : U) (ω : Ω) :
    |empCostFreq P c Xseq Useq N i u ω| ≤ B * empOccFreq P Xseq Useq N i u ω := by
  classical
  rw [empCostFreq_def, empOccFreq_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    ← mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp [hc])) (inv_nonneg.mpr (Nat.cast_nonneg N))
/-- Uniform bound $|\hat{c}_N(p)| \le B$ when $|c| \le B$. -/
theorem abs_empCostEst_le {c : X × U → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ z, |c z| ≤ B)
    (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (p : Fin M × U) :
    |empCostEst P c Xseq Useq N ω p| ≤ B := by
  rw [empCostEst_def]; split_ifs with hpos
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact abs_empCostFreq_le_mul_empOccFreq P hc Xseq Useq N p.1 p.2 ω
  · simpa using hB
/-- Single-trajectory empirical transition probability $\hat{\mathcal{T}}_N(y_j \mid y_i, u)$. -/
def empTransProb (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (i : Fin M) (u : U)
    (j : Fin M) : ℝ :=
  if 0 < empOccFreq P Xseq Useq N i u ω then
    empTransFreq P Xseq Useq N i j u ω / empOccFreq P Xseq Useq N i u ω
  else if j = i then 1 else 0
/-- Definitional unfolding of `empTransProb`. -/
theorem empTransProb_def (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (i : Fin M)
    (u : U) (j : Fin M) : empTransProb P Xseq Useq N ω i u j =
      if 0 < empOccFreq P Xseq Useq N i u ω then
        empTransFreq P Xseq Useq N i j u ω / empOccFreq P Xseq Useq N i u ω
      else if j = i then 1 else 0 := by rfl
/-- Nonnegativity of `empTransProb`. -/
theorem empTransProb_nonneg (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (i : Fin M)
    (u : U) (j : Fin M) : 0 ≤ empTransProb P Xseq Useq N ω i u j := by
  rw [empTransProb_def]; split_ifs with hpos _
  exacts [div_nonneg (empTransFreq_nonneg P Xseq Useq N i j u ω) hpos.le, zero_le_one, le_rfl]
/-- Row-stochasticity $\sum_{j \in [M]} \hat{\mathcal{T}}_N(y_j \mid y_i, u) = 1$. -/
theorem sum_empTransProb_eq_one (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (i : Fin M)
    (u : U) : ∑ j : Fin M, empTransProb P Xseq Useq N ω i u j = 1 := by
  simp_rw [empTransProb_def]; split_ifs with hpos
  · rw [← Finset.sum_div, sum_empTransFreq_eq_empOccFreq, div_self hpos.ne']
  · simp
/-- Upper bound $\hat{\mathcal{T}}_N(y_j \mid y_i, u) \le 1$. -/
theorem empTransProb_le_one (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) (i : Fin M)
    (u : U) (j : Fin M) : empTransProb P Xseq Useq N ω i u j ≤ 1 :=
  (sum_empTransProb_eq_one P Xseq Useq N ω i u) ▸
    Finset.single_le_sum (fun k _ ↦ empTransProb_nonneg P Xseq Useq N ω i u k) (Finset.mem_univ j)
/-- Single-trajectory minorization failure event $\mathcal{E}_{N, M}$. -/
def badMinorEvent [MeasurableSpace U] (π : Measure X) (T : Kernel (X × U) X) (Xseq : ℕ → Ω → X)
    (Useq : ℕ → Ω → U) (N : ℕ) : Set Ω :=
  {ω | ∃ (i j : Fin M) (u : U),
    empTransProb P Xseq Useq N ω i u j < (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}}
/-- Membership characterization for `badMinorEvent`. -/
@[simp]
theorem mem_badMinorEvent [MeasurableSpace U] (π : Measure X) (T : Kernel (X × U) X)
    (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ) (ω : Ω) : ω ∈ badMinorEvent P π T Xseq Useq N ↔
      ∃ (i j : Fin M) (u : U), empTransProb P Xseq Useq N ω i u j <
        (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j} := by rfl
end PureDefs

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (A : Set α) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, Finset.sum_insert hat, ih]
private def kernelOfRowProbs {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U] {M : ℕ}
    (w : Fin M → U → Fin M → ℝ) : Kernel (Fin M × U) (Fin M) where
  toFun p := ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j
  measurable' s _ := by
    rw [show (fun p : Fin M × U ↦ ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j)
      ⁻¹' s = ⋃ i : Fin M, ({i} : Set (Fin M)) ×ˢ (Prod.mk i ⁻¹'
        ((fun p : Fin M × U ↦ ∑ j : Fin M, ENNReal.ofReal (w p.1 p.2 j) • Measure.dirac j)
          ⁻¹' s)) by ext ⟨i, u⟩; simp]
    exact MeasurableSet.iUnion fun i ↦
      (MeasurableSet.singleton i).prod (DiscreteMeasurableSpace.forall_measurableSet _)
private lemma kernelOfRowProbs_singleton {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] {M : ℕ} (w : Fin M → U → Fin M → ℝ) (i : Fin M) (u : U)
    (j : Fin M) : kernelOfRowProbs w (i, u) {j} = ENNReal.ofReal (w i u j) := by
  change (∑ k : Fin M, ENNReal.ofReal (w i u k) • Measure.dirac k) {j} = ENNReal.ofReal (w i u j)
  rw [finset_sum_measure_apply]
  simp [show ∀ k : Fin M, (ENNReal.ofReal (w i u k) • Measure.dirac k) {j} =
    if k = j then ENNReal.ofReal (w i u k) else 0 from fun k ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' k (MeasurableSet.singleton j)]
      by_cases hkj : k = j <;> simp [hkj]]
private lemma isMarkovKernel_kernelOfRowProbs {U : Type*} [MeasurableSpace U]
    [DiscreteMeasurableSpace U] {M : ℕ} {w : Fin M → U → Fin M → ℝ}
    (hnn : ∀ i u j, 0 ≤ w i u j) (hsum : ∀ i u, ∑ j : Fin M, w i u j = 1) :
    IsMarkovKernel (kernelOfRowProbs w) where
  isProbabilityMeasure p := ⟨by
    rcases p with ⟨i, u⟩
    change (∑ k : Fin M, ENNReal.ofReal (w i u k) • Measure.dirac k) Set.univ = 1
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i u j, hsum i u, ENNReal.ofReal_one]⟩
private lemma minorization_extIIKernel_of_half_le_real {X U : Type*}
    [MeasurableSpace X] [MeasurableSpace U] {M : ℕ}
    (P : StatePartition X M) {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (hπ : ∀ i, 0 < π (P.bins i)) (Khat : Kernel (Fin M × U) (Fin M))
    (hK : ∀ (i j : Fin M) (u : U),
      (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j} ≤ (Khat (i, u)).real {j}) :
    Minorization (extIIKernel P Khat) (quantizedMinorant P ρ) (ε / 2) := by
  have : IsProbabilityMeasure ρ := hmin.rho_prob
  have : IsMarkovKernel (quantizedKernel P π T) := isMarkovKernel_quantizedKernel P T hπ
  refine minorization_extIIKernel_of_le_singleton P (half_pos hmin.eps_pos) fun i j u ↦ ?_
  calc ENNReal.ofReal (ε / 2) * ρ (P.bins j)
      = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ε * ρ (P.bins j)) := by
          rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (1 / 2) * quantizedKernel P π T (i, u) {j} :=
        mul_le_mul_right (hmin.le_quantizedKernel_singleton P hπ i j u) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}) := by
          rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((Khat (i, u)).real {j}) := ENNReal.ofReal_le_ofReal (hK i j u)
    _ ≤ Khat (i, u) {j} := ENNReal.ofReal_toReal_le

section EmpiricalKernel
variable {Ω X U : Type*} [MeasurableSpace X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
  {M : ℕ} (P : StatePartition X M) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U) (N : ℕ)

/-- Single-trajectory empirical transition kernel estimator $\hat{\mathcal{T}}_N(\omega)$. -/
def empKernelEst (ω : Ω) : Kernel (Fin M × U) (Fin M) :=
  kernelOfRowProbs (empTransProb P Xseq Useq N ω)
/-- Definitional evaluation of `empKernelEst`. -/
theorem empKernelEst_apply (ω : Ω) (i : Fin M) (u : U) : empKernelEst P Xseq Useq N ω (i, u) =
    ∑ j : Fin M, ENNReal.ofReal (empTransProb P Xseq Useq N ω i u j) • Measure.dirac j := by rfl
/-- Exact singleton mass of `empKernelEst` in `ℝ≥0∞`. -/
@[simp]
theorem empKernelEst_singleton (ω : Ω) (i : Fin M) (u : U) (j : Fin M) :
    empKernelEst P Xseq Useq N ω (i, u) {j} =
      ENNReal.ofReal (empTransProb P Xseq Useq N ω i u j) := kernelOfRowProbs_singleton _ i u j
/-- Exact real singleton mass of `empKernelEst`. -/
@[simp]
theorem empKernelEst_real_singleton (ω : Ω) (i : Fin M) (u : U) (j : Fin M) :
    (empKernelEst P Xseq Useq N ω (i, u)).real {j} = empTransProb P Xseq Useq N ω i u j := by
  rw [measureReal_def, empKernelEst_singleton,
    ENNReal.toReal_ofReal (empTransProb_nonneg P Xseq Useq N ω i u j)]
/-- `empKernelEst P Xseq Useq N ω` is always a Markov kernel. -/
instance instIsMarkovKernelEmpKernelEst (ω : Ω) : IsMarkovKernel (empKernelEst P Xseq Useq N ω) :=
  isMarkovKernel_kernelOfRowProbs (empTransProb_nonneg P Xseq Useq N ω)
    (sum_empTransProb_eq_one P Xseq Useq N ω)
/-- Bochner integral against `empKernelEst P Xseq Useq N ω (i, u)`. -/
theorem integral_empKernelEst (ω : Ω) (i : Fin M) (u : U) (g : Fin M → ℝ) :
    ∫ j, g j ∂(empKernelEst P Xseq Useq N ω (i, u)) =
      ∑ j : Fin M, empTransProb P Xseq Useq N ω i u j * g j := by
  rw [integral_fintype (hf := Integrable.of_finite)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, empKernelEst_real_singleton]
/-- Minorization preservation for $\widetilde{\hat{\mathcal{T}}_N(\omega)}$ outside
$\mathcal{E}_{N,M}$. -/
theorem minorization_extIIKernel_empKernelEst {π : Measure X} [IsFiniteMeasure π]
    {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (hmin : Minorization T ρ ε) (hπ : ∀ i, 0 < π (P.bins i)) {ω : Ω}
    (hω : ω ∉ badMinorEvent P π T Xseq Useq N) :
    Minorization (extIIKernel P (empKernelEst P Xseq Useq N ω))
      (quantizedMinorant P ρ) (ε / 2) := by
  rw [mem_badMinorEvent] at hω; push Not at hω
  exact minorization_extIIKernel_of_half_le_real P hmin hπ _ fun i j u ↦ by
    rw [empKernelEst_real_singleton]; exact hω i j u
end EmpiricalKernel

section MeasurableTrajectory
variable {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace U]
  [DiscreteMeasurableSpace U] {M : ℕ} (P : StatePartition X M)
  {Xseq : ℕ → Ω → X} {Useq : ℕ → Ω → U} (hX : ∀ n, Measurable (Xseq n))
  (hU : ∀ n, Measurable (Useq n)) (N : ℕ)
include hX hU

/-- Measurability of `empOccFreq` in $\omega$. -/
theorem measurable_empOccFreq (i : Fin M) (u : U) : Measurable (empOccFreq P Xseq Useq N i u) := by
  classical
  rw [funext (empOccFreq_def P Xseq Useq N i u)]
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
    Measurable.ite ((hX n (P.bins_measurable i)).inter (hU n (MeasurableSet.singleton u)))
      measurable_const measurable_const)
/-- Measurability of `empCostFreq` in $\omega$. -/
theorem measurable_empCostFreq {c : X × U → ℝ} (hc : Measurable c) (i : Fin M) (u : U) :
    Measurable (empCostFreq P c Xseq Useq N i u) := by
  classical
  rw [funext (empCostFreq_def P c Xseq Useq N i u)]
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
    Measurable.ite ((hX n (P.bins_measurable i)).inter (hU n (MeasurableSet.singleton u)))
      (hc.comp ((hX n).prodMk (hU n))) measurable_const)
/-- Measurability of `empTransFreq` in $\omega$. -/
theorem measurable_empTransFreq (i j : Fin M) (u : U) :
    Measurable (empTransFreq P Xseq Useq N i j u) := by
  classical
  rw [funext (empTransFreq_def P Xseq Useq N i j u)]
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
    Measurable.ite ((hX (n + 1) (P.bins_measurable j)).inter
      ((hX n (P.bins_measurable i)).inter (hU n (MeasurableSet.singleton u))))
      measurable_const measurable_const)
/-- Measurability of `empCostEst` in $\omega$ for each $(i, u)$. -/
theorem measurable_empCostEst {c : X × U → ℝ} (hc : Measurable c) (p : Fin M × U) :
    Measurable (fun ω ↦ empCostEst P c Xseq Useq N ω p) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_empOccFreq P hX hU N p.1 p.2))
    ((measurable_empCostFreq P hX hU N hc p.1 p.2).div
      (measurable_empOccFreq P hX hU N p.1 p.2)) measurable_const
/-- Measurability of `empTransProb` in $\omega$ for each $(i, u, j)$. -/
theorem measurable_empTransProb (i : Fin M) (u : U) (j : Fin M) :
    Measurable (fun ω ↦ empTransProb P Xseq Useq N ω i u j) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_empOccFreq P hX hU N i u))
    ((measurable_empTransFreq P hX hU N i j u).div
      (measurable_empOccFreq P hX hU N i u)) measurable_const
/-- Measurability of `badMinorEvent` when $U$ is countable with discrete measurable space. -/
theorem measurableSet_badMinorEvent [Countable U] (π : Measure X) (T : Kernel (X × U) X) :
    MeasurableSet (badMinorEvent P π T Xseq Useq N) := by
  rw [show badMinorEvent P π T Xseq Useq N = ⋃ (i : Fin M) (j : Fin M) (u : U),
    {ω | empTransProb P Xseq Useq N ω i u j <
      (1 / 2 : ℝ) * (quantizedKernel P π T (i, u)).real {j}} by ext ω; simp [badMinorEvent]]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun u ↦
    measurableSet_lt (measurable_empTransProb P hX hU N i u j) measurable_const
end MeasurableTrajectory

/-- **Markov chain Hoeffding concentration assumption** for
single-trajectory model learning on $(X_n, U_n, X_{n+1})$. -/
structure MarkovLearningAssump {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype U] [MeasurableSpace U] (P_prob : Measure Ω) (T : Kernel (X × U) X)
    (π : Measure X) (φ : U → ℝ) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U)
    {M : ℕ} (part : StatePartition X M) (c₀ C₀ : ℝ) : Prop where
  /-- Invariant state marginal $\pi$ is a probability measure. -/ pi_prob : IsProbabilityMeasure π
  /-- Every bin $B_i$ has positive $\pi$-measure. -/ pi_bins_pos : ∀ i : Fin M, 0 < π (part.bins i)
  /-- Exploration policy assigns positive probability to each action. -/ phi_pos : ∀ u : U, 0 < φ u
  /-- Exploration probabilities sum to $1$. -/ phi_sum_one : ∑ u : U, φ u = 1
  /-- State coordinates $X_n$ are measurable. -/ Xseq_meas : ∀ n, Measurable (Xseq n)
  /-- Action coordinates $U_n$ are measurable. -/ Useq_meas : ∀ n, Measurable (Useq n)
  /-- Exponential rate constant $c_0 > 0$. -/ c0_pos : 0 < c₀
  /-- Exponential prefactor constant $C_0 > 0$. -/ C0_pos : 0 < C₀
  /-- Uniform Hoeffding concentration on $[0, 1]$-valued observables of $(X_t, U_t, X_{t+1})$. -/
  hoeffding : ∀ (f : X × U × X → ℝ), Measurable f → (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 1 ≤ n →
      P_prob.real {ω | ε ≤ |(n : ℝ)⁻¹ *
          (∑ t ∈ Finset.range n, f (Xseq t ω, Useq t ω, Xseq (t + 1) ω)) -
        ∫ x, (∑ u : U, φ u * ∫ x', f (x, u, x') ∂(T (x, u))) ∂π|} ≤
        C₀ * Real.exp (-c₀ * (n : ℝ) * ε ^ 2)

/-- Characterization of `MarkovLearningAssump`. -/
@[simp, grind =]
theorem markovLearningAssump_iff {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype U] [MeasurableSpace U] (P_prob : Measure Ω) (T : Kernel (X × U) X)
    (π : Measure X) (φ : U → ℝ) (Xseq : ℕ → Ω → X) (Useq : ℕ → Ω → U)
    {M : ℕ} (part : StatePartition X M) (c₀ C₀ : ℝ) :
    MarkovLearningAssump P_prob T π φ Xseq Useq part c₀ C₀ ↔
      IsProbabilityMeasure π ∧ (∀ i : Fin M, 0 < π (part.bins i)) ∧
        (∀ u : U, 0 < φ u) ∧ (∑ u : U, φ u = 1) ∧
        (∀ n, Measurable (Xseq n)) ∧ (∀ n, Measurable (Useq n)) ∧ 0 < c₀ ∧ 0 < C₀ ∧
        ∀ (f : X × U × X → ℝ), Measurable f → (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
          ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 1 ≤ n →
            P_prob.real {ω | ε ≤ |(n : ℝ)⁻¹ *
                (∑ t ∈ Finset.range n, f (Xseq t ω, Useq t ω, Xseq (t + 1) ω)) -
              ∫ x, (∑ u : U, φ u * ∫ x', f (x, u, x') ∂(T (x, u))) ∂π|} ≤
              C₀ * Real.exp (-c₀ * (n : ℝ) * ε ^ 2) :=
  ⟨fun h ↦ ⟨h.pi_prob, h.pi_bins_pos, h.phi_pos, h.phi_sum_one, h.Xseq_meas, h.Useq_meas,
      h.c0_pos, h.C0_pos, h.hoeffding⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
end SingleTrajectoryDefs

/-! ### 3. Single-Trajectory Concentration Bounds (Lemma 3.3) -/
section MarkovConcentrationProof

private lemma supNorm_eq_sup'_abs {α : Type*} [Fintype α] (hne : (Finset.univ : Finset α).Nonempty)
    (f : α → ℝ) : supNorm f = (Finset.univ : Finset α).sup' hne (fun a ↦ |f a|) := by
  obtain ⟨a₀, -⟩ := hne; have : Nonempty α := ⟨a₀⟩
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun a _ ↦
    abs_le_supNorm (Set.finite_range _).bddAbove a)
  rw [supNorm_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩; exact Finset.le_sup' (fun b ↦ |f b|) (Finset.mem_univ a)
private lemma measurable_supNorm_fintype {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f : Ω → α → ℝ)
    (hf : ∀ a, Measurable (fun ω ↦ f ω a)) : Measurable (fun ω ↦ supNorm (f ω)) := by
  simp_rw [supNorm_eq_sup'_abs hne]
  suffices ∀ (s : Finset α) (hs : s.Nonempty), Measurable (fun ω ↦ s.sup' hs (fun a ↦ |f ω a|))
    from this Finset.univ hne
  intro s hs; induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa [Function.comp_def] using continuous_abs.measurable.comp (hf a)
    · rw [show (fun ω ↦ (Finset.cons a t hat).sup' hs (fun b ↦ |f ω b|)) =
        fun ω ↦ max |f ω a| (t.sup' ht (fun b ↦ |f ω b|)) by ext ω; exact Finset.sup'_cons ht _]
      exact (continuous_abs.measurable.comp (hf a)).max (ih ht)
private lemma abs_div_sub_div_le {A a Ξ ξ B κ : ℝ} (hκ : 0 < κ) (hA : κ / 2 ≤ A)
    (ha : κ ≤ a) (hξ : |ξ / a| ≤ B) :
    |Ξ / A - ξ / a| ≤ (2 / κ) * |Ξ - ξ| + (2 * B / κ) * |A - a| := by
  have hA_pos : 0 < A := by linarith
  have ha_pos : 0 < a := by linarith
  have hinv_le : A⁻¹ ≤ 2 / κ := by rw [le_div_iff₀ hκ, inv_mul_le_iff₀ hA_pos]; linarith
  calc |Ξ / A - ξ / a| = |A⁻¹ * (Ξ - ξ) - A⁻¹ * (ξ / a) * (A - a)| := by
          congr 1; field_simp [hA_pos.ne', ha_pos.ne']; ring
    _ ≤ |A⁻¹ * (Ξ - ξ)| + |A⁻¹ * (ξ / a) * (A - a)| := abs_sub _ _
    _ = A⁻¹ * |Ξ - ξ| + A⁻¹ * |ξ / a| * |A - a| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA_pos)]
    _ ≤ (2 / κ) * |Ξ - ξ| + (2 / κ) * B * |A - a| :=
        add_le_add (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hinv_le hξ (abs_nonneg _) (by positivity)) (abs_nonneg _))
    _ = (2 / κ) * |Ξ - ξ| + (2 * B / κ) * |A - a| := by ring
private lemma kernelFunDist_eq_zero_of_one {U : Type*} [MeasurableSpace U] (g : Fin 1 → ℝ)
    (K₁ K₂ : Kernel (Fin 1 × U) (Fin 1)) [IsMarkovKernel K₁] [IsMarkovKernel K₂] :
    kernelFunDist g K₁ K₂ = 0 := by
  refine le_antisymm (kernelFunDist_le le_rfl fun p ↦ ?_) (kernelFunDist_nonneg _ _ _)
  have h1 : ∀ (K : Kernel (Fin 1 × U) (Fin 1)) [IsMarkovKernel K], ∫ j, g j ∂(K p) = g 0 := by
    intro K _; rw [integral_fintype (hf := Integrable.of_finite), Fin.sum_univ_one,
      show ({(0 : Fin 1)} : Set (Fin 1)) = Set.univ from
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x _, probReal_univ, one_smul]
  simp [h1 K₁, h1 K₂]
private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ s, μ.real (f i) ≤ R) : μ.real (⋃ i ∈ s, f i) ≤ (s.card : ℝ) * R := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hR)
    ((measure_biUnion_finset_le s f).trans <| (Finset.sum_le_sum fun i hi ↦
      (ENNReal.ofReal_toReal (measure_ne_top μ (f i))) ▸ ENNReal.ofReal_le_ofReal (hf i hi)
    ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))
private lemma subgaussian_scaled_sup'_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [Nonempty U] {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) {P_prob : Measure Ω}
    [IsProbabilityMeasure P_prob] {C₀ c₀ B : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hB : 0 < B)
    {Z : Fin M × U → Ω → ℝ} (hZ_meas : ∀ q, Measurable (Z q))
    (hZ_tail : ∀ q, ∀ ε : ℝ, 0 < ε →
      P_prob.real {ω | B * ε ≤ |Z q ω|} ≤ 2 * C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2)) :
    let hne : (Finset.univ : Finset (Fin M × U)).Nonempty :=
      ⟨(⟨0, hM⟩, Classical.arbitrary U), Finset.mem_univ _⟩
    Integrable (fun ω ↦ (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|)) P_prob ∧
    ∫ ω, (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|) ∂P_prob ≤
      4 * Real.sqrt ((1 + 2 * C₀) / c₀) * B *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) := by
  intro hne; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let Y : Fin M × U → Ω → ℝ := fun q ω ↦ Real.sqrt (N : ℝ) * (Z q ω / B)
  obtain ⟨hintY, hboundY⟩ := integral_sup'_abs_le_of_subgaussian_tail hne (Y := Y)
    (fun q _ ↦ measurable_const.mul ((hZ_meas q).div measurable_const)) hC₀ hc₀ fun q _ t ht ↦ by
      rw [show {ω | t ≤ |Y q ω|} = {ω | B * (t / Real.sqrt (N : ℝ)) ≤ |Z q ω|} by
        ext ω; simp only [Set.mem_ofPred_eq, Y, abs_mul, abs_div, abs_of_pos hsqrt_pos,
          abs_of_pos hB, ← div_le_iff₀' hsqrt_pos, le_div_iff₀ hB, mul_comm B]]
      exact (hZ_tail q (t / Real.sqrt (N : ℝ)) (div_pos ht hsqrt_pos)).trans_eq
        (by congr 2; rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne'])
  let c : ℝ := B * (Real.sqrt (N : ℝ))⁻¹; have hc : 0 < c := by positivity
  have hscale : ∀ ω, (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Z q ω|) =
      c * (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |Y q ω|) := fun ω ↦ by
    have hpt : ∀ q : Fin M × U, |Z q ω| = c * |Y q ω| := fun q ↦ by
      dsimp only [Y, c]; rw [abs_mul, abs_div, abs_of_pos hsqrt_pos, abs_of_pos hB]
      field_simp [hsqrt_pos.ne', hB.ne']
    refine le_antisymm (Finset.sup'_le _ _ fun q hq ↦
        (hpt q).symm ▸ mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p ↦ |Y p ω|) hq) hc.le) ?_
    rw [mul_comm c, ← le_div_iff₀ hc]; refine Finset.sup'_le _ _ fun q hq ↦ ?_
    rw [le_div_iff₀ hc, mul_comm _ c, ← hpt q]; exact Finset.le_sup' (fun p ↦ |Z p ω|) hq
  simp_rw [hscale]; refine ⟨hintY.const_mul _, ?_⟩
  rw [integral_const_mul]
  rw [show ((Finset.univ : Finset (Fin M × U)).card : ℝ) = (M : ℝ) * (Fintype.card U : ℝ) by simp]
    at hboundY
  refine (mul_le_mul_of_nonneg_left hboundY hc.le).trans_eq ?_
  have : (0 : ℝ) ≤ (M : ℝ) * (Fintype.card U : ℝ) := by positivity
  dsimp only [c]; rw [Real.sqrt_div (Real.log_nonneg (by linarith)), div_eq_mul_inv]; ring
private lemma log_one_add_le_three_halves {U : Type*} [Fintype U] {a : ℝ} (ha : 0 ≤ a)
    {M N : ℕ} (hcard : 2 ≤ M * Fintype.card U) :
    a * Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) ≤
      (3 / 2 : ℝ) * a * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) := by
  have hm : (2 : ℝ) ≤ (M : ℝ) * (Fintype.card U : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log ((M : ℝ) * (Fintype.card U : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) ≤
      2 * Real.log ((M : ℝ) * (Fintype.card U : ℝ)) :=
    (Real.log_le_log (by linarith) (by nlinarith : 1 + (M : ℝ) * (Fintype.card U : ℝ) ≤
      ((M : ℝ) * (Fintype.card U : ℝ)) ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hsqrt : Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ))) ≤
      (3 / 2 : ℝ) * Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ))) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith)), Real.sq_sqrt hlog_pos.le]; linarith
  rw [Real.sqrt_div (Real.log_nonneg (by linarith)), Real.sqrt_div hlog_pos.le]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt (Real.sqrt_nonneg _))
    ha).trans_eq (by ring)

section TrajectoryConcentration
variable {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype U]
  [MeasurableSpace U] {M : ℕ}

private lemma integral_action_bin_indicator (P : StatePartition X M) (π : Measure X)
    {T : Kernel (X × U) X} [DecidableEq U]
    (φ : U → ℝ) (i : Fin M) [∀ x, Decidable (x ∈ P.bins i)] (u : U) {h : X × X → ℝ} :
    ∫ x, (∑ u' : U, φ u' * ∫ x',
        (if x ∈ P.bins i ∧ u' = u then h (x, x') else 0) ∂(T (x, u'))) ∂π =
      φ u * ∫ x in P.bins i, (∫ x', h (x, x') ∂(T (x, u))) ∂π := by
  simp_rw [show ∀ x : X,
      (∑ u' : U, φ u' * ∫ x', (if x ∈ P.bins i ∧ u' = u then h (x, x') else 0) ∂(T (x, u'))) =
      (P.bins i).indicator (fun z ↦ φ u * ∫ x', h (z, x') ∂(T (z, u))) x from fun x ↦ by
    by_cases hx : x ∈ P.bins i
    · simp_rw [show ∀ u' : U, φ u' * ∫ x', (if x ∈ P.bins i ∧ u' = u then h (x, x') else 0)
        ∂(T (x, u')) = if u' = u then φ u * ∫ x', h (x, x') ∂(T (x, u)) else 0 from
        fun u' ↦ by split_ifs <;> simp_all]; simp [hx]
    · simp [hx]]
  rw [integral_indicator (P.bins_measurable i), integral_const_mul]

section MarkovAssumpCtx
variable [DiscreteMeasurableSpace U] (P : StatePartition X M) {P_prob : Measure Ω}
  {T : Kernel (X × U) X} [IsMarkovKernel T] {π : Measure X} {φ : U → ℝ}
  {Xseq : ℕ → Ω → X} {Useq : ℕ → Ω → U} {c₀ C₀ : ℝ}
  (hassump : MarkovLearningAssump P_prob T π φ Xseq Useq P c₀ C₀)
include hassump

private lemma markov_binAct_tail [DecidableEq U] [∀ i, DecidablePred (· ∈ P.bins i)]
    {h : X × X → ℝ} {a b B : ℝ} (hB : 0 < B) (hba : b - a = B) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hh_meas : Measurable h) (hh_Icc : ∀ z, h z ∈ Set.Icc a b)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin M) (u : U) {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | B * ε ≤ |(N : ℝ)⁻¹ * (∑ t ∈ Finset.range N,
          if Xseq t ω ∈ P.bins i ∧ Useq t ω = u then h (Xseq t ω, Xseq (t + 1) ω) else 0) -
        φ u * ∫ x in P.bins i, (∫ x', h (x, x') ∂(T (x, u))) ∂π|} ≤
      C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  let f : X × U × X → ℝ := fun z ↦
    (-a + if z.1 ∈ P.bins i ∧ z.2.1 = u then h (z.1, z.2.2) else 0) / B
  let tm : X → U → X → ℝ := fun x u' x' ↦ if x ∈ P.bins i ∧ u' = u then h (x, x') / B else 0
  have htb : ∀ x u' x', |tm x u' x'| ≤ 1 := fun x u' x' ↦ by
    dsimp only [tm]; split_ifs
    · obtain ⟨h1, h2⟩ := hh_Icc (x, x'); rw [abs_div, abs_of_pos hB]
      exact (div_le_one hB).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    · simp
  have hti : ∀ x u', Integrable (tm x u') (T (x, u')) := fun x u' ↦ by
    dsimp only [tm]; by_cases h1 : x ∈ P.bins i ∧ u' = u
    · simp only [h1, and_self, ↓reduceIte]
      exact Integrable.of_bound ((hh_meas.comp measurable_prodMk_left).div
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x' ↦ by
          rw [Real.norm_eq_abs]; simpa only [tm, h1, and_self, ↓reduceIte] using htb x u' x')
    · simp only [h1, ↓reduceIte]; exact integrable_const 0
  have hsum : ∀ ω, (N : ℝ)⁻¹ * (∑ t ∈ Finset.range N, f (Xseq t ω, Useq t ω, Xseq (t + 1) ω)) =
      (-a) / B + ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
        if Xseq t ω ∈ P.bins i ∧ Useq t ω = u then h (Xseq t ω, Xseq (t + 1) ω) else 0) / B := by
    intro ω; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    simp_rw [f, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, mul_div_assoc]
  have hmean : ∫ x, (∑ u' : U, φ u' * ∫ x', f (x, u', x') ∂(T (x, u'))) ∂π =
      (-a) / B + (φ u * ∫ x in P.bins i, (∫ x', h (x, x') ∂(T (x, u))) ∂π) / B := by
    simp_rw [show ∀ x u' x', f (x, u', x') = (-a) / B + tm x u' x' from fun x u' x' ↦ by
      dsimp only [f, tm]; rw [add_div]; split_ifs <;> simp]
    simp_rw [show ∀ x, (∑ u' : U, φ u' * ∫ x', ((-a) / B + tm x u' x') ∂(T (x, u'))) =
        (-a) / B + ∑ u' : U, φ u' * ∫ x', tm x u' x' ∂(T (x, u')) from fun x ↦ by
      simp_rw [show ∀ u', φ u' * ∫ x', ((-a) / B + tm x u' x') ∂(T (x, u')) =
          φ u' * ((-a) / B) + φ u' * ∫ x', tm x u' x' ∂(T (x, u')) from fun u' ↦ by
        rw [integral_add (integrable_const _) (hti x u'), integral_const, probReal_univ, one_smul,
          mul_add], Finset.sum_add_distrib, ← Finset.sum_mul, hassump.phi_sum_one, one_mul]]
    have h2i : Integrable (fun x ↦ ∑ u' : U, φ u' * ∫ x', tm x u' x' ∂(T (x, u'))) π := by
      refine Integrable.of_bound (Finset.measurable_sum _ fun u' _ ↦ measurable_const.mul ?_
        ).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      · by_cases hu' : u' = u
        · have hm0 : Measurable (fun p : X × X ↦ if p.1 ∈ P.bins i then h p / B else 0) :=
            Measurable.ite (measurable_fst (P.bins_measurable i)) (hh_meas.div measurable_const)
              measurable_const
          have hm : Measurable fun x ↦
              ∫ x', (if (x, x').1 ∈ P.bins i then h (x, x') / B else 0)
                ∂(T.comap (Prod.mk · u') measurable_prodMk_right x) :=
            (hm0.stronglyMeasurable.integral_kernel_prod_right'
              (κ := T.comap (Prod.mk · u') measurable_prodMk_right)).measurable
          exact (show (fun x ↦ ∫ x', (if (x, x').1 ∈ P.bins i then h (x, x') / B else 0)
              ∂(T.comap (Prod.mk · u') measurable_prodMk_right x)) =
              (fun x ↦ ∫ x', tm x u' x' ∂(T (x, u'))) from funext fun x ↦ by simp [tm, hu']) ▸ hm
        · simp only [tm, hu', and_false, ↓reduceIte, integral_zero]; exact measurable_const
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun u' _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, mul_one, hassump.phi_sum_one])
        rw [abs_mul, abs_of_pos (hassump.phi_pos u')]
        have hbi : |∫ x', tm x u' x' ∂(T (x, u'))| ≤ 1 := abs_integral_le_integral_abs.trans <|
          (integral_mono (hti x u').abs (integrable_const 1) (htb x u')).trans_eq (by simp)
        exact mul_le_mul_of_nonneg_left hbi (hassump.phi_pos u').le
    rw [integral_add (integrable_const _) h2i, integral_const, probReal_univ, one_smul]; congr 1
    rw [integral_action_bin_indicator P π φ i u (T := T) (h := fun q ↦ h q / B)]
    simp [integral_div, mul_div_assoc]
  rw [show {ω | B * ε ≤ |(N : ℝ)⁻¹ * (∑ t ∈ Finset.range N,
          if Xseq t ω ∈ P.bins i ∧ Useq t ω = u then h (Xseq t ω, Xseq (t + 1) ω) else 0) -
        φ u * ∫ x in P.bins i, (∫ x', h (x, x') ∂(T (x, u))) ∂π|} =
      {ω | ε ≤ |(N : ℝ)⁻¹ * (∑ t ∈ Finset.range N, f (Xseq t ω, Useq t ω, Xseq (t + 1) ω)) -
        ∫ x, (∑ u' : U, φ u' * ∫ x', f (x, u', x') ∂(T (x, u'))) ∂π|} by
    ext ω; simp only [Set.mem_ofPred_eq, hsum ω, hmean, add_sub_add_left_eq_sub, ← sub_div,
      abs_div, abs_of_pos hB, le_div_iff₀ hB, mul_comm ε B]]
  exact hassump.hoeffding f ((measurable_const.add (Measurable.ite ((measurable_fst
      (P.bins_measurable i)).inter ((measurable_fst.comp measurable_snd)
      (MeasurableSet.singleton u))) (hh_meas.comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd))) measurable_const)).div measurable_const)
    (fun z ↦ by
      dsimp only [f]; split_ifs
      · obtain ⟨h1, h2⟩ := hh_Icc (z.1, z.2.2)
        exact ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).mpr (by linarith)⟩
      · exact ⟨div_nonneg (by linarith) hB.le, (div_le_one hB).mpr (by linarith)⟩) ε hε N hN
private lemma occFreq_tail {N : ℕ} (hN : 1 ≤ N) (i : Fin M) (u : U) {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | ε ≤ |empOccFreq P Xseq Useq N i u ω - φ u * π.real (P.bins i)|} ≤
      C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2) := by
  classical
  have : IsProbabilityMeasure π := hassump.pi_prob
  have h1 := markov_binAct_tail P hassump (h := fun _ ↦ (1 : ℝ)) zero_lt_one (sub_zero 1) le_rfl
    zero_le_one measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hN i u hε
  simp only [one_mul, ← empOccFreq_def, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  simpa only [measureReal_def, Measure.restrict_apply_univ] using h1
private lemma costFreq_tail {c : X × U → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ p, 0 ≤ c p)
    {B : ℝ} (hB : 0 < B) (hc_le : ∀ p, c p ≤ B) {N : ℕ} (hN : 1 ≤ N) (i : Fin M) (u : U)
    {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | B * ε ≤ |empCostFreq P c Xseq Useq N i u ω -
        φ u * ∫ z in P.bins i, c (z, u) ∂π|} ≤ C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2) := by
  classical
  have : IsProbabilityMeasure π := hassump.pi_prob
  have heq : ∀ ω, (N : ℝ)⁻¹ * (∑ t ∈ Finset.range N, if Xseq t ω ∈ P.bins i ∧ Useq t ω = u then
      c (Xseq t ω, u) else 0) = empCostFreq P c Xseq Useq N i u ω := fun ω ↦ by
    rw [empCostFreq_def]; exact congrArg ((N : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun t _ ↦ by split_ifs with h <;> simp_all)
  simpa only [heq, integral_const, probReal_univ, one_smul] using
    markov_binAct_tail P hassump (h := fun z ↦ c (z.1, u)) hB (sub_zero B) le_rfl hB.le
      (hc_meas.comp (measurable_fst.prodMk measurable_const)) (fun _ ↦ ⟨hc_nn _, hc_le _⟩)
      hN i u hε
private lemma kernelTestFreq_tail {g : Fin M → ℝ} {a b B : ℝ} (hB : 0 < B) (hba : b - a = B)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hg : ∀ j, g j ∈ Set.Icc a b)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin M) (u : U) {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | B * ε ≤ |(∑ j : Fin M, empTransFreq P Xseq Useq N i j u ω * g j) -
        φ u * π.real (P.bins i) * ∫ j, g j ∂(quantizedKernel P π T (i, u))|} ≤
      C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2) := by
  classical
  have : IsProbabilityMeasure π := hassump.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) :=
    isMarkovKernel_quantizedKernel P T hassump.pi_bins_pos
  have : IsMarkovKernel (binAvgKernel P π T) := isMarkovKernel_binAvgKernel P T hassump.pi_bins_pos
  have hsum : ∀ ω, (N : ℝ)⁻¹ * (∑ t ∈ Finset.range N, if Xseq t ω ∈ P.bins i ∧ Useq t ω = u then
      g (P.binIndex (Xseq (t + 1) ω)) else 0) =
      ∑ j : Fin M, empTransFreq P Xseq Useq N i j u ω * g j := fun ω ↦ by
    simp_rw [empTransFreq_def, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    by_cases htu : Xseq t ω ∈ P.bins i ∧ Useq t ω = u
    · simp [htu, mem_bins_iff_eq_binIndex]
    · simp [htu]
  have hmean : φ u * ∫ x in P.bins i, (∫ x', g (P.binIndex x') ∂(T (x, u))) ∂π =
      φ u * π.real (P.bins i) * ∫ j, g j ∂(quantizedKernel P π T (i, u)) := by
    have hπi : 0 < π.real (P.bins i) :=
      ENNReal.toReal_pos (hassump.pi_bins_pos i).ne' (measure_ne_top π _)
    have hint_g : Integrable (fun y ↦ g (P.binIndex y)) (binAvgKernel P π T (i, u)) :=
      Integrable.of_bound ((measurable_of_finite g).comp P.measurable_binIndex).aestronglyMeasurable
        (max |a| |b|) (ae_of_all _ fun y ↦ by
          obtain ⟨h1, h2⟩ := hg (P.binIndex y); rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
            by linarith [le_abs_self b, le_max_right |a| |b|]⟩)
    rw [quantizedKernel_apply, integral_map P.measurable_binIndex.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable,
      integral_binAvgKernel P T hassump.pi_bins_pos i u hint_g, integral_binCondMeasure]
    field_simp [hπi.ne']
  simpa only [hsum, hmean] using markov_binAct_tail P hassump (h := fun z ↦ g (P.binIndex z.2))
    hB hba ha hb ((measurable_of_finite g).comp (P.measurable_binIndex.comp measurable_snd))
    (fun z ↦ hg (P.binIndex z.2)) hN i u hε
private lemma transFreq_tail {N : ℕ} (hN : 1 ≤ N) (i j : Fin M) (u : U) {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | ε ≤ |empTransFreq P Xseq Useq N i j u ω -
        φ u * π.real (P.bins i) * (quantizedKernel P π T (i, u)).real {j}|} ≤
      C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2) := by
  classical
  have : IsProbabilityMeasure π := hassump.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) :=
    isMarkovKernel_quantizedKernel P T hassump.pi_bins_pos
  have hint : ∫ k, (if k = j then (1 : ℝ) else 0) ∂(quantizedKernel P π T (i, u)) =
      (quantizedKernel P π T (i, u)).real {j} := by
    rw [integral_fintype (hf := Integrable.of_finite)]; simp
  simpa only [one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hint] using kernelTestFreq_tail P hassump (g := fun k ↦ if k = j then 1 else 0)
    zero_lt_one (sub_zero 1) le_rfl zero_le_one (fun k ↦ by split_ifs <;> constructor <;> norm_num)
    hN i u hε
private lemma lowOccEvent_prob_le [Nonempty U] [IsProbabilityMeasure P_prob]
    (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    P_prob.real {ω | ∃ (i : Fin M) (u : U), empOccFreq P Xseq Useq N i u ω < kappaPi P π φ / 2} ≤
      C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  have hκ := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos; have := hassump.C0_pos
  have hunion := measureReal_biUnion_finset_le P_prob (Finset.univ : Finset (Fin M × U))
    (fun q ↦ {ω | kappaPi P π φ / 2 ≤
      |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|}) (by positivity)
    fun q _ ↦ occFreq_tail P hassump hN q.1 q.2 (half_pos hκ)
  rw [show ((Finset.univ : Finset (Fin M × U)).card : ℝ) = (M : ℝ) * (Fintype.card U : ℝ) by
    simp] at hunion
  have hsub : {ω | ∃ (i : Fin M) (u : U), empOccFreq P Xseq Useq N i u ω < kappaPi P π φ / 2} ⊆
      ⋃ q ∈ (Finset.univ : Finset (Fin M × U)), {ω | kappaPi P π φ / 2 ≤
        |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|} :=
    fun ω ⟨i, u, hlt⟩ ↦ Set.mem_iUnion₂.mpr ⟨(i, u), Finset.mem_univ _,
      (by linarith [kappaPi_le P π φ i u] : kappaPi P π φ / 2 ≤
        -(empOccFreq P Xseq Useq N i u ω - φ u * π.real (P.bins i))).trans (neg_le_abs _)⟩
  refine (measureReal_mono hsub (measure_ne_top P_prob _)).trans (hunion.trans_eq ?_)
  rw [show -c₀ * (N : ℝ) * (kappaPi P π φ / 2) ^ 2 =
    -(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ) by ring]; ring
private lemma ratio_supNorm_bound [Nonempty U] [IsProbabilityMeasure P_prob]
    (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) {est : Ω → Fin M × U → ℝ} {limVal : Fin M × U → ℝ}
    {numFreq : Fin M × U → Ω → ℝ} {numLim : Fin M × U → ℝ} {B W : ℝ}
    (hB_pos : 0 < B) (hW_nn : 0 ≤ W) (hest_meas : ∀ q, Measurable (fun ω ↦ est ω q))
    (hnum_meas : ∀ q, Measurable (numFreq q)) (hdiff_bdd : ∀ ω q, |est ω q - limVal q| ≤ W)
    (hratio_eq : ∀ ω q, 0 < empOccFreq P Xseq Useq N q.1 q.2 ω →
      est ω q = numFreq q ω / empOccFreq P Xseq Useq N q.1 q.2 ω)
    (hlim_eq : ∀ q, limVal q = numLim q / (φ q.2 * π.real (P.bins q.1)))
    (hlim_bdd : ∀ q, |limVal q| ≤ B) (hnum_tail : ∀ q, ∀ ε : ℝ, 0 < ε →
      P_prob.real {ω | B * ε ≤ |numFreq q ω - numLim q|} ≤
        2 * C₀ * Real.exp (-c₀ * (N : ℝ) * ε ^ 2)) :
    Integrable (fun ω ↦ supNorm (fun q ↦ est ω q - limVal q)) P_prob ∧
    ∫ ω, supNorm (fun q ↦ est ω q - limVal q) ∂P_prob ≤
      16 * Real.sqrt ((1 + 2 * C₀) / c₀) * B / kappaPi P π φ *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      W * C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  classical
  have : IsProbabilityMeasure π := hassump.pi_prob
  let κ : ℝ := kappaPi P π φ; let q₀ : Fin M × U := (⟨0, hM⟩, Classical.arbitrary U)
  have hne : (Finset.univ : Finset (Fin M × U)).Nonempty := ⟨q₀, Finset.mem_univ _⟩
  have hκ : 0 < κ := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos
  have hD_int : Integrable (fun ω ↦ supNorm (fun q ↦ est ω q - limVal q)) P_prob :=
    Integrable.of_bound (measurable_supNorm_fintype hne (fun ω q ↦ est ω q - limVal q)
      fun q ↦ (hest_meas q).sub measurable_const).aestronglyMeasurable W (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (supNorm_nonneg _)]
        exact supNorm_le hW_nn (hdiff_bdd ω))
  refine ⟨hD_int, ?_⟩
  obtain ⟨hintNum, hboundNum⟩ := subgaussian_scaled_sup'_le hM hN hassump.C0_pos hassump.c0_pos
    hB_pos (Z := fun q ω ↦ numFreq q ω - numLim q)
    (fun q ↦ (hnum_meas q).sub measurable_const) hnum_tail
  obtain ⟨hintA, hboundA⟩ := subgaussian_scaled_sup'_le hM hN hassump.C0_pos hassump.c0_pos
    zero_lt_one (Z := fun q ω ↦ empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1))
    (fun q ↦ (measurable_empOccFreq P hassump.Xseq_meas hassump.Useq_meas N q.1 q.2).sub
      measurable_const) fun q ε hε ↦ by
      simpa only [one_mul] using (occFreq_tail P hassump hN q.1 q.2 hε).trans
        (mul_le_mul_of_nonneg_right (by linarith [hassump.C0_pos]) (Real.exp_pos _).le)
  rw [mul_one] at hboundA
  set Elow : Set Ω := {ω | ∃ (i : Fin M) (u : U), empOccFreq P Xseq Useq N i u ω < κ / 2}
  have hElow_m : MeasurableSet Elow := by
    rw [show Elow = ⋃ (i : Fin M) (u : U), {ω | empOccFreq P Xseq Useq N i u ω < κ / 2} by
      ext ω; simp [Elow]]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun u ↦
      measurableSet_lt (measurable_empOccFreq P hassump.Xseq_meas hassump.Useq_meas N i u)
        measurable_const
  set Snum : Ω → ℝ := fun ω ↦
    (Finset.univ : Finset (Fin M × U)).sup' hne (fun q ↦ |numFreq q ω - numLim q|)
  set Socc : Ω → ℝ := fun ω ↦ (Finset.univ : Finset (Fin M × U)).sup' hne
    (fun q ↦ |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|)
  have hint12 : Integrable (fun ω ↦ (2 / κ) * Snum ω + (2 * B / κ) * Socc ω) P_prob :=
    (hintNum.const_mul _).add (hintA.const_mul _)
  have hint_ind := (integrable_const W (μ := P_prob)).indicator hElow_m
  have hint_le : ∫ ω, supNorm (fun q ↦ est ω q - limVal q) ∂P_prob ≤
      (2 / κ) * ∫ ω, Snum ω ∂P_prob + (2 * B / κ) * ∫ ω, Socc ω ∂P_prob + P_prob.real Elow * W := by
    refine (integral_mono hD_int (hint12.add hint_ind) fun ω ↦ ?_).trans_eq ?_
    · change supNorm (fun q ↦ est ω q - limVal q) ≤
        ((2 / κ) * Snum ω + (2 * B / κ) * Socc ω) + Elow.indicator (fun _ ↦ W) ω
      by_cases hω : ω ∈ Elow
      · have : 0 ≤ Snum ω := (abs_nonneg _).trans
          (Finset.le_sup' (fun q : Fin M × U ↦ |numFreq q ω - numLim q|) (Finset.mem_univ q₀))
        have : 0 ≤ Socc ω := (abs_nonneg _).trans (Finset.le_sup' (fun q : Fin M × U ↦
          |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|) (Finset.mem_univ q₀))
        rw [Set.indicator_of_mem hω]; linarith [supNorm_le hW_nn (hdiff_bdd ω),
          show 0 ≤ (2 / κ) * Snum ω + (2 * B / κ) * Socc ω by positivity]
      · rw [Set.indicator_of_notMem hω, add_zero]; simp only [Elow, Set.mem_ofPred_eq] at hω
        push Not at hω; rw [supNorm_eq_sup'_abs hne]; refine Finset.sup'_le _ _ fun q hq ↦ ?_
        have hrat := abs_div_sub_div_le hκ (hω q.1 q.2) (kappaPi_le P π φ q.1 q.2)
          (Ξ := numFreq q ω) (hlim_eq q ▸ hlim_bdd q)
        rw [← hratio_eq ω q (by linarith [hω q.1 q.2]), ← hlim_eq q] at hrat
        exact hrat.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p ↦
            |numFreq p ω - numLim p|) hq) (by positivity)) (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun p : Fin M × U ↦ |empOccFreq P Xseq Useq N p.1 p.2 ω -
              φ p.2 * π.real (P.bins p.1)|) hq) (by positivity)))
    · change ∫ ω, ((2 / κ) * Snum ω + (2 * B / κ) * Socc ω) +
          Elow.indicator (fun _ ↦ W) ω ∂P_prob = _
      rw [integral_add hint12 hint_ind, integral_add (hintNum.const_mul _) (hintA.const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator_const _ hElow_m, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hboundNum (show 0 ≤ 2 / κ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hboundA (show 0 ≤ 2 * B / κ by positivity)
  have h3 := mul_le_mul_of_nonneg_right (lowOccEvent_prob_le P hassump hM hN) hW_nn
  change _ ≤ 16 * Real.sqrt ((1 + 2 * C₀) / c₀) * B / κ *
      Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
    W * C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) * Real.exp (-(c₀ / 4) * κ ^ 2 * (N : ℝ))
  let R := Real.sqrt ((1 + 2 * C₀) / c₀) *
    Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ))
  let E := C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) * Real.exp (-(c₀ / 4) * κ ^ 2 * (N : ℝ))
  have hS : (2 / κ) * (4 * B * R) + (2 * B / κ) * (4 * R) + E * W = 16 * B * R / κ + W * E := by
    ring
  have h1' : (2 / κ) * ∫ ω, Snum ω ∂P_prob ≤ (2 / κ) * (4 * B * R) :=
    h1.trans_eq (by dsimp only [R]; ring)
  have h2' : (2 * B / κ) * ∫ ω, Socc ω ∂P_prob ≤ (2 * B / κ) * (4 * R) :=
    h2.trans_eq (by dsimp only [R]; ring)
  have hR' : 16 * Real.sqrt ((1 + 2 * C₀) / c₀) * B / κ *
      Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      W * C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) * Real.exp (-(c₀ / 4) * κ ^ 2 * (N : ℝ)) =
      16 * B * R / κ + W * E := by dsimp only [R, E]; ring
  linarith

/-- **Single-trajectory cost concentration (all $M \ge 1, |\mathbb{U}| \ge 1$)** (Lemma 3.3, first
claim with $\log(1 + M |\mathbb{U}|)$). -/
theorem lemma_markov_con_cost [Nonempty U] [IsProbabilityMeasure P_prob]
    {c : X × U → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ M₀ : ℝ, ∀ p, |c p| ≤ M₀) (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ supNorm (fun p ↦
      empCostEst P c Xseq Useq N ω p - quantizedCost P π c p)) P_prob ∧
    ∫ ω, supNorm (fun p ↦ empCostEst P c Xseq Useq N ω p - quantizedCost P π c p) ∂P_prob ≤
      16 * Real.sqrt ((1 + 2 * C₀) / c₀) * supNorm c / kappaPi P π φ *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      2 * C₀ * supNorm c * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  set B : ℝ := supNorm c; have hB_nn : 0 ≤ B := supNorm_nonneg c
  have hc_abs : ∀ p, |c p| ≤ B := fun p ↦ abs_le_supNorm_of_bdd hc_bdd p
  have hc_le : ∀ p, c p ≤ B := fun p ↦ (le_abs_self _).trans (hc_abs p)
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hc0 : ∀ p, c p = 0 := fun p ↦ le_antisymm ((hc_le p).trans hB0.symm.le) (hc_nn p)
    simp_rw [show ∀ ω p, empCostEst P c Xseq Useq N ω p - quantizedCost P π c p = 0 from
      fun ω ⟨i, u⟩ ↦ by
        have h1 : empCostEst P c Xseq Useq N ω (i, u) = 0 := le_antisymm ((le_abs_self _).trans
          ((abs_empCostEst_le P hB_nn hc_abs Xseq Useq N ω (i, u)).trans hB0.symm.le))
          (empCostEst_nonneg P hc_nn Xseq Useq N ω (i, u))
        simp [h1, quantizedCost_apply, hc0], supNorm_zero, ← hB0]
    exact ⟨integrable_const 0, by simp⟩
  · have hres := ratio_supNorm_bound P hassump hM hN (est := empCostEst P c Xseq Useq N)
      (limVal := quantizedCost P π c) (numFreq := fun q ↦ empCostFreq P c Xseq Useq N q.1 q.2)
      (numLim := fun q ↦ φ q.2 * ∫ z in P.bins q.1, c (z, q.2) ∂π) (B := B) (W := 2 * B) hB_pos
      (by positivity) (fun q ↦ measurable_empCostEst P hassump.Xseq_meas hassump.Useq_meas N
        hc_meas q) (fun q ↦ measurable_empCostFreq P hassump.Xseq_meas hassump.Useq_meas N
        hc_meas q.1 q.2) (fun ω q ↦ (abs_sub _ _).trans ((add_le_add (abs_empCostEst_le P hB_nn
        hc_abs Xseq Useq N ω q) (abs_quantizedCost_le P hassump.pi_bins_pos hB_nn hc_abs q)
        ).trans_eq (two_mul B).symm)) (fun ω q hpos ↦ by simp [empCostEst_def, hpos])
      (fun ⟨i, u⟩ ↦ by rw [quantizedCost_eq_div]; field_simp [(hassump.phi_pos u).ne'])
      (fun q ↦ abs_quantizedCost_le P hassump.pi_bins_pos hB_nn hc_abs q)
      (fun q ε hε ↦ (costFreq_tail P hassump hc_meas hc_nn hB_pos hc_le hN q.1 q.2 hε).trans
        (mul_le_mul_of_nonneg_right (by linarith [hassump.C0_pos]) (Real.exp_pos _).le))
    exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- **Single-trajectory cost concentration ($2 \le M |\mathbb{U}|$, exact $\log(M |\mathbb{U}|)$
rate)**: recovers exact $\sqrt{\log(M |\mathbb{U}|) / N}$ scaling with constant $24$. -/
theorem lemma_markov_con_cost_of_two_le [Nonempty U] [IsProbabilityMeasure P_prob]
    {c : X × U → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ M₀ : ℝ, ∀ p, |c p| ≤ M₀) (hM : 0 < M) (hcard : 2 ≤ M * Fintype.card U)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ supNorm (fun p ↦
      empCostEst P c Xseq Useq N ω p - quantizedCost P π c p)) P_prob ∧
    ∫ ω, supNorm (fun p ↦ empCostEst P c Xseq Useq N ω p - quantizedCost P π c p) ∂P_prob ≤
      24 * Real.sqrt ((1 + 2 * C₀) / c₀) * supNorm c / kappaPi P π φ *
        Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      2 * C₀ * supNorm c * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  obtain ⟨hint, hbase⟩ := lemma_markov_con_cost P hassump hc_meas hc_nn hc_bdd hM hN
  have := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos; have := supNorm_nonneg c
  exact ⟨hint, hbase.trans (add_le_add_left ((log_one_add_le_three_halves (N := N)
    (a := 16 * Real.sqrt ((1 + 2 * C₀) / c₀) * supNorm c / kappaPi P π φ)
    (by positivity) hcard).trans_eq (by ring)) _)⟩

/-- **Single-trajectory kernel test-function concentration ($\log(1 + M |\mathbb{U}|)$ form)**. -/
theorem lemma_markov_con_kernel_log_one_add [Nonempty U] [IsProbabilityMeasure P_prob]
    {g : Fin M → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ j, |g j| ≤ L)
    (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ kernelFunDist g (empKernelEst P Xseq Useq N ω)
      (quantizedKernel P π T)) P_prob ∧
    ∫ ω, kernelFunDist g (empKernelEst P Xseq Useq N ω) (quantizedKernel P π T) ∂P_prob ≤
      32 * Real.sqrt ((1 + 2 * C₀) / c₀) * L / kappaPi P π φ *
        Real.sqrt (Real.log (1 + (M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      2 * C₀ * L * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) :=
    isMarkovKernel_quantizedKernel P T hassump.pi_bins_pos
  simp_rw [show ∀ ω, kernelFunDist g (empKernelEst P Xseq Useq N ω) (quantizedKernel P π T) =
      supNorm (fun q : Fin M × U ↦ (∑ j : Fin M, empTransProb P Xseq Useq N ω q.1 q.2 j * g j) -
        ∫ j, g j ∂(quantizedKernel P π T q)) from fun ω ↦ by
    rw [kernelFunDist_eq_supNorm]; congr 1; ext ⟨i, u⟩; rw [integral_empKernelEst]]
  have habs_q : ∀ q : Fin M × U, |∫ j, g j ∂(quantizedKernel P π T q)| ≤ L := fun q ↦
    abs_integral_le_integral_abs.trans ((integral_mono Integrable.of_finite
      (integrable_const L) hg).trans_eq (by simp))
  have hdiff : ∀ ω (q : Fin M × U), |(∑ j : Fin M, empTransProb P Xseq Useq N ω q.1 q.2 j * g j)
      - ∫ j, g j ∂(quantizedKernel P π T q)| ≤ 2 * L := fun ω q ↦ by
    have h1 : |∑ j : Fin M, empTransProb P Xseq Useq N ω q.1 q.2 j * g j| ≤ L := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin M)),
          |empTransProb P Xseq Useq N ω q.1 q.2 j * g j| ≤
            empTransProb P Xseq Useq N ω q.1 q.2 j * L := fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (empTransProb_nonneg P Xseq Useq N ω q.1 q.2 j)]
        exact mul_le_mul_of_nonneg_left (hg j) (empTransProb_nonneg P Xseq Useq N ω q.1 q.2 j)
      exact (Finset.sum_le_sum hle).trans_eq (by rw [← Finset.sum_mul, sum_empTransProb_eq_one,
        one_mul])
    exact (abs_sub _ _).trans (by linarith [habs_q q])
  have hres := ratio_supNorm_bound P hassump hM hN
    (est := fun ω q ↦ ∑ j : Fin M, empTransProb P Xseq Useq N ω q.1 q.2 j * g j)
    (limVal := fun q ↦ ∫ j, g j ∂(quantizedKernel P π T q))
    (numFreq := fun q ω ↦ ∑ j : Fin M, empTransFreq P Xseq Useq N q.1 j q.2 ω * g j)
    (numLim := fun q ↦ φ q.2 * π.real (P.bins q.1) * ∫ j, g j ∂(quantizedKernel P π T q))
    (B := 2 * L) (W := 2 * L) (by positivity) (by positivity)
    (fun q ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_empTransProb P hassump.Xseq_meas
      hassump.Useq_meas N q.1 q.2 j).mul measurable_const)
    (fun q ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_empTransFreq P hassump.Xseq_meas
      hassump.Useq_meas N q.1 j q.2).mul measurable_const) hdiff
    (fun ω q hpos ↦ by
      simp_rw [show ∀ j, empTransProb P Xseq Useq N ω q.1 q.2 j * g j =
        (empTransFreq P Xseq Useq N q.1 j q.2 ω * g j) / empOccFreq P Xseq Useq N q.1 q.2 ω from
        fun j ↦ by simp [empTransProb_def, hpos, div_mul_eq_mul_div], ← Finset.sum_div])
    (fun ⟨i, u⟩ ↦ by
      have hπi : π.real (P.bins i) ≠ 0 :=
        (ENNReal.toReal_pos (hassump.pi_bins_pos i).ne' (measure_ne_top π _)).ne'
      field_simp [(hassump.phi_pos u).ne', hπi])
    (fun q ↦ (habs_q q).trans (by linarith))
    (fun q ε hε ↦ (kernelTestFreq_tail P hassump (a := -L) (b := L) (B := 2 * L) (by positivity)
      (by ring) (by linarith) hL.le (fun j ↦ abs_le.mp (hg j)) hN q.1 q.2 hε).trans
      (mul_le_mul_of_nonneg_right (by linarith [hassump.C0_pos]) (Real.exp_pos _).le))
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- **Single-trajectory kernel test-function concentration (Lemma 3.3, second claim)**: for any
$g : \mathrm{Fin}\,M \to [-L, L]$ ($L > 0$) and all $M \ge 1, |\mathbb{U}| \ge 1$. -/
theorem lemma_markov_con_kernel [Nonempty U] [IsProbabilityMeasure P_prob]
    {g : Fin M → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ j, |g j| ≤ L)
    (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω ↦ kernelFunDist g (empKernelEst P Xseq Useq N ω)
      (quantizedKernel P π T)) P_prob ∧
    ∫ ω, kernelFunDist g (empKernelEst P Xseq Useq N ω) (quantizedKernel P π T) ∂P_prob ≤
      48 * Real.sqrt ((1 + 2 * C₀) / c₀) * L / kappaPi P π φ *
        Real.sqrt (Real.log ((M : ℝ) * (Fintype.card U : ℝ)) / (N : ℝ)) +
      2 * C₀ * L * ((M : ℝ) * (Fintype.card U : ℝ)) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * (N : ℝ)) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) :=
    isMarkovKernel_quantizedKernel P T hassump.pi_bins_pos
  have := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos
  have := hassump.c0_pos; have := hassump.C0_pos
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | hM2
  · simp_rw [kernelFunDist_eq_zero_of_one g _ (quantizedKernel P π T)]
    refine ⟨integrable_const 0, ?_⟩
    rw [integral_const, smul_eq_mul, mul_zero, Nat.cast_one, one_mul]
    have : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
    exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
  · obtain ⟨hint, hbase⟩ := lemma_markov_con_kernel_log_one_add P hassump hL hg hM hN
    exact ⟨hint, hbase.trans (add_le_add_left ((log_one_add_le_three_halves (N := N)
      (a := 32 * Real.sqrt ((1 + 2 * C₀) / c₀) * L / kappaPi P π φ) (by positivity)
      (by have : 1 ≤ Fintype.card U := Fintype.card_pos; nlinarith)).trans_eq (by ring)) _)⟩

/-- **Single-trajectory minorization-failure probability bound** (Lemma 3.3, third claim). -/
theorem lemma_markov_con_badMinorEvent [Nonempty U] [IsProbabilityMeasure P_prob]
    (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) :
    P_prob.real (badMinorEvent P π T Xseq Useq N) ≤
      6 * C₀ * (M : ℝ) ^ 2 * (Fintype.card U : ℝ) *
        Real.exp (-(c₀ / 4) * kappaPi P π φ ^ 2 * kappaT P π T ^ 2 * (N : ℝ) / 16) := by
  have : IsProbabilityMeasure π := hassump.pi_prob
  have : IsMarkovKernel (quantizedKernel P π T) :=
    isMarkovKernel_quantizedKernel P T hassump.pi_bins_pos
  let κπ := kappaPi P π φ; let κT := kappaT P π T
  have hκπ : 0 < κπ := kappaPi_pos P hM hassump.pi_bins_pos hassump.phi_pos
  have hκT : 0 < κT := kappaT_pos P T hM hassump.pi_bins_pos
  have hκT1 : κT ≤ 1 := kappaT_le_one P T hM hassump.pi_bins_pos
  have := hassump.c0_pos; have := hassump.C0_pos
  let eps : ℝ := κπ * κT / 8; have heps : 0 < eps := by positivity
  let E_exp : ℝ := Real.exp (-(c₀ / 4) * κπ ^ 2 * κT ^ 2 * (N : ℝ) / 16)
  have hexp : Real.exp (-c₀ * (N : ℝ) * eps ^ 2) = E_exp := by congr 1; dsimp only [eps]; ring
  set Elow : Set Ω := {ω | ∃ (i : Fin M) (u : U), empOccFreq P Xseq Useq N i u ω < κπ / 2}
  set Etrans : Set Ω := ⋃ q ∈ (Finset.univ : Finset (Fin M × Fin M × U)),
    {ω | eps ≤ |empTransFreq P Xseq Useq N q.1 q.2.1 q.2.2 ω -
      φ q.2.2 * π.real (P.bins q.1) * (quantizedKernel P π T (q.1, q.2.2)).real {q.2.1}|}
  set Eocc : Set Ω := ⋃ q ∈ (Finset.univ : Finset (Fin M × U)),
    {ω | eps ≤ |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|}
  have hcover : badMinorEvent P π T Xseq Useq N ⊆ Etrans ∪ Eocc ∪ Elow := fun ω hω ↦ by
    by_cases hlow : ω ∈ Elow
    · exact Or.inr hlow
    · refine Or.inl ?_; simp only [Elow, Set.mem_ofPred_eq] at hlow; push Not at hlow
      obtain ⟨i, j, u, hlt⟩ := (mem_badMinorEvent P π T Xseq Useq N ω).mp hω
      let a := φ u * π.real (P.bins i); let qij := (quantizedKernel P π T (i, u)).real {j}
      have hq_ge : κT ≤ qij := kappaT_le_of_pos P π T (by
        by_contra! hle
        linarith [le_antisymm hle measureReal_nonneg, empTransProb_nonneg P Xseq Useq N ω i u j])
      have hai_ge : κπ ≤ a := kappaPi_le P π φ i u; have hai_pos : 0 < a := by linarith
      have hdiv : (a * qij) / a = qij := mul_div_cancel_left₀ qij hai_pos.ne'
      have hrat := abs_div_sub_div_le hκπ (hlow i u) hai_ge
        (Ξ := empTransFreq P Xseq Useq N i j u ω) (ξ := a * qij) (B := 1) (by
          rw [hdiv, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one_of_prob (quantizedKernel P π T (i, u)) _)
      rw [← show empTransProb P Xseq Useq N ω i u j =
          empTransFreq P Xseq Useq N i j u ω / empOccFreq P Xseq Useq N i u ω by
        simp [empTransProb_def, show 0 < empOccFreq P Xseq Useq N i u ω by linarith [hlow i u]],
        hdiv] at hrat
      have : κT / 2 < |empTransProb P Xseq Useq N ω i u j - qij| := by
        linarith [(le_abs_self _).trans_eq (abs_sub_comm qij (empTransProb P Xseq Useq N ω i u j))]
      by_cases h1 : eps ≤ |empTransFreq P Xseq Useq N i j u ω - a * qij|
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨(i, j, u), Finset.mem_univ _, h1⟩)
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨(i, u), Finset.mem_univ _, ?_⟩); push Not at h1
        have h1' : (2 / κπ) * |empTransFreq P Xseq Useq N i j u ω - a * qij| < κT / 4 :=
          (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq
            (by dsimp only [eps]; field_simp [hκπ.ne']; ring)
        have h2' : κT / 4 < (2 * 1 / κπ) * |empOccFreq P Xseq Useq N i u ω - a| := by linarith
        have h2_pos : (0 : ℝ) < 2 * 1 / κπ := by positivity
        rw [← show (κT / 4) / (2 * 1 / κπ) = eps by dsimp only [eps]; field_simp [hκπ.ne']; ring]
        exact ((div_lt_iff₀' h2_pos).mpr h2').le
  have hEtrans := measureReal_biUnion_finset_le P_prob (Finset.univ : Finset (Fin M × Fin M × U))
    (fun q ↦ {ω | eps ≤ |empTransFreq P Xseq Useq N q.1 q.2.1 q.2.2 ω -
      φ q.2.2 * π.real (P.bins q.1) * (quantizedKernel P π T (q.1, q.2.2)).real {q.2.1}|})
    (R := C₀ * E_exp) (by positivity) fun q _ ↦ by
      simpa only [hexp] using transFreq_tail P hassump hN q.1 q.2.1 q.2.2 heps
  have hEocc := measureReal_biUnion_finset_le P_prob (Finset.univ : Finset (Fin M × U))
    (fun q ↦ {ω | eps ≤ |empOccFreq P Xseq Useq N q.1 q.2 ω - φ q.2 * π.real (P.bins q.1)|})
    (R := C₀ * E_exp) (by positivity) fun q _ ↦ by
      simpa only [hexp] using occFreq_tail P hassump hN q.1 q.2 heps
  rw [show ((Finset.univ : Finset (Fin M × Fin M × U)).card : ℝ) =
    (M : ℝ) ^ 2 * (Fintype.card U : ℝ) by simp [sq]; ring] at hEtrans
  rw [show ((Finset.univ : Finset (Fin M × U)).card : ℝ) =
    (M : ℝ) * (Fintype.card U : ℝ) by simp] at hEocc
  have hElow : P_prob.real Elow ≤ C₀ * ((M : ℝ) * (Fintype.card U : ℝ)) * E_exp := by
    refine (lowOccEvent_prob_le P hassump hM hN).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; have : κT ^ 2 / 16 ≤ 1 := by nlinarith
    have : (c₀ / 4) * κπ ^ 2 * (κT ^ 2 / 16) * (N : ℝ) ≤ (c₀ / 4) * κπ ^ 2 * 1 * (N : ℝ) := by
      gcongr
    linarith
  have : (M : ℝ) ≤ (M : ℝ) ^ 2 := by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; nlinarith
  have : 0 ≤ C₀ * (Fintype.card U : ℝ) * E_exp := by positivity
  exact ((measureReal_mono hcover (measure_ne_top P_prob _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))).trans
    (by nlinarith)
end MarkovAssumpCtx
end TrajectoryConcentration
end MarkovConcentrationProof

end Papers.arxiv_2410_14116
