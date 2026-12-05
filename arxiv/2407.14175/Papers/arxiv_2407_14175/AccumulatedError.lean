module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.MetricsContraction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# General DDP Framework, Accumulated Projection Error, Non-Expansive Projections, and QDP

This module formalizes the Distributional Dynamic Programming (DDP) iteration framework
(`\label{sec:framework}`, `\label{eq:sequence}`), projection error and accumulated projection error
bounds (`\label{prop:generalbound}`, `\label{lemma:ape-bound}`), fixed non-expansive projections
(`\label{sec:nonexpansion}`, `\label{eq:apebound}`, `\label{eq:expansionbound}`,
`\label{eq:apebound2}`, `\label{eq:fixedpointbound}`), and Quantile Dynamic Programming (QDP)
(`\label{ex:qdp}`, `\label{ex:qdp-time}`, plus the $w_1$ non-expansiveness counterexample).

## Main declarations

- `Papers.«arxiv-2407.14175».ParamProjection`, `Papers.«arxiv-2407.14175».ParamAlgorithm`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ddpStep`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ddpIter`: general DDP iteration.
- `Papers.«arxiv-2407.14175».DistributionalMDP.projError`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_le_accProjError_add`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_le_accProjError_add_of_isConvexMetric`:
  $\mathrm{PE}$, $\mathrm{APE}$, and `\label{prop:generalbound}`.
- `Papers.«arxiv-2407.14175».polylog`, `Papers.«arxiv-2407.14175».summable_polylog`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError_le_of_le_const`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError_le_of_le_rpow`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError_le_of_le_pow_lt`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError_le_of_le_pow_eq`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.accProjError_le_of_le_pow_gt`:
  polylogarithm and `\label{lemma:ape-bound}`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.fixedProjIter`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_fixedProjIter_le_ape`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_fixedProjIter_le_fixedPoint`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ape_fixedProjIter_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.div_le_stateSupDist_fixedPoint_and_le_div`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.returnDist_eq_fixedPoint_iff`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_fixedProjIter_le_piStar`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ape_fixedProjIter_le_piStar`:
  `\label{sec:nonexpansion}` fixed-projection bounds.
- `Papers.«arxiv-2407.14175».qdpProj`, `Papers.«arxiv-2407.14175».wOT_one_qdpProj_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.qdp_wOT_one_error_bound`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.qdp_wOT_one_error_bound_const`,
  `Papers.«arxiv-2407.14175».not_nonexpansive_qdpProj_two`: QDP bounds and $w_1$ counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`),
`\label{sec:framework}`, `\label{eq:sequence}`, `\label{ex:qdp}`, `\label{prop:generalbound}`,
`\label{lemma:ape-bound}`, `\label{ex:qdp-time}`, and `\label{sec:nonexpansion}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. General DDP Iteration (`\label{sec:framework}`, `\label{eq:sequence}`) -/

/-- A parameterised projection $\Pi : \mathscr{P}(\mathbb{R}) \times \Xi \to
\mathscr{P}(\mathbb{R})$ (`\label{sec:framework}`). -/
abbrev ParamProjection (Ξ : Type*) := ProbabilityMeasure ℝ → Ξ → ProbabilityMeasure ℝ

/-- A parameter algorithm $A : \mathscr{P}(\mathbb{R})^{\mathcal{S}} \times \mathcal{S} \times
\mathbb{N} \to \Xi$ (`\label{sec:framework}`). -/
abbrev ParamAlgorithm (S : Type*) (Ξ : Type*) := (S → ProbabilityMeasure ℝ) → S → ℕ → Ξ

namespace DistributionalMDP

section GeneralDDP

variable {S A Ξ : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- One DDP update step $\eta \mapsto [\Pi(\mathcal{T}_s \eta, A(\eta, s, k))]_{s \in \mathcal{S}}$
at iteration index $k$ (`\label{eq:sequence}`). -/
def ddpStep (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ) (k : ℕ)
    (η : S → ProbabilityMeasure ℝ) : S → ProbabilityMeasure ℝ :=
  fun s ↦ proj (mdp.dbo η s) (alg η s k)

lemma ddpStep_def (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ) (k : ℕ)
    (η : S → ProbabilityMeasure ℝ) :
    mdp.ddpStep proj alg k η = fun s ↦ proj (mdp.dbo η s) (alg η s k) := by
  unfold ddpStep; rfl

@[simp]
lemma ddpStep_apply (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ) (k : ℕ)
    (η : S → ProbabilityMeasure ℝ) (s : S) :
    mdp.ddpStep proj alg k η s = proj (mdp.dbo η s) (alg η s k) := by
  rw [ddpStep_def]

/-- Inductive DDP sequence $\eta^{(n)}$ starting from $\eta^{(0)}$, with
$\eta^{(n+1)}_s = \Pi(\mathcal{T}_s \eta^{(n)}, A(\eta^{(n)}, s, n + 1))$
(`\label{eq:sequence}`). -/
def ddpIter (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ)
    (η0 : S → ProbabilityMeasure ℝ) : ℕ → S → ProbabilityMeasure ℝ
  | 0 => η0
  | n + 1 => mdp.ddpStep proj alg (n + 1) (ddpIter proj alg η0 n)

@[simp]
lemma ddpIter_zero (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ)
    (η0 : S → ProbabilityMeasure ℝ) : mdp.ddpIter proj alg η0 0 = η0 := by
  unfold ddpIter; rfl

@[simp]
lemma ddpIter_succ (proj : ParamProjection Ξ) (alg : ParamAlgorithm S Ξ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.ddpIter proj alg η0 (n + 1) =
      mdp.ddpStep proj alg (n + 1) (mdp.ddpIter proj alg η0 n) := by
  conv_lhs => unfold ddpIter

end GeneralDDP

/-! ### 2. Projection Error, Accumulated Projection Error, and General Bound -/

section AccumulatedError

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- The $k$-th projection error $\mathrm{PE}(k, d) = \bar{d}(\eta^{(k)}, \mathcal{T}\eta^{(k-1)})$
(`\label{prop:generalbound}`). -/
def projError (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (k : ℕ) : ℝ≥0∞ :=
  stateSupDist d (η k) (mdp.dbo (η (k - 1)))

lemma projError_def (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (k : ℕ) :
    mdp.projError d η k = stateSupDist d (η k) (mdp.dbo (η (k - 1))) := by
  unfold projError; rfl

/-- The $n$-th accumulated projection error
$\mathrm{APE}(n, d) = \sum_{k=1}^n \gamma^{c(n - k)} \mathrm{PE}(k, d)$
(`\label{prop:generalbound}`). -/
def accProjError (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 n,
    ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) * mdp.projError d η k

lemma accProjError_def (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.accProjError c d η n =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) * mdp.projError d η k := by
  unfold accProjError; rfl

@[simp]
lemma accProjError_zero (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) : mdp.accProjError c d η 0 = 0 := by
  simp [accProjError_def]

/-- Recursive formula $\mathrm{APE}(n + 1, d) = \mathrm{PE}(n + 1, d) + \gamma^c \mathrm{APE}(n, d)$
(`\label{prop:generalbound}`). -/
lemma accProjError_succ (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.accProjError c d η (n + 1) =
      mdp.projError d η (n + 1) + ENNReal.ofReal (mdp.γ ^ c) * mdp.accProjError c d η n := by
  rw [accProjError_def, accProjError_def, ← Finset.insert_Icc_right_eq_Icc_add_one (Nat.succ_pos n)]
  rw [Finset.sum_insert (by simp), Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub : ((n + 1 - k : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
      rw [show n + 1 - k = (n - k) + 1 by have := (Finset.mem_Icc.mp hk).2; omega,
        Nat.cast_add, Nat.cast_one]
    rw [hsub, mul_add, mul_one, add_comm, Real.rpow_add mdp.γ_pos,
      ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg c), mul_assoc]

/-- General accumulated projection error bound (`\label{prop:generalbound}`, $\infty$-convex form):
for a $c$-homogeneous, regular, $\infty$-convex analysis metric $d$ under `(A1)`,
$\bar{d}(\eta^{(n)}, \eta^*) \le \mathrm{APE}(n, d) + \gamma^{cn} \bar{d}(\eta^{(0)}, \eta^*)$. -/
theorem stateSupDist_le_accProjError_add {c : ℝ} (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (η n) mdp.returnDist ≤
      mdp.accProjError c d η n +
        ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d (η 0) mdp.returnDist := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc stateSupDist d (η (n + 1)) mdp.returnDist
        ≤ stateSupDist d (η (n + 1)) (mdp.dbo (η n)) +
            stateSupDist d (mdp.dbo (η n)) mdp.returnDist :=
          d.stateSupDist_triangle (η (n + 1)) (mdp.dbo (η n)) mdp.returnDist
      _ = mdp.projError d η (n + 1) +
            stateSupDist d (mdp.dbo (η n)) (mdp.dbo mdp.returnDist) := by
          rw [projError_def, Nat.add_sub_cancel, mdp.dbo_returnDist hA1]
      _ ≤ mdp.projError d η (n + 1) +
            ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d (η n) mdp.returnDist :=
          add_le_add le_rfl (mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf _ _)
      _ ≤ mdp.projError d η (n + 1) +
            ENNReal.ofReal (mdp.γ ^ c) *
              (mdp.accProjError c d η n +
                ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d (η 0) mdp.returnDist) :=
          add_le_add le_rfl (mul_le_mul_right ih _)
      _ = mdp.accProjError c d η (n + 1) +
            ENNReal.ofReal (mdp.γ ^ (c * ((n + 1 : ℕ) : ℝ))) *
              stateSupDist d (η 0) mdp.returnDist := by
          rw [mul_add, ← add_assoc, ← mdp.accProjError_succ, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg c),
            ← Real.rpow_add mdp.γ_pos, Nat.cast_add, Nat.cast_one]; ring_nf

/-- General accumulated projection error bound (`\label{prop:generalbound}`, convex-metric form):
for a $c$-homogeneous, regular, convex analysis metric $d$ under `(A1)`,
$\bar{d}(\eta^{(n)}, \eta^*) \le \mathrm{APE}(n, d) + \gamma^{cn} \bar{d}(\eta^{(0)}, \eta^*)$. -/
theorem stateSupDist_le_accProjError_add_of_isConvexMetric {c : ℝ} (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hconv : IsConvexMetric d) (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (η n) mdp.returnDist ≤
      mdp.accProjError c d η n +
        ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d (η 0) mdp.returnDist :=
  mdp.stateSupDist_le_accProjError_add d hA1 hhom hreg hconv.isInfConvex η n

end AccumulatedError

end DistributionalMDP

/-! ### 3. Polylogarithm and Accumulated Projection Error Bounds (`\label{lemma:ape-bound}`) -/

/-- The polylogarithm $\mathrm{Li}_s(z) = \sum_{k=1}^\infty k^{-s} z^k$ (`\label{lemma:ape-bound}`).
-/
def polylog (s z : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) ^ (-s)) * z ^ (k + 1)

lemma polylog_def (s z : ℝ) :
    polylog s z = ∑' k : ℕ, ((k + 1 : ℝ) ^ (-s)) * z ^ (k + 1) := by
  unfold polylog
  rfl

/-- Summability of the defining series of `polylog s z` for every $s \in \mathbb{R}$ and $|z| < 1$.
-/
theorem summable_polylog (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-s)) * z ^ (k + 1)) := by
  let N : ℕ := ⌈max (0 : ℝ) (-s)⌉₊
  have hsN : -s ≤ (N : ℝ) := (le_max_right 0 (-s)).trans (Nat.le_ceil _)
  have hnorm_lt : ‖|z|‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hdom0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ N * |z| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N hnorm_lt
  have hdom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * |z| ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hdom0
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_pow,
    Nat.cast_add, Nat.cast_one]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg z) _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hk1 hsN

lemma polylog_nonneg (s : ℝ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ polylog s z := by
  rw [polylog_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hz _)

namespace DistributionalMDP

section APEBounds

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma rpow_mul_natCast_eq_rpow_pow (c : ℝ) (j : ℕ) :
    mdp.γ ^ (c * (j : ℝ)) = (mdp.γ ^ c) ^ j := by
  rw [Real.rpow_mul mdp.γ_nonneg, Real.rpow_natCast]

private lemma sum_Icc_reindex {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (n - j) := by
  refine Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [show n - (n - k) = k by omega]

private lemma sum_range_pow_le_inv_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ (1 - q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range n)
    (fun j _ ↦ pow_nonneg hq0 j)

private lemma accProjError_le_ofReal_sum {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    {η : ℕ → S → ProbabilityMeasure ℝ} {n : ℕ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hPE : ∀ k ∈ Finset.Icc 1 n, mdp.projError d η k ≤ ENNReal.ofReal (b k)) :
    mdp.accProjError c d η n ≤
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n, (mdp.γ ^ c) ^ (n - k) * b k) := by
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  rw [accProjError_def,
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (pow_nonneg hγc_nn _) (hb k))]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [mdp.rpow_mul_natCast_eq_rpow_pow, ENNReal.ofReal_mul (pow_nonneg hγc_nn _)]
  exact mul_le_mul_right (hPE k hk) _

/-- Constant projection-error bound (`\label{lemma:ape-bound}`): if $\mathrm{PE}(k, d) \le D$ for
all $k \in \{1, \dots, n\}$, then $\mathrm{APE}(n, d) \le D / (1 - \gamma^c)$. -/
theorem accProjError_le_of_le_const {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ)
    (hPE : ∀ k ∈ Finset.Icc 1 n, mdp.projError d η k ≤ ENNReal.ofReal D) :
    mdp.accProjError c d η n ≤ ENNReal.ofReal (D / (1 - mdp.γ ^ c)) := by
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  refine (mdp.accProjError_le_ofReal_sum (fun _ ↦ hD) hPE).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sum_Icc_reindex (fun k ↦ (mdp.γ ^ c) ^ (n - k) * D) n, ← Finset.sum_mul, div_eq_inv_mul]
  have hre : ∑ j ∈ Finset.range n, (mdp.γ ^ c) ^ (n - (n - j)) =
      ∑ j ∈ Finset.range n, (mdp.γ ^ c) ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [show n - (n - j) = j by have := Finset.mem_range.mp hj; omega]
  rw [hre]
  exact mul_le_mul_of_nonneg_right (sum_range_pow_le_inv_sub hγc_nn hγc_lt n) hD

/-- Polynomial-decay projection-error bound (`\label{lemma:ape-bound}`): if
$\mathrm{PE}(k, d) \le D k^{-r}$ for all $k \in \{1, \dots, n\}$ ($n \ge 1$, $r > 0$), then
$\mathrm{APE}(n, d) \le (D \cdot \mathrm{Li}_{-r}(\gamma^c) / \gamma^c) \cdot n^{-r}$. -/
theorem accProjError_le_of_le_rpow {c r D : ℝ} (hc : 0 < c) (hr : 0 < r) (hD : 0 ≤ D)
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hPE : ∀ k ∈ Finset.Icc 1 n, mdp.projError d η k ≤ ENNReal.ofReal (D * (k : ℝ) ^ (-r))) :
    mdp.accProjError c d η n ≤
      ENNReal.ofReal ((D * polylog (-r) (mdp.γ ^ c) / mdp.γ ^ c) * (n : ℝ) ^ (-r)) := by
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mdp.accProjError_le_ofReal_sum
    (fun k ↦ mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hPE).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [sum_Icc_reindex (fun k ↦ (mdp.γ ^ c) ^ (n - k) * (D * (k : ℝ) ^ (-r))) n]
  have hstep : ∀ j ∈ Finset.range n,
      (mdp.γ ^ c) ^ (n - (n - j)) * (D * ((n - j : ℕ) : ℝ) ^ (-r)) ≤
        (D / mdp.γ ^ c) * (n : ℝ) ^ (-r) * (((j + 1 : ℝ) ^ (-(-r))) * (mdp.γ ^ c) ^ (j + 1)) := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
    rw [show n - (n - j) = j by omega]
    have hnat_ineq : n ≤ (j + 1) * (n - j) := by
      have h1 : j * (n - 1 - j) + n = (j + 1) * (n - j) := by
        zify [show 1 ≤ n by omega, show j ≤ n - 1 by omega, show j ≤ n by omega]; ring
      omega
    have hreal_ineq : (n : ℝ) ≤ (j + 1 : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
    have hinv : (((n - j : ℕ) : ℝ))⁻¹ ≤ (j + 1 : ℝ) * (n : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hnj_pos]
      calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
        _ ≤ ((j + 1 : ℝ) * ((n - j : ℕ) : ℝ)) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hreal_ineq (inv_nonneg.mpr hn_pos.le)
        _ = (j + 1 : ℝ) * (n : ℝ)⁻¹ * ((n - j : ℕ) : ℝ) := by ring
    have hrpow_le : ((n - j : ℕ) : ℝ) ^ (-r) ≤ (j + 1 : ℝ) ^ r * (n : ℝ) ^ (-r) := by
      rw [Real.rpow_neg hnj_pos.le, ← Real.inv_rpow hnj_pos.le, Real.rpow_neg hn_pos.le,
        ← Real.inv_rpow hn_pos.le, ← Real.mul_rpow (by positivity) (inv_nonneg.mpr hn_pos.le)]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hnj_pos.le) hinv hr.le
    have hpow_eq : (mdp.γ ^ c) ^ j = (mdp.γ ^ c) ^ (j + 1) / mdp.γ ^ c := by
      rw [pow_succ, mul_div_cancel_right₀ _ hγc_pos.ne']
    calc (mdp.γ ^ c) ^ j * (D * ((n - j : ℕ) : ℝ) ^ (-r))
        ≤ (mdp.γ ^ c) ^ j * (D * ((j + 1 : ℝ) ^ r * (n : ℝ) ^ (-r))) := by gcongr
      _ = (D / mdp.γ ^ c) * (n : ℝ) ^ (-r) *
            (((j + 1 : ℝ) ^ (-(-r))) * (mdp.γ ^ c) ^ (j + 1)) := by
          rw [neg_neg, hpow_eq]; ring
  calc ∑ j ∈ Finset.range n, (mdp.γ ^ c) ^ (n - (n - j)) * (D * ((n - j : ℕ) : ℝ) ^ (-r))
      ≤ (D / mdp.γ ^ c) * (n : ℝ) ^ (-r) *
          ∑ j ∈ Finset.range n, ((j + 1 : ℝ) ^ (-(-r))) * (mdp.γ ^ c) ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ ≤ (D / mdp.γ ^ c) * (n : ℝ) ^ (-r) * polylog (-r) (mdp.γ ^ c) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [polylog_def]
        have hsum := summable_polylog (-r) (z := mdp.γ ^ c)
          (by rw [abs_of_pos hγc_pos]; exact hγc_lt)
        exact hsum.sum_le_tsum (Finset.range n) fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hγc_pos.le _)
    _ = (D * polylog (-r) (mdp.γ ^ c) / mdp.γ ^ c) * (n : ℝ) ^ (-r) := by ring

/-- Exponential-decay projection-error bound, fast case $\theta < \gamma^c$
(`\label{lemma:ape-bound}`): if $\mathrm{PE}(k, d) \le D \theta^k$ for $k = 1, \dots, n$, then
$\mathrm{APE}(n, d) \le \frac{D}{(\gamma^c / \theta) - 1} \gamma^{cn}$. -/
theorem accProjError_le_of_le_pow_lt {c θ D : ℝ} (hθ0 : 0 < θ) (hθlt : θ < mdp.γ ^ c)
    (hD : 0 ≤ D) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ)
    (hPE : ∀ k ∈ Finset.Icc 1 n, mdp.projError d η k ≤ ENNReal.ofReal (D * θ ^ k)) :
    mdp.accProjError c d η n ≤
      ENNReal.ofReal ((D / (mdp.γ ^ c / θ - 1)) * mdp.γ ^ (c * (n : ℝ))) := by
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  let q : ℝ := θ / mdp.γ ^ c
  have hq0 : 0 ≤ q := div_nonneg hθ0.le hγc_pos.le
  have hq1 : q < 1 := (div_lt_one hγc_pos).mpr hθlt
  have hden_pos : 0 < mdp.γ ^ c / θ - 1 := sub_pos.mpr ((one_lt_div hθ0).mpr hθlt)
  refine (mdp.accProjError_le_ofReal_sum (fun k ↦ mul_nonneg hD (pow_nonneg hθ0.le k)) hPE).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mdp.rpow_mul_natCast_eq_rpow_pow]
  have hrewrite : ∑ k ∈ Finset.Icc 1 n, (mdp.γ ^ c) ^ (n - k) * (D * θ ^ k) =
      D * (mdp.γ ^ c) ^ n * q * ∑ j ∈ Finset.range n, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hpow : (mdp.γ ^ c) ^ n = (mdp.γ ^ c) ^ (n - k) * (mdp.γ ^ c) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk.2]
      have hqpow : q * q ^ (k - 1) = θ ^ k / (mdp.γ ^ c) ^ k := by
        rw [← pow_succ', show k - 1 + 1 = k by omega, div_pow]
      calc (mdp.γ ^ c) ^ (n - k) * (D * θ ^ k)
          = D * ((mdp.γ ^ c) ^ (n - k) * (mdp.γ ^ c) ^ k) * (θ ^ k / (mdp.γ ^ c) ^ k) := by
            field_simp [pow_ne_zero k hγc_pos.ne']
        _ = D * (mdp.γ ^ c) ^ n * q * q ^ (k - 1) := by rw [← hpow, ← hqpow]; ring
  rw [hrewrite]
  calc D * (mdp.γ ^ c) ^ n * q * ∑ j ∈ Finset.range n, q ^ j
      ≤ D * (mdp.γ ^ c) ^ n * q * (1 - q)⁻¹ := by
        have := sum_range_pow_le_inv_sub hq0 hq1 n; gcongr
    _ = (D / (mdp.γ ^ c / θ - 1)) * (mdp.γ ^ c) ^ n := by
        have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
        have hident : q * (1 - q)⁻¹ = (mdp.γ ^ c / θ - 1)⁻¹ := by
          dsimp only [q]; field_simp [hγc_pos.ne', hθ0.ne', hden_pos.ne', h1q]
        rw [mul_assoc (D * (mdp.γ ^ c) ^ n), hident]; ring

/-- Exponential-decay projection-error bound, critical case $\theta = \gamma^c$
(`\label{lemma:ape-bound}`): if $\mathrm{PE}(k, d) \le D \gamma^{ck}$ for $k = 1, \dots, n$, then
$\mathrm{APE}(n, d) \le D \cdot n \cdot \gamma^{cn}$. -/
theorem accProjError_le_of_le_pow_eq {c D : ℝ} (hD : 0 ≤ D)
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ)
    (hPE : ∀ k ∈ Finset.Icc 1 n,
      mdp.projError d η k ≤ ENNReal.ofReal (D * (mdp.γ ^ c) ^ k)) :
    mdp.accProjError c d η n ≤ ENNReal.ofReal (D * (n : ℝ) * mdp.γ ^ (c * (n : ℝ))) := by
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  refine (mdp.accProjError_le_ofReal_sum (fun k ↦ mul_nonneg hD (pow_nonneg hγc_nn k)) hPE).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [mdp.rpow_mul_natCast_eq_rpow_pow]
  have hconst : ∑ k ∈ Finset.Icc 1 n, (mdp.γ ^ c) ^ (n - k) * (D * (mdp.γ ^ c) ^ k) =
      ∑ _k ∈ Finset.Icc 1 n, D * (mdp.γ ^ c) ^ n :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hk).2]
  rw [hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-- Exponential-decay projection-error bound, slow case $\theta > \gamma^c$
(`\label{lemma:ape-bound}`): if $\mathrm{PE}(k, d) \le D \theta^k$ for $k = 1, \dots, n$, then
$\mathrm{APE}(n, d) \le \frac{D}{1 - \gamma^c / \theta} \theta^n$. -/
theorem accProjError_le_of_le_pow_gt {c θ D : ℝ} (hθgt : mdp.γ ^ c < θ) (hD : 0 ≤ D)
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η : ℕ → S → ProbabilityMeasure ℝ) (n : ℕ)
    (hPE : ∀ k ∈ Finset.Icc 1 n, mdp.projError d η k ≤ ENNReal.ofReal (D * θ ^ k)) :
    mdp.accProjError c d η n ≤ ENNReal.ofReal ((D / (1 - mdp.γ ^ c / θ)) * θ ^ n) := by
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  have hθ0 : 0 < θ := hγc_pos.trans hθgt
  let q : ℝ := mdp.γ ^ c / θ
  have hq0 : 0 ≤ q := div_nonneg hγc_pos.le hθ0.le
  have hq1 : q < 1 := (div_lt_one hθ0).mpr hθgt
  refine (mdp.accProjError_le_ofReal_sum (fun k ↦ mul_nonneg hD (pow_nonneg hθ0.le k)) hPE).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [sum_Icc_reindex (fun k ↦ (mdp.γ ^ c) ^ (n - k) * (D * θ ^ k)) n]
  have hre : ∑ j ∈ Finset.range n, (mdp.γ ^ c) ^ (n - (n - j)) * (D * θ ^ (n - j)) =
      D * θ ^ n * ∑ j ∈ Finset.range n, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hpow : θ ^ n = θ ^ j * θ ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjlt.le]
    rw [show n - (n - j) = j by omega, hpow]
    dsimp only [q]; rw [div_pow]; field_simp [pow_ne_zero j hθ0.ne']
  rw [hre]
  calc D * θ ^ n * ∑ j ∈ Finset.range n, q ^ j
      ≤ D * θ ^ n * (1 - q)⁻¹ := by
        have := sum_range_pow_le_inv_sub hq0 hq1 n; gcongr
    _ = (D / (1 - mdp.γ ^ c / θ)) * θ ^ n := by dsimp only [q]; ring

end APEBounds

/-! ### 4. Fixed Non-Expansive Projection (`\label{sec:nonexpansion}`) -/

section FixedProjection

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Iterates of a fixed component-wise projection composed with the DBO,
$\eta^{(n)} = (\bar\Pi \mathcal{T})^{\circ n}(\eta^{(0)})$ (`\label{sec:nonexpansion}`). -/
def fixedProjIter (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) : S → ProbabilityMeasure ℝ :=
  (fun η s ↦ proj (mdp.dbo η s))^[n] η0

lemma fixedProjIter_def (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.fixedProjIter proj η0 n = (fun η s ↦ proj (mdp.dbo η s))^[n] η0 := by
  unfold fixedProjIter; rfl

@[simp]
lemma fixedProjIter_zero (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) : mdp.fixedProjIter proj η0 0 = η0 := by
  rw [fixedProjIter_def, Function.iterate_zero_apply]

@[simp]
lemma fixedProjIter_succ (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.fixedProjIter proj η0 (n + 1) =
      fun s ↦ proj (mdp.dbo (mdp.fixedProjIter proj η0 n) s) := by
  rw [fixedProjIter_def, Function.iterate_succ_apply', ← fixedProjIter_def]

/-- A fixed projection coincides with the general DDP framework on a one-point parameter space. -/
lemma fixedProjIter_eq_ddpIter (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.fixedProjIter proj η0 n =
      mdp.ddpIter (fun μ (_ : Unit) ↦ proj μ) (fun _ _ _ ↦ ()) η0 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [fixedProjIter_succ, ddpIter_succ, ddpStep_def, ih]

/-- The APE bound specialized to a fixed projection (`\label{eq:apebound}`):
$\bar{d}(\eta^{(n)}, \eta^*) \le \gamma^{cn}\bar{d}(\eta^{(0)}, \eta^*) + \mathrm{APE}(n, d)$. -/
theorem stateSupDist_fixedProjIter_le_ape {c : ℝ} (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) (proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.fixedProjIter proj η0 n) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 mdp.returnDist +
        mdp.accProjError c d (mdp.fixedProjIter proj η0) n := by
  rw [add_comm]
  simpa using mdp.stateSupDist_le_accProjError_add d hA1 hhom hreg hinf
    (mdp.fixedProjIter proj η0) n

/-- Contraction of $\bar\Pi \mathcal{T}$ when $\Pi$ is non-expansive with respect to $d$. -/
lemma stateSupDist_fixedProjStep_le {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d (fun s ↦ proj (mdp.dbo η s)) (fun s ↦ proj (mdp.dbo η' s)) ≤
      ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η η' :=
  ((stateSupDist_le_iff ..).mpr fun s ↦ (hproj _ _).trans
    (le_stateSupDist d (mdp.dbo η) (mdp.dbo η') s)).trans
    (mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf η η')

/-- Geometric contraction of `fixedProjIter` towards a fixed point
$\hat\eta = \bar\Pi\mathcal{T}\hat\eta$. -/
lemma stateSupDist_fixedProjIter_fixedPoint_le {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ} (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.fixedProjIter proj η0 n) ηHat ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fixedProjIter_succ]
    calc stateSupDist d (fun s ↦ proj (mdp.dbo (mdp.fixedProjIter proj η0 n) s)) ηHat
        = stateSupDist d (fun s ↦ proj (mdp.dbo (mdp.fixedProjIter proj η0 n) s))
            (fun s ↦ proj (mdp.dbo ηHat s)) := by rw [hfix]
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d (mdp.fixedProjIter proj η0 n) ηHat :=
          mdp.stateSupDist_fixedProjStep_le hhom hreg hinf hproj _ _
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) *
            (ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal (mdp.γ ^ (c * ((n + 1 : ℕ) : ℝ))) * stateSupDist d η0 ηHat := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg c),
            ← Real.rpow_add mdp.γ_pos, Nat.cast_add, Nat.cast_one]; ring_nf

/-- Fixed-point approximation error bound (`\label{eq:expansionbound}`): for a non-expansive
projection $\Pi$ and fixed point $\hat\eta = \bar\Pi\mathcal{T}\hat\eta$,
$\bar{d}(\eta^{(n)}, \eta^*) \le \gamma^{cn}\bar{d}(\eta^{(0)}, \hat\eta) +
\bar{d}(\hat\eta, \eta^*)$. -/
theorem stateSupDist_fixedProjIter_le_fixedPoint {c : ℝ} (d : AnalysisMetric)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ} (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.fixedProjIter proj η0 n) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat +
        stateSupDist d ηHat mdp.returnDist :=
  (d.stateSupDist_triangle _ ηHat _).trans
    (add_le_add (mdp.stateSupDist_fixedProjIter_fixedPoint_le hhom hreg hinf hproj hfix η0 n)
      le_rfl)

/-- Per-step projection error bound for a fixed non-expansive projection:
$\mathrm{PE}(k, d) \le 2 \gamma^{ck} \bar{d}(\eta^{(0)}, \hat\eta) +
\bar{d}(\mathcal{T}\hat\eta, \hat\eta)$. -/
lemma projError_fixedProjIter_le {c : ℝ} (d : AnalysisMetric)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (η0 : S → ProbabilityMeasure ℝ) {k : ℕ} (hk : 1 ≤ k) :
    mdp.projError d (mdp.fixedProjIter proj η0) k ≤
      2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat +
        stateSupDist d (mdp.dbo ηHat) ηHat := by
  rw [projError_def]
  have htri1 := d.stateSupDist_triangle (mdp.fixedProjIter proj η0 k) ηHat
    (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1)))
  have htri2 := d.stateSupDist_triangle ηHat (mdp.dbo ηHat)
    (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1)))
  have h1 := mdp.stateSupDist_fixedProjIter_fixedPoint_le hhom hreg hinf hproj hfix η0 k
  have h2 : stateSupDist d (mdp.dbo ηHat) (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1))) ≤
      ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat := by
    calc stateSupDist d (mdp.dbo ηHat) (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1)))
        ≤ ENNReal.ofReal (mdp.γ ^ c) *
            stateSupDist d ηHat (mdp.fixedProjIter proj η0 (k - 1)) :=
          mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf _ _
      _ = ENNReal.ofReal (mdp.γ ^ c) *
            stateSupDist d (mdp.fixedProjIter proj η0 (k - 1)) ηHat := by
          rw [d.stateSupDist_symm]
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) *
            (ENNReal.ofReal (mdp.γ ^ (c * ((k - 1 : ℕ) : ℝ))) * stateSupDist d η0 ηHat) :=
          mul_le_mul_right
            (mdp.stateSupDist_fixedProjIter_fixedPoint_le hhom hreg hinf hproj hfix η0 (k - 1)) _
      _ = ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg c),
            ← Real.rpow_add mdp.γ_pos]
          congr 3
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
          rw [hcast]; ring
  calc stateSupDist d (mdp.fixedProjIter proj η0 k) (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1)))
      ≤ stateSupDist d (mdp.fixedProjIter proj η0 k) ηHat +
          (stateSupDist d ηHat (mdp.dbo ηHat) +
            stateSupDist d (mdp.dbo ηHat) (mdp.dbo (mdp.fixedProjIter proj η0 (k - 1)))) :=
        htri1.trans (add_le_add le_rfl htri2)
    _ ≤ ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat +
          (stateSupDist d (mdp.dbo ηHat) ηHat +
            ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat) := by
        rw [d.stateSupDist_symm ηHat (mdp.dbo ηHat)]
        exact add_le_add h1 (add_le_add le_rfl h2)
    _ = 2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat +
          stateSupDist d (mdp.dbo ηHat) ηHat := by
        rw [two_mul, add_mul]; ac_rfl

/-- Accumulated projection error bound for a fixed non-expansive projection
(`\label{eq:apebound2}`):
$\mathrm{APE}(n, d) \le 2 n \gamma^{cn} \bar{d}(\eta^{(0)}, \hat\eta) +
\bar{d}(\mathcal{T}\hat\eta, \hat\eta) / (1 - \gamma^c)$. -/
theorem ape_fixedProjIter_le {c : ℝ} (hc : 0 < c) (d : AnalysisMetric)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    mdp.accProjError c d (mdp.fixedProjIter proj η0) n ≤
      2 * (n : ℝ≥0∞) * ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat +
        stateSupDist d (mdp.dbo ηHat) ηHat / ENNReal.ofReal (1 - mdp.γ ^ c) := by
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have h1_pos : 0 < 1 - mdp.γ ^ c := sub_pos.mpr hγc_lt
  rw [accProjError_def]
  calc ∑ k ∈ Finset.Icc 1 n,
          ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
            mdp.projError d (mdp.fixedProjIter proj η0) k
      ≤ ∑ k ∈ Finset.Icc 1 n,
          ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
            (2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat +
              stateSupDist d (mdp.dbo ηHat) ηHat) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_right
          (mdp.projError_fixedProjIter_le d hhom hreg hinf hproj hfix η0
            (Finset.mem_Icc.mp hk).1) _
    _ = (∑ k ∈ Finset.Icc 1 n,
            ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
              (2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat)) +
          (∑ k ∈ Finset.Icc 1 n,
            ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
              stateSupDist d (mdp.dbo ηHat) ηHat) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 2 * (n : ℝ≥0∞) * ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat +
          stateSupDist d (mdp.dbo ηHat) ηHat / ENNReal.ofReal (1 - mdp.γ ^ c) := by
        refine add_le_add ?_ ?_
        · have hterm : ∀ k ∈ Finset.Icc 1 n,
              ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
                (2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat) =
              2 * ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat := by
            intro k hk
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            have hmul : ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
                ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) =
                ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg _),
                ← Real.rpow_add mdp.γ_pos, ← mul_add, ← Nat.cast_add, Nat.sub_add_cancel hkn]
            calc ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
                  (2 * ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ))) * stateSupDist d η0 ηHat)
                = 2 * (ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) *
                    ENNReal.ofReal (mdp.γ ^ (c * (k : ℝ)))) * stateSupDist d η0 ηHat := by ring
              _ = 2 * ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat := by
                  rw [hmul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
          exact le_of_eq (by ring)
        · rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm (stateSupDist d (mdp.dbo ηHat) ηHat)]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_inv_of_pos h1_pos]
          have hsum_eq : ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ))) =
              ENNReal.ofReal (∑ j ∈ Finset.range n, (mdp.γ ^ c) ^ j) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ pow_nonneg hγc_nn j),
              sum_Icc_reindex (fun k ↦ ENNReal.ofReal (mdp.γ ^ (c * ((n - k : ℕ) : ℝ)))) n]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [show n - (n - j) = j by have := Finset.mem_range.mp hj; omega,
              mdp.rpow_mul_natCast_eq_rpow_pow]
          rw [hsum_eq]
          exact ENNReal.ofReal_le_ofReal (sum_range_pow_le_inv_sub hγc_nn hγc_lt n)

/-- Two-sided fixed-point error comparison (`\label{eq:fixedpointbound}`):
$\frac{\max\{\bar{d}(\bar\Pi\eta^*, \eta^*), \bar{d}(\mathcal{T}\hat\eta, \hat\eta)\}}{1+\gamma^c}
\le \bar{d}(\hat\eta, \eta^*) \le
\frac{\min\{\bar{d}(\bar\Pi\eta^*, \eta^*), \bar{d}(\mathcal{T}\hat\eta, \hat\eta)\}}{1-\gamma^c}$.
-/
theorem div_le_stateSupDist_fixedPoint_and_le_div {c : ℝ} (hc : 0 < c) (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (hfin : stateSupDist d ηHat mdp.returnDist ≠ ∞) :
    max (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist)
        (stateSupDist d (mdp.dbo ηHat) ηHat) / ENNReal.ofReal (1 + mdp.γ ^ c) ≤
      stateSupDist d ηHat mdp.returnDist ∧
    stateSupDist d ηHat mdp.returnDist ≤
      min (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist)
        (stateSupDist d (mdp.dbo ηHat) ηHat) / ENNReal.ofReal (1 - mdp.γ ^ c) := by
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have h1p_pos : 0 < 1 + mdp.γ ^ c := by linarith
  have h1m_pos : 0 < 1 - mdp.γ ^ c := sub_pos.mpr hγc_lt
  have hpi_step : stateSupDist d (fun s ↦ proj (mdp.returnDist s)) ηHat ≤
      ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist := by
    calc stateSupDist d (fun s ↦ proj (mdp.returnDist s)) ηHat
        = stateSupDist d (fun s ↦ proj (mdp.dbo mdp.returnDist s))
            (fun s ↦ proj (mdp.dbo ηHat s)) := by rw [mdp.dbo_returnDist hA1, hfix]
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d mdp.returnDist ηHat :=
          mdp.stateSupDist_fixedProjStep_le hhom hreg hinf hproj _ _
      _ = ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist := by
          rw [d.stateSupDist_symm]
  have hdbo_step : stateSupDist d (mdp.dbo ηHat) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist := by
    have h := mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf ηHat mdp.returnDist
    rwa [mdp.dbo_returnDist hA1] at h
  constructor
  · rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr h1p_pos) ENNReal.ofReal_ne_top]
    have hmul_sum : stateSupDist d ηHat mdp.returnDist * ENNReal.ofReal (1 + mdp.γ ^ c) =
        ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist +
          stateSupDist d ηHat mdp.returnDist := by
      rw [ENNReal.ofReal_add zero_le_one hγc_nn, ENNReal.ofReal_one, mul_add, mul_one, mul_comm,
        add_comm]
    rw [hmul_sum]
    refine max_le ((d.stateSupDist_triangle _ ηHat _).trans (add_le_add hpi_step le_rfl)) ?_
    calc stateSupDist d (mdp.dbo ηHat) ηHat
        ≤ stateSupDist d (mdp.dbo ηHat) mdp.returnDist + stateSupDist d mdp.returnDist ηHat :=
          d.stateSupDist_triangle _ _ _
      _ = stateSupDist d (mdp.dbo ηHat) mdp.returnDist + stateSupDist d ηHat mdp.returnDist := by
          rw [d.stateSupDist_symm mdp.returnDist ηHat]
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist +
            stateSupDist d ηHat mdp.returnDist := add_le_add hdbo_step le_rfl
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr h1m_pos))
      (Or.inl ENNReal.ofReal_ne_top)]
    refine le_min ?_ ?_
    · have htri : stateSupDist d ηHat mdp.returnDist ≤
          stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist +
            ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist := by
        calc stateSupDist d ηHat mdp.returnDist
            ≤ stateSupDist d ηHat (fun s ↦ proj (mdp.returnDist s)) +
                stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist :=
              d.stateSupDist_triangle _ _ _
          _ = stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist +
                stateSupDist d (fun s ↦ proj (mdp.returnDist s)) ηHat := by
              rw [d.stateSupDist_symm ηHat, add_comm]
          _ ≤ stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist +
                ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d ηHat mdp.returnDist :=
              add_le_add le_rfl hpi_step
      by_cases htop : stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist = ∞
      · rw [htop]; exact le_top
      · have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨htop, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) htri
        rw [ENNReal.toReal_add htop (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hγc_nn] at hR
        have hmul : (stateSupDist d ηHat mdp.returnDist).toReal * (1 - mdp.γ ^ c) ≤
            (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist).toReal := by linarith
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal htop,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal hmul
    · have hdiv := mdp.stateSupDist_returnDist_le_div_of_isInfConvex hc d hA1 hhom hreg hinf
        ηHat hfin
      rw [d.stateSupDist_symm ηHat (mdp.dbo ηHat),
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr h1m_pos))
          (Or.inl ENNReal.ofReal_ne_top)] at hdiv
      exact hdiv

/-- Fixed-point coincidence equivalences (`\label{eq:fixedpointbound}` footnote): when
$\bar{d}(\hat\eta, \eta^*) < \infty$, $\eta^* = \hat\eta \iff \bar\Pi\eta^* = \eta^* \iff
\mathcal{T}\hat\eta = \hat\eta$. -/
theorem returnDist_eq_fixedPoint_iff {c : ℝ} (hc : 0 < c) (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (hfin : stateSupDist d ηHat mdp.returnDist ≠ ∞) :
    (mdp.returnDist = ηHat ↔ (∀ s, proj (mdp.returnDist s) = mdp.returnDist s)) ∧
    (mdp.returnDist = ηHat ↔ mdp.dbo ηHat = ηHat) := by
  have hle := (mdp.div_le_stateSupDist_fixedPoint_and_le_div hc d hA1 hhom hreg hinf hproj hfix
    hfin).2
  constructor
  · constructor
    · intro heq s
      have hs := congrFun hfix s
      rw [← heq, mdp.dbo_returnDist hA1] at hs
      exact hs
    · intro hpi
      have h0 : stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist = 0 := by
        rw [d.stateSupDist_eq_zero_iff]; exact funext hpi
      have hdist0 : stateSupDist d ηHat mdp.returnDist = 0 :=
        le_antisymm (hle.trans (by rw [h0, min_eq_left (zero_le ..), ENNReal.zero_div]))
          (zero_le ..)
      exact ((d.stateSupDist_eq_zero_iff _ _).mp hdist0).symm
  · constructor
    · intro heq; rw [← heq, mdp.dbo_returnDist hA1]
    · intro hdbo
      have h0 : stateSupDist d (mdp.dbo ηHat) ηHat = 0 := by rw [hdbo, d.stateSupDist_self]
      have hdist0 : stateSupDist d ηHat mdp.returnDist = 0 :=
        le_antisymm (hle.trans (by rw [h0, min_eq_right (zero_le ..), ENNReal.zero_div]))
          (zero_le ..)
      exact ((d.stateSupDist_eq_zero_iff _ _).mp hdist0).symm

/-- Comparison bound for `\label{eq:expansionbound}` in terms of $\bar{d}(\bar\Pi\eta^*, \eta^*)$
(`\label{sec:nonexpansion}`). -/
theorem stateSupDist_fixedProjIter_le_piStar {c : ℝ} (hc : 0 < c) (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (hfin : stateSupDist d ηHat mdp.returnDist ≠ ∞)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.fixedProjIter proj η0 n) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat +
        stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
          ENNReal.ofReal (1 - mdp.γ ^ c) := by
  have hfp := (mdp.div_le_stateSupDist_fixedPoint_and_le_div hc d hA1 hhom hreg hinf hproj hfix
    hfin).2
  have hle_pi : stateSupDist d ηHat mdp.returnDist ≤
      stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
        ENNReal.ofReal (1 - mdp.γ ^ c) :=
    hfp.trans (ENNReal.div_le_div_right (min_le_left _ _) _)
  exact (mdp.stateSupDist_fixedProjIter_le_fixedPoint d hhom hreg hinf hproj hfix η0 n).trans
    (add_le_add le_rfl hle_pi)

/-- Comparison bound for `\label{eq:apebound}` in terms of $\bar{d}(\bar\Pi\eta^*, \eta^*)$
(`\label{sec:nonexpansion}`). -/
theorem ape_fixedProjIter_le_piStar {c : ℝ} (hc : 0 < c) (d : AnalysisMetric)
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) {proj : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ}
    (hproj : ∀ μ ν : ProbabilityMeasure ℝ, d (proj μ) (proj ν) ≤ d μ ν)
    {ηHat : S → ProbabilityMeasure ℝ}
    (hfix : (fun s ↦ proj (mdp.dbo ηHat s)) = ηHat)
    (hfin : stateSupDist d ηHat mdp.returnDist ≠ ∞)
    (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 mdp.returnDist +
        mdp.accProjError c d (mdp.fixedProjIter proj η0) n ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 mdp.returnDist +
        2 * (n : ℝ≥0∞) * ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η0 ηHat +
        ENNReal.ofReal ((1 + mdp.γ ^ c) / (1 - mdp.γ ^ c)) *
          (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
            ENNReal.ofReal (1 - mdp.γ ^ c)) := by
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have h1p_pos : 0 < 1 + mdp.γ ^ c := by linarith [Real.rpow_nonneg mdp.γ_nonneg c]
  have h1m_pos : 0 < 1 - mdp.γ ^ c := sub_pos.mpr hγc_lt
  have hfp := mdp.div_le_stateSupDist_fixedPoint_and_le_div hc d hA1 hhom hreg hinf hproj hfix hfin
  have hdbo_le : stateSupDist d (mdp.dbo ηHat) ηHat ≤
      ENNReal.ofReal (1 + mdp.γ ^ c) *
        (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
          ENNReal.ofReal (1 - mdp.γ ^ c)) := by
    have h1 : stateSupDist d (mdp.dbo ηHat) ηHat / ENNReal.ofReal (1 + mdp.γ ^ c) ≤
        stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
          ENNReal.ofReal (1 - mdp.γ ^ c) :=
      ((ENNReal.div_le_div_right (le_max_right _ _) _).trans hfp.1).trans
        (hfp.2.trans (ENNReal.div_le_div_right (min_le_left _ _) _))
    rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr h1p_pos) ENNReal.ofReal_ne_top,
      mul_comm] at h1
    exact h1
  have hdiv_le : stateSupDist d (mdp.dbo ηHat) ηHat / ENNReal.ofReal (1 - mdp.γ ^ c) ≤
      ENNReal.ofReal ((1 + mdp.γ ^ c) / (1 - mdp.γ ^ c)) *
        (stateSupDist d (fun s ↦ proj (mdp.returnDist s)) mdp.returnDist /
          ENNReal.ofReal (1 - mdp.γ ^ c)) := by
    refine (ENNReal.div_le_div_right hdbo_le _).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos h1m_pos, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      mul_assoc, mul_comm _ (ENNReal.ofReal (1 - mdp.γ ^ c))⁻¹, ← mul_assoc]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  exact (mdp.ape_fixedProjIter_le hc d hhom hreg hinf hproj hfix η0 n).trans
    (add_le_add le_rfl hdiv_le)

end FixedProjection

end DistributionalMDP

/-! ### 5. Quantile Dynamic Programming (`\label{ex:qdp}`, `\label{ex:qdp-time}`) -/

section QDP

/-- The Quantile Dynamic Programming (QDP) projection (`\label{ex:qdp}`): for $m \ge 1$,
$\Pi(\mu, m) = \frac{1}{m} \sum_{i=1}^m \delta_{F_\mu^{-1}((2i - 1)/(2m))}$ (defaulting to
$\delta_0$ at $m = 0$). -/
def qdpProj (μ : ProbabilityMeasure ℝ) (m : ℕ) : ProbabilityMeasure ℝ :=
  if hm : m = 0 then diracProb 0
  else
    mixProb (fun _ : Fin m ↦ (1 : ℝ) / (m : ℝ)) (fun _ ↦ by positivity)
      (by have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm; simp [hmpos])
      (fun i : Fin m ↦
        diracProb ((μ : Measure ℝ).quantile ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ)))))

lemma qdpProj_of_pos (μ : ProbabilityMeasure ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (qdpProj μ m : Measure ℝ) =
      ∑ i : Fin m, ENNReal.ofReal ((1 : ℝ) / (m : ℝ)) •
        Measure.dirac ((μ : Measure ℝ).quantile ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ)))) := by
  have hne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  unfold qdpProj; split_ifs with h0
  · exact (hne h0).elim
  · rw [coe_mixProb]; simp_rw [coe_diracProb]

private lemma lintegral_Ioo_add_shift {a h : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioo a (a + h), f u = ∫⁻ t in Ioo (0 : ℝ) h, f (a + t) := by
  have hpre : (fun t : ℝ ↦ a + t) ⁻¹' Ioo a (a + h) = Ioo 0 h := by ext t; simp [Set.mem_Ioo]
  have hmap : (volume : Measure ℝ).map (fun t : ℝ ↦ a + t) = volume :=
    (measurePreserving_add_left (volume : Measure ℝ) a).map_eq
  conv_lhs => rw [← hmap]
  rw [setLIntegral_map measurableSet_Ioo hf (by fun_prop), hpre]

private lemma lintegral_Ioo_sub_shift {b h : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioo (b - h) b, f u = ∫⁻ t in Ioo (0 : ℝ) h, f (b - t) := by
  have hpre : (fun t : ℝ ↦ b - t) ⁻¹' Ioo (b - h) b = Ioo 0 h := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ ↦ b - t) volume volume := by
    rw [show (fun t : ℝ ↦ b - t) = (fun x : ℝ ↦ b + x) ∘ (fun t : ℝ ↦ -t) by
      ext t; simp [sub_eq_add_neg]]
    exact (measurePreserving_add_left volume b).comp (Measure.measurePreserving_neg volume)
  conv_lhs => rw [← hmp.map_eq]
  rw [setLIntegral_map measurableSet_Ioo hf (by fun_prop), hpre]

private lemma lintegral_finset_sum_priv {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma qdp_unit_partition {m : ℕ} (hm : 1 ≤ m) :
    let I : Fin m → Set ℝ := fun i ↦ Ico ((i.1 : ℝ) / m) (((i.1 : ℝ) + 1) / m)
    (⋃ i : Fin m, I i) = Ico (0 : ℝ) 1 ∧ Pairwise (fun i j : Fin m ↦ Disjoint (I i) (I j)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp only; constructor
  · ext u; simp only [Set.mem_iUnion, Set.mem_Ico]; constructor
    · rintro ⟨i, hi1, hi2⟩
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hi1, lt_of_lt_of_le hi2 ?_⟩
      rw [div_le_one hm_pos]; exact_mod_cast i.2
    · rintro ⟨hu0, hu1⟩
      refine ⟨⟨Nat.floor ((m : ℝ) * u),
        by rw [Nat.floor_lt (mul_nonneg hm_pos.le hu0)]; nlinarith⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hm_pos]; simpa [mul_comm] using Nat.floor_le (mul_nonneg hm_pos.le hu0)
      · rw [lt_div_iff₀ hm_pos]; simpa [mul_comm] using Nat.lt_floor_add_one ((m : ℝ) * u)
  · intro i j hij
    wlog hlt : i.1 < j.1 generalizing i j
    · exact (this hij.symm (by omega)).symm
    rw [Set.disjoint_left]; intro u hui huj
    have := div_le_div_of_nonneg_right (show (i.1 : ℝ) + 1 ≤ j.1 by exact_mod_cast hlt) hm_pos.le
    linarith [hui.2, huj.1]

/-- One-step $w_1$ projection error bound for QDP (`\label{ex:qdp-time}`): for every $m \ge 1$ and
$\mu \in \mathscr{P}(\mathbb{R})$,
$w_1(\Pi(\mu, m), \mu) \le \int_0^{1/(2m)} (F_\mu^{-1}(1 - u) - F_\mu^{-1}(u))\,du$. -/
theorem wOT_one_qdpProj_le (μ : ProbabilityMeasure ℝ) {m : ℕ} (hm : 1 ≤ m) :
    wOT 1 (qdpProj μ m) μ ≤
      ∫⁻ u in Ioo (0 : ℝ) (1 / (2 * (m : ℝ))),
        ENNReal.ofReal ((μ : Measure ℝ).quantile (1 - u) - (μ : Measure ℝ).quantile u) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let g : ℝ → ℝ := fun u ↦ q ((2 * (Nat.floor ((m : ℝ) * u) : ℝ) + 1) / (2 * (m : ℝ)))
  have hfl_meas : Measurable (fun u : ℝ ↦ (Nat.floor ((m : ℝ) * u) : ℝ)) :=
    Measurable.of_discrete.comp
      (Nat.floor_mono.measurable.comp (measurable_const.mul measurable_id))
  have hg_meas : Measurable g :=
    (Measure.measurable_quantile (μ : Measure ℝ)).comp
      (((measurable_const.mul hfl_meas).add measurable_const).div_const _)
  have hqg_meas : Measurable (fun u : ℝ ↦ ‖g u - q u‖ₑ) :=
    (hg_meas.sub (Measure.measurable_quantile _)).eNorm
  obtain ⟨hUnion, hdisj⟩ := qdp_unit_partition hm
  let I : Fin m → Set ℝ := fun i ↦ Ico ((i.1 : ℝ) / m) (((i.1 : ℝ) + 1) / m)
  have hg_const : ∀ (i : Fin m) (u : ℝ), u ∈ I i →
      g u = q ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))) := by
    intro i u ⟨hu1, hu2⟩
    have hfl : Nat.floor ((m : ℝ) * u) = i.1 := by
      rw [Nat.floor_eq_iff (mul_nonneg hm_pos.le (le_trans (div_nonneg (Nat.cast_nonneg _)
        hm_pos.le) hu1))]
      exact ⟨by rwa [div_le_iff₀ hm_pos, mul_comm] at hu1,
        by rwa [lt_div_iff₀ hm_pos, mul_comm] at hu2⟩
    simp [g, hfl]
  have hmap_g : (volume.restrict (Ioo (0 : ℝ) 1)).map g = (qdpProj μ m : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply hg_meas hs, Measure.restrict_apply (hg_meas hs), qdpProj_of_pos μ hm]
    simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hae_eq : (g ⁻¹' s ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (g ⁻¹' s ∩ Ico (0 : ℝ) 1 : Set ℝ) := by
      filter_upwards [Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1)] with u hu
      exact and_congr_right fun _ ↦ hu
    rw [measure_congr hae_eq, ← hUnion, Set.inter_iUnion,
      measure_iUnion (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)
        (fun i ↦ (hg_meas hs).inter measurableSet_Ico),
      tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : q ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))) ∈ s
    · have hinter : g ⁻¹' s ∩ I i = I i := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hu; rw [hg_const i u hu]; exact hmem
      rw [hinter, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Real.volume_Ico]
      congr 1; field_simp [hm_pos.ne']; ring
    · have hinter : g ⁻¹' s ∩ I i = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hgu hu; rw [hg_const i u hu] at hgu; exact hmem hgu
      rw [hinter, measure_empty, Set.indicator_of_notMem hmem, mul_zero]
  let π : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ (g u, q u))
  have hcoup : TauCeti.IsCoupling π (qdpProj μ m : Measure ℝ) (μ : Measure ℝ) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hg_meas.prodMk
          (Measure.measurable_quantile _))]; exact hmap_g,
     by rw [Measure.snd, Measure.map_map measurable_snd (hg_meas.prodMk
          (Measure.measurable_quantile _))]; exact Measure.map_quantile_volume_Ioo (μ : Measure ℝ)⟩
  have hw1_le : wOT 1 (qdpProj μ m) μ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ‖g u - q u‖ₑ := by
    have h := wOT_rpow_max_le_lintegral (β := 1) zero_lt_one hcoup
    rw [max_self, ENNReal.rpow_one] at h
    refine h.trans_eq ?_
    rw [lintegral_map (by fun_prop) (hg_meas.prodMk (Measure.measurable_quantile _))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp [eDist_eq_eNorm_sub, q]
  refine hw1_le.trans ?_
  have hpart : (∫⁻ u in Ioo (0 : ℝ) 1, ‖g u - q u‖ₑ) =
      ∑ i : Fin m,
        ((∫⁻ u in Ioo ((i.1 : ℝ) / m) ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))), ‖g u - q u‖ₑ) +
         (∫⁻ u in Ioo ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))) (((i.1 : ℝ) + 1) / m),
           ‖g u - q u‖ₑ)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico, ← hUnion,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let a : ℝ := (i.1 : ℝ) / m
    let c : ℝ := (2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))
    let b : ℝ := ((i.1 : ℝ) + 1) / m
    have hac : a ≤ c := by dsimp only [a, c]; rw [div_le_div_iff₀ hm_pos h2m_pos]; linarith
    have hcb : c ≤ b := by dsimp only [c, b]; rw [div_le_div_iff₀ h2m_pos hm_pos]; linarith
    have hdisj_ab : Disjoint (Ico a c) (Ico c b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    change ∫⁻ u in Ico a b, ‖g u - q u‖ₑ = _
    rw [← Set.Ico_union_Ico_eq_Ico hac hcb, lintegral_union measurableSet_Ico hdisj_ab,
      setLIntegral_congr Ioo_ae_eq_Ico.symm, setLIntegral_congr Ioo_ae_eq_Ico.symm]
  rw [hpart]
  have hshift : ∀ i : Fin m,
      (∫⁻ u in Ioo ((i.1 : ℝ) / m) ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))), ‖g u - q u‖ₑ) +
      (∫⁻ u in Ioo ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))) (((i.1 : ℝ) + 1) / m), ‖g u - q u‖ₑ) =
      ∫⁻ t in Ioo (0 : ℝ) (1 / (2 * (m : ℝ))),
        ENNReal.ofReal (q (((i.1 : ℝ) + 1) / m - t) - q ((i.1 : ℝ) / m + t)) := by
    intro i
    let a : ℝ := (i.1 : ℝ) / m
    let c : ℝ := (2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))
    let b : ℝ := ((i.1 : ℝ) + 1) / m
    let h : ℝ := 1 / (2 * (m : ℝ))
    have hc_eq1 : c = a + h := by dsimp only [a, c, h]; field_simp [hm_pos.ne']
    have hc_eq2 : c = b - h := by dsimp only [b, c, h]; field_simp [hm_pos.ne']; ring
    have hb1 : b ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast i.2
    have hah_lt : a + h < b := by rw [← hc_eq1, hc_eq2]; linarith [show 0 < h by positivity]
    have ha_lt_bh : a < b - h := by rw [← hc_eq2, hc_eq1]; linarith [show 0 < h by positivity]
    have hmem_c : c ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_lt_one h2m_pos]; linarith [show (i.1 : ℝ) + 1 ≤ m by exact_mod_cast i.2]⟩
    have hq_lo : ∀ t ∈ Ioo (0 : ℝ) h, q (a + t) ≤ q c := fun t ht ↦
      Measure.monotoneOn_quantile (μ : Measure ℝ)
        ⟨by linarith [div_nonneg (Nat.cast_nonneg i.1) hm_pos.le, ht.1], by linarith [ht.2]⟩
        hmem_c (by rw [hc_eq1]; linarith [ht.2])
    have hq_hi : ∀ t ∈ Ioo (0 : ℝ) h, q c ≤ q (b - t) := fun t ht ↦
      Measure.monotoneOn_quantile (μ : Measure ℝ) hmem_c
        ⟨by linarith [div_nonneg (Nat.cast_nonneg i.1) hm_pos.le, ht.2], by linarith [ht.1]⟩
        (by rw [hc_eq2]; linarith [ht.2])
    have hL : (∫⁻ u in Ioo a c, ‖g u - q u‖ₑ) =
        ∫⁻ t in Ioo (0 : ℝ) h, ENNReal.ofReal (q c - q (a + t)) := by
      rw [show Ioo a c = Ioo a (a + h) by rw [hc_eq1], lintegral_Ioo_add_shift hqg_meas]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hg_const i (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (hq_lo t ht))]
    have hR : (∫⁻ u in Ioo c b, ‖g u - q u‖ₑ) =
        ∫⁻ t in Ioo (0 : ℝ) h, ENNReal.ofReal (q (b - t) - q c) := by
      rw [show Ioo c b = Ioo (b - h) b by rw [hc_eq2], lintegral_Ioo_sub_shift hqg_meas]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hg_const i (b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        Real.eNorm_eq_ofReal_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hq_hi t ht))]
    have hmL : Measurable (fun t : ℝ ↦ ENNReal.ofReal (q c - q (a + t))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub
          ((Measure.measurable_quantile _).comp (measurable_const.add measurable_id)))
    rw [hL, hR, ← lintegral_add_left hmL]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hq_lo t ht)) (sub_nonneg.mpr (hq_hi t ht))]
    congr 1; dsimp only [a, b]; ring
  simp_rw [hshift]
  have hm_term : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Measurable (fun t : ℝ ↦
        ENNReal.ofReal (q (((i.1 : ℝ) + 1) / m - t) - q ((i.1 : ℝ) / m + t))) := fun i _ ↦
    ENNReal.measurable_ofReal.comp
      (((Measure.measurable_quantile _).comp (measurable_const.sub measurable_id)).sub
        ((Measure.measurable_quantile _).comp (measurable_const.add measurable_id)))
  rw [← lintegral_finset_sum_priv Finset.univ hm_term]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have hterm_nn : ∀ i : Fin m, 0 ≤ q (((i.1 : ℝ) + 1) / m - t) - q ((i.1 : ℝ) / m + t) := by
    intro i
    have hb1 : ((i.1 : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast i.2
    have h2t : 2 * t < 1 / m := by
      have := ht.2; rw [lt_div_iff₀ h2m_pos] at this; rw [lt_div_iff₀ hm_pos]; linarith
    refine sub_nonneg.mpr (Measure.monotoneOn_quantile (μ : Measure ℝ) ?_ ?_ ?_)
    · refine ⟨by linarith [div_nonneg (Nat.cast_nonneg i.1) hm_pos.le, ht.1], ?_⟩
      have : (i.1 : ℝ) / m + 1 / (2 * (m : ℝ)) < ((i.1 : ℝ) + 1) / m := by
        rw [div_add_div _ _ hm_pos.ne' h2m_pos.ne',
          div_lt_div_iff₀ (mul_pos hm_pos h2m_pos) hm_pos]; nlinarith
      linarith [ht.2]
    · refine ⟨?_, by linarith [ht.1]⟩
      have : 1 / (2 * (m : ℝ)) < ((i.1 : ℝ) + 1) / m := by
        rw [div_lt_div_iff₀ h2m_pos hm_pos]
        nlinarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]
      linarith [ht.2]
    · have : ((i.1 : ℝ) + 1) / m - (i.1 : ℝ) / m = 1 / m := by rw [← sub_div]; ring
      linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hterm_nn i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htele : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∑ j ∈ Finset.range k, (q (((j : ℝ) + 1) / m - t) - q ((j : ℝ) / m + t)) ≤
        q ((k : ℝ) / m - t) - q t := by
    intro k hk1 hkm; induction k with
    | zero => omega
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp
      · have hprev := ih hkpos (by omega)
        have hgap : q ((k : ℝ) / m - t) ≤ q ((k : ℝ) / m + t) := by
          refine Measure.monotoneOn_quantile (μ : Measure ℝ) ?_ ?_ (by linarith [ht.1])
          · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
            have h1 : 1 / (2 * (m : ℝ)) < (k : ℝ) / m := by
              rw [div_lt_div_iff₀ h2m_pos hm_pos]; nlinarith
            have h2 : (k : ℝ) / m ≤ 1 := by
              rw [div_le_one hm_pos]; exact_mod_cast (show k ≤ m by omega)
            exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          · have hkm' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
            have h3 : (k : ℝ) / m + 1 / (2 * (m : ℝ)) < 1 := by
              rw [div_add_div _ _ hm_pos.ne' h2m_pos.ne',
                div_lt_one (mul_pos hm_pos h2m_pos)]; nlinarith
            exact ⟨by linarith [div_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hm_pos.le, ht.1],
              by linarith [ht.2]⟩
        push_cast; linarith
  have hfin := htele m hm le_rfl; rw [div_self hm_pos.ne'] at hfin
  rwa [← Fin.sum_univ_eq_sum_range
    (fun j ↦ q (((j : ℝ) + 1) / m - t) - q ((j : ℝ) / m + t))] at hfin

/-- For any law supported a.s. on $[v_{\min}, v_{\max}]$,
$w_1(\Pi_{\mathrm{QDP}}(\mu, m), \mu) \le (v_{\max} - v_{\min}) / (2m)$. -/
theorem wOT_one_qdpProj_le_of_ae_mem_Icc {μ : ProbabilityMeasure ℝ} {vmin vmax : ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc vmin vmax) {m : ℕ} (hm : 1 ≤ m) :
    wOT 1 (qdpProj μ m) μ ≤ ENNReal.ofReal ((vmax - vmin) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  refine (wOT_one_qdpProj_le μ hm).trans ?_
  calc ∫⁻ u in Ioo (0 : ℝ) (1 / (2 * (m : ℝ))),
          ENNReal.ofReal ((μ : Measure ℝ).quantile (1 - u) - (μ : Measure ℝ).quantile u)
      ≤ ∫⁻ _u in Ioo (0 : ℝ) (1 / (2 * (m : ℝ))), ENNReal.ofReal (vmax - vmin) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        have hu1 : u < 1 := hu.2.trans
          ((div_lt_one h2m_pos).mpr (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]))
        have hq1 := ordConnected_Icc.quantile_mem hμ (sub_pos.mpr hu1) (by linarith [hu.1])
        have hq2 := ordConnected_Icc.quantile_mem hμ hu.1 hu1
        exact ENNReal.ofReal_le_ofReal (by linarith [hq1.2, hq2.1])
    _ = ENNReal.ofReal (vmax - vmin) * volume (Ioo (0 : ℝ) (1 / (2 * (m : ℝ)))) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal ((vmax - vmin) / (2 * (m : ℝ))) := by
        rw [Real.volume_Ioo, sub_zero]
        by_cases hv : vmin ≤ vmax
        · rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hv), mul_one_div]
        · have hneg1 : vmax - vmin ≤ 0 := by linarith
          have hneg2 : (vmax - vmin) / (2 * (m : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hneg1 h2m_pos.le
          rw [ENNReal.ofReal_eq_zero.mpr hneg1, ENNReal.ofReal_eq_zero.mpr hneg2, zero_mul]

/-- Two distributions a.s. supported on $[v_{\min}, v_{\max}]$ have $w_\infty$-distance at most
$v_{\max} - v_{\min}$. -/
lemma wInfty_le_of_ae_mem_Icc {μ ν : ProbabilityMeasure ℝ} {vmin vmax : ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc vmin vmax)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc vmin vmax) :
    wInfty μ ν ≤ ENNReal.ofReal (vmax - vmin) := by
  rw [wInfty_eq_essSup_quantile_sub]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hqμ := ordConnected_Icc.quantile_mem hμ hu.1 hu.2
  have hqν := ordConnected_Icc.quantile_mem hν hu.1 hu.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal
    (abs_le.mpr ⟨by linarith [hqμ.1, hqν.2], by linarith [hqμ.2, hqν.1]⟩)

namespace DistributionalMDP

section QDPAnalysis

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Support invariance of the DBO on $[r_{\min}/(1-\gamma), r_{\max}/(1-\gamma)]$
(`\label{ex:qdp-time}`). -/
lemma dbo_ae_mem_Icc_of_hasBoundedRewards {rmin rmax : ℝ}
    (hbdd : mdp.HasBoundedRewards rmin rmax) {η : S → ProbabilityMeasure ℝ}
    (hη : ∀ s, ∀ᵐ x ∂(η s : Measure ℝ),
      x ∈ Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ))) (s : S) :
    ∀ᵐ x ∂(mdp.dbo η s : Measure ℝ),
      x ∈ Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ)) := by
  let vmin : ℝ := rmin / (1 - mdp.γ)
  let vmax : ℝ := rmax / (1 - mdp.γ)
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  rw [hasBoundedRewards_def] at hbdd; rw [ae_iff, dbo_apply_set]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
  suffices hconv0 :
      ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y)))
        {x | ¬x ∈ Icc vmin vmax} = 0 by rw [hconv0, mul_zero]
  have hmeas_c : MeasurableSet ({x : ℝ | ¬x ∈ Icc vmin vmax}) := measurableSet_Icc.compl
  rw [Measure.conv, Measure.map_apply measurable_add hmeas_c]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {x | ¬x ∈ Icc vmin vmax} ⊆
      ({r : ℝ | ¬r ∈ Icc rmin rmax} ×ˢ Set.univ) ∪
        (Set.univ ×ˢ {z : ℝ | ¬z ∈ Icc (mdp.γ * vmin) (mdp.γ * vmax)}) := by
    rintro ⟨r, z⟩ hrz; by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_not] at hnot
    have hlo : rmin + mdp.γ * vmin = vmin := by dsimp only [vmin]; field_simp [h1γ.ne']; ring
    have hhi : rmax + mdp.γ * vmax = vmax := by dsimp only [vmax]; field_simp [h1γ.ne']; ring
    exact hrz ⟨by linarith [hnot.1.1, hnot.2.1], by linarith [hnot.1.2, hnot.2.2]⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (hbdd.2 s a s'), zero_mul]
  · rw [Measure.prod_prod]
    have hmeas_z : MeasurableSet ({z : ℝ | ¬z ∈ Icc (mdp.γ * vmin) (mdp.γ * vmax)}) :=
      measurableSet_Icc.compl
    have hmap0 : ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))
        {z : ℝ | ¬z ∈ Icc (mdp.γ * vmin) (mdp.γ * vmax)} = 0 := by
      rw [Measure.map_apply (measurable_const_mul mdp.γ) hmeas_z]
      have hpre_sub : (fun y : ℝ ↦ mdp.γ * y) ⁻¹' {z | ¬z ∈ Icc (mdp.γ * vmin) (mdp.γ * vmax)} ⊆
          {a | ¬a ∈ Icc vmin vmax} := fun y hy hy_mem ↦
        hy ⟨mul_le_mul_of_nonneg_left hy_mem.1 mdp.γ_nonneg,
            mul_le_mul_of_nonneg_left hy_mem.2 mdp.γ_nonneg⟩
      exact measure_mono_null hpre_sub (ae_iff.mp (hη s'))
    rw [hmap0, mul_zero]

private lemma qdpProj_ae_mem_Icc {μ : ProbabilityMeasure ℝ} {vmin vmax : ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc vmin vmax) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂(qdpProj μ m : Measure ℝ), x ∈ Icc vmin vmax := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [ae_iff, qdpProj_of_pos μ hm]; simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hu1 : (2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ)) < 1 := by
    rw [div_lt_one h2m_pos]; linarith [show (i.1 : ℝ) + 1 ≤ m by exact_mod_cast i.2]
  have hmem := ordConnected_Icc.quantile_mem hμ (by positivity) hu1
  have hnotmem : (μ : Measure ℝ).quantile ((2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ))) ∉
      ({a : ℝ | ¬a ∈ Icc vmin vmax}) := fun h ↦ h hmem
  have hmeas_a : MeasurableSet ({a : ℝ | ¬a ∈ Icc vmin vmax}) := measurableSet_Icc.compl
  rw [Measure.dirac_apply' _ hmeas_a, Set.indicator_of_notMem hnotmem, mul_zero]

/-- QDP $w_1$ approximation error bound (`\label{ex:qdp-time}`): under bounded rewards
$[r_{\min}, r_{\max}]$, initial support in $[v_{\min}, v_{\max}] = [r_{\min}/(1-\gamma),
r_{\max}/(1-\gamma)]$, and size function $M : \mathbb{N} \to \mathbb{N}$ with $M(k) \ge 1$, the
QDP iterates satisfy
$\overline{w}_1(\eta^{(n)}, \eta^*) \le
\sum_{k=1}^n \gamma^{n-k} \frac{v_{\max} - v_{\min}}{2 M(k)} + \gamma^n (v_{\max} - v_{\min})$. -/
theorem qdp_wOT_one_error_bound {rmin rmax : ℝ} (hbdd : mdp.HasBoundedRewards rmin rmax)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (η0 : S → ProbabilityMeasure ℝ)
    (hη0 : ∀ s, ∀ᵐ x ∂(η0 s : Measure ℝ),
      x ∈ Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ))) (n : ℕ) :
    let vmin : ℝ := rmin / (1 - mdp.γ)
    let vmax : ℝ := rmax / (1 - mdp.γ)
    let η : ℕ → S → ProbabilityMeasure ℝ := mdp.ddpIter qdpProj (fun _ _ k ↦ M k) η0
    stateSupDist (wOT 1) (η n) mdp.returnDist ≤
      ENNReal.ofReal
        ((∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * ((vmax - vmin) / (2 * (M k : ℝ)))) +
          mdp.γ ^ n * (vmax - vmin)) := by
  let vmin : ℝ := rmin / (1 - mdp.γ)
  let vmax : ℝ := rmax / (1 - mdp.γ)
  let η : ℕ → S → ProbabilityMeasure ℝ := mdp.ddpIter qdpProj (fun _ _ k ↦ M k) η0
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hv_nn : 0 ≤ vmax - vmin :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right ((hasBoundedRewards_def _ _ _).mp hbdd).1 h1γ.le)
  have hA1 : mdp.HasLogMoment :=
    mdp.hasLogMoment_of_hasPolyMoment zero_lt_one
      (mdp.hasPolyMoment_of_hasExpMoment zero_lt_one zero_lt_one
        (mdp.hasExpMoment_of_hasBoundedRewards hbdd zero_le_one))
  have hsupp : ∀ k : ℕ, ∀ s : S, ∀ᵐ x ∂(η k s : Measure ℝ), x ∈ Icc vmin vmax := by
    intro k; induction k with
    | zero => simpa [η] using hη0
    | succ k ih =>
      intro s; rw [show η (k + 1) s = qdpProj (mdp.dbo (η k) s) (M (k + 1)) by simp [η]]
      exact qdpProj_ae_mem_Icc (mdp.dbo_ae_mem_Icc_of_hasBoundedRewards hbdd ih s) (hM (k + 1))
  have hPE : ∀ k ∈ Finset.Icc 1 n,
      mdp.projError (wOT 1) η k ≤ ENNReal.ofReal ((vmax - vmin) / (2 * (M k : ℝ))) := by
    intro k hk; rw [projError_def, stateSupDist_le_iff]; intro s
    have hstep : η k s = qdpProj (mdp.dbo (η (k - 1)) s) (M k) := by
      rcases k with _ | j
      · have := (Finset.mem_Icc.mp hk).1; omega
      · simp [η]
    rw [hstep]
    exact wOT_one_qdpProj_le_of_ae_mem_Icc
      (mdp.dbo_ae_mem_Icc_of_hasBoundedRewards hbdd (hsupp (k - 1)) s) (hM k)
  have hdist_eq : (wOTMetric 1 zero_lt_one).dist = wOT 1 :=
    funext fun μ ↦ funext fun ν ↦ wOTMetric_apply 1 zero_lt_one μ ν
  have hgen := mdp.stateSupDist_le_accProjError_add_of_isConvexMetric
    (wOTMetric 1 zero_lt_one) hA1
    (by rw [hdist_eq]; simpa [min_self] using isCHomogeneous_wOT (β := 1) zero_lt_one)
    (by rw [hdist_eq]; exact isRegularMetric_wOT zero_lt_one)
    (by rw [hdist_eq]; exact isConvexMetric_wOT zero_lt_one) η n
  rw [hdist_eq] at hgen
  have hinit : stateSupDist (wOT 1) (η 0) mdp.returnDist ≤ ENNReal.ofReal (vmax - vmin) := by
    rw [stateSupDist_le_iff]; intro s
    exact (wOT_le_wInfty le_rfl (η 0 s) (mdp.returnDist s)).trans
      (wInfty_le_of_ae_mem_Icc (hsupp 0 s) (mdp.returnDist_ae_mem_Icc_of_hasBoundedRewards hbdd s))
  have hape : mdp.accProjError 1 (wOT 1) η n ≤
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n,
        mdp.γ ^ (n - k) * ((vmax - vmin) / (2 * (M k : ℝ)))) := by
    rw [accProjError_def, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      mul_nonneg (pow_nonneg mdp.γ_nonneg _) (by positivity))]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [one_mul, Real.rpow_natCast, ENNReal.ofReal_mul (pow_nonneg mdp.γ_nonneg _)]
    exact mul_le_mul_right (hPE k hk) _
  have hterm2 : ENNReal.ofReal (mdp.γ ^ (1 * (n : ℝ))) * stateSupDist (wOT 1) (η 0) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ n * (vmax - vmin)) := by
    rw [one_mul, Real.rpow_natCast, ENNReal.ofReal_mul (pow_nonneg mdp.γ_nonneg _)]
    exact mul_le_mul_right hinit _
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * ((vmax - vmin) / (2 * (M k : ℝ))) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg mdp.γ_nonneg _) (by positivity)
  exact hgen.trans ((add_le_add hape hterm2).trans_eq
    (ENNReal.ofReal_add hsum_nn (mul_nonneg (pow_nonneg mdp.γ_nonneg _) hv_nn)).symm)

/-- Constant-size QDP $w_1$ corollary (`\label{ex:qdp-time}` footnote): when $M(k) \equiv m \ge 1$,
$\overline{w}_1(\eta^{(n)}, \eta^*) \le (v_{\max} - v_{\min}) \cdot
(\frac{1}{2m(1-\gamma)} + \gamma^n)$. -/
theorem qdp_wOT_one_error_bound_const {rmin rmax : ℝ} (hbdd : mdp.HasBoundedRewards rmin rmax)
    {m : ℕ} (hm : 1 ≤ m) (η0 : S → ProbabilityMeasure ℝ)
    (hη0 : ∀ s, ∀ᵐ x ∂(η0 s : Measure ℝ),
      x ∈ Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ))) (n : ℕ) :
    let vmin : ℝ := rmin / (1 - mdp.γ)
    let vmax : ℝ := rmax / (1 - mdp.γ)
    let η : ℕ → S → ProbabilityMeasure ℝ := mdp.ddpIter qdpProj (fun _ _ _ ↦ m) η0
    stateSupDist (wOT 1) (η n) mdp.returnDist ≤
      ENNReal.ofReal
        ((vmax - vmin) * (1 / (2 * (m : ℝ) * (1 - mdp.γ)) + mdp.γ ^ n)) := by
  let vmin : ℝ := rmin / (1 - mdp.γ)
  let vmax : ℝ := rmax / (1 - mdp.γ)
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine (mdp.qdp_wOT_one_error_bound hbdd (fun _ ↦ m) (fun _ ↦ hm) η0 hη0 n).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hgeom : ∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) ≤ (1 - mdp.γ)⁻¹ := by
    rw [sum_Icc_reindex (fun k ↦ mdp.γ ^ (n - k)) n]
    have hre : ∑ j ∈ Finset.range n, mdp.γ ^ (n - (n - j)) = ∑ j ∈ Finset.range n, mdp.γ ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [show n - (n - j) = j by have := Finset.mem_range.mp hj; omega]
    rw [hre]; exact sum_range_pow_le_inv_sub mdp.γ_nonneg mdp.γ_lt_one n
  calc (∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * ((vmax - vmin) / (2 * (m : ℝ)))) +
          mdp.γ ^ n * (vmax - vmin)
      = (∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k)) * ((vmax - vmin) / (2 * (m : ℝ))) +
          mdp.γ ^ n * (vmax - vmin) := by rw [← Finset.sum_mul]
    _ ≤ (1 - mdp.γ)⁻¹ * ((vmax - vmin) / (2 * (m : ℝ))) + mdp.γ ^ n * (vmax - vmin) := by
        have hv_nn : 0 ≤ vmax - vmin := sub_nonneg.mpr
          (div_le_div_of_nonneg_right ((hasBoundedRewards_def _ _ _).mp hbdd).1 h1γ.le)
        gcongr
    _ = (vmax - vmin) * (1 / (2 * (m : ℝ) * (1 - mdp.γ)) + mdp.γ ^ n) := by
        field_simp [hm_pos.ne', h1γ.ne']

end QDPAnalysis

end DistributionalMDP

/-- Concrete Bernoulli mixture $\alpha \delta_0 + (1 - \alpha) \delta_1$ for $\alpha \in [0, 1]$. -/
private def bernoulli01 (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : ProbabilityMeasure ℝ :=
  mixProb ![α, 1 - α]
    (fun i ↦ by fin_cases i <;> simp [h0, sub_nonneg.mpr h1])
    (by simp [Fin.sum_univ_two])
    ![diracProb 0, diracProb 1]

private lemma cdf_bernoulli01 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℝ) :
    cdf (bernoulli01 α h0 h1 : Measure ℝ) x =
      if x < 0 then 0 else if x < 1 then α else 1 := by
  have hcdf_dirac : ∀ (a : ℝ), cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := fun a ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    split_ifs with hax
    · rw [Set.indicator_of_mem hax, Pi.one_apply, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hax, ENNReal.toReal_zero]
  rw [cdf_eq_real, measureReal_def, bernoulli01, coe_mixProb]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, coe_diracProb,
    add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ← measureReal_def, ← measureReal_def,
    ← cdf_eq_real, ← cdf_eq_real, hcdf_dirac 0, hcdf_dirac 1]
  split_ifs <;> linarith

private lemma quantile_bernoulli01 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (bernoulli01 α h0 h1 : Measure ℝ).quantile t = if t ≤ α then 0 else 1 := by
  have hiff : ∀ x : ℝ, (bernoulli01 α h0 h1 : Measure ℝ).quantile t ≤ x ↔
      t ≤ cdf (bernoulli01 α h0 h1 : Measure ℝ) x :=
    fun x ↦ Measure.quantile_le_iff _ ht0 ht1
  split_ifs with hta
  · refine le_antisymm ((hiff 0).mpr (by rw [cdf_bernoulli01]; simp [hta])) ?_
    by_contra hlt; push Not at hlt
    have hle := (hiff _).mp (le_rfl : (bernoulli01 α h0 h1 : Measure ℝ).quantile t ≤ _)
    rw [cdf_bernoulli01] at hle; split_ifs at hle <;> linarith
  · push Not at hta
    refine le_antisymm ((hiff 1).mpr (by rw [cdf_bernoulli01]; split_ifs <;> linarith)) ?_
    by_contra hlt; push Not at hlt
    have hle := (hiff _).mp (le_rfl : (bernoulli01 α h0 h1 : Measure ℝ).quantile t ≤ _)
    rw [cdf_bernoulli01] at hle; split_ifs at hle <;> linarith

/-- Counterexample to non-expansiveness of QDP in $w_1$ (closing remark of
`\label{sec:nonexpansion}`, line 492): for $m = 2$,
$\mu = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$, and
$\nu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_1$, we have
$w_1(\mu, \nu) = 1/12 < 1/2 = w_1(\Pi_{\mathrm{QDP}}(\mu, 2), \Pi_{\mathrm{QDP}}(\nu, 2))$. -/
theorem not_nonexpansive_qdpProj_two :
    ∃ μ ν : ProbabilityMeasure ℝ,
      wOT 1 μ ν < wOT 1 (qdpProj μ 2) (qdpProj ν 2) := by
  let μ : ProbabilityMeasure ℝ := bernoulli01 (3 / 4) (by norm_num) (by norm_num)
  let ν : ProbabilityMeasure ℝ := bernoulli01 (2 / 3) (by norm_num) (by norm_num)
  refine ⟨μ, ν, ?_⟩
  have hμ_q : qdpProj μ 2 = diracProb 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [qdpProj_of_pos μ (by norm_num), Fin.sum_univ_two, coe_diracProb]
    have hq0 : (μ : Measure ℝ).quantile ((2 * ((0 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ))) = 0 := by
      rw [show (2 * ((0 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ)) = 1 / 4 by norm_num,
        quantile_bernoulli01 _ _ (by norm_num) (by norm_num)]; norm_num
    have hq1 : (μ : Measure ℝ).quantile ((2 * ((1 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ))) = 0 := by
      rw [show (2 * ((1 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ)) = 3 / 4 by norm_num,
        quantile_bernoulli01 _ _ (by norm_num) (by norm_num)]; norm_num
    rw [hq0, hq1, ← add_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have hν_q : qdpProj ν 2 = bernoulli01 (1 / 2) (by norm_num) (by norm_num) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [qdpProj_of_pos ν (by norm_num), bernoulli01, coe_mixProb, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coe_diracProb]
    have hq0 : (ν : Measure ℝ).quantile ((2 * ((0 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ))) = 0 := by
      rw [show (2 * ((0 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ)) = 1 / 4 by norm_num,
        quantile_bernoulli01 _ _ (by norm_num) (by norm_num)]; norm_num
    have hq1 : (ν : Measure ℝ).quantile ((2 * ((1 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ))) = 1 := by
      rw [show (2 * ((1 : Fin 2).1 : ℝ) + 1) / (2 * (2 : ℕ)) = 3 / 4 by norm_num,
        quantile_bernoulli01 _ _ (by norm_num) (by norm_num)]; norm_num
    rw [hq0, hq1]; norm_num
  have hw1_bern : ∀ {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1),
      wOT 1 (bernoulli01 α hα0 hα1) (bernoulli01 β hβ0 hβ1) = ENNReal.ofReal |α - β| := by
    intro α β hα0 hα1 hβ0 hβ1
    rw [← lBeta_one_eq_wOT_one, lBeta_of_one_le le_rfl, div_one, ENNReal.rpow_one]
    have hfun : (fun x : ℝ ↦
        ‖cdf (bernoulli01 α hα0 hα1 : Measure ℝ) x -
          cdf (bernoulli01 β hβ0 hβ1 : Measure ℝ) x‖ₑ ^ (1 : ℝ)) =
        (Ico (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal |α - β|) := by
      ext x; rw [ENNReal.rpow_one, cdf_bernoulli01, cdf_bernoulli01]
      rcases lt_or_ge x 0 with hx0 | hx0
      · simp [hx0]
      · rcases lt_or_ge x 1 with hx1 | hx1
        · simp [not_lt.mpr hx0, hx1, hx0, Real.eNorm_eq_ofReal_abs]
        · simp [not_lt.mpr hx0, not_lt.mpr hx1]
    rw [hfun, lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_one, mul_one]
  have hdirac0 : diracProb 0 = bernoulli01 1 (by norm_num) (by norm_num) :=
    ProbabilityMeasure.toMeasure_injective
      (by rw [bernoulli01, coe_mixProb, Fin.sum_univ_two, coe_diracProb]; simp)
  rw [hμ_q, hν_q, hdirac0, hw1_bern, hw1_bern]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end QDP

end Papers.arxiv_2407_14175
