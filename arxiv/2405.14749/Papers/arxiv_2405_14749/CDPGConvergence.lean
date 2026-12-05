module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CDPGAlgorithm
public import Papers.arxiv_2405_14749.CDPGErrorBounds

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probability Measure Gradient Error, CVaR Gradient Error, and CDPG Convergence

Formalization of almost-sure finite-time absorption (`eq:gradient-eta-finite`, `root.tex:495-500`),
`lemma:ProbMeasureGradError` (`root.tex:1168-1196`), `lemma:CVaR_Grad_Error`
(`root.tex:1237-1257`), and `theorem:CDPG_Convergence` (`root.tex:575-583, 1264-1287`) of Yu, Xiao,
and Ying (`arXiv:2405.14749v3`) strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See `CDPGConvergenceWitness.lean` for the companion
non-degenerate joint witness on `convWitnessMDP` and `convWitnessPolicy`.

## Main declarations

- `Papers.«arxiv-2405.14749».absorbingTime`,
  `Papers.«arxiv-2405.14749».measurable_absorbingTime`,
  `Papers.«arxiv-2405.14749».ae_absorbing_persist`,
  `Papers.«arxiv-2405.14749».catGradTrunc`,
  `Papers.«arxiv-2405.14749».integral_catGradTrunc_ae_absorbing_eq`,
  `Papers.«arxiv-2405.14749».probMeasureGradError_traj_le`,
  `Papers.«arxiv-2405.14749».probMeasureGradError_tsum_le`,
  `Papers.«arxiv-2405.14749».probMeasureGradError_absorbing_le`.
- `Papers.«arxiv-2405.14749».cdpgStateEvalProbs`,
  `Papers.«arxiv-2405.14749».cdpgExpectedCVaRGradVec`,
  `Papers.«arxiv-2405.14749».exactCVaRGradVec`,
  `Papers.«arxiv-2405.14749».cvarGradError_norm_le`,
  `Papers.«arxiv-2405.14749».cvarGradError_lt_of_kappa_gt`,
  `Papers.«arxiv-2405.14749».cvarGradError_le_of_kappa_le`.
- `Papers.«arxiv-2405.14749».cdpgConvergence`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Sections
4.2–4.3 (`root.tex:495-500, 559-583`) and Appendix II (`lemma:CVaRSmooth`,
`lemma:ProbMeasureGradError`, `lemma:CVaR_Grad_Error`, and `theorem:CDPG_Convergence`,
`root.tex:1034-1287`).

## Formalization notes

1. `theorem:CDPG_Convergence` (`root.tex:1265`) prints `|\tau_\theta + 1|` as a typographical
   slip for `|\tau_\theta| + 1` in `root.tex:577`; the formalization uses the intended
   `k h ≥ κ N (h + 1)` (`root.tex:577, 1190-1193, 1226`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Papers.arxiv_2405_14749

universe u v

/-! ### 1. Positive-Iteration Evaluation Bridges and Logarithmic Thresholds -/

section ConvergenceHelpers

variable {S A : Type u} [Fintype S] [Fintype A]

private lemma cdpgEval_eq_finiteProbMeasure_of_pos (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (s : S) (a : A) :
    cdpgEval M N π₀ k η₀ (s, a) =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (cdpgEvalActionProbs M N π₀ k η₀ s a) := by
  have _ := isProbabilityMeasure_cdpgEval M hN hz π₀ k hη₀ (s, a)
  have hsupp : cdpgEval M N π₀ k η₀ (s, a) (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0 := by
    cases k with
    | zero => omega
    | succ m => exact cdpgEval_succ_compl_range_eq_zero M N π₀ η₀ m (s, a)
  have hae : ∀ᵐ x ∂cdpgEval M N π₀ k η₀ (s, a),
      x ∈ Finset.univ.image (gridNode M.zMin M.zMax N) := by
    rw [ae_iff]; convert hsupp using 2; ext x; simp
  conv_lhs => rw [Measure.ae_mem_finset_iff.1 hae, Finset.sum_image
    (f := fun x ↦ (cdpgEval M N π₀ k η₀ (s, a)) {x} • Measure.dirac x)
    fun i _ j _ h ↦ (strictMono_gridNode hN hz).injective h]
  rw [finiteProbMeasure_def]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [cdpgEvalActionProbs_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma isWeightVec_cdpgEvalActionProbs_of_pos (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (s : S) (a : A) :
    IsWeightVec (cdpgEvalActionProbs M N π₀ k η₀ s a) := by
  have _ := isProbabilityMeasure_cdpgEval M hN hz π₀ k hη₀ (s, a)
  refine ⟨cdpgEvalActionProbs_nonneg M N π₀ k η₀ s a, ?_⟩
  have h1 := congrArg (· Set.univ)
    (cdpgEval_eq_finiteProbMeasure_of_pos M hN hz hk π₀ hη₀ s a)
  rw [measure_univ, finiteProbMeasure_apply _ _ MeasurableSet.univ] at h1
  simp only [indicator_univ, Pi.one_apply, mul_one] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ cdpgEvalActionProbs_nonneg M N π₀ k η₀ s a i),
    eq_comm, ENNReal.ofReal_eq_one] at h1

/-- State-level categorical probability vector induced by `k`-step CDPG policy evaluation. -/
def cdpgStateEvalProbs (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (k : ℕ)
    (η₀ : S × A → Measure ℝ) (s : S) (i : Fin N) : ℝ :=
  ∑ a : A, (π₀ s a).toReal * cdpgEvalActionProbs M N π₀ k η₀ s a i

lemma cdpgStateEvalProbs_def (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (k : ℕ)
    (η₀ : S × A → Measure ℝ) (s : S) :
    cdpgStateEvalProbs M N π₀ k η₀ s =
      fun i ↦ ∑ a : A, (π₀ s a).toReal * cdpgEvalActionProbs M N π₀ k η₀ s a i := by rfl

@[simp, grind =] lemma cdpgStateEvalProbs_apply (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A)
    (k : ℕ) (η₀ : S × A → Measure ℝ) (s : S) (i : Fin N) :
    cdpgStateEvalProbs M N π₀ k η₀ s i =
      ∑ a : A, (π₀ s a).toReal * cdpgEvalActionProbs M N π₀ k η₀ s a i := by rfl

theorem cdpgStateEvalProbs_nonneg (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (k : ℕ)
    (η₀ : S × A → Measure ℝ) (s : S) (i : Fin N) : 0 ≤ cdpgStateEvalProbs M N π₀ k η₀ s i :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (cdpgEvalActionProbs_nonneg M N π₀ k η₀ s a i)

theorem isWeightVec_cdpgStateEvalProbs_of_pos (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (s : S) :
    IsWeightVec (cdpgStateEvalProbs M N π₀ k η₀ s) := by
  refine ⟨cdpgStateEvalProbs_nonneg M N π₀ k η₀ s, ?_⟩
  simp_rw [cdpgStateEvalProbs_apply]; rw [Finset.sum_comm]
  calc ∑ a : A, ∑ i : Fin N, (π₀ s a).toReal * cdpgEvalActionProbs M N π₀ k η₀ s a i
      = ∑ a : A, (π₀ s a).toReal * ∑ i : Fin N, cdpgEvalActionProbs M N π₀ k η₀ s a i :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : A, (π₀ s a).toReal := Finset.sum_congr rfl fun a _ ↦ by
        rw [(isWeightVec_cdpgEvalActionProbs_of_pos M hN hz hk π₀ hη₀ s a).sum_eq_one, mul_one]
    _ = 1 := (π₀ s).sum_toReal_eq_one

private lemma distStateLaw_cdpgEval_eq_finiteProbMeasure (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (s : S) :
    distStateLaw π₀ (cdpgEval M N π₀ k η₀) s =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (cdpgStateEvalProbs M N π₀ k η₀ s) := by
  rw [distStateLaw_apply]
  have hterm : ∀ a : A, π₀ s a • cdpgEval M N π₀ k η₀ (s, a) =
      ENNReal.ofReal (π₀ s a).toReal • finiteProbMeasure (gridNode M.zMin M.zMax N)
        (cdpgEvalActionProbs M N π₀ k η₀ s a) := fun a ↦ by
    rw [ENNReal.ofReal_toReal ((π₀ s).apply_ne_top a),
      cdpgEval_eq_finiteProbMeasure_of_pos M hN hz hk π₀ hη₀ s a]
  simp_rw [hterm]; ext E hE; rw [sum_apply, finiteProbMeasure_apply _ _ hE]
  simp only [smul_apply, smul_eq_mul, finiteProbMeasure_apply _ _ hE, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ a : A, ENNReal.ofReal (π₀ s a).toReal * (ENNReal.ofReal
      (cdpgEvalActionProbs M N π₀ k η₀ s a i) * E.indicator 1 (gridNode M.zMin M.zMax N i)) =
      ENNReal.ofReal ((π₀ s a).toReal * cdpgEvalActionProbs M N π₀ k η₀ s a i) *
        E.indicator 1 (gridNode M.zMin M.zMax N i) := fun a ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [h1, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (cdpgEvalActionProbs_nonneg M N π₀ k η₀ s a i)]
  rfl

private lemma cramerDistSq_cdpgEval_le (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ} {δ₀ : ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N π₀ sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa) (catActionReturnMeasure M N π₀ sa.1 sa.2) ≤ δ₀)
    (s : S) (a : A) :
    cramerDistSq (cdpgEval M N π₀ k η₀ (s, a)) (catActionReturnMeasure M N π₀ s a) ≤
      M.gamma ^ k * δ₀ := by
  have _ : Nonempty S := ⟨s⟩; have _ : Nonempty A := ⟨a⟩
  have hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s, a))
  have hsup : supCramerDist η₀ (fun sa ↦ catActionReturnMeasure M N π₀ sa.1 sa.2) ≤
      Real.sqrt δ₀ := by
    rw [supCramerDist_eq_finset_sup']
    refine Finset.sup'_le _ _ fun sa _ ↦ ?_
    rw [cramerDist_def]; exact Real.sqrt_le_sqrt (hcram sa)
  have hcd := (cramerDist_cdpgEval_le M hN hz π₀ k hη₀ hint s a).trans
    (mul_le_mul_of_nonneg_left hsup (pow_nonneg (Real.sqrt_nonneg _) k))
  have hpow := pow_le_pow_left₀ (cramerDist_nonneg _ _) hcd 2
  rw [cramerDist_def, Real.sq_sqrt (cramerDistSq_nonneg _ _), mul_pow, ← pow_mul, mul_comm k 2,
    pow_mul, Real.sq_sqrt M.gamma_nonneg, Real.sq_sqrt hδ₀] at hpow
  exact hpow

private lemma cramerDistSq_cdpgEvalState_le (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) (π₀ : S → PMF A) {η₀ : S × A → Measure ℝ} {δ₀ : ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N π₀ sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa) (catActionReturnMeasure M N π₀ sa.1 sa.2) ≤ δ₀)
    (s : S) :
    cramerDistSq (finiteProbMeasure (gridNode M.zMin M.zMax N) (cdpgStateEvalProbs M N π₀ k η₀ s))
        (finiteProbMeasure (gridNode M.zMin M.zMax N) (catStateProbs M N π₀ s)) ≤
      M.gamma ^ k * δ₀ := by
  have _ : Nonempty S := ⟨s⟩
  obtain ⟨a₀, _⟩ := (π₀ s).support_nonempty; have _ : Nonempty A := ⟨a₀⟩
  have hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s, a₀))
  have hsup : supCramerDist η₀ (fun sa ↦ catActionReturnMeasure M N π₀ sa.1 sa.2) ≤
      Real.sqrt δ₀ := by
    rw [supCramerDist_eq_finset_sup']
    refine Finset.sup'_le _ _ fun sa _ ↦ ?_
    rw [cramerDist_def]; exact Real.sqrt_le_sqrt (hcram sa)
  have hcd := (cramerDist_cdpgEvalState_le M hN hz π₀ k hη₀ hint s).trans
    (mul_le_mul_of_nonneg_left hsup (pow_nonneg (Real.sqrt_nonneg _) k))
  have hpow := pow_le_pow_left₀ (cramerDist_nonneg _ _) hcd 2
  rw [cramerDist_def, Real.sq_sqrt (cramerDistSq_nonneg _ _), mul_pow, ← pow_mul, mul_comm k 2,
    pow_mul, Real.sq_sqrt M.gamma_nonneg, Real.sq_sqrt hδ₀,
    distStateLaw_cdpgEval_eq_finiteProbMeasure M hN hz hk π₀ hη₀ s,
    catStateReturnMeasure_eq_finiteProbMeasure M hN hz π₀ s] at hpow
  exact hpow

omit [Fintype S] [Fintype A] in
private lemma sqrt_gamma_pow_le_of_kappa {γ κ : ℝ} {N k h : ℕ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hk : κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k : ℝ)) :
    Real.sqrt (γ ^ k) ≤ (γ ^ (κ * (N : ℝ) / 2)) ^ (h + 1) := by
  have hrpow : γ ^ (k : ℝ) ≤ γ ^ (κ * (N : ℝ) * ((h : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le hk
  have hnat : γ ^ k = γ ^ (k : ℝ) := (Real.rpow_natCast γ k).symm
  have hsq : Real.sqrt (γ ^ k) = (γ ^ (k : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [hnat, Real.sqrt_eq_rpow]
  rw [hsq]
  calc (γ ^ (k : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (γ ^ (κ * (N : ℝ) * ((h : ℝ) + 1))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hγ.1.le _) hrpow (by norm_num)
    _ = (γ ^ (κ * (N : ℝ) / 2)) ^ ((h + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul hγ.1.le, ← Real.rpow_mul hγ.1.le, Nat.cast_add, Nat.cast_one]
        congr 1; ring
    _ = (γ ^ (κ * (N : ℝ) / 2)) ^ (h + 1) := Real.rpow_natCast _ (h + 1)

omit [Fintype S] [Fintype A] in
private lemma mul_gamma_rpow_le_of_kappa_le {γ A B κ : ℝ} {N : ℕ} (hN : 0 < N)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hκ : 2 * Real.log (max 1 (A / B)) / ((N : ℝ) * Real.log (1 / γ)) ≤ κ) :
    A * γ ^ (κ * (N : ℝ) / 2) ≤ B := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ.1 hγ.2)
  have hden_pos : 0 < (N : ℝ) * Real.log (1 / γ) := mul_pos hN_pos hlog_pos
  have hκ_nn : 0 ≤ κ := le_trans (div_nonneg (mul_nonneg zero_le_two
    (Real.log_nonneg (le_max_left _ _))) hden_pos.le) hκ
  rcases lt_or_ge A B with hlt | hge
  · exact (mul_le_of_le_one_right hA
      (Real.rpow_le_one hγ.1.le hγ.2.le (by positivity))).trans hlt.le
  · have h1 : 1 ≤ A / B := (one_le_div hB).2 hge
    rw [max_eq_right h1] at hκ
    have hlog_le : Real.log (A / B) ≤ (κ * (N : ℝ) / 2) * Real.log (1 / γ) := by
      have h' := (div_le_iff₀ hden_pos).1 hκ; linarith
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one h1), mul_comm, Real.exp_mul,
      Real.exp_log (div_pos one_pos hγ.1), one_div, Real.inv_rpow hγ.1.le] at hexp
    have hpos_pow : 0 < γ ^ (κ * (N : ℝ) / 2) := Real.rpow_pos_of_pos hγ.1 _
    rw [div_le_iff₀ hB] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp hpos_pow.le
    rw [mul_right_comm, inv_mul_cancel₀ hpos_pow.ne', one_mul] at hmul
    exact hmul

omit [Fintype S] [Fintype A] in
private lemma mul_gamma_rpow_lt_of_kappa_gt {γ A B κ : ℝ} {N : ℕ} (hN : 0 < N)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hκ : 2 * Real.log (max 1 (A / B)) / ((N : ℝ) * Real.log (1 / γ)) < κ) :
    A * γ ^ (κ * (N : ℝ) / 2) < B := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ.1 hγ.2)
  have hden_pos : 0 < (N : ℝ) * Real.log (1 / γ) := mul_pos hN_pos hlog_pos
  have hκ_pos : 0 < κ := lt_of_le_of_lt (div_nonneg (mul_nonneg zero_le_two
    (Real.log_nonneg (le_max_left _ _))) hden_pos.le) hκ
  rcases lt_or_ge A B with hlt | hge
  · exact (mul_le_of_le_one_right hA
      (Real.rpow_le_one hγ.1.le hγ.2.le (by positivity))).trans_lt hlt
  · have h1 : 1 ≤ A / B := (one_le_div hB).2 hge
    rw [max_eq_right h1] at hκ
    have hlog_lt : Real.log (A / B) < (κ * (N : ℝ) / 2) * Real.log (1 / γ) := by
      have h' := (div_lt_iff₀ hden_pos).1 hκ; linarith
    have hexp := Real.exp_lt_exp.2 hlog_lt
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one h1), mul_comm, Real.exp_mul,
      Real.exp_log (div_pos one_pos hγ.1), one_div, Real.inv_rpow hγ.1.le] at hexp
    have hpos_pow : 0 < γ ^ (κ * (N : ℝ) / 2) := Real.rpow_pos_of_pos hγ.1 _
    rw [div_lt_iff₀ hB] at hexp
    have hmul := mul_lt_mul_of_pos_right hexp hpos_pow
    rw [mul_right_comm, inv_mul_cancel₀ hpos_pow.ne', one_mul] at hmul
    exact hmul

end ConvergenceHelpers

/-! ### 2. Probability Measure Gradient Error (`lemma:ProbMeasureGradError`) -/

section ProbMeasureGradErrorSection

variable {Θ : Type v} {S A : Type u} [Fintype S] [Fintype A]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- First hitting time `|τ|` at which a trajectory `ω : ℕ → S × A` visits a zero-cost
absorbing state (`0` if never reached; `root.tex:495-500`). -/
def absorbingTime (M : FiniteMDP S A) (ω : ℕ → S × A) : ℕ := by
  classical exact if h : ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1 then Nat.find h else 0

lemma absorbingTime_def (M : FiniteMDP S A) (ω : ℕ → S × A) :
    absorbingTime M ω =
      by classical exact
        if h : ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1 then Nat.find h else 0 := by rfl

theorem isZeroCostAbsorbingState_absorbingTime {M : FiniteMDP S A} {ω : ℕ → S × A}
    (h : ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1) :
    IsZeroCostAbsorbingState M (ω (absorbingTime M ω)).1 := by
  classical
  dsimp only [absorbingTime]; split_ifs; exact Nat.find_spec h

theorem absorbingTime_le {M : FiniteMDP S A} {ω : ℕ → S × A} {t : ℕ}
    (ht : IsZeroCostAbsorbingState M (ω t).1) : absorbingTime M ω ≤ t := by
  classical
  dsimp only [absorbingTime]; split_ifs with h
  · exact Nat.find_min' h ht
  · exact absurd ⟨t, ht⟩ h

theorem absorbingTime_eq_of_first {M : FiniteMDP S A} {ω : ℕ → S × A} {n : ℕ}
    (hn : IsZeroCostAbsorbingState M (ω n).1)
    (hprev : ∀ t < n, ¬ IsZeroCostAbsorbingState M (ω t).1) :
    absorbingTime M ω = n := by
  classical
  dsimp only [absorbingTime]; split_ifs with h
  · exact Nat.le_antisymm (Nat.find_min' h hn)
      (not_lt.mp fun hlt ↦ hprev _ hlt (Nat.find_spec h))
  · exact absurd ⟨n, hn⟩ h

theorem absorbingTime_eq_zero_iff {M : FiniteMDP S A} {ω : ℕ → S × A} :
    absorbingTime M ω = 0 ↔
      IsZeroCostAbsorbingState M (ω 0).1 ∨ ¬ ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1 := by
  classical
  constructor
  · intro h0
    by_cases hex : ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1
    · exact Or.inl (h0 ▸ isZeroCostAbsorbingState_absorbingTime hex)
    · exact Or.inr hex
  · rintro (h0 | hne)
    · exact Nat.eq_zero_of_le_zero (absorbingTime_le h0)
    · dsimp only [absorbingTime]; split_ifs; rfl

private lemma measurableSet_absorbing_at [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] (M : FiniteMDP S A) (t : ℕ) :
    MeasurableSet {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω t).1} := by
  change MeasurableSet ((fun ω : ℕ → S × A ↦ (ω t).1) ⁻¹' {s : S | IsZeroCostAbsorbingState M s})
  exact (Set.Finite.measurableSet (Set.toFinite _)).preimage
    (measurable_fst.comp (measurable_pi_apply t))

@[fun_prop]
theorem measurable_absorbingTime [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] (M : FiniteMDP S A) : Measurable (absorbingTime M) := by
  have hAt := measurableSet_absorbing_at M
  have hfib : ∀ n : ℕ, MeasurableSet ((absorbingTime M) ⁻¹' {n}) := fun n ↦ by
    cases n with
    | zero =>
      rw [show (absorbingTime M) ⁻¹' {0} = {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω 0).1} ∪
          (⋃ t : ℕ, {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω t).1})ᶜ from by
        ext ω; simp [absorbingTime_eq_zero_iff]]
      exact (hAt 0).union (MeasurableSet.iUnion hAt).compl
    | succ m =>
      have heq : (absorbingTime M) ⁻¹' {m + 1} =
          {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω (m + 1)).1} ∩
            ⋂ t ∈ Finset.range (m + 1),
              {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω t).1}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
        refine ⟨fun h ↦ ?_, fun ⟨hm, hprev⟩ ↦ absorbingTime_eq_of_first hm hprev⟩
        have hex : ∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1 := by
          by_contra hne; have h0 := absorbingTime_eq_zero_iff.mpr (Or.inr hne); omega
        exact ⟨h ▸ isZeroCostAbsorbingState_absorbingTime hex,
          fun t ht habs ↦ Nat.not_lt.mpr (absorbingTime_le habs) (h ▸ ht)⟩
      rw [heq]; exact (hAt (m + 1)).inter (MeasurableSet.biInter (Finset.range (m +
        1)).countable_toSet
        fun t _ ↦ (hAt t).compl)
  intro s _
  rw [show absorbingTime M ⁻¹' s = ⋃ n ∈ s, (absorbingTime M) ⁻¹' {n} from by ext ω; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hfib n

/-- Truncated exact categorical policy-gradient trajectory vector up to step `H`
(`root.tex:498, 1177`). -/
def catGradTrunc (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (ω : ℕ → S × A) (H : ℕ) : Fin N → ℝ :=
  ∑ t ∈ Finset.range (H + 1),
    catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
      (catStateGradVec M N π dπ θ₀ v (ω t).1)

lemma catGradTrunc_def (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (ω : ℕ → S × A) (H : ℕ) :
    catGradTrunc M N π dπ θ₀ v ω H = ∑ t ∈ Finset.range (H + 1),
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (catStateGradVec M N π dπ θ₀ v (ω t).1) := by rfl

@[simp, grind =] lemma catGradTrunc_apply (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A)
    (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (ω : ℕ → S × A) (H : ℕ) (i : Fin N) :
    catGradTrunc M N π dπ θ₀ v ω H i = ∑ t ∈ Finset.range (H + 1),
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (catStateGradVec M N π dπ θ₀ v (ω t).1) i := by
  simp [catGradTrunc, Finset.sum_apply]

private lemma catStateGradVec_sub_cdpgStateGradVec_abs_le (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hk : 1 ≤ k) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {η₀ : S × A → Measure ℝ} {θ₀ : Θ} {δ₀ DpiBound : ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (v : Θ) (s : S) (i : Fin N) :
    |catStateGradVec M N π dπ θ₀ v s i - cdpgStateGradVec M N π dπ k η₀ θ₀ v s i| ≤
      2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ * projErrorC N M.zMin M.zMax M.gamma δ₀ k := by
  rw [catStateGradVec_apply, cdpgStateGradVec_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a : A, |dπ s a v * catActionProbs M N (π.policy θ₀) s a i -
      dπ s a v * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i| ≤
      DpiBound * ‖v‖ * (2 * projErrorC N M.zMin M.zMax M.gamma δ₀ k) := fun a ↦ by
    rw [← mul_sub, abs_mul]
    have hdv : |dπ s a v| ≤ DpiBound * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact (dπ s a).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hdπ_bd s a) (norm_nonneg _))
    have hact : |catActionProbs M N (π.policy θ₀) s a i -
        cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i| ≤
        2 * projErrorC N M.zMin M.zMax M.gamma δ₀ k := by
      refine weight_sub_abs_le_two_mul_projErrorC hN hz
        (isWeightVec_cdpgEvalActionProbs_of_pos M hN hz hk (π.policy θ₀) hη₀ s a)
        (isWeightVec_catActionProbs M hN hz (π.policy θ₀) s a) ?_ i
      rw [← cdpgEval_eq_finiteProbMeasure_of_pos M hN hz hk (π.policy θ₀) hη₀ s a,
        ← catActionReturnMeasure_eq_finiteProbMeasure M hN hz (π.policy θ₀) s a]
      exact cramerDistSq_cdpgEval_le M hN hz (π.policy θ₀) hη₀ hint hcram s a
    exact mul_le_mul hdv hact (abs_nonneg _)
      (mul_nonneg ((norm_nonneg (dπ s a)).trans (hdπ_bd s a)) (norm_nonneg _))
  exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

/-- **Trajectory-wise gradient difference bound (`lemma:ProbMeasureGradError`,
`root.tex:1178-1184`)**: on every trajectory `ω` of length `H`, the `ℓ_∞` error between exact
truncated categorical policy gradient and `k`-step empirical CDPG gradient is bounded by
`2 |A| DpiBound ‖v‖ ((δ_Π^{H+1} - 1) / (δ_Π - 1)) C(N, k)`. -/
theorem probMeasureGradError_traj_le (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hγ : 0 < M.gamma) (hk : 1 ≤ k) {π : ParamPolicy Θ S A}
    {dπ : S → A → Θ →L[ℝ] ℝ} {η₀ : S × A → Measure ℝ} {θ₀ : Θ} {δ₀ DpiBound : ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (v : Θ) (ω : ℕ → S × A) (H : ℕ) (i : Fin N) :
    |catGradTrunc M N π dπ θ₀ v ω H i - cdpgGradTrunc M N π dπ k η₀ θ₀ v ω H i| ≤
      2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
        ((projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N ^ (H + 1) - 1) /
          (projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N - 1)) *
        projErrorC N M.zMin M.zMax M.gamma δ₀ k := by
  let dPi := projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N
  have hcMinMax : M.cMin ≤ M.cMax := by
    have := M.cost_mem_Icc (ω 0).1 (ω 0).2; exact this.1.trans this.2
  have hdPi2 : 2 ≤ dPi := (nat_le_projErrorAmp hN hz hγ M.gamma_lt_one.le hcMinMax).2
  have hdPi1 : dPi ≠ 1 := by linarith
  rw [catGradTrunc_apply, cdpgGradTrunc_eq_sum_range, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ t : ℕ, |catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2)
      M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) i -
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1) i| ≤
      dPi ^ t * (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
        projErrorC N M.zMin M.zMax M.gamma δ₀ k) := fun t ↦ by
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    have hsup := catProjChainVec_linfty_le hN hz hγ M.gamma_lt_one.le hcMinMax
      (fun m ↦ M.cost (ω m).1 (ω m).2) t (fun m _ ↦ M.cost_mem_Icc (ω m).1 (ω m).2)
      (catStateGradVec M N π dπ θ₀ v (ω t).1) (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1)
    have hloc := Finset.sup'_le hne _ fun j _ ↦
      catStateGradVec_sub_cdpgStateGradVec_abs_le M hN hz hk hη₀ hint hcram hdπ_bd v (ω t).1 j
    exact (Finset.le_sup' (fun i' : Fin N ↦
      |catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (catStateGradVec M N π dπ θ₀ v (ω t).1) i' -
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1) i'|) (Finset.mem_univ i)).trans
      (hsup.trans (mul_le_mul_of_nonneg_left hloc (pow_nonneg (by linarith) t)))
  calc ∑ t ∈ Finset.range (H + 1), |catProjChainVec M.zMin M.zMax N
          (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) i -
          catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
            (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1) i|
      ≤ ∑ t ∈ Finset.range (H + 1), dPi ^ t * (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
          projErrorC N M.zMin M.zMax M.gamma δ₀ k) := Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (∑ t ∈ Finset.range (H + 1), dPi ^ t) * (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
          projErrorC N M.zMin M.zMax M.gamma δ₀ k) := (Finset.sum_mul _ _ _).symm
    _ = ((dPi ^ (H + 1) - 1) / (dPi - 1)) * (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
          projErrorC N M.zMin M.zMax M.gamma δ₀ k) := by rw [geom_sum_eq hdPi1]
    _ = _ := by ring

/-- **Trajectory-length series bound (`lemma:ProbMeasureGradError`, `root.tex:1185-1195`)**:
averaging over trajectory lengths `h : ℕ` with oracle call budget `k h ≥ κ N (h + 1)`
gives the `O(N^{0.5} γ^{κ N / 2})` bound. -/
theorem probMeasureGradError_tsum_le {zMin zMax cMin cMax γ δ₀ DpiBound κ normV : ℝ}
    {N cardA : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hc : cMin ≤ cMax)
    (hδ₀ : 0 ≤ δ₀) (hDpi : 0 ≤ DpiBound) (hV : 0 ≤ normV)
    {w : ℕ → ℝ} (hw0 : ∀ h, 0 ≤ w h) (hw1 : ∀ h, w h ≤ 1)
    {k : ℕ → ℕ} (hk : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hconv : projErrorAmp zMin zMax cMin cMax γ N * γ ^ (κ * (N : ℝ) / 2) < 1) :
    let dPi := projErrorAmp zMin zMax cMin cMax γ N
    let f : ℕ → ℝ := fun h ↦ w h * (2 * (cardA : ℝ) * DpiBound * normV *
      ((dPi ^ (h + 1) - 1) / (dPi - 1)) * projErrorC N zMin zMax γ δ₀ (k h))
    Summable f ∧ ∑' h : ℕ, f h ≤
      (2 * Real.sqrt N * (cardA : ℝ) * DpiBound * normV / (dPi - 1)) *
        Real.sqrt (δ₀ / (zMax - zMin)) *
        (dPi * γ ^ (κ * (N : ℝ) / 2) / (1 - dPi * γ ^ (κ * (N : ℝ) / 2))) := by
  intro dPi f
  have hdPi2 : 2 ≤ dPi := (nat_le_projErrorAmp hN hz hγ.1 hγ.2.le hc).2
  have hdPi1_pos : 0 < dPi - 1 := sub_pos.2 (by linarith)
  have hz_pos : 0 < zMax - zMin := sub_pos.2 hz
  let K : ℝ := (2 * Real.sqrt N * (cardA : ℝ) * DpiBound * normV / (dPi - 1)) *
    Real.sqrt (δ₀ / (zMax - zMin))
  let r : ℝ := dPi * γ ^ (κ * (N : ℝ) / 2)
  have hr_nn : 0 ≤ r := mul_nonneg (by linarith) (Real.rpow_nonneg hγ.1.le _)
  have _hK_nn : 0 ≤ K := by positivity
  have hC_eq : ∀ h : ℕ, projErrorC N zMin zMax γ δ₀ (k h) =
      Real.sqrt N * Real.sqrt (δ₀ / (zMax - zMin)) * Real.sqrt (γ ^ k h) := fun h ↦ by
    rw [projErrorC_def,
      show (N : ℝ) / (zMax - zMin) * γ ^ k h * δ₀ =
        ((N : ℝ) * (δ₀ / (zMax - zMin))) * γ ^ k h by ring,
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ₀ hz_pos.le)),
      Real.sqrt_mul (Nat.cast_nonneg _)]
  have hf_nn : ∀ h : ℕ, 0 ≤ f h := fun h ↦ by
    have hpow1 : 0 ≤ dPi ^ (h + 1) - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have hC_nn : 0 ≤ projErrorC N zMin zMax γ δ₀ (k h) := by rw [hC_eq h]; positivity
    have hw0h := hw0 h
    dsimp only [f]; positivity
  have hle_geom : ∀ h : ℕ, f h ≤ K * r ^ (h + 1) := fun h ↦ by
    have hpow_le : (dPi ^ (h + 1) - 1) * Real.sqrt (γ ^ k h) ≤
        dPi ^ (h + 1) * (γ ^ (κ * (N : ℝ) / 2)) ^ (h + 1) := by
      refine mul_le_mul (by linarith) (sqrt_gamma_pow_le_of_kappa hγ (hk h))
        (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
    rw [← mul_pow] at hpow_le
    have hfac_nn : 0 ≤ 2 * (cardA : ℝ) * DpiBound * normV / (dPi - 1) *
        (Real.sqrt N * Real.sqrt (δ₀ / (zMax - zMin))) := by positivity
    have hpow1 : 0 ≤ dPi ^ (h + 1) - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have hC_nn : 0 ≤ projErrorC N zMin zMax γ δ₀ (k h) := by rw [hC_eq h]; positivity
    calc f h ≤ 1 * (2 * (cardA : ℝ) * DpiBound * normV *
            ((dPi ^ (h + 1) - 1) / (dPi - 1)) * projErrorC N zMin zMax γ δ₀ (k h)) :=
          mul_le_mul_of_nonneg_right (hw1 h) (by positivity)
      _ = (2 * (cardA : ℝ) * DpiBound * normV / (dPi - 1) *
            (Real.sqrt N * Real.sqrt (δ₀ / (zMax - zMin)))) *
            ((dPi ^ (h + 1) - 1) * Real.sqrt (γ ^ k h)) := by rw [hC_eq h]; ring
      _ ≤ (2 * (cardA : ℝ) * DpiBound * normV / (dPi - 1) *
            (Real.sqrt N * Real.sqrt (δ₀ / (zMax - zMin)))) * r ^ (h + 1) :=
          mul_le_mul_of_nonneg_left hpow_le hfac_nn
      _ = K * r ^ (h + 1) := by dsimp only [K, r]; ring
  have hgeom_sum : Summable (fun h : ℕ ↦ K * r ^ (h + 1)) := by
    have h1 : Summable (fun h : ℕ ↦ r ^ h) := summable_geometric_of_lt_one hr_nn hconv
    simpa [pow_succ, mul_assoc] using (h1.mul_right r).mul_left K
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hle_geom hgeom_sum
  refine ⟨hf_sum, (hf_sum.tsum_le_tsum hle_geom hgeom_sum).trans_eq ?_⟩
  have htsum_eq : ∑' h : ℕ, K * r ^ (h + 1) = K * (r / (1 - r)) := by
    calc ∑' h : ℕ, K * r ^ (h + 1)
        = K * ∑' h : ℕ, r ^ (h + 1) := tsum_mul_left
      _ = K * ((∑' h : ℕ, r ^ h) * r) := by simp_rw [pow_succ, tsum_mul_right]
      _ = K * (r / (1 - r)) := by rw [tsum_geometric_of_lt_one hr_nn hconv]; ring
  exact htsum_eq

/-- Simplified `8 |A| DpiBound √(δ₀ / (zMax - zMin)) ‖v‖ √N γ^{κ N / 2}` bound when
`δ_Π γ^{κ N / 2} ≤ 1 / 2`. -/
theorem probMeasureGradError_tsum_le_of_half {zMin zMax cMin cMax γ δ₀ DpiBound κ normV : ℝ}
    {N cardA : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hc : cMin ≤ cMax)
    (hδ₀ : 0 ≤ δ₀) (hDpi : 0 ≤ DpiBound) (hV : 0 ≤ normV)
    {w : ℕ → ℝ} (hw0 : ∀ h, 0 ≤ w h) (hw1 : ∀ h, w h ≤ 1)
    {k : ℕ → ℕ} (hk : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp zMin zMax cMin cMax γ N * γ ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) :
    let dPi := projErrorAmp zMin zMax cMin cMax γ N
    ∑' h : ℕ, w h * (2 * (cardA : ℝ) * DpiBound * normV * ((dPi ^ (h + 1) - 1) / (dPi - 1)) *
        projErrorC N zMin zMax γ δ₀ (k h)) ≤
      (8 * (cardA : ℝ) * DpiBound * Real.sqrt (δ₀ / (zMax - zMin)) * normV) *
        Real.sqrt N * γ ^ (κ * (N : ℝ) / 2) := by
  intro dPi
  have hconv : dPi * γ ^ (κ * (N : ℝ) / 2) < 1 := hhalf.trans_lt (by norm_num)
  have htsum := (probMeasureGradError_tsum_le (cardA := cardA)
    hN hz hγ hc hδ₀ hDpi hV hw0 hw1 hk hconv).2
  have hdPi2 : 2 ≤ dPi := (nat_le_projErrorAmp hN hz hγ.1 hγ.2.le hc).2
  have hdPi1_pos : 0 < dPi - 1 := sub_pos.2 (by linarith)
  have _hr_nn : 0 ≤ dPi * γ ^ (κ * (N : ℝ) / 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hγ.1.le _)
  have _h1r_ge : 1 / 2 ≤ 1 - dPi * γ ^ (κ * (N : ℝ) / 2) := by linarith
  have hdiv1 : dPi / (dPi - 1) ≤ 2 := (div_le_iff₀ hdPi1_pos).2 (by linarith)
  have hdiv2 : 1 / (1 - dPi * γ ^ (κ * (N : ℝ) / 2)) ≤ 2 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hrew : (2 * Real.sqrt N * (cardA : ℝ) * DpiBound * normV / (dPi - 1)) *
      Real.sqrt (δ₀ / (zMax - zMin)) *
      (dPi * γ ^ (κ * (N : ℝ) / 2) / (1 - dPi * γ ^ (κ * (N : ℝ) / 2))) =
      (2 * Real.sqrt N * (cardA : ℝ) * DpiBound * normV * Real.sqrt (δ₀ / (zMax - zMin)) *
        γ ^ (κ * (N : ℝ) / 2)) * ((dPi / (dPi - 1)) * (1 / (1 - dPi * γ ^ (κ * (N : ℝ) / 2)))) := by
    ring
  refine htsum.trans (hrew ▸ ?_)
  have hmul : (dPi / (dPi - 1)) * (1 / (1 - dPi * γ ^ (κ * (N : ℝ) / 2))) ≤ 2 * 2 :=
    mul_le_mul hdiv1 hdiv2 (div_nonneg zero_le_one (by linarith)) (by norm_num)
  have hpref : 0 ≤ 2 * Real.sqrt N * (cardA : ℝ) * DpiBound * normV *
      Real.sqrt (δ₀ / (zMax - zMin)) * γ ^ (κ * (N : ℝ) / 2) := by
    have hpow := Real.rpow_nonneg hγ.1.le (κ * (N : ℝ) / 2); positivity
  exact (mul_le_mul_of_nonneg_left hmul hpref).trans_eq (by ring)

private lemma ae_prefixPMF_ne_zero_trajMeasure (M : FiniteMDP S A) [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (π₀ : S → PMF A) (s₀ : S) (H : ℕ) :
    ∀ᵐ ω ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀),
      MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ H
        (MDP.trajToHistory H ω) ≠ 0 := by
  let pH := MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ H
  rw [ae_iff]
  have hS : MeasurableSet {h : MDP.History S A H | pH h = 0} :=
    Set.Finite.measurableSet (Set.toFinite _)
  have heq : {ω : ℕ → S × A | ¬ pH (MDP.trajToHistory H ω) ≠ 0} =
      MDP.trajToHistory H ⁻¹' {h : MDP.History S A H | pH h = 0} := by
    ext ω; simp
  rw [heq, ← Measure.map_apply (MDP.measurable_trajToHistory H) hS,
    MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_fintype]
  exact Finset.sum_eq_zero fun h _ ↦ by
    rw [Set.indicator_apply]; split_ifs with hmem
    · exact hmem
    · rfl

/-- Almost-sure persistence of zero-cost absorbing states along `MDP.trajMeasure`:
once a trajectory visits a zero-cost absorbing state at time `t`, it remains at that same
state (hence zero-cost absorbing) for all `k ≥ t`. -/
theorem ae_absorbing_persist [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A)
    (π₀ : S → PMF A) (s₀ : S) :
    ∀ᵐ ω ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀),
      ∀ t k : ℕ, t ≤ k → IsZeroCostAbsorbingState M (ω t).1 →
        (ω k).1 = (ω t).1 ∧ IsZeroCostAbsorbingState M (ω k).1 := by
  let μT := MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂μT,
      IsZeroCostAbsorbingState M (ω t).1 → (ω (t + 1)).1 = (ω t).1 := fun t ↦ by
    filter_upwards [ae_prefixPMF_ne_zero_trajMeasure M π₀ s₀ (t + 1)] with ω hne habs
    rw [MDP.trajToHistory_succ, MDP.prefixPMF_succ] at hne
    have hmem : (MDP.trajToHistory t ω, (ω t).2, (ω (t + 1)).1) ∈
        ((MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀ t).bind fun h ↦
          (MDP.StationaryPolicy.toHistoryPolicy π₀ t h).bind fun a ↦
            (M.trans h.lastState a).map fun x' ↦ (h, a, x')).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨h, _, ha⟩ := hmem
    rw [PMF.mem_support_bind_iff] at ha
    obtain ⟨a, _, hx⟩ := ha
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨x', hx'_supp, hx'_eq⟩ := hx
    rcases Prod.mk.inj hx'_eq with ⟨rfl, hx''⟩
    rcases Prod.mk.inj hx'' with ⟨rfl, rfl⟩
    have hlast : (MDP.trajToHistory t ω).lastState = (ω t).1 := by cases t <;> rfl
    rw [hlast, PMF.mem_support_iff, ((isZeroCostAbsorbingState_iff M _).mp habs).2] at hx'_supp
    simpa [PMF.pure_apply] using hx'_supp
  filter_upwards [ae_all_iff.mpr hstep] with ω hω t k htk habs
  have heq : ∀ d : ℕ, (ω (t + d)).1 = (ω t).1 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hd : IsZeroCostAbsorbingState M (ω (t + d)).1 := ih ▸ habs
      exact (hω (t + d) hd).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  exact ⟨heq d, (heq d) ▸ habs⟩

omit [Fintype S] [Fintype A] in
private lemma catHistoryStageCost_trajToHistory (c : S → A → ℝ) :
    ∀ {t : ℕ} (ω : ℕ → S × A) {k : ℕ}, k < t →
      catHistoryStageCost c (MDP.trajToHistory t ω) k = c (ω k).1 (ω k).2
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | t + 1, ω, k, hk => by
      rw [MDP.trajToHistory_succ]
      refine (catHistoryStageCost_succ c (MDP.trajToHistory t ω) (ω t).2 (ω (t + 1)).1 k).trans ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp [hlt, catHistoryStageCost_trajToHistory c ω hlt]
      · have hlast : (MDP.trajToHistory k ω).lastState = (ω k).1 := by cases k <;> rfl
        simp [hlast]

omit [Fintype S] [Fintype A] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
private lemma measurable_of_prefix [Countable S] [Countable A] [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {β : Type*} [MeasurableSpace β] (H : ℕ) (f : (ℕ → S × A) → β)
    (hf : ∀ ω₁ ω₂ : ℕ → S × A, (∀ m ≤ H, ω₁ m = ω₂ m) → f ω₁ = f ω₂) : Measurable f := by
  let pref : (ℕ → S × A) → (Fin (H + 1) → S × A) := fun ω m ↦ ω m.1
  let ext : (Fin (H + 1) → S × A) → (ℕ → S × A) := fun p m ↦
    if hm : m < H + 1 then p ⟨m, hm⟩ else p ⟨0, Nat.zero_lt_succ H⟩
  rw [show f = (fun p ↦ f (ext p)) ∘ pref from funext fun ω ↦ hf ω (ext (pref ω)) fun m hm ↦ by
    dsimp [ext, pref]; split_ifs <;> [rfl; omega]]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun m ↦ measurable_pi_apply m.1)

private lemma measurable_sum_catProjChainVec_absorbing [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) (N : ℕ)
    (ν : ℕ → S → Fin N → ℝ) (i : Fin N) :
    Measurable fun ω ↦ ∑ t ∈ Finset.range (absorbingTime M ω + 1),
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (ν (absorbingTime M ω) (ω t).1) i := by
  intro s hs
  let g : ℕ → (ℕ → S × A) → ℝ := fun h ω ↦ ∑ t ∈ Finset.range (h + 1),
    catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t (ν h (ω t).1) i
  have hg : ∀ h : ℕ, Measurable (g h) := fun h ↦
    measurable_of_prefix h (g h) fun ω₁ ω₂ hω ↦ Finset.sum_congr rfl fun t ht ↦ by
      have htl : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [hω t htl]
      exact congrFun (catProjChainVec_congr _ _ M.gamma t _ fun m hm ↦ by
        rw [hω m (hm.le.trans htl)]) i
  rw [show (fun ω ↦ g (absorbingTime M ω) ω) ⁻¹' s =
      ⋃ n : ℕ, (absorbingTime M ⁻¹' {n} ∩ (g n) ⁻¹' s) from by ext ω; simp]
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_absorbingTime M) (measurableSet_singleton n)).inter ((hg n) hs)

private lemma abs_catGradTrunc_le [Nonempty S] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (v : Θ) (ω : ℕ → S × A)
    (H : ℕ) (i : Fin N) :
    |catGradTrunc M N π dπ θ₀ v ω H i| ≤
      2 * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) / (1 - Real.sqrt M.gamma) := by
  let C₀ : ℝ := 2 * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg zero_le_two (cramerSupNorm_nonneg _ _)
  have hsqrt_lt : Real.sqrt M.gamma < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt M.gamma_nonneg M.gamma_lt_one
  have hstep : ∀ t : ℕ, |catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2)
      M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) i| ≤ C₀ * (Real.sqrt M.gamma) ^ t :=
        fun t ↦ by
    have hsum0 := sum_catStateGradVec_eq_zero M hN hz v (hdπ (ω t).1)
    have hsum_t : ∑ j : Fin N, catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2)
        M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) j = 0 :=
      (sum_catProjChainVec hN hz _ _ _ _).trans hsum0
    have h1 := abs_le_two_mul_norm_catPartialSumVec hsum_t i
    have h2 := norm_catPartialSumVec_catProjChainVec_le hN hz
      (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma_nonneg t hsum0
    have h3 := norm_catPartialSumVec_le_cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) (ω t).1
    have hmul : Real.sqrt M.gamma ^ t *
        ‖catPartialSumVec N (catStateGradVec M N π dπ θ₀ v (ω t).1)‖ ≤
        Real.sqrt M.gamma ^ t * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (Real.sqrt_nonneg _) t)
    nlinarith
  have hgeom : ∑ t ∈ Finset.range (H + 1), (Real.sqrt M.gamma) ^ t ≤
      (1 - Real.sqrt M.gamma)⁻¹ :=
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg M.gamma) hsqrt_lt).sum_le_tsum
      (Finset.range (H + 1)) fun t _ ↦ pow_nonneg (Real.sqrt_nonneg _) t).trans_eq
      (tsum_geometric_of_lt_one (Real.sqrt_nonneg M.gamma) hsqrt_lt)
  rw [catGradTrunc_apply, div_eq_mul_inv]
  calc |∑ t ∈ Finset.range (H + 1), catProjChainVec M.zMin M.zMax N
          (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) i|
      ≤ ∑ t ∈ Finset.range (H + 1), |catProjChainVec M.zMin M.zMax N
          (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t (catStateGradVec M N π dπ θ₀ v (ω t).1) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (H + 1), C₀ * (Real.sqrt M.gamma) ^ t :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = C₀ * ∑ t ∈ Finset.range (H + 1), (Real.sqrt M.gamma) ^ t := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * (1 - Real.sqrt M.gamma)⁻¹ := mul_le_mul_of_nonneg_left hgeom hC₀_nn

private lemma integrable_catProjChainVec_coord [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) (N : ℕ)
    (π₀ : S → PMF A) (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) (i : Fin N) :
    Integrable (fun ω ↦ catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2)
        M.gamma t (ν (ω t).1) i)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy π₀) s₀) := by
  let g : MDP.History S A t → ℝ := fun h ↦
    catProjChainVec M.zMin M.zMax N (catHistoryStageCost M.cost h) M.gamma t (ν h.lastState) i
  refine (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
    (MDP.measurable_trajToHistory t).aemeasurable).1
    (by rw [MDP.map_trajMeasure_eq_prefixPMF]; exact Integrable.of_finite) |>.congr
    (ae_of_all _ fun ω ↦ ?_)
  have hlast : (MDP.trajToHistory t ω).lastState = (ω t).1 := by cases t <;> rfl
  simp only [Function.comp_apply, g, hlast]
  exact congrFun (catProjChainVec_congr _ _ M.gamma t _ fun m hm ↦
    catHistoryStageCost_trajToHistory M.cost ω hm) i

private lemma integrable_catGradTrunc_coord [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (θ₀ v : Θ) (s₀ : S) (H : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ catGradTrunc M N π dπ θ₀ v ω H i)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  simp_rw [catGradTrunc_apply]; exact integrable_finsetSum _ fun t _ ↦
    integrable_catProjChainVec_coord M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀ i

private lemma integrable_cdpgGradTrunc_coord [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) (N k : ℕ)
    (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (η₀ : S × A → Measure ℝ)
    (θ₀ v : Θ) (s₀ : S) (H : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ cdpgGradTrunc M N π dπ k η₀ θ₀ v ω H i)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  simp_rw [cdpgGradTrunc_eq_sum_range, Finset.sum_apply]
  exact integrable_finsetSum _ fun t _ ↦
    integrable_catProjChainVec_coord M N (π.policy θ₀) (cdpgStateGradVec M N π dπ k η₀ θ₀ v) t s₀ i

private lemma integrable_catGradTrunc_absorbingTime_coord [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {θ₀ : Θ} (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (v : Θ) (s₀ : S)
    (i : Fin N) :
    Integrable (fun ω ↦ catGradTrunc M N π dπ θ₀ v ω (absorbingTime M ω) i)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  have _ : Nonempty S := ⟨s₀⟩
  have hm := measurable_sum_catProjChainVec_absorbing M N (fun _ ↦ catStateGradVec M N π dπ θ₀ v) i
  simp_rw [← catGradTrunc_apply] at hm
  exact Integrable.of_bound hm.aestronglyMeasurable
    (2 * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) / (1 - Real.sqrt M.gamma))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_catGradTrunc_le M hN hz hdπ v ω (absorbingTime M ω) i)

private lemma probMeasureGradError_traj_le_of_half (M : FiniteMDP S A) {N k : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (hγ : M.gamma ∈ Ioo (0 : ℝ) 1) (hk : 1 ≤ k)
    {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {η₀ : S × A → Measure ℝ} {θ₀ : Θ}
    {δ₀ DpiBound κ : ℝ} (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (s₀ : S) (h : ℕ)
    (hκ_k : κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) (v : Θ) (ω : ℕ → S × A) (i : Fin N) :
    |catGradTrunc M N π dπ θ₀ v ω h i - cdpgGradTrunc M N π dπ k η₀ θ₀ v ω h i| ≤
      (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)) * ‖v‖) *
        Real.sqrt N * M.gamma ^ (κ * (N : ℝ) / 2) := by
  obtain ⟨a₀, _⟩ := (π.policy θ₀ s₀).support_nonempty
  have hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s₀, a₀))
  have hDpi : 0 ≤ DpiBound := (norm_nonneg (dπ s₀ a₀)).trans (hdπ_bd s₀ a₀)
  have hc : M.cMin ≤ M.cMax := let hcm := M.cost_mem_Icc s₀ a₀; hcm.1.trans hcm.2
  let k' : ℕ → ℕ := fun h' ↦ if h' = h then k else Nat.ceil (max 0 (κ * (N : ℝ) * ((h' : ℝ) + 1)))
  have hk' : ∀ h' : ℕ, κ * (N : ℝ) * ((h' : ℝ) + 1) ≤ (k' h' : ℝ) := fun h' ↦ by
    by_cases heq : h' = h
    · simp [k', heq, hκ_k]
    · simp only [k', heq, ↓reduceIte]; exact (le_max_right (0 : ℝ) _).trans (Nat.le_ceil _)
  have htsum := probMeasureGradError_tsum_le_of_half (cardA := Fintype.card A) hN hz hγ hc hδ₀
    hDpi (norm_nonneg v) (w := fun h' ↦ if h' = h then (1 : ℝ) else 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num) hk' hhalf
  dsimp only at htsum
  rw [tsum_eq_single h (fun h' hne ↦ by simp [hne])] at htsum
  simp only [↓reduceIte, one_mul, k'] at htsum
  exact (probMeasureGradError_traj_le M hN hz hγ.1 hk hη₀ hint hcram hdπ_bd v ω h i).trans htsum

private lemma integrable_cdpgGradTrunc_absorbingTime_coord [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ}
    {k : ℕ → ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (hγ : M.gamma ∈ Ioo (0 : ℝ) 1)
    (hk_pos : ∀ h : ℕ, 1 ≤ k h) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {η₀ : S × A → Measure ℝ} {θ₀ : Θ} {δ₀ DpiBound κ : ℝ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀) (s₀ : S)
    (hκ_k : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) (v : Θ) (i : Fin N) :
    Integrable (fun ω ↦ cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀ v ω
        (absorbingTime M ω) i)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  have _ : Nonempty S := ⟨s₀⟩
  have hm := measurable_sum_catProjChainVec_absorbing M N
    (fun h ↦ cdpgStateGradVec M N π dπ (k h) η₀ θ₀ v) i
  simp_rw [← Finset.sum_apply, ← cdpgGradTrunc_eq_sum_range] at hm
  let B : ℝ := 2 * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) / (1 - Real.sqrt M.gamma) +
    (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)) * ‖v‖) *
      Real.sqrt N * M.gamma ^ (κ * (N : ℝ) / 2)
  refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_le.mp (abs_catGradTrunc_le M hN hz hdπ v ω (absorbingTime M ω) i)
  have h2 := abs_le.mp (probMeasureGradError_traj_le_of_half M hN hz hγ (hk_pos (absorbingTime M ω))
    hη₀ hint hcram hdπ_bd s₀ (absorbingTime M ω) (hκ_k (absorbingTime M ω)) hhalf v ω i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Almost-sure absorbing expectation identity (`eq:gradient-eta-finite`, `root.tex:495-500`)**:
when trajectories reach a zero-cost absorbing state almost surely in finite time, the expectation
of `catGradTrunc ... ω (absorbingTime M ω) i` under `μ_traj` equals `catStateProbsGrad`. -/
theorem integral_catGradTrunc_ae_absorbing_eq [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {θ₀ : Θ} (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀) (v : Θ) (s₀ : S)
    (habs : ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1) (i : Fin N) :
    ∫ ω, catGradTrunc M N π dπ θ₀ v ω (absorbingTime M ω) i
      ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) =
      catStateProbsGrad M N π dπ θ₀ s₀ i v := by
  have _ : Nonempty S := ⟨s₀⟩
  let μT := MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀
  let B : ℝ := 2 * cramerSupNorm N (catStateGradVec M N π dπ θ₀ v) / (1 - Real.sqrt M.gamma)
  have hF_lim : ∀ᵐ ω ∂μT, Tendsto (fun H : ℕ ↦ catGradTrunc M N π dπ θ₀ v ω H i) atTop
      (𝓝 (catGradTrunc M N π dπ θ₀ v ω (absorbingTime M ω) i)) := by
    filter_upwards [habs, ae_absorbing_persist M (π.policy θ₀) s₀] with ω hω hpers
    have h_abs := isZeroCostAbsorbingState_absorbingTime hω
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨absorbingTime M ω, fun H hH ↦ ?_⟩)
    simp only [catGradTrunc_apply]
    exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hH 1)) fun t _ ht_not ↦ by
      have hle : absorbingTime M ω ≤ t := by simp only [Finset.mem_range, not_lt] at ht_not; omega
      rw [catStateGradVec_of_absorbing M hN hz (hdπ (ω t).1)
        (hpers (absorbingTime M ω) t hle h_abs).2 v, catProjChainVec_zero_vec]
      rfl
  have htend_dom := tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun H ↦ (integrable_catGradTrunc_coord M N π dπ θ₀ v s₀ H i).aestronglyMeasurable)
    (integrable_const B) (fun H ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_catGradTrunc_le M hN hz hdπ v ω H i) hF_lim
  have htend_rhs : Tendsto (fun H : ℕ ↦ ∫ ω, catGradTrunc M N π dπ θ₀ v ω H i ∂μT) atTop
      (𝓝 (catStateProbsGrad M N π dπ θ₀ s₀ i v)) := by
    have heq : (fun H : ℕ ↦ ∫ ω, catGradTrunc M N π dπ θ₀ v ω H i ∂μT) =
        fun H : ℕ ↦ ∑ t ∈ Finset.range (H + 1), catPrefixExpectationVec M N (π.policy θ₀)
          (catStateGradVec M N π dπ θ₀ v) t s₀ i := by
      ext H; simp_rw [catGradTrunc_apply]
      rw [MeasureTheory.integral_finsetSum _ fun t _ ↦
        integrable_catProjChainVec_coord M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀ i]
      exact Finset.sum_congr rfl fun t _ ↦
        (catPrefixExpectationVec_eq_integral_trajMeasure M N (π.policy θ₀)
          (catStateGradVec M N π dπ θ₀ v) t s₀ i).symm
    rw [heq]; exact (catPolicyGrad_tendsto M hN hz hdπ v s₀ i).2.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique htend_dom htend_rhs

/-- **Almost-sure absorbing `lemma:ProbMeasureGradError` (`root.tex:1168-1196`)**: compares the
exact categorical state-probability gradient `catStateProbsGrad` with the `μ_traj`-expectation of
the empirical `cdpgGradTrunc` estimator evaluated at random trajectory length `absorbingTime M ω`
and step budget `k (absorbingTime M ω)` satisfying `∀ h, 1 ≤ k h` and `∀ h, κ N (h + 1) ≤ k h`
when `δ_Π γ^{κ N / 2} ≤ 1/2`. -/
theorem probMeasureGradError_absorbing_le [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ}
    {k : ℕ → ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (hγ : M.gamma ∈ Ioo (0 : ℝ) 1)
    (hk_pos : ∀ h : ℕ, 1 ≤ k h) {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ}
    {η₀ : S × A → Measure ℝ} {θ₀ : Θ} {δ₀ DpiBound κ : ℝ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (s₀ : S) (habs : ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1)
    (hκ_k : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2)
    (v : Θ) (i : Fin N) :
    let μT := MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀
    |catStateProbsGrad M N π dπ θ₀ s₀ i v -
        ∫ ω, cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀ v ω
          (absorbingTime M ω) i ∂μT| ≤
      (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)) * ‖v‖) *
        Real.sqrt N * M.gamma ^ (κ * (N : ℝ) / 2) := by
  intro μT
  obtain ⟨a₀, _⟩ := (π.policy θ₀ s₀).support_nonempty
  have _ : Nonempty A := ⟨a₀⟩
  have hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s₀, a₀))
  have hDpi : 0 ≤ DpiBound := (norm_nonneg (dπ s₀ a₀)).trans (hdπ_bd s₀ a₀)
  have hcMinMax : M.cMin ≤ M.cMax := let hcm := M.cost_mem_Icc s₀ a₀; hcm.1.trans hcm.2
  have hi1 := integrable_catGradTrunc_absorbingTime_coord M hN hz hdπ v s₀ i
  have hi2 := integrable_cdpgGradTrunc_absorbingTime_coord M hN hz hγ hk_pos hdπ hdπ_bd hη₀ hint
    hcram s₀ hκ_k hhalf v i
  let E : ℕ → Set (ℕ → S × A) := fun h ↦
    {ω | (∃ t : ℕ, IsZeroCostAbsorbingState M (ω t).1) ∧ absorbingTime M ω = h}
  have hE_meas : ∀ h : ℕ, MeasurableSet (E h) := fun h ↦ by
    rw [show E h = (⋃ t : ℕ, {ω : ℕ → S × A | IsZeroCostAbsorbingState M (ω t).1}) ∩
        absorbingTime M ⁻¹' {h} from by ext ω; simp [E]]
    exact (MeasurableSet.iUnion (measurableSet_absorbing_at M)).inter
      ((measurable_absorbingTime M) (measurableSet_singleton h))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun h₁ h₂ hne ↦
    Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne (hω₁.2.symm.trans hω₂.2)
  let diff : (ℕ → S × A) → ℝ := fun ω ↦
    catGradTrunc M N π dπ θ₀ v ω (absorbingTime M ω) i -
      cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀ v ω (absorbingTime M ω) i
  have hae_union : ∀ᵐ ω ∂μT, ω ∈ ⋃ h : ℕ, E h :=
    habs.mono fun ω hω ↦ Set.mem_iUnion.2 ⟨absorbingTime M ω, hω, rfl⟩
  have hset_eq : ∫ ω, diff ω ∂μT = ∑' h : ℕ, ∫ ω in E h, diff ω ∂μT := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae_union]
    exact MeasureTheory.integral_iUnion hE_meas hE_disj (hi1.sub hi2).integrableOn
  let dPi := projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N
  let termBound : ℕ → ℝ := fun h ↦ μT.real (E h) * (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
    ((dPi ^ (h + 1) - 1) / (dPi - 1)) * projErrorC N M.zMin M.zMax M.gamma δ₀ (k h))
  have hterm_le : ∀ h : ℕ, |∫ ω in E h, diff ω ∂μT| ≤ termBound h := fun h ↦ by
    have hcongr : ∫ ω in E h, diff ω ∂μT =
        ∫ ω in E h, (catGradTrunc M N π dπ θ₀ v ω h i -
          cdpgGradTrunc M N π dπ (k h) η₀ θ₀ v ω h i) ∂μT :=
      setIntegral_congr_fun (hE_meas h) fun ω hω ↦ by dsimp only [diff]; rw [hω.2]
    have hsub : Integrable (fun ω ↦ catGradTrunc M N π dπ θ₀ v ω h i -
        cdpgGradTrunc M N π dπ (k h) η₀ θ₀ v ω h i) μT :=
      (integrable_catGradTrunc_coord M N π dπ θ₀ v s₀ h i).sub
        (integrable_cdpgGradTrunc_coord M N (k h) π dπ η₀ θ₀ v s₀ h i)
    rw [hcongr]
    calc |∫ ω in E h, (catGradTrunc M N π dπ θ₀ v ω h i -
            cdpgGradTrunc M N π dπ (k h) η₀ θ₀ v ω h i) ∂μT|
        = ‖∫ ω in E h, (catGradTrunc M N π dπ θ₀ v ω h i -
            cdpgGradTrunc M N π dπ (k h) η₀ θ₀ v ω h i) ∂μT‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω in E h, ‖catGradTrunc M N π dπ θ₀ v ω h i -
            cdpgGradTrunc M N π dπ (k h) η₀ θ₀ v ω h i‖ ∂μT := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E h, (2 * (Fintype.card A : ℝ) * DpiBound * ‖v‖ *
            ((dPi ^ (h + 1) - 1) / (dPi - 1)) * projErrorC N M.zMin M.zMax M.gamma δ₀ (k h)) ∂μT :=
          setIntegral_mono_ae hsub.norm.integrableOn (integrable_const _)
            (ae_of_all _ fun ω ↦ by
              dsimp only; rw [Real.norm_eq_abs]
              exact probMeasureGradError_traj_le M hN hz hγ.1 (hk_pos h) hη₀ hint hcram hdπ_bd
                v ω h i)
      _ = termBound h := by rw [setIntegral_const, smul_eq_mul]
  have hterm_sum : Summable termBound :=
    (probMeasureGradError_tsum_le (cardA := Fintype.card A) hN hz hγ hcMinMax hδ₀ hDpi
      (norm_nonneg v) (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) hκ_k
      (hhalf.trans_lt (by norm_num))).1
  have hnorm_sum : Summable fun h : ℕ ↦ ‖∫ ω in E h, diff ω ∂μT‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun h ↦ by rw [Real.norm_eq_abs]; exact hterm_le h) hterm_sum
  rw [← integral_catGradTrunc_ae_absorbing_eq M hN hz hdπ v s₀ habs i, ← integral_sub hi1 hi2]
  change |∫ ω, diff ω ∂μT| ≤ _; rw [hset_eq]
  calc |∑' h : ℕ, ∫ ω in E h, diff ω ∂μT|
      ≤ ∑' h : ℕ, ‖∫ ω in E h, diff ω ∂μT‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' h : ℕ, termBound h :=
        hnorm_sum.tsum_le_tsum (fun h ↦ by rw [Real.norm_eq_abs]; exact hterm_le h) hterm_sum
    _ ≤ _ := probMeasureGradError_tsum_le_of_half (cardA := Fintype.card A) hN hz hγ hcMinMax
        hδ₀ hDpi (norm_nonneg v) (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
        hκ_k hhalf

end ProbMeasureGradErrorSection

/-! ### 3. CVaR Gradient Error (`lemma:CVaR_Grad_Error`, `root.tex:1237-1257`) -/

section CVaRGradErrorSection

variable {d N : ℕ} {S A : Type u} [Fintype S] [Fintype A]

/-- Exact discrete CVaR policy gradient vector in `EuclideanSpace ℝ (Fin d)` at `θ₀`. -/
def exactCVaRGradVec (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let q := finVaR (catStateProbs M N (π.policy θ₀) s₀) (1 - α) (gridNode M.zMin M.zMax N)
  euclideanGrad (α⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ q < gridNode M.zMin M.zMax N j),
    (gridNode M.zMin M.zMax N j - q) • catStateProbsGrad M N π dπ θ₀ s₀ j)

lemma exactCVaRGradVec_def (M : FiniteMDP S A) (N : ℕ)
    (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) :
    exactCVaRGradVec M N π dπ θ₀ s₀ α =
      let q := finVaR (catStateProbs M N (π.policy θ₀) s₀) (1 - α) (gridNode M.zMin M.zMax N)
      euclideanGrad (α⁻¹ •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ q < gridNode M.zMin M.zMax N j),
          (gridNode M.zMin M.zMax N j - q) • catStateProbsGrad M N π dπ θ₀ s₀ j) := by rfl

/-- Expectation under `MDP.trajMeasure` of the CDPG CVaR policy gradient estimator
`cdpgCVaRGradVec` evaluated at random absorbing time `absorbingTime M ω` and step budget
`k (absorbingTime M ω)`. -/
def cdpgExpectedCVaRGradVec [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ → ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ ω, cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω (absorbingTime M ω)
    ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀)

lemma cdpgExpectedCVaRGradVec_def [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ → ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) :
    cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α =
      ∫ ω, cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω (absorbingTime M ω)
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  rfl

private lemma euclideanSpace_sum_apply' {d : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin d))
    (i : Fin d) : (∑ r : Fin d, f r) i = ∑ r : Fin d, f r i := by
  change ((EuclideanSpace.equiv (Fin d) ℝ) (∑ r : Fin d, f r)) i = _
  rw [map_sum, Finset.sum_apply]; rfl

private lemma cdpgCVaRGradVec_eq_euclideanGrad (M : FiniteMDP S A) (N k : ℕ)
    (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (η₀ : S × A → Measure ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) (ω : ℕ → S × A) (H : ℕ) (r : Fin d) :
    (cdpgCVaRGradVec M N π dπ k η₀ θ₀ s₀ α ω H) r =
      let p := cdpgStateEvalProbs M N (π.policy θ₀) k η₀ s₀
      let q := finVaR p (1 - α) (gridNode M.zMin M.zMax N)
      α⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ q < gridNode M.zMin M.zMax N j),
        (gridNode M.zMin M.zMax N j - q) *
          cdpgGradTrunc M N π dπ k η₀ θ₀ (EuclideanSpace.single r 1) ω H j := by
  have hr : (cdpgCVaRGradVec M N π dπ k η₀ θ₀ s₀ α ω H) r =
      ⟪cdpgCVaRGradVec M N π dπ k η₀ θ₀ s₀ α ω H, EuclideanSpace.single r 1⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  rw [hr, inner_cdpgCVaRGradVec_eq, cdpgCVaRGradCLM_apply]
  simp only [ParamPolicy.prob_apply]
  rw [← cdpgStateEvalProbs_def]

private lemma integrable_cdpgCVaRGradVec [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ → ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) {q₀ : ℝ}
    (hq_const : ∀ h : ℕ,
      finVaR (cdpgStateEvalProbs M N (π.policy θ₀) (k h) η₀ s₀) (1 - α)
        (gridNode M.zMin M.zMax N) = q₀)
    (hint_grad : ∀ (r : Fin d) (j : Fin N), Integrable (fun ω ↦
      cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
        (EuclideanSpace.single r 1) ω (absorbingTime M ω) j)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀)) :
    Integrable (fun ω ↦
        cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω (absorbingTime M ω))
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  have hsum : (fun ω ↦ cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω
        (absorbingTime M ω)) = fun ω ↦ ∑ r : Fin d,
        ((cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω
          (absorbingTime M ω)) r) • EuclideanSpace.single r 1 :=
    funext fun ω ↦ by
      ext r
      rw [euclideanSpace_sum_apply', Finset.sum_eq_single r
        (fun r' _ hr' ↦ by simp [EuclideanSpace.single, hr'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [EuclideanSpace.single]
  rw [hsum]; refine integrable_finsetSum _ fun r _ ↦ Integrable.smul_const ?_ _
  simp_rw [cdpgCVaRGradVec_eq_euclideanGrad, hq_const]
  refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
  exact (hint_grad r j).const_mul _

private lemma cdpgExpectedCVaRGradVec_apply [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ → ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (α : ℝ) {q₀ : ℝ}
    (hq_const : ∀ h : ℕ,
      finVaR (cdpgStateEvalProbs M N (π.policy θ₀) (k h) η₀ s₀) (1 - α)
        (gridNode M.zMin M.zMax N) = q₀)
    (hint_grad : ∀ (r : Fin d) (j : Fin N), Integrable (fun ω ↦
      cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
        (EuclideanSpace.single r 1) ω (absorbingTime M ω) j)
      (MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀))
    (r : Fin d) :
    (cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α) r =
      α⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ q₀ < gridNode M.zMin M.zMax N j),
        (gridNode M.zMin M.zMax N j - q₀) * ∫ ω,
          cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
            (EuclideanSpace.single r 1) ω (absorbingTime M ω) j
            ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  let μT := MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀
  have hi := integrable_cdpgCVaRGradVec M N π dπ k η₀ θ₀ s₀ α hq_const hint_grad
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hi
  have h1 : (cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α) r =
      ∫ ω, (cdpgCVaRGradVec M N π dπ (k (absorbingTime M ω)) η₀ θ₀ s₀ α ω
        (absorbingTime M ω)) r ∂μT := by
    rw [cdpgExpectedCVaRGradVec_def]
    exact (hproj.symm : (EuclideanSpace.proj r) (∫ ω, _ ∂μT) = ∫ ω, (EuclideanSpace.proj r) _ ∂μT)
  rw [h1]
  simp_rw [cdpgCVaRGradVec_eq_euclideanGrad, hq_const]
  have hint_j : ∀ j : Fin N, Integrable (fun ω : ℕ → S × A ↦ (gridNode M.zMin M.zMax N j - q₀) *
      cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀ (EuclideanSpace.single r 1) ω
        (absorbingTime M ω) j) μT := fun j ↦ (hint_grad r j).const_mul _
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_j j]
  simp_rw [integral_const_mul]; rfl

/-- **`lemma:CVaR_Grad_Error` (`root.tex:1237-1257`)**: under almost-sure finite-time
absorption and `∀ h, 1 ≤ k h` with `∀ h, κ N (h + 1) ≤ k h`, preserves
`finVaR ... (1 - α) = z j₀` for every `h` and bounds
`‖exactCVaRGradVec - cdpgExpectedCVaRGradVec‖` by
`√d α⁻¹ (zMax - zMin) C_prob N^{3/2} γ^{κ N / 2}`. -/
theorem cvarGradError_norm_le [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) {k : ℕ → ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    (hγ : M.gamma ∈ Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hk_pos : ∀ h : ℕ, 1 ≤ k h)
    {π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A}
    {dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {η₀ : S × A → Measure ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {δ₀ DpiBound κ : ℝ}
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (s₀ : S) {j₀ : Fin N}
    (hj₀ : IsStrictUpperQuantileSep (catStateProbs M N (π.policy θ₀) s₀) α j₀)
    (habs : ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1)
    (hκ_quant : Real.log ((N : ℝ) * δ₀ /
        ((quantileMargin (catStateProbs M N (π.policy θ₀) s₀) (1 - α) j₀) ^ 2 *
          (M.zMax - M.zMin))) / ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_k : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) :
    (∀ h : ℕ, finVaR (cdpgStateEvalProbs M N (π.policy θ₀) (k h) η₀ s₀) (1 - α)
        (gridNode M.zMin M.zMax N) = gridNode M.zMin M.zMax N j₀) ∧
      ‖exactCVaRGradVec M N π dπ θ₀ s₀ α -
          cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α‖ ≤
        (Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
          (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
          ((N : ℝ) ^ (3 / 2 : ℝ) * M.gamma ^ (κ * (N : ℝ) / 2)) := by
  let pInf := catStateProbs M N (π.policy θ₀) s₀
  let z := gridNode M.zMin M.zMax N
  have hpInf_wt := isWeightVec_catStateProbs M hN hz (π.policy θ₀) s₀
  have hqInf : finVaR pInf (1 - α) z = z j₀ := finVaR_eq_of_isStrictAlphaQuantile
    (strictMono_gridNode hN hz) (isProbDist_iff.mpr ⟨hpInf_wt.nonneg, hpInf_wt.sum_eq_one⟩)
    ⟨sub_pos.2 hα.2, sub_lt_self 1 hα.1⟩ (isStrictUpperQuantileSep_iff.mp hj₀)
  have hqk : ∀ h : ℕ, finVaR (cdpgStateEvalProbs M N (π.policy θ₀) (k h) η₀ s₀) (1 - α) z =
      z j₀ := fun h ↦
    (alphaQuantileCorollary_upperTail hN hz hγ hα (Nat.cast_nonneg h)
      (isWeightVec_cdpgStateEvalProbs_of_pos M hN hz (hk_pos h) (π.policy θ₀) hη₀ s₀) hpInf_wt hj₀
      (cramerDistSq_cdpgEvalState_le M hN hz (hk_pos h) (π.policy θ₀) hη₀ hint hcram s₀)
      hκ_quant (hκ_k h)).2.2
  refine ⟨hqk, ?_⟩
  let μT := MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀
  have hint_grad : ∀ (r : Fin d) (j : Fin N), Integrable (fun ω ↦
      cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
        (EuclideanSpace.single r 1) ω (absorbingTime M ω) j) μT := fun r j ↦
    integrable_cdpgGradTrunc_absorbingTime_coord M hN hz hγ hk_pos hdπ hdπ_bd hη₀ hint hcram s₀
      hκ_k hhalf (EuclideanSpace.single r 1) j
  let C_prob : ℝ := 8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin))
  let Ldiff : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    innerSL ℝ (exactCVaRGradVec M N π dπ θ₀ s₀ α -
      cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α)
  have heq_grad : exactCVaRGradVec M N π dπ θ₀ s₀ α -
      cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α = euclideanGrad Ldiff := by
    ext r; rw [euclideanGrad_apply]; dsimp only [Ldiff]
    rw [innerSL_apply_apply, PiLp.inner_apply]; simp [RCLike.inner_apply]
  let errP := C_prob * Real.sqrt N * M.gamma ^ (κ * (N : ℝ) / 2)
  obtain ⟨a₀, _⟩ := (π.policy θ₀ s₀).support_nonempty
  have _ : Nonempty A := ⟨a₀⟩
  have _hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s₀, a₀))
  have hDpi : 0 ≤ DpiBound := (norm_nonneg (dπ s₀ a₀)).trans (hdπ_bd s₀ a₀)
  have herrP_nn : 0 ≤ errP := by
    have hp := Real.rpow_nonneg hγ.1.le (κ * (N : ℝ) / 2); positivity
  have hcoord : ∀ r : Fin d, |Ldiff (EuclideanSpace.single r 1)| ≤
      α⁻¹ * (N : ℝ) * (M.zMax - M.zMin) * errP := fun r ↦ by
    have hL : Ldiff (EuclideanSpace.single r 1) = exactCVaRGradVec M N π dπ θ₀ s₀ α r -
        (cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α) r := by
      dsimp only [Ldiff]; rw [innerSL_apply_apply, PiLp.inner_apply]; simp [RCLike.inner_apply]
    rw [hL, exactCVaRGradVec_def, euclideanGrad_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, cdpgExpectedCVaRGradVec_apply M N π dπ k η₀ θ₀ s₀ α hqk hint_grad r]
    dsimp only; rw [← show z = gridNode M.zMin M.zMax N from rfl,
      ← show pInf = catStateProbs M N (π.policy θ₀) s₀ from rfl, hqInf]
    simp_rw [smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hα.1), ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin N, |(z j - z j₀) * catStateProbsGrad M N π dπ θ₀ s₀ j
          (EuclideanSpace.single r 1) - (z j - z j₀) * ∫ ω, cdpgGradTrunc M N π dπ
          (k (absorbingTime M ω)) η₀ θ₀ (EuclideanSpace.single r 1) ω
          (absorbingTime M ω) j ∂μT| ≤ (M.zMax - M.zMin) * errP := fun j ↦ by
      rw [← mul_sub, abs_mul]
      have hz_diff : |z j - z j₀| ≤ M.zMax - M.zMin := by
        have hj := gridNode_mem_Icc hN hz.le j; have hj0 := gridNode_mem_Icc hN hz.le j₀
        exact abs_le.2 ⟨by linarith [hj.1, hj0.2], by linarith [hj.2, hj0.1]⟩
      have hpr : |catStateProbsGrad M N π dπ θ₀ s₀ j (EuclideanSpace.single r 1) -
          ∫ ω, cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
            (EuclideanSpace.single r 1) ω (absorbingTime M ω) j ∂μT| ≤ errP :=
        (probMeasureGradError_absorbing_le M hN hz hγ hk_pos hdπ hdπ_bd hη₀ hint hcram s₀
          habs hκ_k hhalf (EuclideanSpace.single r 1) j).trans_eq (by
            rw [PiLp.norm_single, norm_one, mul_one])
      exact mul_le_mul hz_diff hpr (abs_nonneg _) (sub_pos.2 hz).le
    have hcard : ((Finset.univ.filter fun j : Fin N ↦ z j₀ < z j).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have hsum_le : |∑ j ∈ Finset.univ.filter fun j : Fin N ↦ z j₀ < z j,
          ((z j - z j₀) * catStateProbsGrad M N π dπ θ₀ s₀ j (EuclideanSpace.single r 1) -
            (z j - z j₀) * ∫ ω, cdpgGradTrunc M N π dπ (k (absorbingTime M ω)) η₀ θ₀
              (EuclideanSpace.single r 1) ω (absorbingTime M ω) j ∂μT)| ≤
        (N : ℝ) * ((M.zMax - M.zMin) * errP) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (sub_pos.2 hz).le herrP_nn)))
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hα.1.le)).trans_eq (by ring)
  have hB_nn : 0 ≤ α⁻¹ * (N : ℝ) * (M.zMax - M.zMin) * errP := by
    have := hα.1.le; have := (sub_pos.2 hz).le; positivity
  rw [heq_grad]
  refine (norm_euclideanGrad_le_sqrt_mul_of_le Ldiff hB_nn hcoord).trans_eq ?_
  have hN15 : (N : ℝ) * Real.sqrt N = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add (Nat.cast_pos.2 (by omega))]; norm_num
  calc Real.sqrt d * (α⁻¹ * (N : ℝ) * (M.zMax - M.zMin) * errP)
      = (Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) * C_prob) *
          (((N : ℝ) * Real.sqrt N) * M.gamma ^ (κ * (N : ℝ) / 2)) := by dsimp only [errP]; ring
    _ = _ := by rw [hN15]

/-- Logarithmic-threshold form of `lemma:CVaR_Grad_Error` (`root.tex:1237-1257`): gives
`‖exactCVaRGradVec - cdpgExpectedCVaRGradVec‖ < ε_g`. -/
theorem cvarGradError_lt_of_kappa_gt [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) {k : ℕ → ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    (hγ : M.gamma ∈ Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hk_pos : ∀ h : ℕ, 1 ≤ k h)
    {π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A}
    {dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {η₀ : S × A → Measure ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {δ₀ DpiBound κ ε_g : ℝ} (hεg : 0 < ε_g)
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (s₀ : S) {j₀ : Fin N}
    (hj₀ : IsStrictUpperQuantileSep (catStateProbs M N (π.policy θ₀) s₀) α j₀)
    (habs : ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1)
    (hκ_grad : 2 * Real.log (max 1 ((Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
        (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
        (N : ℝ) ^ (3 / 2 : ℝ) / ε_g)) / ((N : ℝ) * Real.log (1 / M.gamma)) < κ)
    (hκ_quant : Real.log ((N : ℝ) * δ₀ /
        ((quantileMargin (catStateProbs M N (π.policy θ₀) s₀) (1 - α) j₀) ^ 2 *
          (M.zMax - M.zMin))) / ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_k : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) :
    ‖exactCVaRGradVec M N π dπ θ₀ s₀ α -
        cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α‖ < ε_g := by
  have hle := (cvarGradError_norm_le M hN hz hγ hα hk_pos hdπ hdπ_bd hη₀ hint hcram s₀ hj₀ habs
    hκ_quant hκ_k hhalf).2
  obtain ⟨a₀, _⟩ := (π.policy θ₀ s₀).support_nonempty; have _ : Nonempty A := ⟨a₀⟩
  have hDpi : 0 ≤ DpiBound := (norm_nonneg (dπ s₀ a₀)).trans (hdπ_bd s₀ a₀)
  have hA_nn : 0 ≤ (Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
      (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
      (N : ℝ) ^ (3 / 2 : ℝ) := by
    have := hα.1.le; have := (sub_pos.2 hz).le; positivity
  have hlt := mul_gamma_rpow_lt_of_kappa_gt (by omega) hγ hA_nn hεg hκ_grad
  exact hle.trans_lt (by simpa [mul_assoc] using hlt)

/-- Non-strict logarithmic-threshold form of `lemma:CVaR_Grad_Error` (`root.tex:1237-1257`): gives
`‖exactCVaRGradVec - cdpgExpectedCVaRGradVec‖ ≤ ε_g`. -/
theorem cvarGradError_le_of_kappa_le [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) {k : ℕ → ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    (hγ : M.gamma ∈ Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hk_pos : ∀ h : ℕ, 1 ≤ k h)
    {π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A}
    {dπ : S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {η₀ : S × A → Measure ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {δ₀ DpiBound κ ε_g : ℝ} (hεg : 0 < ε_g)
    (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
    (hdπ_bd : ∀ s a, ‖dπ s a‖ ≤ DpiBound) (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) x) ^ 2))
    (hcram : ∀ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ₀) sa.1 sa.2) ≤ δ₀)
    (s₀ : S) {j₀ : Fin N}
    (hj₀ : IsStrictUpperQuantileSep (catStateProbs M N (π.policy θ₀) s₀) α j₀)
    (habs : ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1)
    (hκ_grad : 2 * Real.log (max 1 ((Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
        (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
        (N : ℝ) ^ (3 / 2 : ℝ) / ε_g)) / ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_quant : Real.log ((N : ℝ) * δ₀ /
        ((quantileMargin (catStateProbs M N (π.policy θ₀) s₀) (1 - α) j₀) ^ 2 *
          (M.zMax - M.zMin))) / ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_k : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ))
    (hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2) :
    ‖exactCVaRGradVec M N π dπ θ₀ s₀ α -
        cdpgExpectedCVaRGradVec M N π dπ k η₀ θ₀ s₀ α‖ ≤ ε_g := by
  have hle := (cvarGradError_norm_le M hN hz hγ hα hk_pos hdπ hdπ_bd hη₀ hint hcram s₀ hj₀ habs
    hκ_quant hκ_k hhalf).2
  obtain ⟨a₀, _⟩ := (π.policy θ₀ s₀).support_nonempty; have _ : Nonempty A := ⟨a₀⟩
  have _hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hcram (s₀, a₀))
  have hDpi : 0 ≤ DpiBound := (norm_nonneg (dπ s₀ a₀)).trans (hdπ_bd s₀ a₀)
  have hA_nn : 0 ≤ (Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
      (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
      (N : ℝ) ^ (3 / 2 : ℝ) := by
    have := hα.1.le; have := (sub_pos.2 hz).le; positivity
  have hle_b := mul_gamma_rpow_le_of_kappa_le (by omega) hγ hA_nn hεg hκ_grad
  exact hle.trans (by simpa [mul_assoc] using hle_b)

end CVaRGradErrorSection

/-! ### 4. Main Convergence Theorem (`theorem:CDPG_Convergence`) -/

section CDPGConvergenceTheorem

private lemma kappa_quant_mono_of_le {N : ℕ} {δ₀ ε₁ ε₂ zMin zMax γ : ℝ} (hN : 0 < N)
    (hz : zMin < zMax) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 ≤ δ₀) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    Real.log ((N : ℝ) * δ₀ / (ε₂ ^ 2 * (zMax - zMin))) / ((N : ℝ) * Real.log (1 / γ)) ≤
      Real.log ((N : ℝ) * δ₀ / (ε₁ ^ 2 * (zMax - zMin))) / ((N : ℝ) * Real.log (1 / γ)) := by
  have hden : 0 < (N : ℝ) * Real.log (1 / γ) :=
    mul_pos (Nat.cast_pos.2 hN) (Real.log_pos (one_lt_one_div hγ.1 hγ.2))
  refine div_le_div_of_nonneg_right ?_ hden.le
  rcases hδ₀.eq_or_lt with rfl | hδ₀_pos
  · simp
  · refine Real.log_le_log (div_pos (mul_pos (Nat.cast_pos.2 hN) hδ₀_pos)
      (mul_pos (sq_pos_of_pos (lt_of_lt_of_le hε₁ hε)) (sub_pos.2 hz))) ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hδ₀)
      (mul_pos (sq_pos_of_pos hε₁) (sub_pos.2 hz))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε₁.le hε 2) (sub_pos.2 hz).le)

/-- **`theorem:CDPG_Convergence` (`root.tex:575-583, 1264-1287`)**: under strict
`(1 - α)`-quantile separation with margin `ε_α`, smooth second derivatives, almost-sure
finite-time absorption, stepsize `δ = β⁻¹` with `β = N α⁻¹ (zMax - zMin) CP2` (`root.tex:1053`),
`T ≥ 4 β (ρ(θ₁) - ρ*) / ε`, and trajectory-dependent oracle call budget `k h ≥ max 1 (κ N (h + 1))`
meeting the logarithmic complexity bounds, the CDPG iterates satisfy
`(T : ℝ)⁻¹ ∑_{t < T} ‖∇ρ(θ_t)‖² ≤ ε` and `∃ t < T, ‖∇ρ(θ_t)‖² ≤ ε`. -/
theorem cdpgConvergence {d N T : ℕ} {k : ℕ → ℕ} {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    (hγ : M.gamma ∈ Ioo (0 : ℝ) 1) (π : ParamPolicy (EuclideanSpace ℝ (Fin d)) S A)
    (dπ : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (ddp : EuclideanSpace ℝ (Fin d) → Fin N → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (s₀ : S) (η₀ : S × A → Measure ℝ) (α δ₀ DpiBound CP2 κ δ ε ε_α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hCP2 : 0 < CP2) (hε : 0 < ε) (hε_α : 0 < ε_α)
    (hp_deriv : ∀ θ s a, HasFDerivAt (fun θ' ↦ π.prob θ' s a) (dπ θ s a) θ)
    (hdπ_bd : ∀ θ s a, ‖dπ θ s a‖ ≤ DpiBound)
    (hddp_deriv : ∀ θ j r, HasFDerivAt (fun θ' ↦
      catStateProbsGrad M N π (dπ θ') θ' s₀ j (EuclideanSpace.single r 1)) (ddp θ j r) θ)
    (hddp_bd : ∀ θ j r, ∑ s : Fin d, |ddp θ j r (EuclideanSpace.single s 1)| ≤ CP2)
    (hsep : ∀ θ, ∃ j : Fin N, IsStrictUpperQuantileSep (catStateProbs M N (π.policy θ) s₀) α j)
    (hmargin : ∀ θ j, IsStrictUpperQuantileSep (catStateProbs M N (π.policy θ) s₀) α j →
      ε_α ≤ quantileMargin (catStateProbs M N (π.policy θ) s₀) (1 - α) j)
    (hη₀_prob : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hη₀_int : ∀ θ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N (π.policy θ) sa.1 sa.2) x) ^ 2))
    (hη₀_cram : ∀ θ sa, cramerDistSq (η₀ sa)
      (catActionReturnMeasure M N (π.policy θ) sa.1 sa.2) ≤ δ₀)
    (habs : ∀ θ, ∀ᵐ ω ∂(MDP.trajMeasure M.trans
      (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ)) s₀),
      ∃ H : ℕ, IsZeroCostAbsorbingState M (ω H).1)
    (θ₁ : EuclideanSpace ℝ (Fin d))
    (hδ : δ = ((N : ℝ) * α⁻¹ * (M.zMax - M.zMin) * CP2)⁻¹)
    (hT_pos : 0 < T)
    (hT : 4 * ((N : ℝ) * α⁻¹ * (M.zMax - M.zMin) * CP2) *
        (upperTailCVaR (catStateReturnMeasure M N (π.policy θ₁) s₀) α -
          sInf (Set.range fun θ ↦
            upperTailCVaR (catStateReturnMeasure M N (π.policy θ) s₀) α)) / ε ≤ (T : ℝ))
    (hκ_half : 2 * Real.log (max 1 (2 * projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N)) /
        ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_grad : 2 * Real.log (max 1 ((Real.sqrt d * α⁻¹ * (M.zMax - M.zMin) *
        (8 * (Fintype.card A : ℝ) * DpiBound * Real.sqrt (δ₀ / (M.zMax - M.zMin)))) *
        (N : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (ε / 2))) / ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hκ_quant : Real.log ((N : ℝ) * δ₀ / (ε_α ^ 2 * (M.zMax - M.zMin))) /
        ((N : ℝ) * Real.log (1 / M.gamma)) ≤ κ)
    (hk_pos : ∀ h : ℕ, 1 ≤ k h) (hk : ∀ h : ℕ, κ * (N : ℝ) * ((h : ℝ) + 1) ≤ (k h : ℝ)) :
    let g := cvarFinGrad (fun θ ↦ catStateProbsGrad M N π (dπ θ) θ s₀)
      (fun θ ↦ catStateProbs M N (π.policy θ) s₀) (gridNode M.zMin M.zMax N) α
    let gradEst := fun θ ↦ cdpgExpectedCVaRGradVec M N π (dπ θ) k η₀ θ s₀ α
    let θ_seq := cdpgIter δ gradEst θ₁
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖g (θ_seq t)‖ ^ 2 ≤ ε ∧
      ∃ t ∈ Finset.range T, ‖g (θ_seq t)‖ ^ 2 ≤ ε := by
  intro g gradEst θ_seq
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨a₀, _⟩ := (π.policy θ₁ s₀).support_nonempty; let _ : Nonempty A := ⟨a₀⟩
  have hδ₀ : 0 ≤ δ₀ := (cramerDistSq_nonneg _ _).trans (hη₀_cram θ₁ (s₀, a₀))
  let β : ℝ := (N : ℝ) * α⁻¹ * (M.zMax - M.zMin) * CP2
  have hβ_pos : 0 < β := mul_pos (mul_pos (mul_pos (Nat.cast_pos.2 (by omega))
    (inv_pos.2 hα.1)) (sub_pos.2 hz)) hCP2
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ ↦ finUpperTailCVaR (catStateProbs M N (π.policy θ) s₀) α (gridNode M.zMin M.zMax N)
  have hρ_eq : ∀ θ, ρ θ = upperTailCVaR (catStateReturnMeasure M N (π.policy θ) s₀) α := fun θ ↦
    finUpperTailCVaR_catStateProbs_eq_upperTailCVaR M hN hz (π.policy θ) s₀ hα
  have hsmooth : TauCeti.HasLipschitzGrad β ρ g :=
    cvar_hasLipschitzGrad_of_strictUpperQuantile hN hz hα hCP2.le
      (fun θ ↦ isWeightVec_catStateProbs M hN hz (π.policy θ) s₀)
      (fun θ j ↦ hasFDerivAt_catStateProbs M hN hz (hp_deriv θ) s₀ j) hddp_deriv hddp_bd hsep
  let ρStar := sInf (Set.range ρ)
  have hbdd : BddBelow (Set.range ρ) := ⟨M.zMin, by
    rintro _ ⟨θ, rfl⟩; rw [hρ_eq θ, upperTailCVaR_apply]
    have _ := isProbabilityMeasure_catStateReturnMeasure M N (π.policy θ) s₀
    have hae := catStateReturnMeasure_ae_mem_Icc M hN hz (π.policy θ) s₀
    have hint := integrable_id_of_ae_mem_Icc hae
    have hm : M.zMin ≤ ∫ x, x ∂catStateReturnMeasure M N (π.policy θ) s₀ := by
      have h1 := integral_mono_ae (integrable_const M.zMin) hint (hae.mono fun _ hx ↦ hx.1)
      rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    exact hm.trans (integral_le_expectedShortfall hint ⟨(sub_pos.2 hα.2).le, sub_lt_self 1 hα.1⟩)⟩
  have hρStar : ∀ u, ρStar ≤ ρ u := fun u ↦ csInf_le hbdd ⟨u, rfl⟩
  have hhalf : projErrorAmp M.zMin M.zMax M.cMin M.cMax M.gamma N *
      M.gamma ^ (κ * (N : ℝ) / 2) ≤ 1 / 2 := by
    have hcMinMax : M.cMin ≤ M.cMax := let hcm := M.cost_mem_Icc s₀ a₀; hcm.1.trans hcm.2
    have hdPi2 := (nat_le_projErrorAmp hN hz hγ.1 hγ.2.le hcMinMax).2
    exact mul_gamma_rpow_le_of_kappa_le (by omega) hγ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      (by simpa only [div_one, show ∀ x : ℝ, x / (1 / 2) = 2 * x from fun x ↦ by ring]
        using hκ_half)
  let e : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ gradEst (θ_seq t) - g (θ_seq t)
  have he : ∀ t < T, ‖e t‖ ≤ Real.sqrt (ε / 2) := fun t _ ↦ by
    obtain ⟨j_t, hj_t⟩ := hsep (θ_seq t)
    have hq_t := (kappa_quant_mono_of_le (by omega) hz hγ hδ₀ hε_α
      (hmargin (θ_seq t) j_t hj_t)).trans hκ_quant
    have hle := cvarGradError_le_of_kappa_le M hN hz hγ hα hk_pos (Real.sqrt_pos.2 (half_pos hε))
      (hp_deriv (θ_seq t)) (hdπ_bd (θ_seq t)) hη₀_prob (hη₀_int (θ_seq t)) (hη₀_cram (θ_seq t))
      s₀ hj_t (habs (θ_seq t)) hκ_grad hq_t hk hhalf
    have hg_eq : exactCVaRGradVec M N π (dπ (θ_seq t)) (θ_seq t) s₀ α = g (θ_seq t) := by
      dsimp only [g]; rw [exactCVaRGradVec_def, cvarFinGrad_apply]
    rwa [hg_eq, norm_sub_rev] at hle
  have hx : ∀ t < T, θ_seq (t + 1) = θ_seq t - δ • (g (θ_seq t) + e t) := fun t _ ↦ by
    dsimp only [θ_seq, e]; rw [cdpgIter_succ, cdpgStep_apply, add_sub_cancel]
  have havg := inexactGrad_avg_sq_norm_le hsmooth hβ_pos hδ hT_pos hρStar he hx
  have hex := inexactGrad_exists_sq_norm_le hsmooth hβ_pos hδ hT_pos hρStar he hx
  have hterm1 : 2 * β * (ρ (θ_seq 0) - ρStar) / T ≤ ε / 2 := by
    simp_rw [← hρ_eq] at hT
    have h4 := (div_le_iff₀ hε).1 (show 4 * β * (ρ (θ_seq 0) - ρStar) / ε ≤ (T : ℝ) by
      dsimp only [β, ρStar, θ_seq]; rw [cdpgIter_zero]; exact hT)
    rw [div_le_iff₀ (Nat.cast_pos.2 hT_pos)]; linarith
  have hterm2 : (Real.sqrt (ε / 2)) ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  refine ⟨havg.trans (by linarith), ?_⟩
  obtain ⟨t, ht, hgt⟩ := hex; exact ⟨t, ht, hgt.trans (by linarith)⟩

end CDPGConvergenceTheorem

end Papers.arxiv_2405_14749

end
