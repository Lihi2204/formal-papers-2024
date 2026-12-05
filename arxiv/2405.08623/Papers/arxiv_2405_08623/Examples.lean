module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.ApproximationAccuracy
public import Papers.arxiv_2405_08623.LoadBalancingModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Examples, Fleet Conservation, and Joint Non-Vacuity Witnesses

Formalization of Section 5 of Allmeier and Gast
(`arXiv:2405.08623v1`), covering:

1. **JSQ(2) Load Balancing System**: sharpened lower-tail
   Chernoff degree bound `N / 8 ≤ d^N(k)` (`1 - 1 / N` for `N ≥ 1600`), unit-interval boundedness
   `lbTildeMatrix (A ω) ∈ [0, 1]`, high-probability `O(√(log N / N))` mean-field accuracy and
   marginal probability / tail-occupancy bounds (`1 - 5 / N`), and numerical instantiation at
   `K_L = 10`, `λ_L = 1`, `μ_L = 1.1`.
2. **Heterogeneous Bike-Sharing System**: normalized asymmetric
   station graphon `bikeGraphon` (`(2 / 3) (1 - u / 2) ∈ [1 / 3, 2 / 3]`), Lipschitz rate and
   exact drift correspondences, `O(1 / N)` accuracy via Corollary 1
   (`corollary_het_approx_results`), literal fleet-constrained CTMC generator `bikeLiteralJumpRate`
   with exact fleet-capacity invariance on `{σ | ∑ l, σ_l ≤ M}`, and formal refutations of
   the unnormalized `(4 / 3)(1 - v / 2)` graphon range and negative un-clamped rates when `α < K_B`.
3. **Joint Non-Vacuity Witnesses**: non-degenerate joint witnesses on canonical graphon, flow, and
   product-Bernoulli sample carriers for `approximation_accuracy`, `corollary_het_approx_results`,
   `corollary_graphon_results`, and general `K_R = 1, K_G = 1` multi-cell parameters.

## Main declarations

- **JSQ(2) Load Balancing**: `lbTildeMatrix_mem_Icc`,
  `one_sub_div_le_measureReal_lbDiscreteDegree_ge_div_eight`,
  `lb_approximation_accuracy_highProb`, `lb_marginal_prob_highProb`,
  `lb_example_canonical_witness`.
- **Heterogeneous Bike-Sharing**: `bikePopularity`, `integral_bikePopularity_eq`, `bikeGraphon`,
  `isGraphon_bikeGraphon`, `isWeightGraphon_bikeGraphon`, `isPiecewiseLipschitzOn_bikeGraphon`,
  `bikeUniRate`, `bikePairRate`, `isPiecewiseLipschitzRates_bike`, `bike_discreteDrift_eq`,
  `bike_coeFn_graphonDrift_eq`, `bike_corollary_het_approx_results`, `bike_marginal_prob_bounds`,
  `bikeLiteralJumpRate`, `bikeLiteralJumpRate_eq_zero_of_sum_le_of_lt_sum`,
  `bikeLiteralJumpRate_eq_particleJumpRate`, `bike_literal_graphon_gt_one`,
  `bike_literal_pair_rate_neg`.
- **Joint Non-Vacuity**: `lbGraphon_corollary_graphon_results_witness`,
  `bike_corollary_het_approx_results_witness`, `general_multicell_corollary_graphon_witness`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 5.1:
  `lb_approximation_accuracy_highProb`, `lb_marginal_prob_highProb`,
  `lb_example_canonical_witness`.
- `arXiv:2405.08623v1`, Section 5.2: `bikePopularity`, `bikeGraphon`,
  `bikeUniRate`, `bikePairRate`, `bike_discreteDrift_eq`, `bike_coeFn_graphonDrift_eq`,
  `bike_corollary_het_approx_results`, `bikeLiteralJumpRate`,
  `bikeLiteralJumpRate_eq_zero_of_sum_le_of_lt_sum`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Section 5.2 (`\label{sec:bike_example}`, L742–759), the literal ratio
  `p_B(v) / ∫₀¹ p_B(ν) dν = (4 / 3)(1 - v / 2)` strictly exceeds `1` on `(0, 1 / 2)`
  (`bike_literal_graphon_gt_one`), the arrival rate at station `k` evaluates `p_B` at station `u`
  rather than `v`, the continuum drift writes `M - ∫₀¹ ∑_s x_{v,s} dv` without the `s` weight and
  `1 / N` scaling (and prints outflow sign only), and the per-station kernel factor `α - s_l`
  is negative for `s_l > α` when `α < K_B` (`bike_literal_pair_rate_neg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Shared Marginal Projection and Helper Bounds -/

private lemma abs_mean_subset_particleProb_sub_integral_le {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ)
    (G : ℝ → ℝ → ℝ) (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) (U : Finset S) :
    |(N : ℝ)⁻¹ * ∑ k : Fin N, ∑ s ∈ U,
        ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
          (fun σ ↦ configIndicator σ k s) σ₀ -
        ∫ u, ∑ s ∈ U, graphonODE rUni rPair G t (configStepL2 σ₀) s u ∂unitIocMeasure| ≤
      Real.sqrt (Fintype.card S : ℝ) *
        ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ -
          graphonODE rUni rPair G t (configStepL2 σ₀)‖ := by
  let p : Fin N → S → ℝ := fun k s ↦
    ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
      (fun σ ↦ configIndicator σ k s) σ₀
  let φ := graphonODE rUni rPair G t (configStepL2 σ₀)
  let e := expectedParticleStateL2 rUniN rPairN GN t σ₀
  have he_eq : e = stateStepL2 p := expectedParticleStateL2_eq_stateStepL2 rUniN rPairN GN t σ₀
  have hint_p (s : S) :
      (N : ℝ)⁻¹ * ∑ k : Fin N, p k s = ∫ u, e s u ∂unitIocMeasure := by
    have hcoe : (e s : ℝ → ℝ) =ᵐ[unitIocMeasure] vecStepFun (fun k ↦ p k s) := by
      rw [he_eq, stateStepL2_apply]; exact coeFn_vecStepL2 (fun k ↦ p k s)
    rw [integral_congr_ae hcoe, integral_unitIocMeasure_vecStepFun]
  have hsum_eq :
      (N : ℝ)⁻¹ * ∑ k : Fin N, ∑ s ∈ U, p k s -
          ∫ u, ∑ s ∈ U, φ s u ∂unitIocMeasure =
        ∑ s ∈ U, ∫ u, (e s u - φ s u) ∂unitIocMeasure := by
    rw [Finset.sum_comm, Finset.mul_sum,
      integral_finsetSum U fun s _ ↦ integrable_unitIocL2 (φ s), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hint_p s, ← integral_sub (integrable_unitIocL2 (e s)) (integrable_unitIocL2 (φ s))]
  have hle_sum :
      |∑ s ∈ U, ∫ u, (e s u - φ s u) ∂unitIocMeasure| ≤ ∑ s ∈ U, ‖(e - φ) s‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hsub : (fun u ↦ e s u - φ s u) =ᵐ[unitIocMeasure] fun u ↦ (e - φ) s u :=
      (Lp.coeFn_sub (e s) (φ s)).symm
    calc |∫ u, (e s u - φ s u) ∂unitIocMeasure|
        = |∫ u, (e - φ) s u ∂unitIocMeasure| := by rw [integral_congr_ae hsub]
      _ ≤ ∫ u, |(e - φ) s u| ∂unitIocMeasure := abs_integral_le_integral_abs
      _ ≤ ‖(e - φ) s‖ := integral_abs_le_norm_unitIocL2 ((e - φ) s)
  have hcs : ∑ s ∈ U, ‖(e - φ) s‖ ≤ Real.sqrt (Fintype.card S : ℝ) * ‖e - φ‖ := by
    have hsq : (∑ s ∈ U, ‖(e - φ) s‖) ^ 2 ≤
        (Real.sqrt (Fintype.card S : ℝ) * ‖e - φ‖) ^ 2 := by
      calc (∑ s ∈ U, ‖(e - φ) s‖) ^ 2
          = (∑ s ∈ U, ‖(e - φ) s‖ * (1 : ℝ)) ^ 2 := by simp_rw [mul_one]
        _ ≤ (∑ s ∈ U, ‖(e - φ) s‖ ^ 2) * (∑ _s ∈ U, (1 : ℝ) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq U (fun s ↦ ‖(e - φ) s‖) (fun _ ↦ 1)
        _ ≤ (∑ s : S, ‖(e - φ) s‖ ^ 2) * (Fintype.card S : ℝ) := by
            refine mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
              fun _ _ _ ↦ sq_nonneg _) ?_ (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_univ U
        _ = (Real.sqrt (Fintype.card S : ℝ) * ‖e - φ‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [hsum_eq]
  exact hle_sum.trans hcs

private lemma stochasticGraphSample_mem_Icc_local {G : ℝ → ℝ → ℝ} {N : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {A : Ω₀ → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω₀}
    (hSample : IsStochasticGraphSample G N A P) (ω : Ω₀) (k l : Fin N) :
    0 ≤ A ω k l ∧ A ω k l ≤ 1 := by
  rcases (isStochasticGraphSample_iff G N A P).mp hSample with ⟨hsym, _, hdiag, hbin, _, _⟩
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rcases hbin ω ⟨(k, l), hkl⟩ with h | h <;> simp [h]
  · exact hdiag ω k
  · have hkl' : A ω k l = A ω l k := (hsym ω k l).symm
    rcases hbin ω ⟨(l, k), hlk⟩ with h | h <;> simp [hkl', h]

/-! ### 2. Section 5.1 JSQ(2) Load Balancing Model: Accuracy and Numerical Witness -/

/-- Whenever `0 ≤ A k l ≤ 1` and every discrete node degree satisfies `(N : ℝ) / 8 ≤ d^N(k)`,
the degree-normalized matrix `lbTildeMatrix A` takes values in `[0, 1]`. -/
theorem lbTildeMatrix_mem_Icc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ k l, 0 ≤ A k l ∧ A k l ≤ 1)
    (hdeg : ∀ k : Fin N, (N : ℝ) / 8 ≤ lbDiscreteDegree A k) (k l : Fin N) :
    0 ≤ lbTildeMatrix A k l ∧ lbTildeMatrix A k l ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hdk_pos : (N : ℝ) / 8 ≤ lbDiscreteDegree A k := hdeg k
  have hdl_pos : (N : ℝ) / 8 ≤ lbDiscreteDegree A l := hdeg l
  have hdk_ne : lbDiscreteDegree A k ≠ 0 := by linarith
  have hdl_ne : lbDiscreteDegree A l ≠ 0 := by linarith
  have hterm_k : (N : ℝ) / 16 * (A k l / lbDiscreteDegree A k) ≤ 1 / 2 := by
    have hdiv : A k l / lbDiscreteDegree A k ≤ 8 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      nlinarith [(hA k l).2, hdk_pos]
    calc (N : ℝ) / 16 * (A k l / lbDiscreteDegree A k)
        ≤ (N : ℝ) / 16 * (8 / (N : ℝ)) := by gcongr
      _ = 1 / 2 := by field_simp [hNpos.ne']; norm_num
  have hterm_l : (N : ℝ) / 16 * (A k l / lbDiscreteDegree A l) ≤ 1 / 2 := by
    have hdiv : A k l / lbDiscreteDegree A l ≤ 8 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      nlinarith [(hA k l).2, hdl_pos]
    calc (N : ℝ) / 16 * (A k l / lbDiscreteDegree A l)
        ≤ (N : ℝ) / 16 * (8 / (N : ℝ)) := by gcongr
      _ = 1 / 2 := by field_simp [hNpos.ne']; norm_num
  have hnn_k : 0 ≤ (N : ℝ) / 16 * (A k l / lbDiscreteDegree A k) :=
    mul_nonneg (by positivity) (div_nonneg (hA k l).1 (by linarith))
  have hnn_l : 0 ≤ (N : ℝ) / 16 * (A k l / lbDiscreteDegree A l) :=
    mul_nonneg (by positivity) (div_nonneg (hA k l).1 (by linarith))
  rw [lbTildeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hdk_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hdl_ne]
  exact ⟨add_nonneg hnn_k hnn_l, by linarith⟩

private def lbRowEdgeIdx {N : ℕ} (k l : Fin N) (hlk : l ≠ k) : UpperTriIdx N :=
  if h : k < l then ⟨(k, l), h⟩ else ⟨(l, k), lt_of_le_of_ne (not_lt.mp h) hlk⟩

private lemma lbRowEdgeIdx_injective {N : ℕ} (k : Fin N) :
    ∀ l₁ (hl₁ : l₁ ∈ Finset.univ.erase k) l₂ (hl₂ : l₂ ∈ Finset.univ.erase k),
      lbRowEdgeIdx k l₁ (Finset.ne_of_mem_erase hl₁) =
        lbRowEdgeIdx k l₂ (Finset.ne_of_mem_erase hl₂) → l₁ = l₂ := by
  intro l₁ hl₁ l₂ hl₂ heq
  have h1 : l₁ ≠ k := Finset.ne_of_mem_erase hl₁
  have h2 : l₂ ≠ k := Finset.ne_of_mem_erase hl₂
  dsimp [lbRowEdgeIdx] at heq
  split_ifs at heq with hk1 hk2 hk2
  · exact congrArg (fun p : UpperTriIdx N ↦ p.1.2) heq
  · exfalso; exact h2 (congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq).symm
  · exfalso; exact h1 (congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq)
  · exact congrArg (fun p : UpperTriIdx N ↦ p.1.1) heq

/-- Sharpened multiplicative Chernoff lower-tail bound for discrete JSQ(2) degrees: for
`1600 ≤ N`, with probability at least `1 - 1 / N`, every node satisfies
`(N : ℝ) / 8 ≤ lbDiscreteDegree (A ω) k`. -/
theorem one_sub_div_le_measureReal_lbDiscreteDegree_ge_div_eight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 1600 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hSample : IsLooplessStochasticGraphSample lbGraphon N A P) :
    1 - 1 / (N : ℝ) ≤ P.real {ω | ∀ k : Fin N, (N : ℝ) / 8 ≤ lbDiscreteDegree (A ω) k} := by
  have hNr : (1600 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rcases (isLooplessStochasticGraphSample_iff lbGraphon N A P).mp hSample with ⟨hSample_s, hDiag⟩
  rcases (isStochasticGraphSample_iff lbGraphon N A P).mp hSample_s with
    ⟨hSymm, hMeas, _, hBin, hIndep, hInt⟩
  let μk (k : Fin N) : ℝ :=
    ∑ l ∈ Finset.univ.erase k, lbGraphon (gridPoint N k) (gridPoint N l)
  have hμ_ge (k : Fin N) : 9 / 40 * (N : ℝ) ≤ μk k := by
    have herr := abs_sum_ne_lbGraphon_sub_mul_lbDegree_le (by omega : 0 < N) k
    have hd := lbDegree_ge_quarter (gridPoint_mem_Ioc k)
    have h1 : (N : ℝ) / 4 ≤ (N : ℝ) * lbDegree (gridPoint N k) := by nlinarith
    rw [abs_sub_le_iff] at herr
    change 9 / 40 * (N : ℝ) ≤ μk k
    linarith [herr.2]
  have hrow_indep (k : Fin N) :
      ProbabilityTheory.iIndepFun (fun (l : {l : Fin N // l ∈ Finset.univ.erase k}) ω ↦
        A ω k l.1) P := by
    let g : {l : Fin N // l ∈ Finset.univ.erase k} → UpperTriIdx N := fun l ↦
      lbRowEdgeIdx k l.1 (Finset.ne_of_mem_erase l.2)
    have hg_inj : Function.Injective g := fun l₁ l₂ heq ↦ Subtype.ext <|
      lbRowEdgeIdx_injective k l₁.1 l₁.2 l₂.1 l₂.2 heq
    have hpre := hIndep.precomp hg_inj
    have hfun : (fun (l : {l : Fin N // l ∈ Finset.univ.erase k}) ω ↦ A ω k l.1) =
        fun l ω ↦ A ω (g l).1.1 (g l).1.2 := by
      ext l ω; dsimp only [g, lbRowEdgeIdx]
      split_ifs
      · rfl
      · exact hSymm ω l.1 k
    rwa [hfun]
  let badDeg (k : Fin N) : Set Ω := {ω | lbDiscreteDegree (A ω) k < (N : ℝ) / 8}
  have hbad_meas (k : Fin N) : MeasurableSet (badDeg k) :=
    (Finset.measurable_sum Finset.univ fun l _ ↦ hMeas k l) measurableSet_Iio
  have hbad_prob (k : Fin N) : P.real (badDeg k) ≤ 1 / (N : ℝ) ^ 2 := by
    have hX_meas : ∀ l ∈ (Finset.univ : Finset {l : Fin N // l ∈ Finset.univ.erase k}),
        AEMeasurable (fun ω ↦ A ω k l.1) P := fun l _ ↦ (hMeas k l.1).aemeasurable
    have hX_01 : ∀ l ∈ (Finset.univ : Finset {l : Fin N // l ∈ Finset.univ.erase k}),
        ∀ᵐ ω ∂P, A ω k l.1 ∈ Set.Icc (0 : ℝ) 1 := fun l _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase l.2) with hlk | hkl
      · have hb := hBin ω ⟨(l.1, k), hlk⟩
        rw [hSymm ω l.1 k]; rcases hb with h | h <;> simp [h]
      · rcases hBin ω ⟨(k, l.1), hkl⟩ with h | h <;> simp [h]
    have hX_int_eq (l : {l : Fin N // l ∈ Finset.univ.erase k}) :
        ∫ ω, A ω k l.1 ∂P = lbGraphon (gridPoint N k) (gridPoint N l.1) := by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase l.2) with hlk | hkl
      · have heq : (fun ω ↦ A ω k l.1) = fun ω ↦ A ω l.1 k := funext fun ω ↦ hSymm ω l.1 k
        rw [heq, hInt ⟨(l.1, k), hlk⟩]
        exact isSymmKernelOnIoc_lbGraphon _ (gridPoint_mem_Ioc l.1) _ (gridPoint_mem_Ioc k)
      · exact hInt ⟨(k, l.1), hkl⟩
    have hsum_X (ω : Ω) : (∑ l : {l : Fin N // l ∈ Finset.univ.erase k}, A ω k l.1) =
        lbDiscreteDegree (A ω) k := by
      rw [lbDiscreteDegree_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hDiag ω k,
        zero_add]
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ Iff.rfl) (fun l ↦ A ω k l)).symm
    have hsum_int :
        (∑ l : {l : Fin N // l ∈ Finset.univ.erase k}, ∫ ω, A ω k l.1 ∂P) = μk k := by
      simp_rw [hX_int_eq]
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ Iff.rfl)
        (fun l ↦ lbGraphon (gridPoint N k) (gridPoint N l))).symm
    have hdn_raw := (hrow_indep k).measureReal_sum_le_one_sub_mul_le_exp
      hX_meas hX_01 (by norm_num : (0 : ℝ) ≤ 3 / 8)
    simp_rw [hsum_X, hsum_int] at hdn_raw
    have hsub : badDeg k ⊆ {ω | lbDiscreteDegree (A ω) k ≤ (1 - 3 / 8) * μk k} := fun ω hω ↦ by
      change lbDiscreteDegree (A ω) k < (N : ℝ) / 8 at hω
      change lbDiscreteDegree (A ω) k ≤ (1 - 3 / 8) * μk k
      linarith [hμ_ge k]
    have hexp_ge : (N : ℝ) ^ 2 ≤ Real.exp ((N : ℝ) / 64) := by
      have hpow := Real.pow_div_factorial_le_exp (x := (N : ℝ) / 64) (by positivity) 9
      have h9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num
      rw [h9] at hpow
      have hsq_nn : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
      have h7 : (1600 : ℝ) ^ 7 ≤ (N : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hNr 7
      have hc : (1 : ℝ) ≤ (1600 : ℝ) ^ 7 / (64 ^ 9 * 362880) := by norm_num
      have hN_pow : (N : ℝ) ^ 2 ≤ ((N : ℝ) / 64) ^ 9 / 362880 := by
        calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) ^ 2 * ((1600 : ℝ) ^ 7 / (64 ^ 9 * 362880)) :=
              mul_le_mul_of_nonneg_left hc hsq_nn
          _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 7 / (64 ^ 9 * 362880)) := by gcongr
          _ = ((N : ℝ) / 64) ^ 9 / 362880 := by ring
      exact hN_pow.trans hpow
    have hexp_le : Real.exp (-μk k * (3 / 8) ^ 2 / 2) ≤ 1 / (N : ℝ) ^ 2 := by
      have harg : (N : ℝ) / 64 ≤ μk k * (3 / 8) ^ 2 / 2 := by linarith [hμ_ge k]
      have hcalc : Real.exp (-μk k * (3 / 8) ^ 2 / 2) ≤ ((N : ℝ) ^ 2)⁻¹ :=
        calc Real.exp (-μk k * (3 / 8) ^ 2 / 2)
            ≤ Real.exp (-((N : ℝ) / 64)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp ((N : ℝ) / 64))⁻¹ := Real.exp_neg _
          _ ≤ ((N : ℝ) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hNpos) hexp_ge
      exact hcalc.trans_eq (one_div _).symm
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (hdn_raw.trans hexp_le)
  let E_bad : Set Ω := ⋃ k : Fin N, badDeg k
  have hE_meas : MeasurableSet E_bad := MeasurableSet.iUnion hbad_meas
  have hE_prob : P.real E_bad ≤ 1 / (N : ℝ) := by
    have hsum_card : (∑ _k : Fin N, 1 / (N : ℝ) ^ 2) = 1 / (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    exact (measureReal_iUnion_fintype_le badDeg).trans
      ((Finset.sum_le_sum fun k _ ↦ hbad_prob k).trans_eq hsum_card)
  have hcompl : P.real E_badᶜ = 1 - P.real E_bad := by rw [measureReal_compl hE_meas, probReal_univ]
  refine (sub_le_sub_left hE_prob 1).trans
    (hcompl.symm.trans_le <| measureReal_mono (fun ω hω k ↦ ?_) (measure_ne_top P _))
  by_contra hlt
  push Not at hlt
  exact hω (Set.mem_iUnion.mpr ⟨k, hlt⟩)

/-- **JSQ(2) High-Probability Mean-Field Accuracy**: for `1600 ≤ N`, `t ≥ 0`, `lam ≥ 0`, `mu ≥ 0`,
and any loopless stochastic graph sample `(A, P)` of `lbGraphon`, with probability at least
`1 - 5 / N` the `L²((0, 1])^(K_L + 1)` error between the JSQ(2) particle system on
`lbTildeMatrix (A ω)` and `graphonODE` on `lbTildeGraphon` is `O(1 / N + √(log N / N))`. -/
theorem lb_approximation_accuracy_highProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_L N : ℕ} (hN : 1600 ≤ N)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hSample : IsLooplessStochasticGraphSample lbGraphon N A P)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → Fin (K_L + 1)) :
    1 - 5 / (N : ℝ) ≤
      P.real {ω |
        ‖expectedParticleStateL2 (sampleUniRates (lbUniRate K_L mu) N)
              (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix (A ω)) t σ₀ -
            graphonODE (lbUniRate K_L mu) (lbPairRate K_L lam) lbTildeGraphon t
              (configStepL2 σ₀)‖ ≤
          approxLipConst (Fin (K_L + 1)) (max (16 * lam) mu) 0 t / (N : ℝ) +
            approxGraphonConst (Fin (K_L + 1)) 0 (max (16 * lam) mu) 0 t *
              ((20 * graphonPsiHighProb 0 (1 / 2) N +
                240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8)} := by
  have hR := isPiecewiseLipschitzRates_lb K_L hlam hmu
  have h1 := one_sub_div_le_measureReal_lbDiscreteDegree_ge_div_eight hN hSample
  have h2 := one_sub_four_div_le_measureReal_lbTilde_kernelL2OpNorm_le (by omega : 360 ≤ N) hSample
  rcases (isStochasticGraphSample_iff lbGraphon N A P).mp hSample.isStochasticGraphSample with
    ⟨_, hMeas, _, _, _, _⟩
  let S₁ : Set Ω := {ω | ∀ k : Fin N, (N : ℝ) / 8 ≤ lbDiscreteDegree (A ω) k}
  let S₂ : Set Ω :=
    {ω | kernelL2OpNorm (fun u v ↦
        lbTildeGraphon u v - matrixStepKernel (lbTildeMatrix (A ω)) u v) ≤
      (20 * graphonPsiHighProb 0 (1 / 2) N +
        240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8}
  have hS₁_meas : MeasurableSet S₁ := by
    rw [show S₁ = ⋂ k : Fin N, {ω | (N : ℝ) / 8 ≤ lbDiscreteDegree (A ω) k} by ext ω; simp [S₁]]
    exact MeasurableSet.iInter fun k ↦
      (Finset.measurable_sum Finset.univ fun l _ ↦ hMeas k l) measurableSet_Ici
  have hS₁c_prob : P.real S₁ᶜ ≤ 1 / (N : ℝ) := by
    rw [measureReal_compl hS₁_meas, probReal_univ]; linarith
  have hsub_union : S₂ ⊆ (S₁ ∩ S₂) ∪ S₁ᶜ := fun ω hω ↦ by
    by_cases h1ω : ω ∈ S₁
    · exact Or.inl ⟨h1ω, hω⟩
    · exact Or.inr h1ω
  have hS₁₂_prob : 1 - 5 / (N : ℝ) ≤ P.real (S₁ ∩ S₂) := by
    have hu := (measureReal_mono hsub_union (measure_ne_top P _)).trans
      (measureReal_union_le (S₁ ∩ S₂) S₁ᶜ)
    change 1 - 4 / (N : ℝ) ≤ P.real S₂ at h2
    have h45 : 4 / (N : ℝ) + 1 / (N : ℝ) = 5 / (N : ℝ) := by ring
    linarith
  refine hS₁₂_prob.trans (measureReal_mono (fun ω ⟨hω1, hω2⟩ ↦ ?_) (measure_ne_top P _))
  have hGN : ∀ k l : Fin N, 0 ≤ lbTildeMatrix (A ω) k l ∧ lbTildeMatrix (A ω) k l ≤ 1 :=
    lbTildeMatrix_mem_Icc
      (stochasticGraphSample_mem_Icc_local hSample.isStochasticGraphSample ω) hω1
  have hacc := approximation_accuracy hR isWeightGraphon_lbTildeGraphon (by omega : 0 < N) hGN ht σ₀
  have hB : 0 ≤ approxGraphonConst (Fin (K_L + 1)) 0 (max (16 * lam) mu) 0 t :=
    approxGraphonConst_nonneg (Fin (K_L + 1)) 0 (by positivity) le_rfl ht
  have hmul := mul_le_mul_of_nonneg_left hω2 hB
  simp only [Set.mem_ofPred_eq] at hmul ⊢
  linarith

/-- **JSQ(2) High-Probability Marginal & Tail-Queue Bounds**: under the hypotheses of
`lb_approximation_accuracy_highProb`, with probability at least `1 - 5 / N`, single-server
probability errors, mean-square marginal errors, and average queue-at-least-`s` tail errors
`|E[Q_s(t)] - q_s(t)|` are controlled simultaneously by the `O(√(log N / N))` envelope. -/
theorem lb_marginal_prob_highProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_L N : ℕ} (hN : 1600 ≤ N)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hSample : IsLooplessStochasticGraphSample lbGraphon N A P)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → Fin (K_L + 1)) (s_min : ℕ) :
    let eps : ℝ := approxLipConst (Fin (K_L + 1)) (max (16 * lam) mu) 0 t / (N : ℝ) +
      approxGraphonConst (Fin (K_L + 1)) 0 (max (16 * lam) mu) 0 t *
        ((20 * graphonPsiHighProb 0 (1 / 2) N +
          240 * Real.sqrt (6 * Real.log (N : ℝ) / (N : ℝ)) + 88 / (N : ℝ)) / 8)
    let tail : Finset (Fin (K_L + 1)) := Finset.univ.filter fun s' ↦ s_min ≤ s'.1
    1 - 5 / (N : ℝ) ≤
      P.real {ω |
        (∀ (k : Fin N) (s : Fin (K_L + 1)),
          |ProbabilityTheory.jumpSemigroup
                (particleJumpRate (sampleUniRates (lbUniRate K_L mu) N)
                  (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix (A ω)))
                t (fun σ ↦ configIndicator σ k s) σ₀ -
              (N : ℝ) * ∫ u in iocCell N k,
                graphonODE (lbUniRate K_L mu) (lbPairRate K_L lam) lbTildeGraphon t
                  (configStepL2 σ₀) s u ∂unitIocMeasure| ≤
            Real.sqrt (N : ℝ) * eps) ∧
        |(N : ℝ)⁻¹ * ∑ k : Fin N, ∑ s' ∈ tail,
            ProbabilityTheory.jumpSemigroup
              (particleJumpRate (sampleUniRates (lbUniRate K_L mu) N)
                (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix (A ω)))
              t (fun σ ↦ configIndicator σ k s') σ₀ -
            ∫ u, ∑ s' ∈ tail,
              graphonODE (lbUniRate K_L mu) (lbPairRate K_L lam) lbTildeGraphon t
                (configStepL2 σ₀) s' u ∂unitIocMeasure| ≤
          Real.sqrt ((K_L + 1 : ℕ) : ℝ) * eps} := by
  intro eps tail
  have hNpos : 0 < N := by omega
  refine (lb_approximation_accuracy_highProb hN hlam hmu hSample ht σ₀).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨fun k s ↦ ?_, ?_⟩
  · have hm := abs_particleProb_sub_cellAvg_le hNpos (lbUniRate K_L mu) (lbPairRate K_L lam)
      lbTildeGraphon (sampleUniRates (lbUniRate K_L mu) N)
      (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix (A ω)) t σ₀ k s
    exact hm.trans (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
  · have hq := abs_mean_subset_particleProb_sub_integral_le (lbUniRate K_L mu)
      (lbPairRate K_L lam) lbTildeGraphon (sampleUniRates (lbUniRate K_L mu) N)
      (samplePairRates (lbPairRate K_L lam) N) (lbTildeMatrix (A ω)) t σ₀ tail
    rw [Fintype.card_fin] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))

/-- Concrete canonical-product-space instantiation of the JSQ(2) parameters
(`K_L = 10`, `λ_L = 1`, `μ_L = 11 / 10`, `N = 1600`, `t = 2`) with a non-constant initial
configuration `σ₀`. -/
theorem lb_example_canonical_witness :
    let σ₀ : Fin 1600 → Fin 11 := fun k ↦ ⟨k.1 % 11, Nat.mod_lt _ (by decide)⟩
    IsLooplessStochasticGraphSample lbGraphon 1600 (canonicalGraphSampleMatrix 1600)
        (canonicalGraphSampleMeasure lbGraphon 1600) ∧
      1 - 5 / (1600 : ℝ) ≤
        (canonicalGraphSampleMeasure lbGraphon 1600).real {ω |
          ‖expectedParticleStateL2 (sampleUniRates (lbUniRate 10 (11 / 10)) 1600)
                (samplePairRates (lbPairRate 10 1) 1600)
                (lbTildeMatrix (canonicalGraphSampleMatrix 1600 ω)) 2 σ₀ -
              graphonODE (lbUniRate 10 (11 / 10)) (lbPairRate 10 1) lbTildeGraphon 2
                (configStepL2 σ₀)‖ ≤
            approxLipConst (Fin 11) (max (16 * 1) (11 / 10)) 0 2 / (1600 : ℝ) +
              approxGraphonConst (Fin 11) 0 (max (16 * 1) (11 / 10)) 0 2 *
                ((20 * graphonPsiHighProb 0 (1 / 2) 1600 +
                  240 * Real.sqrt (6 * Real.log (1600 : ℝ) / (1600 : ℝ)) +
                  88 / (1600 : ℝ)) / 8)} := by
  intro σ₀
  have hIcc := ((isWeightGraphon_def lbGraphon).mp isWeightGraphon_lbGraphon).2
  have hSample : IsLooplessStochasticGraphSample lbGraphon 1600 (canonicalGraphSampleMatrix 1600)
      (canonicalGraphSampleMeasure lbGraphon 1600) :=
    isLooplessStochasticGraphSample_canonical fun p ↦
      hIcc _ (gridPoint_mem_Ioc p.1.1) _ (gridPoint_mem_Ioc p.1.2)
  exact ⟨hSample, lb_approximation_accuracy_highProb (le_refl 1600) zero_le_one
    (by norm_num) hSample (by norm_num) σ₀⟩

/-! ### 3. Section 5.2 Heterogeneous Bike-Sharing Model -/

/-- Bike-sharing station popularity function `p_B(u) = 1 - u / 2`. -/
@[expose] def bikePopularity (u : ℝ) : ℝ := 1 - u / 2

/-- Unapplied definitional equality for `bikePopularity`. -/
theorem bikePopularity_def : bikePopularity = fun u ↦ 1 - u / 2 := rfl

/-- Pointwise evaluation of `bikePopularity`. -/
@[simp, grind =]
theorem bikePopularity_apply (u : ℝ) : bikePopularity u = 1 - u / 2 := rfl

/-- Exact unit-interval integral `∫₀¹ bikePopularity u du = 3 / 4`. -/
theorem integral_bikePopularity_eq :
    ∫ u, bikePopularity u ∂unitIocMeasure = 3 / 4 := by
  rw [← setIntegral_Ioc_eq_integral_unitIocMeasure, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 4) (bikePopularity u) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (u / 2) u := by
      convert (hasDerivAt_pow 2 u).div_const 4 using 1; ring
    exact hd1.sub hd2
  have hint : IntervalIntegrable bikePopularity volume 0 1 := by
    change IntervalIntegrable (fun u : ℝ ↦ 1 - u / 2) volume 0 1
    exact (by fun_prop : Continuous fun u : ℝ ↦ 1 - u / 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

/-- Normalized asymmetric bike-sharing graphon `G_B(u, v) = (1 / 2) * (p_B(u) / ∫₀¹ p_B) =
(2 / 3) * (1 - u / 2)` taking values in `[1 / 3, 2 / 3) ⊆ (0, 1]` on `(0, 1]²`. -/
@[expose] def bikeGraphon (u _v : ℝ) : ℝ := (2 / 3) * bikePopularity u

/-- Unapplied definitional equality for `bikeGraphon`. -/
theorem bikeGraphon_def : bikeGraphon = fun u _v ↦ (2 / 3) * bikePopularity u := rfl

/-- Pointwise evaluation of `bikeGraphon`. -/
@[simp, grind =]
theorem bikeGraphon_apply (u v : ℝ) : bikeGraphon u v = (2 / 3) * bikePopularity u := rfl

/-- `bikeGraphon` takes values in `(0, 1]` on `(0, 1]²` and thus satisfies `IsGraphon`. -/
theorem isGraphon_bikeGraphon : IsGraphon bikeGraphon := by
  rw [isGraphon_def]
  have hm : AEStronglyMeasurable (Function.uncurry bikeGraphon)
      (unitIocMeasure.prod unitIocMeasure) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ (2 / 3 : ℝ) * (1 - p.1 / 2)) := by fun_prop
    exact hc.measurable.aestronglyMeasurable
  refine ⟨hm, fun u hu v _ ↦ ?_⟩
  rw [bikeGraphon_apply, bikePopularity_apply]
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- `bikeGraphon` satisfies `IsWeightGraphon`. -/
theorem isWeightGraphon_bikeGraphon : IsWeightGraphon bikeGraphon :=
  isGraphon_bikeGraphon.isWeightGraphon

/-- `bikeGraphon` is globally `(1 / 3)`-Lipschitz on `trivialIocPartition`. -/
theorem isPiecewiseLipschitzOn_bikeGraphon :
    IsPiecewiseLipschitzOn trivialIocPartition (1 / 3) bikeGraphon := by
  rw [isPiecewiseLipschitzOn_def]
  refine ⟨by norm_num, fun _ _ u _ u' _ v _ v' _ ↦ ?_⟩
  rw [bikeGraphon_apply, bikeGraphon_apply, bikePopularity_apply, bikePopularity_apply]
  have heq : (2 / 3 : ℝ) * (1 - u / 2) - (2 / 3) * (1 - u' / 2) = -(1 / 3) * (u - u') := by ring
  rw [heq, abs_mul, show |-(1 / 3 : ℝ)| = 1 / 3 by norm_num]
  linarith [abs_nonneg (v - v')]

/-- Bike-sharing customer arrival unilateral rate `λ_B * 1_{s' + 1 = s ∧ 0 < s}` on station
occupancy states `Fin (K_B + 1)`. -/
@[expose] def bikeUniRate (K_B : ℕ) (lam : ℝ) (_u : ℝ) (s s' : Fin (K_B + 1)) : ℝ :=
  if s'.1 + 1 = s.1 ∧ 0 < s.1 then lam else 0

/-- Unapplied definitional equality for `bikeUniRate`. -/
theorem bikeUniRate_def (K_B : ℕ) (lam : ℝ) :
    bikeUniRate K_B lam = fun _ s s' ↦ if s'.1 + 1 = s.1 ∧ 0 < s.1 then lam else 0 := rfl

/-- Pointwise evaluation of `bikeUniRate`. -/
@[simp, grind =]
theorem bikeUniRate_apply (K_B : ℕ) (lam u : ℝ) (s s' : Fin (K_B + 1)) :
    bikeUniRate K_B lam u s s' = if s'.1 + 1 = s.1 ∧ 0 < s.1 then lam else 0 := rfl

/-- Rescaled bike-sharing in-transit bike arrival pairwise rate
`2 * μ_B * max (α - s_l) 0 * 1_{s + 1 = s' ∧ s < K_B}` matching `(p_B(u) / (3 / 4)) * μ_B`
when multiplied by `bikeGraphon u v`. -/
@[expose] def bikePairRate (K_B : ℕ) (mu α : ℝ) (_u _v : ℝ) (s s' sl : Fin (K_B + 1)) : ℝ :=
  if s.1 + 1 = s'.1 ∧ s.1 < K_B then 2 * mu * max (α - (sl.1 : ℝ)) 0 else 0

/-- Unapplied definitional equality for `bikePairRate`. -/
theorem bikePairRate_def (K_B : ℕ) (mu α : ℝ) :
    bikePairRate K_B mu α = fun _ _ s s' sl ↦
      if s.1 + 1 = s'.1 ∧ s.1 < K_B then 2 * mu * max (α - (sl.1 : ℝ)) 0 else 0 := rfl

/-- Pointwise evaluation of `bikePairRate`. -/
@[simp, grind =]
theorem bikePairRate_apply (K_B : ℕ) (mu α u v : ℝ) (s s' sl : Fin (K_B + 1)) :
    bikePairRate K_B mu α u v s s' sl =
      if s.1 + 1 = s'.1 ∧ s.1 < K_B then 2 * mu * max (α - (sl.1 : ℝ)) 0 else 0 := rfl

/-- Bike-sharing rates satisfy `IsPiecewiseLipschitzRates` on `trivialIocPartition` with `L_R = 0`
and `C_R = max lam (2 * mu * α)` for all `lam ≥ 0`, `mu ≥ 0`, `α ≥ 0`. -/
theorem isPiecewiseLipschitzRates_bike (K_B : ℕ) {lam mu α : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hα : 0 ≤ α) :
    IsPiecewiseLipschitzRates trivialIocPartition (max lam (2 * mu * α)) 0
      (bikeUniRate K_B lam) (bikePairRate K_B mu α) := by
  rw [isPiecewiseLipschitzRates_iff, isNonnegRates_iff]
  refine ⟨le_max_of_le_left hlam, ⟨fun s s' _ _ _ ↦ ?_, fun s s' sl _ _ _ _ _ ↦ ?_⟩,
    fun s s' u _ ↦ ?_, fun s s' sl u _ v _ ↦ ?_,
    fun s s' ↦ ⟨le_rfl, fun _ u _ u' _ ↦ by simp⟩,
    fun s s' sl ↦ ⟨le_rfl, fun _ _ u _ u' _ v _ v' _ ↦ by simp⟩⟩
  · rw [bikeUniRate_apply]; split_ifs <;> [exact hlam; exact le_rfl]
  · rw [bikePairRate_apply]; split_ifs <;> positivity
  · rw [bikeUniRate_apply]; split_ifs
    · rw [abs_of_nonneg hlam]; exact le_max_left _ _
    · rw [abs_zero]; exact le_max_of_le_left hlam
  · rw [bikePairRate_apply]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have hmax : max (α - (sl.1 : ℝ)) 0 ≤ α :=
        max_le (sub_le_self α (Nat.cast_nonneg sl.1)) hα
      exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans (le_max_right _ _)
    · rw [abs_zero]; exact le_max_of_le_left hlam

/-- Exact finite-`N` bike-sharing drift identity identifying `discreteDrift` on
`(bikeUniRate, bikePairRate, detSampleMatrix bikeGraphon N)` with the station arrival and
customer departure balance. -/
theorem bike_discreteDrift_eq {K_B N : ℕ} (hN : 0 < N) (lam mu α : ℝ)
    (X : Fin N → Fin (K_B + 1) → ℝ) (k : Fin N) (s : Fin (K_B + 1)) :
    let arrivalFactor : ℝ :=
      (bikePopularity (gridPoint N k) / (3 / 4)) * mu * (N : ℝ)⁻¹ *
        ∑ l : Fin N, ∑ sl : Fin (K_B + 1), max (α - (sl.1 : ℝ)) 0 * X l sl
    discreteDrift (sampleUniRates (bikeUniRate K_B lam) N)
        (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N) X k s =
      (if 0 < s.1 then X k ⟨s.1 - 1, by omega⟩ * arrivalFactor else 0) -
      (if s.1 < K_B then X k s * arrivalFactor else 0) +
      (if hsn : s.1 < K_B then lam * X k ⟨s.1 + 1, by omega⟩ else 0) -
      (if 0 < s.1 then lam * X k s else 0) := by
  intro arrivalFactor
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteDrift_eq_inflow_sub_outflow]
  simp_rw [discreteTransitionRate_def, sampleUniRates_apply, samplePairRates_apply]
  have hfactor (a b : Fin (K_B + 1)) (hab : a.1 + 1 = b.1 ∧ a.1 < K_B) :
      X k a * ∑ l : Fin N, ∑ sl : Fin (K_B + 1),
        bikePairRate K_B mu α (gridPoint N k) (gridPoint N l) a b sl *
          (detSampleMatrix bikeGraphon N k l / (N : ℝ)) * X l sl =
      X k a * arrivalFactor := by
    have hterm (l : Fin N) (sl : Fin (K_B + 1)) :
        bikePairRate K_B mu α (gridPoint N k) (gridPoint N l) a b sl *
          (detSampleMatrix bikeGraphon N k l / (N : ℝ)) * X l sl =
        ((bikePopularity (gridPoint N k) / (3 / 4)) * mu * (N : ℝ)⁻¹) *
          (max (α - (sl.1 : ℝ)) 0 * X l sl) := by
      rw [bikePairRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hab h, detSampleMatrix_apply,
        bikeGraphon_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  have huni_in : (∑ s' : Fin (K_B + 1), X k s' * bikeUniRate K_B lam (gridPoint N k) s' s) =
      if hsn : s.1 < K_B then lam * X k ⟨s.1 + 1, by omega⟩ else 0 := by
    by_cases hsn : s.1 < K_B
    · simp only [hsn, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
      · rw [bikeUniRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, Nat.succ_pos _⟩ h]; ring
      · intro s' _ hs'
        have hne : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext h1.symm)
        rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hsn, ↓reduceDIte]
      exact Finset.sum_eq_zero fun s' _ ↦ by
        have hne : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ by omega
        rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have huni_out : (∑ s' : Fin (K_B + 1), X k s * bikeUniRate K_B lam (gridPoint N k) s s') =
      if 0 < s.1 then lam * X k s else 0 := by
    by_cases hs0 : 0 < s.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
      · simp only [bikeUniRate_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hs0⟩ h]; ring
      · intro s' _ hs'
        have hne : ¬ (s'.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext (by dsimp; omega))
        rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      exact Finset.sum_eq_zero fun s' _ ↦ by
        have hne : ¬ (s'.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨_, h2⟩ ↦ hs0 h2
        rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have hpair_in : (∑ s' : Fin (K_B + 1), X k s' * ∑ l : Fin N, ∑ sl : Fin (K_B + 1),
        bikePairRate K_B mu α (gridPoint N k) (gridPoint N l) s' s sl *
          (detSampleMatrix bikeGraphon N k l / (N : ℝ)) * X l sl) =
      if 0 < s.1 then X k ⟨s.1 - 1, by omega⟩ * arrivalFactor else 0 := by
    by_cases hs0 : 0 < s.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
      · exact hfactor ⟨s.1 - 1, by omega⟩ s ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro s' _ hs'
        have hne : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_B) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext (by dsimp; omega))
        simp [bikePairRate_apply, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
      exact Finset.sum_eq_zero fun s' _ ↦ by
        have hne : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_B) := fun ⟨h1, _⟩ ↦ by omega
        simp [bikePairRate_apply, hne]
  have hpair_out : (∑ s' : Fin (K_B + 1), X k s * ∑ l : Fin N, ∑ sl : Fin (K_B + 1),
        bikePairRate K_B mu α (gridPoint N k) (gridPoint N l) s s' sl *
          (detSampleMatrix bikeGraphon N k l / (N : ℝ)) * X l sl) =
      if s.1 < K_B then X k s * arrivalFactor else 0 := by
    by_cases hsn : s.1 < K_B
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsn h, Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
      · exact hfactor s ⟨s.1 + 1, by omega⟩ ⟨rfl, hsn⟩
      · intro s' _ hs'
        have hne : ¬ (s.1 + 1 = s'.1 ∧ s.1 < K_B) := fun ⟨h1, _⟩ ↦ hs' (Fin.ext h1.symm)
        simp [bikePairRate_apply, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsn]
      exact Finset.sum_eq_zero fun s' _ ↦ by simp [bikePairRate_apply, hsn]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    huni_in, huni_out, hpair_in, hpair_out]; ring

/-- Almost-everywhere continuum bike-sharing drift identity identifying `graphonDrift` on
`(bikeUniRate, bikePairRate, bikeGraphon)` with the conservative inflow-minus-outflow
mean-field equation. -/
theorem bike_coeFn_graphonDrift_eq {K_B : ℕ} {lam mu α : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hα : 0 ≤ α)
    (x : GraphonStateL2 (Fin (K_B + 1))) (s : Fin (K_B + 1)) :
    let arrivalInt : ℝ :=
      ∫ v, ∑ sl : Fin (K_B + 1), max (α - (sl.1 : ℝ)) 0 * x sl v ∂unitIocMeasure
    (graphonDrift (bikeUniRate K_B lam) (bikePairRate K_B mu α) bikeGraphon x s : ℝ → ℝ)
      =ᵐ[unitIocMeasure] fun u ↦
        (if 0 < s.1 then
          x ⟨s.1 - 1, by omega⟩ u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0) -
        (if s.1 < K_B then x s u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0) +
        (if hsn : s.1 < K_B then lam * x ⟨s.1 + 1, by omega⟩ u else 0) -
        (if 0 < s.1 then lam * x s u else 0) := by
  intro arrivalInt
  have hR := (isPiecewiseLipschitzRates_bike K_B hlam hmu hα).isBoundedRates
  have hG := isWeightGraphon_bikeGraphon.isBoundedKernelOnIoc
  filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_graphonDrift hR hG x s] with u _ hdrift
  rw [hdrift]
  have huni_eq : (∑ s' : Fin (K_B + 1), continuumUniMatrix (bikeUniRate K_B lam) u s s' * x s' u) =
      (if hsn : s.1 < K_B then lam * x ⟨s.1 + 1, by omega⟩ u else 0) -
        (if 0 < s.1 then lam * x s u else 0) := by
    have hout : (∑ st ∈ Finset.univ.erase s, bikeUniRate K_B lam u s st) =
        if 0 < s.1 then lam else 0 := by
      by_cases hs0 : 0 < s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
        · simp only [bikeUniRate_apply]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hs0⟩ h]
        · intro st _ hne
          have hfalse : ¬ (st.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨h1, _⟩ ↦
            hne (Fin.ext (by dsimp only; omega))
          rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
        · exact fun hmem ↦ absurd
            (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
        exact Finset.sum_eq_zero fun st _ ↦ by
          have hfalse : ¬ (st.1 + 1 = s.1 ∧ 0 < s.1) := fun ⟨_, h2⟩ ↦ hs0 h2
          rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
    have hin_sum : (∑ s' ∈ Finset.univ.erase s, bikeUniRate K_B lam u s' s * x s' u) =
        if hsn : s.1 < K_B then lam * x ⟨s.1 + 1, by omega⟩ u else 0 := by
      by_cases hsn : s.1 < K_B
      · simp only [hsn, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
        · rw [bikeUniRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, Nat.succ_pos _⟩ h]
        · intro s' _ hne
          have hfalse : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ hne (Fin.ext h1.symm)
          rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul]
        · exact fun hmem ↦ absurd
            (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩) hmem
      · simp only [hsn, ↓reduceDIte]
        exact Finset.sum_eq_zero fun s' _ ↦ by
          have hfalse : ¬ (s.1 + 1 = s'.1 ∧ 0 < s'.1) := fun ⟨h1, _⟩ ↦ by omega
          rw [bikeUniRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), continuumUniMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hout]
    have hrest : (∑ s' ∈ Finset.univ.erase s,
          continuumUniMatrix (bikeUniRate K_B lam) u s s' * x s' u) =
        ∑ s' ∈ Finset.univ.erase s, bikeUniRate K_B lam u s' s * x s' u :=
      Finset.sum_congr rfl fun s' hs' ↦ by
        rw [continuumUniMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')]
    rw [hrest, hin_sum]; split_ifs <;> ring
  have hpair_term (a b : Fin (K_B + 1)) (hab : b.1 + 1 = a.1 ∧ b.1 < K_B) :
      x b u * ∫ v, (∑ sl : Fin (K_B + 1),
        bikePairRate K_B mu α u v b a sl * bikeGraphon u v * x sl v) ∂unitIocMeasure =
      x b u * (bikePopularity u / (3 / 4)) * mu * arrivalInt := by
    have hsum_fn : (fun v ↦ ∑ sl : Fin (K_B + 1),
          bikePairRate K_B mu α u v b a sl * bikeGraphon u v * x sl v) =
        fun v ↦ ((bikePopularity u / (3 / 4)) * mu) *
          ∑ sl : Fin (K_B + 1), max (α - (sl.1 : ℝ)) 0 * x sl v := by
      ext v
      have hterm (sl : Fin (K_B + 1)) :
          bikePairRate K_B mu α u v b a sl * bikeGraphon u v * x sl v =
          ((bikePopularity u / (3 / 4)) * mu) * (max (α - (sl.1 : ℝ)) 0 * x sl v) := by
        rw [bikePairRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hab h, bikeGraphon_apply]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum_fn, integral_const_mul]
    ring
  have hpair_eq : (∑ s' : Fin (K_B + 1), x s' u * ∫ v, (∑ sl : Fin (K_B + 1),
        continuumPairMatrix (bikePairRate K_B mu α) u v s s' sl * bikeGraphon u v * x sl v)
        ∂unitIocMeasure) =
      (if 0 < s.1 then
        x ⟨s.1 - 1, by omega⟩ u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0) -
      (if s.1 < K_B then x s u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hdiag : x s u * ∫ v, (∑ sl : Fin (K_B + 1),
          continuumPairMatrix (bikePairRate K_B mu α) u v s s sl * bikeGraphon u v * x sl v)
          ∂unitIocMeasure =
        -(if s.1 < K_B then
          x s u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0) := by
      by_cases hsn : s.1 < K_B
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsn h]
        have hneg_eq : (fun v ↦ ∑ sl : Fin (K_B + 1),
              continuumPairMatrix (bikePairRate K_B mu α) u v s s sl * bikeGraphon u v * x sl v) =
            fun v ↦ -(∑ sl : Fin (K_B + 1),
              bikePairRate K_B mu α u v s ⟨s.1 + 1, by omega⟩ sl * bikeGraphon u v * x sl v) := by
          ext v; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, neg_mul, neg_mul]
          congr 1
          rw [Finset.sum_eq_single ⟨s.1 + 1, by omega⟩]
          · intro st _ hne
            have hfalse : ¬ (s.1 + 1 = st.1 ∧ s.1 < K_B) := fun ⟨h1, _⟩ ↦ hne (Fin.ext h1.symm)
            rw [bikePairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
          · intro hmem; exfalso; apply hmem
            exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩
        rw [hneg_eq, integral_neg, mul_neg, hpair_term ⟨s.1 + 1, by omega⟩ s ⟨rfl, hsn⟩]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsn, neg_zero]
        have hzero_fn : (fun v ↦ ∑ sl : Fin (K_B + 1),
              continuumPairMatrix (bikePairRate K_B mu α) u v s s sl * bikeGraphon u v * x sl v) =
            0 := by
          ext v; refine Finset.sum_eq_zero fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hsum0 : ∑ st ∈ Finset.univ.erase s, bikePairRate K_B mu α u v s st sl = 0 :=
            Finset.sum_eq_zero fun st _ ↦ by
              rw [bikePairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsn]
          rw [hsum0, neg_zero, zero_mul, zero_mul]
        rw [hzero_fn]; simp
    have hoff : (∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_B + 1),
          continuumPairMatrix (bikePairRate K_B mu α) u v s s' sl * bikeGraphon u v * x sl v)
          ∂unitIocMeasure) =
        if 0 < s.1 then
          x ⟨s.1 - 1, by omega⟩ u * (bikePopularity u / (3 / 4)) * mu * arrivalInt else 0 := by
      have hcongr : (∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_B + 1),
            continuumPairMatrix (bikePairRate K_B mu α) u v s s' sl * bikeGraphon u v * x sl v)
            ∂unitIocMeasure) =
          ∑ s' ∈ Finset.univ.erase s, x s' u * ∫ v, (∑ sl : Fin (K_B + 1),
            bikePairRate K_B mu α u v s' s sl * bikeGraphon u v * x sl v) ∂unitIocMeasure :=
        Finset.sum_congr rfl fun s' hs' ↦ by
          congr 2; ext v; refine Finset.sum_congr rfl fun sl _ ↦ ?_
          rw [continuumPairMatrix_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')]
      rw [hcongr]
      by_cases hs0 : 0 < s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h, Finset.sum_eq_single ⟨s.1 - 1, by omega⟩]
        · exact hpair_term s ⟨s.1 - 1, by omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
        · intro s' _ hne
          have hfalse : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_B) := fun ⟨h1, _⟩ ↦ by
            apply hne; ext; dsimp only; omega
          have h0 : (fun v ↦ ∑ sl : Fin (K_B + 1),
                bikePairRate K_B mu α u v s' s sl * bikeGraphon u v * x sl v) = 0 := by
            ext v; refine Finset.sum_eq_zero fun sl _ ↦ ?_
            rw [bikePairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse,
              zero_mul, zero_mul]
          rw [h0]; simp
        · intro hmem; exact absurd
            (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), Finset.mem_univ _⟩) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
        exact Finset.sum_eq_zero fun s' _ ↦ by
          have hfalse : ¬ (s'.1 + 1 = s.1 ∧ s'.1 < K_B) := fun ⟨h1, _⟩ ↦ by omega
          have h0 : (fun v ↦ ∑ sl : Fin (K_B + 1),
                bikePairRate K_B mu α u v s' s sl * bikeGraphon u v * x sl v) = 0 := by
            ext v; exact Finset.sum_eq_zero fun sl _ ↦ by
              rw [bikePairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfalse, zero_mul,
                zero_mul]
          rw [h0]; simp
    rw [hdiag, hoff]; ring
  rw [huni_eq, hpair_eq]; ring

/-- On the state-density simplex, whenever `(K_B : ℝ) ≤ α`, the bike arrival integral factor in
`bike_coeFn_graphonDrift_eq` equals `α - ∑ sl, sl * ∫₀¹ x_{v,sl} dv`. -/
theorem bike_arrivalInt_eq_of_isStateDensityProfile {K_B : ℕ} {α : ℝ} (hK : (K_B : ℝ) ≤ α)
    {x : GraphonStateL2 (Fin (K_B + 1))} (hx : IsStateDensityProfile x) :
    ∫ v, ∑ sl : Fin (K_B + 1), max (α - (sl.1 : ℝ)) 0 * x sl v ∂unitIocMeasure =
      α - ∑ sl : Fin (K_B + 1), (sl.1 : ℝ) * ∫ v, x sl v ∂unitIocMeasure := by
  have hint_sl (sl : Fin (K_B + 1)) : Integrable (fun v ↦ (α - (sl.1 : ℝ)) * x sl v)
      unitIocMeasure := (integrable_unitIocL2 (x sl)).const_mul _
  have hmax : ∀ sl : Fin (K_B + 1), max (α - (sl.1 : ℝ)) 0 = α - (sl.1 : ℝ) := fun sl ↦ by
    refine max_eq_left (sub_nonneg.mpr ?_)
    have hle : (sl.1 : ℝ) ≤ (K_B : ℝ) := by exact_mod_cast Nat.le_of_lt_succ sl.2
    exact hle.trans hK
  simp_rw [hmax]
  rw [integral_finsetSum Finset.univ fun sl _ ↦ hint_sl sl]
  have hterm (sl : Fin (K_B + 1)) :
      ∫ v, (α - (sl.1 : ℝ)) * x sl v ∂unitIocMeasure =
        α * ∫ v, x sl v ∂unitIocMeasure - (sl.1 : ℝ) * ∫ v, x sl v ∂unitIocMeasure := by
    rw [integral_const_mul, sub_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun sl _ ↦ integrable_unitIocL2 (x sl)]
  have hx2 : ∀ᵐ v ∂unitIocMeasure, ∑ sl : Fin (K_B + 1), x sl v = 1 :=
    ((isStateDensityProfile_iff x).mp hx).2
  have hsum1 : ∫ v, (∑ sl : Fin (K_B + 1), x sl v) ∂unitIocMeasure = 1 := by
    rw [integral_congr_ae hx2, integral_const, measureReal_unitIocMeasure_univ, smul_eq_mul,
      mul_one]
  rw [hsum1, mul_one]

/-- **Heterogeneous Bike-Sharing Accuracy**: deterministic discretization on
`detSampleMatrix bikeGraphon N` achieves exact `O(1 / N)` accuracy for every `0 < N`, `t ≥ 0`,
`lam ≥ 0`, `mu ≥ 0`, and `α ≥ 0`. -/
theorem bike_corollary_het_approx_results {K_B N : ℕ} (hN : 0 < N)
    {lam mu α : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hα : 0 ≤ α)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → Fin (K_B + 1)) :
    ‖expectedParticleStateL2 (sampleUniRates (bikeUniRate K_B lam) N)
          (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N) t σ₀ -
        graphonODE (bikeUniRate K_B lam) (bikePairRate K_B mu α) bikeGraphon t
          (configStepL2 σ₀)‖ ≤
      (approxLipConst (Fin (K_B + 1)) (max lam (2 * mu * α)) 0 t +
        2 * approxGraphonConst (Fin (K_B + 1)) 0 (max lam (2 * mu * α)) 0 t * (1 / 3)) /
          (N : ℝ) :=
  corollary_het_approx_results (isPiecewiseLipschitzRates_bike K_B hlam hmu hα)
    isWeightGraphon_bikeGraphon isPiecewiseLipschitzOn_bikeGraphon hN ht σ₀

/-- **Bike-Sharing Marginal Projections**: pointwise and mean-square station occupancy probability
errors inherit exact `O(1 / √N)` and `O(1 / N)` rates. -/
theorem bike_marginal_prob_bounds {K_B N : ℕ} (hN : 0 < N)
    {lam mu α : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hα : 0 ≤ α)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → Fin (K_B + 1)) :
    let eps :=
      (approxLipConst (Fin (K_B + 1)) (max lam (2 * mu * α)) 0 t +
        2 * approxGraphonConst (Fin (K_B + 1)) 0 (max lam (2 * mu * α)) 0 t * (1 / 3)) /
          (N : ℝ)
    (∀ (k : Fin N) (s : Fin (K_B + 1)),
      |ProbabilityTheory.jumpSemigroup
            (particleJumpRate (sampleUniRates (bikeUniRate K_B lam) N)
              (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N))
            t (fun σ ↦ configIndicator σ k s) σ₀ -
          (N : ℝ) * ∫ u in iocCell N k,
            graphonODE (bikeUniRate K_B lam) (bikePairRate K_B mu α) bikeGraphon t
              (configStepL2 σ₀) s u ∂unitIocMeasure| ≤
        Real.sqrt (N : ℝ) * eps) ∧
    Real.sqrt ((N : ℝ)⁻¹ * ∑ s : Fin (K_B + 1), ∑ k : Fin N,
      (ProbabilityTheory.jumpSemigroup
          (particleJumpRate (sampleUniRates (bikeUniRate K_B lam) N)
            (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N))
          t (fun σ ↦ configIndicator σ k s) σ₀ -
        (N : ℝ) * ∫ u in iocCell N k,
          graphonODE (bikeUniRate K_B lam) (bikePairRate K_B mu α) bikeGraphon t
            (configStepL2 σ₀) s u ∂unitIocMeasure) ^ 2) ≤ eps := by
  intro eps
  have hacc := bike_corollary_het_approx_results hN hlam hmu hα ht σ₀
  refine ⟨fun k s ↦ ?_, ?_⟩
  · have h1 := abs_particleProb_sub_cellAvg_le hN (bikeUniRate K_B lam) (bikePairRate K_B mu α)
      bikeGraphon (sampleUniRates (bikeUniRate K_B lam) N)
      (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N) t σ₀ k s
    exact h1.trans (mul_le_mul_of_nonneg_left hacc (Real.sqrt_nonneg _))
  · exact (sqrt_mean_sq_particleProb_sub_cellAvg_le hN (bikeUniRate K_B lam)
      (bikePairRate K_B mu α) bikeGraphon (sampleUniRates (bikeUniRate K_B lam) N)
      (samplePairRates (bikePairRate K_B mu α) N) (detSampleMatrix bikeGraphon N) t σ₀).trans hacc

/-- Literal finite-`N` bike-sharing CTMC jump rate kernel with fixed total bike fleet `M`
(customer departure `-1` at rate `lam`, transit arrival `+1` at rate
`(p_B(k / N) / (3 / 4)) * (M - ∑ l, σ_l) * mu`). -/
@[expose] def bikeLiteralJumpRate (K_B N M : ℕ) (lam mu : ℝ)
    (σ σ' : Fin N → Fin (K_B + 1)) : ℝ :=
  ∑ k : Fin N,
    ((if hk : 0 < (σ k).1 then
      if σ' = Function.update σ k ⟨(σ k).1 - 1, by omega⟩ then lam else 0
    else 0) +
    (if hk : (σ k).1 < K_B then
      if σ' = Function.update σ k ⟨(σ k).1 + 1, by omega⟩ then
        (bikePopularity (gridPoint N k) / (3 / 4)) * ((M : ℝ) - ∑ l : Fin N, ((σ l).1 : ℝ)) * mu
      else 0
    else 0))

/-- Definitional unfolding of `bikeLiteralJumpRate`. -/
theorem bikeLiteralJumpRate_def (K_B N M : ℕ) (lam mu : ℝ)
    (σ σ' : Fin N → Fin (K_B + 1)) :
    bikeLiteralJumpRate K_B N M lam mu σ σ' =
      ∑ k : Fin N,
        ((if hk : 0 < (σ k).1 then
          if σ' = Function.update σ k ⟨(σ k).1 - 1, by omega⟩ then lam else 0
        else 0) +
        (if hk : (σ k).1 < K_B then
          if σ' = Function.update σ k ⟨(σ k).1 + 1, by omega⟩ then
            (bikePopularity (gridPoint N k) / (3 / 4)) *
              ((M : ℝ) - ∑ l : Fin N, ((σ l).1 : ℝ)) * mu
          else 0
        else 0)) := rfl

/-- On the fleet-constrained set `{σ | ∑ l, (σ l).1 ≤ M}`, `bikeLiteralJumpRate` has nonnegative
values everywhere whenever `lam ≥ 0` and `mu ≥ 0`. -/
theorem bikeLiteralJumpRate_nonneg_of_sum_le {K_B N M : ℕ} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) {σ : Fin N → Fin (K_B + 1)}
    (hfleet : ∑ l : Fin N, (σ l).1 ≤ M) (σ' : Fin N → Fin (K_B + 1)) :
    0 ≤ bikeLiteralJumpRate K_B N M lam mu σ σ' := by
  rw [bikeLiteralJumpRate_def]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · split_ifs <;> [exact hlam; exact le_rfl; exact le_rfl]
  · split_ifs
    · have hpop : 0 ≤ bikePopularity (gridPoint N k) := by
        rw [bikePopularity_apply]; linarith [(gridPoint_mem_Ioc k).2]
      have hfleet_r : (∑ l : Fin N, ((σ l).1 : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hfleet
      exact mul_nonneg (mul_nonneg (div_nonneg hpop (by norm_num)) (sub_nonneg.mpr hfleet_r)) hmu
    all_goals exact le_rfl

/-- **Fleet-capacity invariance**: starting from any configuration `σ` with `∑ l, (σ l).1 ≤ M`,
`bikeLiteralJumpRate` vanishes identically on transitions into `{σ' | M < ∑ l, (σ' l).1}`. -/
theorem bikeLiteralJumpRate_eq_zero_of_sum_le_of_lt_sum {K_B N M : ℕ} (lam mu : ℝ)
    {σ σ' : Fin N → Fin (K_B + 1)} (hfleet : ∑ l : Fin N, (σ l).1 ≤ M)
    (hgt : M < ∑ l : Fin N, (σ' l).1) :
    bikeLiteralJumpRate K_B N M lam mu σ σ' = 0 := by
  rw [bikeLiteralJumpRate_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hdn : ∀ (hk : 0 < (σ k).1),
      σ' ≠ Function.update σ k ⟨(σ k).1 - 1, by omega⟩ := fun hk heq ↦ by
    have hsum_upd : ∑ l : Fin N, (Function.update σ k ⟨(σ k).1 - 1, by omega⟩ l).1 ≤
        ∑ l : Fin N, (σ l).1 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      by_cases hlk : l = k
      · subst hlk; rw [Function.update_self]; exact Nat.sub_le _ _
      · rw [Function.update_of_ne hlk]
    rw [heq] at hgt
    exact absurd (hgt.trans_le (hsum_upd.trans hfleet)) (lt_irrefl _)
  have h1 : (if hk : 0 < (σ k).1 then
      if σ' = Function.update σ k ⟨(σ k).1 - 1, by omega⟩ then lam else 0 else 0) = 0 := by
    split_ifs with hk heq <;> [exact absurd heq (hdn hk); rfl; rfl]
  have h2 : (if hk : (σ k).1 < K_B then
      if σ' = Function.update σ k ⟨(σ k).1 + 1, by omega⟩ then
        (bikePopularity (gridPoint N k) / (3 / 4)) * ((M : ℝ) - ∑ l : Fin N, ((σ l).1 : ℝ)) * mu
      else 0 else 0) = 0 := by
    split_ifs with hk heq
    · have hsum_upd : ∑ l : Fin N, (σ' l).1 = (∑ l : Fin N, (σ l).1) + 1 := by
        rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ (fun l ↦ (σ l).1) (Finset.mem_univ k),
          Function.update_self]
        have hrest : ∑ l ∈ Finset.univ.erase k,
            (Function.update σ k ⟨(σ k).1 + 1, by omega⟩ l).1 =
            ∑ l ∈ Finset.univ.erase k, (σ l).1 := Finset.sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hrest]; dsimp only; omega
      have hMr : (M : ℝ) - ∑ l : Fin N, ((σ l).1 : ℝ) = 0 := by
        have hcast : (∑ l : Fin N, ((σ l).1 : ℝ)) = (M : ℝ) := by exact_mod_cast (by omega : _ = M)
        linarith
      rw [hMr, mul_zero, zero_mul]
    all_goals rfl
  rw [h1, h2, add_zero]

/-- Exact equivalence between `bikeLiteralJumpRate` at full fleet `M = K_B * N` (with
per-destination `1 / N` scaling `mu / N`) and `particleJumpRate` for
`(bikeUniRate K_B lam, bikePairRate K_B mu K_B, detSampleMatrix bikeGraphon N)`. -/
theorem bikeLiteralJumpRate_eq_particleJumpRate {K_B N : ℕ} (hN : 0 < N) (lam mu : ℝ)
    (σ σ' : Fin N → Fin (K_B + 1)) :
    bikeLiteralJumpRate K_B N (K_B * N) lam (mu / (N : ℝ)) σ σ' =
      particleJumpRate (sampleUniRates (bikeUniRate K_B lam) N)
        (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
        (detSampleMatrix bikeGraphon N) σ σ' := by
  have _ : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [bikeLiteralJumpRate_def, particleJumpRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpair_rate (s' : Fin (K_B + 1)) :
      discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
          (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
          (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' =
        (if s'.1 + 1 = (σ k).1 ∧ 0 < (σ k).1 then lam else 0) +
        (if (σ k).1 + 1 = s'.1 ∧ (σ k).1 < K_B then
          (bikePopularity (gridPoint N k) / (3 / 4)) *
            (((K_B * N : ℕ) : ℝ) - ∑ l : Fin N, ((σ l).1 : ℝ)) * (mu / (N : ℝ)) else 0) := by
    rw [discreteJumpIntensity_def, sampleUniRates_apply, bikeUniRate_apply]
    congr 1
    by_cases hup : (σ k).1 + 1 = s'.1 ∧ (σ k).1 < K_B
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hup h]
      have hterm (l : Fin N) (sl : Fin (K_B + 1)) :
          samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N k l (σ k) s' sl *
              (detSampleMatrix bikeGraphon N k l / (N : ℝ)) * configIndicator σ l sl =
            ((bikePopularity (gridPoint N k) / (3 / 4)) * (mu / (N : ℝ))) *
              (max ((K_B : ℝ) - (sl.1 : ℝ)) 0 * configIndicator σ l sl) := by
        rw [samplePairRates_apply, bikePairRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hup h,
          detSampleMatrix_apply, bikeGraphon_apply]
        ring
      have hinner (l : Fin N) :
          ∑ sl : Fin (K_B + 1), max ((K_B : ℝ) - (sl.1 : ℝ)) 0 * configIndicator σ l sl =
            (K_B : ℝ) - ((σ l).1 : ℝ) := by
        rw [Finset.sum_eq_single (σ l)]
        · rw [configIndicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          exact max_eq_left (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ (σ l).2))
        · intro sl _ hsl
          rw [configIndicator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hsl.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ (σ l)) hmem
      simp_rw [hterm, ← Finset.mul_sum, hinner, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hup]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun sl _ ↦ ?_
      rw [samplePairRates_apply, bikePairRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hup,
        zero_mul, zero_mul]
  have hdn_ne (hk : 0 < (σ k).1) : (⟨(σ k).1 - 1, by omega⟩ : Fin (K_B + 1)) ≠ σ k :=
    Fin.ne_of_val_ne (by dsimp only; omega)
  have hup_ne (hk : (σ k).1 < K_B) : (⟨(σ k).1 + 1, by omega⟩ : Fin (K_B + 1)) ≠ σ k :=
    Fin.ne_of_val_ne (by dsimp only; omega)
  have hdn_up_ne (hk1 : 0 < (σ k).1) (hk2 : (σ k).1 < K_B) :
      (⟨(σ k).1 - 1, by omega⟩ : Fin (K_B + 1)) ≠ ⟨(σ k).1 + 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp only; omega)
  symm
  have hsplit : (∑ s' ∈ Finset.univ.erase (σ k),
      if σ' = Function.update σ k s' then
        discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
          (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
          (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) =
      (if hk : 0 < (σ k).1 then
        if σ' = Function.update σ k ⟨(σ k).1 - 1, by omega⟩ then
          discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
            (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
            (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k)
            ⟨(σ k).1 - 1, by omega⟩ else 0 else 0) +
      (if hk : (σ k).1 < K_B then
        if σ' = Function.update σ k ⟨(σ k).1 + 1, by omega⟩ then
          discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
            (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
            (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k)
            ⟨(σ k).1 + 1, by omega⟩ else 0 else 0) := by
    have hzero_other : ∀ s' ∈ Finset.univ.erase (σ k),
        s'.1 + 1 ≠ (σ k).1 → (σ k).1 + 1 ≠ s'.1 →
        (if σ' = Function.update σ k s' then
          discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
            (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
            (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) = 0 := by
      intro s' _ h1 h2
      rw [hpair_rate s']
      simp [h1, h2]
    by_cases hk1 : 0 < (σ k).1 <;> by_cases hk2 : (σ k).1 < K_B
    · have ha1 : (⟨(σ k).1 - 1, by omega⟩ : Fin (K_B + 1)) ∈ Finset.univ.erase (σ k) :=
        Finset.mem_erase.mpr ⟨hdn_ne hk1, Finset.mem_univ _⟩
      have ha2 : (⟨(σ k).1 + 1, by omega⟩ : Fin (K_B + 1)) ∈
          (Finset.univ.erase (σ k)).erase ⟨(σ k).1 - 1, by omega⟩ :=
        Finset.mem_erase.mpr ⟨(hdn_up_ne hk1 hk2).symm,
          Finset.mem_erase.mpr ⟨hup_ne hk2, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ ha1, ← Finset.add_sum_erase _ _ ha2]
      have hrest : ∑ s' ∈ ((Finset.univ.erase (σ k)).erase ⟨(σ k).1 - 1, by omega⟩).erase
          ⟨(σ k).1 + 1, by omega⟩, (if σ' = Function.update σ k s' then
            discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
              (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
              (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) = 0 :=
        Finset.sum_eq_zero fun s' hs' ↦ hzero_other s'
          (Finset.erase_subset _ _ (Finset.erase_subset _ _ hs'))
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hs').2).1 (Fin.ext (by dsimp; omega)))
          (fun h ↦ (Finset.mem_erase.mp hs').1 (Fin.ext (by dsimp; omega)))
      simp [hk1, hk2, hrest]
    · have ha1 : (⟨(σ k).1 - 1, by omega⟩ : Fin (K_B + 1)) ∈ Finset.univ.erase (σ k) :=
        Finset.mem_erase.mpr ⟨hdn_ne hk1, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ ha1]
      have hrest : ∑ s' ∈ (Finset.univ.erase (σ k)).erase ⟨(σ k).1 - 1, by omega⟩,
          (if σ' = Function.update σ k s' then
            discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
              (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
              (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) = 0 :=
        Finset.sum_eq_zero fun s' hs' ↦ hzero_other s' (Finset.erase_subset _ _ hs')
          (fun h ↦ (Finset.mem_erase.mp hs').1 (Fin.ext (by dsimp; omega))) (fun _ ↦ by omega)
      simp [hk1, hk2, hrest]
    · have ha2 : (⟨(σ k).1 + 1, by omega⟩ : Fin (K_B + 1)) ∈ Finset.univ.erase (σ k) :=
        Finset.mem_erase.mpr ⟨hup_ne hk2, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ ha2]
      have hrest : ∑ s' ∈ (Finset.univ.erase (σ k)).erase ⟨(σ k).1 + 1, by omega⟩,
          (if σ' = Function.update σ k s' then
            discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
              (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
              (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) = 0 :=
        Finset.sum_eq_zero fun s' hs' ↦ hzero_other s' (Finset.erase_subset _ _ hs')
          (fun _ ↦ by omega)
          (fun h ↦ (Finset.mem_erase.mp hs').1 (Fin.ext (by dsimp; omega)))
      simp [hk1, hk2, hrest]
    · have hrest : ∑ s' ∈ Finset.univ.erase (σ k),
          (if σ' = Function.update σ k s' then
            discreteJumpIntensity (sampleUniRates (bikeUniRate K_B lam) N)
              (samplePairRates (bikePairRate K_B mu (K_B : ℝ)) N)
              (detSampleMatrix bikeGraphon N) (configIndicator σ) k (σ k) s' else 0) = 0 :=
        Finset.sum_eq_zero fun s' hs' ↦ hzero_other s' hs' (fun _ ↦ by omega) (fun _ ↦ by omega)
      simp [hk1, hk2, hrest]
  rw [hsplit]
  congr 1
  · split_ifs with hk heq
    · rw [hpair_rate ⟨(σ k).1 - 1, by omega⟩]
      have hd1 : (σ k).1 - 1 + 1 = (σ k).1 ∧ 0 < (σ k).1 := ⟨by omega, hk⟩
      have hd2 : ¬ ((σ k).1 + 1 = (σ k).1 - 1 ∧ (σ k).1 < K_B) := fun ⟨h, _⟩ ↦ by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd2, add_zero]
    all_goals rfl
  · split_ifs with hk heq
    · rw [hpair_rate ⟨(σ k).1 + 1, by omega⟩]
      have hu1 : ¬ ((σ k).1 + 1 + 1 = (σ k).1 ∧ 0 < (σ k).1) := fun ⟨h, _⟩ ↦ by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1,
        ite_eq_left_iff.mpr fun h ↦ absurd (⟨rfl, hk⟩ : _ ∧ (σ k).1 < K_B) h, zero_add]
    all_goals rfl

/-- Refutation of the unnormalized graphon ratio `p_B(v) / ∫₀¹ p_B`: for every `v ∈ (0, 1 / 2)`,
`1 < bikePopularity v / ∫ w, bikePopularity w`, so it fails `IsGraphon` and `IsWeightGraphon`. -/
theorem bike_literal_graphon_gt_one :
    (∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2),
      1 < bikePopularity v / ∫ w, bikePopularity w ∂unitIocMeasure) ∧
    ¬ IsWeightGraphon (fun _u v ↦ bikePopularity v / ∫ w, bikePopularity w ∂unitIocMeasure) := by
  have hgt : ∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2),
      1 < bikePopularity v / ∫ w, bikePopularity w ∂unitIocMeasure := fun v hv ↦ by
    rw [integral_bikePopularity_eq, bikePopularity_apply, one_lt_div (by norm_num)]
    linarith [hv.1, hv.2]
  refine ⟨hgt, fun hW ↦ ?_⟩
  have hmem := hW.2 1 ⟨zero_lt_one, le_rfl⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
  have h1 := hgt (1 / 4) ⟨by norm_num, by norm_num⟩
  linarith [hmem.2]

/-- Refutation of nonnegativity for un-clamped per-station pairwise rates `c * (α - s_l)` when
`α < K_B`: whenever `0 < c`, `0 < K_B`, and `α < K_B`, the un-clamped rate at `s_l = K_B` is
strictly negative and therefore fails `IsNonnegRates`. -/
theorem bike_literal_pair_rate_neg {K_B : ℕ} (hK : 0 < K_B) {c α : ℝ} (hc : 0 < c)
    (hα : α < (K_B : ℝ)) (rUni : ℝ → Fin (K_B + 1) → Fin (K_B + 1) → ℝ) :
    let rPair : ℝ → ℝ → Fin (K_B + 1) → Fin (K_B + 1) → Fin (K_B + 1) → ℝ :=
      fun _ _ s s' sl ↦ if s.1 + 1 = s'.1 ∧ s.1 < K_B then c * (α - (sl.1 : ℝ)) else 0
    rPair 1 1 ⟨0, Nat.succ_pos K_B⟩ ⟨1, by omega⟩ ⟨K_B, Nat.lt_succ_self K_B⟩ < 0 ∧
      ¬ IsNonnegRates rUni rPair := by
  intro rPair
  have hval : rPair 1 1 ⟨0, Nat.succ_pos K_B⟩ ⟨1, by omega⟩ ⟨K_B, Nat.lt_succ_self K_B⟩ < 0 := by
    dsimp only [rPair]
    split_ifs with h
    · exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hα)
    · exfalso; exact h ⟨rfl, hK⟩
  refine ⟨hval, fun hNN ↦ ?_⟩
  have hne : (⟨0, Nat.succ_pos K_B⟩ : Fin (K_B + 1)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hnonneg := ((isNonnegRates_iff rUni rPair).mp hNN).2 _ _ ⟨K_B, Nat.lt_succ_self K_B⟩ hne 1
    ⟨zero_lt_one, le_rfl⟩ 1 ⟨zero_lt_one, le_rfl⟩
  exact hval.not_ge hnonneg

/-! ### 4. Joint Non-Vacuity Witnesses for Main Accuracy Theorems -/

private lemma integrable_lbGraphon_local (u : ℝ) :
    Integrable (fun v ↦ lbGraphon u v) unitIocMeasure := by
  have hm : AEStronglyMeasurable (fun v ↦ lbGraphon u v) unitIocMeasure :=
    (by fun_prop : Continuous fun v : ℝ ↦ (1 - |u - v|) / 2).aestronglyMeasurable.congr
      (ae_of_all _ fun v ↦ (lbGraphon_apply u v).symm)
  refine Integrable.of_bound hm (1 + |u|) ?_
  filter_upwards [ae_mem_Ioc_unitIocMeasure] with v hv
  rw [lbGraphon_apply, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsub : |1 - (|u - v|)| ≤ 1 + |u - v| :=
    abs_le.mpr ⟨by linarith [abs_nonneg (u - v)], by linarith [abs_nonneg (u - v)]⟩
  have huv : |u - v| ≤ |u| + 1 :=
    (abs_sub u v).trans (add_le_add_right (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) |u|)
  linarith [abs_nonneg u]

private lemma isLargeEnoughN_lbGraphon {N : ℕ} (hN : 360 ≤ N) :
    IsLargeEnoughN trivialIocPartition (1 / 2) lbGraphon (2 / (N : ℝ)) N := by
  have hNr : (360 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_lin : Real.log (N : ℝ) ≤ (N : ℝ) / 144 + 4 := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < (N : ℝ) / 144)
    rw [Real.log_div hNpos.ne' (by norm_num)] at h
    have h144 : Real.log 144 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (Real.exp 5 : ℝ) = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [pow_lt_pow_left₀ he (by norm_num) (by norm_num : 5 ≠ 0),
        show (144 : ℝ) ≤ (2.71 : ℝ) ^ 5 by norm_num]
    linarith
  rw [isLargeEnoughN_def]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have hexp : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ hNpos (Real.exp_pos 1)]; linarith
  · rw [trivialIocPartition_minWidth]; exact (div_lt_one hNpos).mpr (by linarith)
  · have hsSup : 1 / 4 ≤ sSup ((fun u ↦ ∫ v, lbGraphon u v ∂unitIocMeasure) '' Set.Ioc 0 1) := by
      have hmem : (1 / 4 : ℝ) = ∫ v, lbGraphon 1 v ∂unitIocMeasure := by
        rw [lbDegree_eq_integral ⟨zero_lt_one, le_rfl⟩, lbDegree_apply]; norm_num
      rw [hmem]
      refine le_csSup ⟨1, ?_⟩ (Set.mem_image_of_mem _ ⟨zero_lt_one, le_rfl⟩)
      rintro _ ⟨u, hu, rfl⟩
      have hIcc := ((isWeightGraphon_def lbGraphon).mp isWeightGraphon_lbGraphon).2
      exact (integral_mono_ae (integrable_lbGraphon_local u) (integrable_const (1 : ℝ))
        (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ (hIcc u hu v hv).2)).trans_eq (by simp)
    have harg_eq : 2 * (N : ℝ) / (2 / (N : ℝ)) = (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
    have hlog2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
      rw [Real.log_pow]; push_cast; ring
    rw [harg_eq, hlog2]
    have hdiv1 : 2 * Real.log (N : ℝ) / (N : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ hNpos]; linarith
    have hdiv2 : (2 * ((0 : ℕ) : ℝ) + 3 * (1 / 2 : ℝ)) / (N : ℝ) ≤ 3 / 2 / 360 := by
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact (div_le_div_iff₀ hNpos (by norm_num)).mpr (by linarith)
    linarith
  · rw [lt_div_iff₀ hNpos]
    have hexp_ge : (N : ℝ) ^ 2 < Real.exp ((N : ℝ) / 5) := by
      have hpow := Real.pow_div_factorial_le_exp (x := (N : ℝ) / 5) (by positivity) 4
      rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hpow
      have hN4 : (N : ℝ) ^ 2 < ((N : ℝ) / 5) ^ 4 / 24 := by
        have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
        calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ < (N : ℝ) ^ 2 * (72 ^ 2 / 600) := mul_lt_mul_of_pos_left (by norm_num) hsq_pos
          _ ≤ (N : ℝ) ^ 2 * (((N : ℝ) / 5) ^ 2 / 600) := by
              gcongr; linarith
          _ = ((N : ℝ) / 5) ^ 4 / 24 := by ring
      linarith
    calc (N : ℝ) * Real.exp (-(N : ℝ) / 5) * (N : ℝ)
        = (N : ℝ) ^ 2 / Real.exp ((N : ℝ) / 5) := by
          rw [show -(N : ℝ) / 5 = -((N : ℝ) / 5) by ring, Real.exp_neg]; ring
      _ < 1 := (div_lt_one (Real.exp_pos _)).mpr hexp_ge
      _ < 2 := by norm_num

/-- Joint non-vacuity witness directly inhabiting all hypotheses of `corollary_graphon_results`
on the symmetric JSQ(2) graphon `lbGraphon`, canonical Bernoulli graph sample at `N = 360`, and
non-degenerate transition rates `(lbUniRate, lbPairRate)`
(`|S| = 11`, `λ = 1`, `μ = 1.1`, `t = 2`). -/
theorem lbGraphon_corollary_graphon_results_witness :
    let σ₀ : Fin 360 → Fin 11 := fun k ↦ ⟨k.1 % 11, Nat.mod_lt _ (by decide)⟩
    IsLargeEnoughN trivialIocPartition (1 / 2) lbGraphon (2 / (360 : ℝ)) 360 ∧
      IsStochasticGraphSample lbGraphon 360 (canonicalGraphSampleMatrix 360)
        (canonicalGraphSampleMeasure lbGraphon 360) ∧
      1 - 2 / (360 : ℝ) ≤
        (canonicalGraphSampleMeasure lbGraphon 360).real {ω |
          ‖expectedParticleStateL2 (sampleUniRates (lbUniRate 10 (11 / 10)) 360)
                (samplePairRates (lbPairRate 10 1) 360)
                (canonicalGraphSampleMatrix 360 ω) 2 σ₀ -
              graphonODE (lbUniRate 10 (11 / 10)) (lbPairRate 10 1) lbGraphon 2
                (configStepL2 σ₀)‖ ≤
            approxLipConst (Fin 11) (max (16 * 1) (11 / 10)) 0 2 / (360 : ℝ) +
              approxGraphonConst (Fin 11) 0 (max (16 * 1) (11 / 10)) 0 2 *
                graphonPsiHighProb 0 (1 / 2) 360} := by
  intro σ₀
  have hIcc := ((isWeightGraphon_def lbGraphon).mp isWeightGraphon_lbGraphon).2
  have hLarge := isLargeEnoughN_lbGraphon (le_refl 360)
  have hSample : IsStochasticGraphSample lbGraphon 360 (canonicalGraphSampleMatrix 360)
      (canonicalGraphSampleMeasure lbGraphon 360) :=
    (isLooplessStochasticGraphSample_canonical fun p ↦
      hIcc _ (gridPoint_mem_Ioc p.1.1) _ (gridPoint_mem_Ioc p.1.2)).isStochasticGraphSample
  have hR := isPiecewiseLipschitzRates_lb 10 (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 11 / 10)
  exact ⟨hLarge, hSample, corollary_graphon_results hR isWeightGraphon_lbGraphon
    isSymmKernelOnIoc_lbGraphon isPiecewiseLipschitzOn_lbGraphon hLarge hSample (by norm_num) σ₀⟩

/-- Joint non-vacuity witness instantiating `corollary_het_approx_results` and
`approximation_accuracy` on the asymmetric bike-sharing model (`K_B = 10`, `λ_B = 1`, `μ_B = 1`,
`α = 7`, `N = 50`, `t = 2.5`). -/
theorem bike_corollary_het_approx_results_witness :
    let σ₀ : Fin 50 → Fin 11 := fun k ↦ ⟨k.1 % 8, by omega⟩
    IsGraphon bikeGraphon ∧
      IsPiecewiseLipschitzOn trivialIocPartition (1 / 3) bikeGraphon ∧
      IsPiecewiseLipschitzRates trivialIocPartition (max 1 (2 * 1 * 7)) 0
        (bikeUniRate 10 1) (bikePairRate 10 1 7) ∧
      ‖expectedParticleStateL2 (sampleUniRates (bikeUniRate 10 1) 50)
            (samplePairRates (bikePairRate 10 1 7) 50) (detSampleMatrix bikeGraphon 50) (5 / 2) σ₀ -
          graphonODE (bikeUniRate 10 1) (bikePairRate 10 1 7) bikeGraphon (5 / 2)
            (configStepL2 σ₀)‖ ≤
        (approxLipConst (Fin 11) (max 1 (2 * 1 * 7)) 0 (5 / 2) +
          2 * approxGraphonConst (Fin 11) 0 (max 1 (2 * 1 * 7)) 0 (5 / 2) * (1 / 3)) /
            (50 : ℝ) := by
  intro σ₀
  exact ⟨isGraphon_bikeGraphon, isPiecewiseLipschitzOn_bikeGraphon,
    isPiecewiseLipschitzRates_bike 10 zero_le_one zero_le_one (by norm_num),
    bike_corollary_het_approx_results (by omega) zero_le_one zero_le_one (by norm_num)
      (by norm_num) σ₀⟩

/-- Half-interval partition `0 < 1 / 2 < 1` of `(0, 1]` into two blocks. -/
@[expose] def halfBreakPartition : IocPartition 1 where
  a := ![0, 1 / 2, 1]
  a_zero := rfl
  a_last := rfl
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

/-- Definitional equality for `halfBreakPartition.a`. -/
theorem halfBreakPartition_a_def : halfBreakPartition.a = ![0, 1 / 2, 1] := rfl

private lemma halfBreakPartition_minWidth : halfBreakPartition.minWidth = 1 / 2 := by
  rw [IocPartition.minWidth_def]
  refine le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [halfBreakPartition]))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp [halfBreakPartition]; norm_num)

private lemma mem_halfBreak_zero {u : ℝ} (hu : u ∈ halfBreakPartition.cell 0) :
    0 < u ∧ u ≤ 1 / 2 := by
  rw [IocPartition.cell_def, halfBreakPartition_a_def] at hu; exact hu

private lemma mem_halfBreak_one {u : ℝ} (hu : u ∈ halfBreakPartition.cell 1) :
    1 / 2 < u ∧ u ≤ 1 := by
  rw [IocPartition.cell_def, halfBreakPartition_a_def] at hu; exact hu

/-- Joint non-vacuity witness for the general multi-cell `K_R = 1, K_G = 1` statements
(`approximation_accuracy_general`, `corollary_het_approx_results_general`, and
`corollary_graphon_results_general`) with genuinely discontinuous piecewise-constant rates and
a symmetric `2 × 2` `(0, 1]`-valued block graphon at `N = 400`. -/
theorem general_multicell_corollary_graphon_witness :
    let P : IocPartition 1 := halfBreakPartition
    let rUni : ℝ → Fin 3 → Fin 3 → ℝ :=
      fun u s s' ↦ if s = 0 ∧ s' = 1 then (if u ≤ 1 / 2 then 1 else 2) else 0
    let rPair : ℝ → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun u v s s' sl ↦
        if s = 1 ∧ s' = 2 ∧ sl = 0 then (if 1 / 2 < u ∧ 1 / 2 < v then 2 else 1 / 2) else 0
    let G : ℝ → ℝ → ℝ :=
      fun u v ↦ if (u ≤ 1 / 2 ∧ v ≤ 1 / 2) ∨ (1 / 2 < u ∧ 1 / 2 < v) then 1 else 1 / 4
    let σ₀ : Fin 400 → Fin 3 := fun k ↦ if k.1 % 2 = 0 then 0 else 1
    IsGraphon G ∧
      IsSymmKernelOnIoc G ∧
      IsPiecewiseLipschitzOn P 0 G ∧
      IsPiecewiseLipschitzRates P 2 0 rUni rPair ∧
      IsLargeEnoughN P 0 G (2 / (400 : ℝ)) 400 ∧
      1 - 2 / (400 : ℝ) ≤
        (canonicalGraphSampleMeasure G 400).real {ω |
          ‖expectedParticleStateL2 (sampleUniRates rUni 400) (samplePairRates rPair 400)
                (canonicalGraphSampleMatrix 400 ω) 1 σ₀ -
              graphonODE rUni rPair G 1 (configStepL2 σ₀)‖ ≤
            approxLipConst (Fin 3) 2 0 1 / (400 : ℝ) +
              approxJumpConst (Fin 3) 2 1 * Real.sqrt ((1 : ℝ) / (400 : ℝ)) +
              approxGraphonConst (Fin 3) 1 2 0 1 * graphonPsiHighProb 1 0 400} := by
  intro P rUni rPair G σ₀
  have hG_pl : IsPiecewiseLipschitzOn P 0 G := by
    rw [isPiecewiseLipschitzOn_def]
    refine ⟨le_rfl, fun i j u hu u' hu' v hv v' hv' ↦ ?_⟩
    rw [zero_mul]
    fin_cases i <;> fin_cases j
    · have ha : G u v = 1 := ite_eq_left_iff.mpr fun h ↦
        absurd (Or.inl ⟨(mem_halfBreak_zero hu).2, (mem_halfBreak_zero hv).2⟩) h
      have hb : G u' v' = 1 := ite_eq_left_iff.mpr fun h ↦
        absurd (Or.inl ⟨(mem_halfBreak_zero hu').2, (mem_halfBreak_zero hv').2⟩) h
      rw [ha, hb, sub_self, abs_zero]
    · have ha : G u v = 1 / 4 := ite_eq_right_iff.mpr
        (by rintro (h | h) <;> linarith [(mem_halfBreak_zero hu).2, (mem_halfBreak_one hv).1])
      have hb : G u' v' = 1 / 4 := ite_eq_right_iff.mpr
        (by rintro (h | h) <;> linarith [(mem_halfBreak_zero hu').2, (mem_halfBreak_one hv').1])
      rw [ha, hb, sub_self, abs_zero]
    · have ha : G u v = 1 / 4 := ite_eq_right_iff.mpr
        (by rintro (h | h) <;> linarith [(mem_halfBreak_one hu).1, (mem_halfBreak_zero hv).2])
      have hb : G u' v' = 1 / 4 := ite_eq_right_iff.mpr
        (by rintro (h | h) <;> linarith [(mem_halfBreak_one hu').1, (mem_halfBreak_zero hv').2])
      rw [ha, hb, sub_self, abs_zero]
    · have ha : G u v = 1 := ite_eq_left_iff.mpr fun h ↦
        absurd (Or.inr ⟨(mem_halfBreak_one hu).1, (mem_halfBreak_one hv).1⟩) h
      have hb : G u' v' = 1 := ite_eq_left_iff.mpr fun h ↦
        absurd (Or.inr ⟨(mem_halfBreak_one hu').1, (mem_halfBreak_one hv').1⟩) h
      rw [ha, hb, sub_self, abs_zero]
  have hG : IsGraphon G :=
    ⟨hG_pl.aestronglyMeasurable, fun _ _ _ _ ↦ by dsimp [G]; split_ifs <;> norm_num⟩
  have hSymm : IsSymmKernelOnIoc G := fun _ _ _ _ ↦ by dsimp [G]; simp only [and_comm]
  have hR : IsPiecewiseLipschitzRates P 2 0 rUni rPair := by
    rw [isPiecewiseLipschitzRates_iff, isNonnegRates_iff]
    refine ⟨by norm_num, ⟨fun s s' _ _ _ ↦ by dsimp [rUni]; split_ifs <;> norm_num,
        fun s s' sl _ _ _ _ _ ↦ by dsimp [rPair]; split_ifs <;> norm_num⟩,
      fun _ _ _ _ ↦ by dsimp [rUni]; split_ifs <;> norm_num,
      fun _ _ _ _ _ _ _ ↦ by dsimp [rPair]; split_ifs <;> norm_num,
      fun s s' ↦ ⟨le_rfl, fun i u hu u' hu' ↦ ?_⟩,
      fun s s' sl ↦ ⟨le_rfl, fun i j u hu u' hu' v hv v' hv' ↦ ?_⟩⟩
    · rw [zero_mul]; fin_cases i
      · have h1 : (if u ≤ 1 / 2 then (1 : ℝ) else 2) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_halfBreak_zero hu).2 h
        have h2 : (if u' ≤ 1 / 2 then (1 : ℝ) else 2) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_halfBreak_zero hu').2 h
        dsimp [rUni]; rw [h1, h2, sub_self, abs_zero]
      · have h1 : (if u ≤ 1 / 2 then (1 : ℝ) else 2) = 2 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (mem_halfBreak_one hu).1.not_ge
        have h2 : (if u' ≤ 1 / 2 then (1 : ℝ) else 2) = 2 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (mem_halfBreak_one hu').1.not_ge
        dsimp [rUni]; rw [h1, h2, sub_self, abs_zero]
    · rw [zero_mul]
      have hconst {a b a' b' : ℝ}
          (ha : (if 1 / 2 < a ∧ 1 / 2 < b then (2 : ℝ) else 1 / 2) =
            (if 1 / 2 < a' ∧ 1 / 2 < b' then (2 : ℝ) else 1 / 2)) :
          |rPair a b s s' sl - rPair a' b' s s' sl| ≤ 0 := by
        dsimp [rPair]; rw [ha, sub_self, abs_zero]
      fin_cases i <;> fin_cases j
      · exact hconst <|
          (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (mem_halfBreak_zero hu).2.not_gt).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (mem_halfBreak_zero hu').2.not_gt).symm
      · exact hconst <|
          (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (mem_halfBreak_zero hu).2.not_gt).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (mem_halfBreak_zero hu').2.not_gt).symm
      · exact hconst <|
          (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (mem_halfBreak_zero hv).2.not_gt).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (mem_halfBreak_zero hv').2.not_gt).symm
      · exact hconst <| (ite_eq_left_iff.mpr fun h ↦
            absurd ⟨(mem_halfBreak_one hu).1, (mem_halfBreak_one hv).1⟩ h).trans
          (ite_eq_left_iff.mpr fun h ↦
            absurd ⟨(mem_halfBreak_one hu').1, (mem_halfBreak_one hv').1⟩ h).symm
  have hLarge : IsLargeEnoughN P 0 G (2 / (400 : ℝ)) 400 := by
    rw [isLargeEnoughN_def]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_inv : (2 / (400 : ℝ)) < Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hint1 : (5 / 8 : ℝ) ≤ ∫ v, G 1 v ∂unitIocMeasure := by
      have hae : (fun v ↦ G 1 v) =ᵐ[unitIocMeasure]
          fun v ↦ (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 4 : ℝ)) v +
            (Set.Ioc (1 / 2) 1).indicator (fun _ ↦ (1 : ℝ)) v := by
        filter_upwards [ae_mem_Ioc_unitIocMeasure] with v hv
        by_cases hv12 : v ≤ 1 / 2
        · have hG14 : G 1 v = 1 / 4 := ite_eq_right_iff.mpr (by rintro (h | h) <;> linarith [hv12])
          rw [hG14, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hv12⟩),
            Set.indicator_of_notMem (s := Set.Ioc (1 / 2) 1) (fun h ↦ hv12.not_gt h.1), add_zero]
        · have hG1 : G 1 v = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨by norm_num, lt_of_not_ge hv12⟩) h
          rw [hG1, Set.indicator_of_notMem (s := Set.Ioc 0 (1 / 2)) (fun h ↦ hv12 h.2),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_of_not_ge hv12, hv.2⟩), zero_add]
      have h14 : unitIocMeasure.real (Set.Ioc (0 : ℝ) (1 / 2)) = 1 / 2 := by
        rw [Measure.real, unitIocMeasure_def, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl (by norm_num)), Real.volume_Ioc,
          ENNReal.toReal_ofReal (by norm_num)]; norm_num
      have h11 : unitIocMeasure.real (Set.Ioc (1 / 2 : ℝ) 1) = 1 / 2 := by
        rw [Measure.real, unitIocMeasure_def, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by norm_num) le_rfl), Real.volume_Ioc,
          ENNReal.toReal_ofReal (by norm_num)]; norm_num
      rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator measurableSet_Ioc)
        ((integrable_const _).indicator measurableSet_Ioc),
        integral_indicator_const _ measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc,
        h14, h11]; norm_num
    have hbdd : BddAbove ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) := by
      refine ⟨1, fun y ⟨u, _, hy⟩ ↦ ?_⟩; rw [← hy]
      have hm : Measurable (fun v ↦ G u v) := measurable_const.ite
        (((MeasurableSet.const _).inter measurableSet_Iic).union
          ((MeasurableSet.const _).inter measurableSet_Ioi)) measurable_const
      refine (integral_mono_ae (Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; dsimp [G]; split_ifs <;> norm_num))
        (integrable_const 1) (ae_of_all _ fun v ↦ by dsimp [G]; split_ifs <;> norm_num)).trans_eq
        (by simp)
    have hsup_ge : (5 / 8 : ℝ) ≤ sSup ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc 0 1) :=
      hint1.trans (le_csSup hbdd ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
    have hlog_lt : Real.log (2 * (400 : ℝ) / (2 / (400 : ℝ))) < 18 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : (2 : ℝ) ^ (18 : ℕ) < Real.exp 18 := by
        rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
      linarith [show 2 * (400 : ℝ) / (2 / (400 : ℝ)) < (2 : ℝ) ^ (18 : ℕ) by norm_num]
    have hexp_tail : (400 : ℝ) * Real.exp (-(400 : ℝ) / 5) < 2 / (400 : ℝ) := by
      have hpow : (80000 : ℝ) < Real.exp ((400 : ℝ) / 5) :=
        calc (80000 : ℝ) < (2 : ℝ) ^ (80 : ℕ) := by norm_num
          _ < (Real.exp 1) ^ (80 : ℕ) := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
          _ = Real.exp ((400 : ℝ) / 5) := by rw [← Real.exp_nat_mul]; norm_num
      rw [neg_div, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; nlinarith
    refine ⟨by norm_num, hexp_inv, ?_, ?_, hexp_tail⟩
    · dsimp [P]; rw [halfBreakPartition_minWidth]; norm_num
    · have hdiv_lt : Real.log (2 * (400 : ℝ) / (2 / (400 : ℝ))) / (400 : ℝ) +
          (2 * ((1 : ℕ) : ℝ) + 3 * 0) / (400 : ℝ) < 5 / 8 := by linarith
      exact hdiv_lt.trans_le hsup_ge
  have hSample : IsStochasticGraphSample G 400 (canonicalGraphSampleMatrix 400)
      (canonicalGraphSampleMeasure G 400) :=
    (isLooplessStochasticGraphSample_canonical fun p ↦
      hG.isWeightGraphon.2 _ (gridPoint_mem_Ioc p.1.1) _
        (gridPoint_mem_Ioc p.1.2)).isStochasticGraphSample
  refine ⟨hG, hSymm, hG_pl, hR, hLarge, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    corollary_graphon_results_general hR hG.isWeightGraphon hSymm hG_pl hLarge hSample
      zero_le_one σ₀

end Papers.arxiv_2405_08623
