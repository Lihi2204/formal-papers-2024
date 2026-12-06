module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.PracticalSchedule

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Practical Existence Theory for Near-Optimal Deep Learning

Formalizes Section 8 (Theorem `thm:main-res-dnn`, `\label{trainingprob1}`, `\label{main_err_bd}`),
Section 9.4 (post-training pruning of handcrafted DNNs), and a joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` for `arXiv:2404.03761v1`, building on `PracticalSchedule`.

## Main declarations

* **Theorem `\label{thm:main-res-dnn}` (`near_optimal_learning_dnn`)**:
  practical existence theorem for tanh DNNs achieving the near-optimal rate
  `(m / L(m, ε))^{1/2 - 1/p}` with probability at least `1 - ε`.
* **Post-training pruned DNN generalization (Section 9.4,
  `pruned_handcrafted_dnn_generalization`)**:
  top-`n` pruning yields `width ≤ 4 m^2`, `depth ≤ 4 log m`, and near-optimal generalization.
* **Joint non-vacuity witness (`practical_existence_nonvacuity_witness`)**:
  simultaneously verifies all hypotheses of `near_optimal_learning_poly`,
  `near_optimal_learning_dnn`, `pruned_handcrafted_dnn_generalization`, and
  `exists_dnnZeroMinimizer` on a non-degenerate function into `EuclideanSpace ℝ (Fin 2)` with a
  proper subspace `V_h ≠ ⊤`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Section 8.2–8.3 (`\label{thm:main-res-dnn}`, `\label{trainingprob1}`, `\label{main_err_bd}`):
    `near_optimal_learning_dnn`.
  - Section 9.4 (Post-training pruning and sparsification):
    `pruned_handcrafted_dnn_generalization`.

## Formalization notes

None in Section 8 or Section 9.4 beyond the sampling-matrix normalization typo (`\label{Ab-CS-def}`)
and `L_ε` necessity remark resolved upstream in `WeightedCS` and `WeightedCSCore`.
-/

public section

open Filter MeasureTheory NeuralNetwork ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

private lemma matActHilbert_eq_sum {ι J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Matrix ι J ℝ) (z : J → V) (i : ι) :
    matActHilbert A z i = ∑ j, A i j • z j := by rfl

private lemma hilbertL2Norm_eq_sqrt {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (z : J → V) : hilbertL2Norm z = Real.sqrt (∑ j, ‖z j‖ ^ 2) := by rfl

private lemma hilbertWeightedL1Norm_eq_sum {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (w : J → ℝ) (z : J → V) : hilbertWeightedL1Norm w z = ∑ j, w j * ‖z j‖ := by rfl

private lemma weightedSqrtLassoObj_eq {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) :
    weightedSqrtLassoObj w lam A f z =
      lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f) := by rfl

/-! ### 1. Theorem `thm:main-res-dnn` and Section 9.4 Pruned DNN Generalization -/

section PracticalExistenceTheorems

private lemma width_depth_handcrafted_le {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (e : Fin (hyperbolicCross (polyTruncSize m ε)).card ≃ hyperbolicCross (polyTruncSize m ε))
    {δ : ℝ} (hδ : 0 < δ) {K : ℕ} {Φ : ANN}
    (hΦ : Φ ∈ handcraftedDNNClass (hyperbolicCross (polyTruncSize m ε))
      (Finset.range (polyTruncSize m ε)) (fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν)
      e hδ K) :
    (dnnWidth Φ : ℝ) ≤ 12 * (m : ℝ) ^ (3 + Real.logb 2 (m : ℝ)) ∧
      (dnnDepth Φ : ℝ) ≤ 4 * Real.log (m : ℝ) := by
  let n := polyTruncSize m ε
  let Λ := hyperbolicCross n
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hnm := polyTruncSize_le hm hε0 hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  refine ⟨?_, ?_⟩
  · have hwN := dnnWidth_of_mem_handcraftedDNNClass hΦ
    have hwNat : dnnWidth (handcraftedFeatureDNN Λ (Finset.range n)
        (fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν) e hδ) ≤ 4 * Λ.card * n :=
      dnnWidth_handcraftedFeatureDNN_le_of_subset_hyperbolicCross hn1 (Finset.Subset.rfl)
        (Finset.range n) _ e hδ
    have hwR : (dnnWidth Φ : ℝ) ≤ 4 * (Λ.card : ℝ) * (n : ℝ) := by
      rw [hwN]; exact_mod_cast hwNat
    have hcard := card_hyperbolicCross_le n hn1
    have h4e : 4 * Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
    have hrpow_step : (n : ℝ) ^ (2 + Real.logb 2 (n : ℝ)) * (n : ℝ) =
        (n : ℝ) ^ (3 + Real.logb 2 (n : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos hnmR
    have hlogb_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    have hrpow_le : (n : ℝ) ^ (3 + Real.logb 2 (n : ℝ)) ≤ (m : ℝ) ^ (3 + Real.logb 2 (m : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)).trans
        (Real.rpow_le_rpow hn_pos.le hnmR (by linarith))
    calc (dnnWidth Φ : ℝ) ≤ 4 * (Real.exp 1 * (n : ℝ) ^ (2 + Real.logb 2 (n : ℝ))) * (n : ℝ) :=
          hwR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num))
            hn_pos.le)
      _ = (4 * Real.exp 1) * ((n : ℝ) ^ (2 + Real.logb 2 (n : ℝ)) * (n : ℝ)) := by ring
      _ = (4 * Real.exp 1) * (n : ℝ) ^ (3 + Real.logb 2 (n : ℝ)) := by rw [hrpow_step]
      _ ≤ 12 * (m : ℝ) ^ (3 + Real.logb 2 (m : ℝ)) :=
          mul_le_mul h4e hrpow_le (Real.rpow_nonneg hn_pos.le _) (by norm_num)
  · have hdN := dnnDepth_of_mem_handcraftedDNNClass hΦ
    have hdR := dnnDepth_handcraftedFeatureDNN_le_of_subset_hyperbolicCross hn1
      (Finset.Subset.rfl) (Finset.range n)
      (fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν) e hδ
    rw [← hdN] at hdR
    have he3 : Real.exp 1 < (m : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (by exact_mod_cast hm)
    have h1_lt_logm : 1 < Real.log (m : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos 1) he3
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2div : 2 / Real.log 2 ≤ 3 := (div_le_iff₀ hlog2).mpr (by linarith [Real.log_two_gt_d9])
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hn_pos hnmR
    have hlogb_eq : 2 * Real.logb 2 (n : ℝ) = (2 / Real.log 2) * Real.log (n : ℝ) := by
      rw [Real.logb]; ring
    calc (dnnDepth Φ : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 1 := hdR
      _ = (2 / Real.log 2) * Real.log (n : ℝ) + 1 := by rw [hlogb_eq]
      _ ≤ 3 * Real.log (m : ℝ) + Real.log (m : ℝ) :=
          add_le_add ((mul_le_mul h2div hlogn_le hlogn_nn (by norm_num)).trans_eq rfl)
            h1_lt_logm.le
      _ = 4 * Real.log (m : ℝ) := by ring

private lemma combine_dnn_full
    {L_err E_h B_l2 tail_c R_d hl2 rpow E_e γ C₂ CwCs C_tail C_exp C : ℝ}
    (hE_h : 0 ≤ E_h) (hE_e : 0 ≤ E_e) (hγ : 0 ≤ γ) (hrpow : 0 ≤ rpow)
    (hB : B_l2 ≤ C₂ * rpow) (htc : tail_c ≤ CwCs * rpow)
    (hRd : R_d ≤ C_tail * rpow + C_exp * rpow + E_h + E_e)
    (hC : C₂ + CwCs + C_tail + C_exp ≤ C)
    (hC₂ : 0 ≤ C₂) (hCwCs : 0 ≤ CwCs) (hC_tail : 0 ≤ C_tail) (hC_exp : 0 ≤ C_exp)
    (hhl2 : hl2 ≤ 22 * tail_c + 50 * R_d + 30 * γ)
    (hl_full : L_err ≤ E_h + B_l2 + hl2 + (C_exp * rpow + hl2)) :
    L_err ≤ 160 * (C * rpow + E_e + E_h + γ) := by
  have hcoef : (C₂ + 44 * CwCs + 100 * C_tail + 101 * C_exp) * rpow ≤ 160 * C * rpow :=
    mul_le_mul_of_nonneg_right (by linarith) hrpow
  linarith [mul_nonneg hC_exp hrpow]

private lemma combine_dnn_pruned
    {L_err E_h B_l2 tail_c R_d hl1 hl2 rpow E_e γ C₂ CwCs C_tail C_exp C : ℝ}
    (hE_h : 0 ≤ E_h) (hE_e : 0 ≤ E_e) (hγ : 0 ≤ γ) (hrpow : 0 ≤ rpow)
    (hB : B_l2 ≤ C₂ * rpow) (htc : tail_c ≤ CwCs * rpow)
    (hRd : R_d ≤ C_tail * rpow + C_exp * rpow + E_h + E_e)
    (hC : C₂ + CwCs + C_tail + C_exp ≤ C)
    (hC₂ : 0 ≤ C₂) (hCwCs : 0 ≤ CwCs) (hC_tail : 0 ≤ C_tail) (hC_exp : 0 ≤ C_exp)
    (hhl1 : hl1 ≤ 12 * tail_c + 28 * R_d + 16 * γ)
    (hhl2 : hl2 ≤ 22 * tail_c + 50 * R_d + 30 * γ)
    (hl_pruned : L_err ≤ E_h + B_l2 + (hl2 + hl1 + tail_c) + (C_exp * rpow + hl2)) :
    L_err ≤ 160 * (C * rpow + E_e + E_h + γ) := by
  have hcoef : (C₂ + 57 * CwCs + 128 * C_tail + 129 * C_exp) * rpow ≤ 160 * C * rpow :=
    mul_le_mul_of_nonneg_right (by linarith) hrpow
  linarith [mul_nonneg hC_exp hrpow]

private lemma prob_inter_ge_one_sub_dnn {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) {ε : ℝ} (h₁ : 1 - ε / 2 ≤ ν.real E₁)
    (h₂ : 1 - ε / 2 ≤ ν.real E₂) : 1 - ε ≤ ν.real (E₁ ∩ E₂) := by
  have hc1 := measureReal_compl hE₁ (μ := ν); have hc2 := measureReal_compl hE₂ (μ := ν)
  have h := measureReal_compl (hE₁.inter hE₂) (μ := ν); rw [probReal_univ] at hc1 hc2 h
  have hc12 : ν.real (E₁ ∩ E₂)ᶜ ≤ ε := by
    rw [Set.compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  linarith

private lemma hilbertL2Norm_le_weightedL1_local {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) (z : J → V) :
    hilbertL2Norm z ≤ hilbertWeightedL1Norm w z := by
  have h1 : hilbertL2Norm z ≤ ∑ j : J, ‖z j‖ := by
    rw [hilbertL2Norm_eq_sqrt, Real.sqrt_le_iff]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  exact h1.trans (Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left (norm_nonneg _) (hw j))

private lemma dnn_l1_coef_bounds {ρ' τ' : ℝ} (_hρ0 : 0 ≤ ρ') (hρle : ρ' ≤ 2 / 3)
    (hτ0 : 0 ≤ τ') (hτle : τ' ≤ 4 / 3) :
    4 / (1 - ρ') ≤ 12 ∧ (7 - ρ') / (1 - ρ') * τ' ≤ 28 ∧ 4 / (1 - ρ') * τ' ≤ 16 := by
  have h1mρ : 0 < 1 - ρ' := by linarith
  have hc1 : 4 / (1 - ρ') ≤ 12 := (div_le_iff₀ h1mρ).mpr (by linarith)
  have h7 : (7 - ρ') / (1 - ρ') ≤ 21 := (div_le_iff₀ h1mρ).mpr (by linarith)
  exact ⟨hc1, (mul_le_mul h7 hτle hτ0 (by norm_num)).trans (by norm_num),
    (mul_le_mul hc1 hτle hτ0 (by norm_num)).trans (by norm_num)⟩

private lemma dnn_l2_coef_bounds {ρ' τ' : ℝ} (hρle : ρ' ≤ 2 / 3)
    (hτ0 : 0 ≤ τ') (hτle : τ' ≤ 4 / 3) :
    2 * (3 + ρ') / (1 - ρ') ≤ 22 ∧ (11 + 2 * ρ' - ρ' ^ 2) / (1 - ρ') * τ' ≤ 50 ∧
      2 * (3 + ρ') / (1 - ρ') * τ' ≤ 30 := by
  have h1mρ : 0 < 1 - ρ' := by linarith
  have hc1 : 2 * (3 + ρ') / (1 - ρ') ≤ 22 := (div_le_iff₀ h1mρ).mpr (by linarith)
  have h11 : (11 + 2 * ρ' - ρ' ^ 2) / (1 - ρ') ≤ 37 :=
    (div_le_iff₀ h1mρ).mpr (by nlinarith [sq_nonneg ρ'])
  exact ⟨hc1, (mul_le_mul h11 hτle hτ0 (by norm_num)).trans (by norm_num),
    (mul_le_mul hc1 hτle hτ0 (by norm_num)).trans (by norm_num)⟩

private lemma near_optimal_learning_dnn_joint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
        {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {K : ℕ}
        (φ : Module.Basis (Fin K) ℝ V_h)
        (e : Fin (hyperbolicCross (polyTruncSize m ε)).card ≃
          hyperbolicCross (polyTruncSize m ε))
        {f : UnitCubeInf → V}, InHoloClass b f →
        let n := polyTruncSize m ε
        let Λ := hyperbolicCross n
        let hsupp : ∀ ν ∈ Λ, ν.support ⊆ Finset.range n :=
          fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν
        let w : Fin Λ.card → ℝ := fun j ↦ legendreWeight (e j).1
        let φV : Fin K → V := fun k ↦ (φ k : V)
        let δ := deltaDNN m ε
        let h := handcraftedScale Λ e δ
        let 𝒩 := handcraftedDNNClass Λ (Finset.range n) hsupp e (deltaDNN_pos hm hε0 hε1) K
        1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
          {y : Fin m → UnitCubeInf |
            ∀ (err : Fin m → V) {γ : ℝ}, 0 ≤ γ →
              ∀ ΦHat : ANN,
                IsDNNGammaMinimizer m (Finset.range n) y (fun i ↦ f (y i) + err i)
                  (lamDNN m ε) w φV h 𝒩 γ ΦHat →
                ∃ (hin : ΦHat.inDim = n) (hout : ΦHat.outDim = K),
                  let ZHat := extractOutputWeights Λ.card K h ΦHat
                  let ΦCheck := prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                    (deltaDNN_pos hm hε0 hε1)
                  let hinC : ΦCheck.inDim = n :=
                    (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                      (deltaDNN_pos hm hε0 hε1)).trans (Finset.card_range n)
                  let houtC : ΦCheck.outDim = K :=
                    outDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                      (deltaDNN_pos hm hε0 hε1)
                  let ζ := C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                    hilbertL2Norm err / Real.sqrt (m : ℝ) +
                    sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ
                  l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hin hout x) ≤
                      160 * ζ ∧
                    dnnWidth ΦCheck ≤ 4 * m ^ 2 ∧
                    (dnnDepth ΦCheck : ℝ) ≤ 4 * Real.log (m : ℝ) ∧
                    l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦCheck hinC houtC x) ≤
                      160 * ζ} := by
  obtain ⟨C₂, hC₂_pos, hL2⟩ := l2BochnerNorm_sub_hyperbolicCross_le hp0 hp1 hb hb_mon
  obtain ⟨C_tail, hCtail_pos, htail_prob⟩ :=
    prob_empirical_hyperbolicCross_tail_le hp0 hp1 hb hb_mon
  obtain ⟨C_w, hCw_pos, hCw⟩ := exists_weighted_oracle_tail_le hp0 hp1 hb hb_mon
  let C_exp : ℝ := ((Nat.ceil (1 / p)).factorial : ℝ)
  have hCexp_pos : 0 < C_exp := by dsimp only [C_exp]; exact_mod_cast Nat.factorial_pos _
  let C_small : ℝ := polyWRIPConst ^ (1 / p - 1 / (2 : ℝ))
  have hCsmall_pos : 0 < C_small := Real.rpow_pos_of_pos polyWRIPConst_pos _
  let C : ℝ := max C_small (C₂ + C_w * C_small + C_tail + C_exp)
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro m hm ε hε0 hε1 V _ _ _ V_h _ K φ e f hf n Λ hsupp w φV δ h 𝒩
  have hδ_pos := deltaDNN_pos hm hε0 hε1
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hL_pos := polyLearningL_pos hm hε0 hε1
  have hmL_pos : 0 < (m : ℝ) / polyLearningL m ε := div_pos hm_pos hL_pos
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hnm := polyTruncSize_le hm hε0 hε1
  have hexp_le : 1 / (2 : ℝ) - 1 / p ≤ 0 := by
    have : 1 < 1 / p := (one_lt_div hp0).mpr hp1; linarith
  have hsqrtΛδ_eq : Real.sqrt (Λ.card : ℝ) * δ = Real.exp (-(m : ℝ)) / (20 * (m : ℝ)) :=
    sqrt_card_hyperbolicCross_mul_deltaDNN hm hε0 hε1
  have hexp_bound : Real.exp (-(m : ℝ)) ≤ C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) -
      1 / p) := exp_neg_le_factorial_mul_rpow hm hε0 hε1 hp0 hp1
  have hsqrtΛδ_le_rpow : Real.sqrt (Λ.card : ℝ) * δ ≤
      C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
    rw [hsqrtΛδ_eq]
    have h20m : (1 : ℝ) ≤ 20 * (m : ℝ) := by linarith
    exact (div_le_self (Real.exp_pos _).le h20m).trans hexp_bound
  have hsqrtΛδ_le_one_sixty : Real.sqrt (Λ.card : ℝ) * δ ≤ 1 / 60 := by
    rw [hsqrtΛδ_eq]
    have hexp1 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden : (60 : ℝ) ≤ 20 * (m : ℝ) := by exact_mod_cast (by omega : 60 ≤ 20 * m)
    exact (div_le_div₀ zero_le_one hexp1 (by positivity) hden).trans (by norm_num)
  have hsqrtnδ_le_exp : Real.sqrt (n : ℝ) * δ ≤ Real.exp (-(m : ℝ)) / 20 := by
    have hcard1 : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨0, zero_mem_hyperbolicCross hn1⟩
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by dsimp only [n]; exact_mod_cast hnm
    have hsqrtn_m : Real.sqrt (n : ℝ) ≤ (m : ℝ) :=
      (Real.sqrt_le_sqrt hnmR).trans (Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩)
    have h1Λ : 1 ≤ Real.sqrt (Λ.card : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hcard1 : (1 : ℝ) ≤ (Λ.card : ℝ))
    rw [show δ = deltaDNN m ε from rfl, deltaDNN_def]
    calc Real.sqrt (n : ℝ) *
          (Real.exp (-(m : ℝ)) / (20 * (m : ℝ) * Real.sqrt (Λ.card : ℝ)))
        ≤ (m : ℝ) * (Real.exp (-(m : ℝ)) / (20 * (m : ℝ) * 1)) := by
          refine mul_le_mul hsqrtn_m (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
            (mul_le_mul_of_nonneg_left h1Λ (by positivity))) (by positivity) hm_pos.le
      _ = Real.exp (-(m : ℝ)) / 20 := by field_simp [hm_pos.ne']
  have hsqrtnδ_le_rpow : Real.sqrt (n : ℝ) * δ ≤
      C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) :=
    hsqrtnδ_le_exp.trans ((div_le_self (Real.exp_pos _).le (by norm_num)).trans hexp_bound)
  have hsqrtnδ_le_one_twenty : Real.sqrt (n : ℝ) * δ ≤ 1 / 20 :=
    hsqrtnδ_le_exp.trans (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num))
  have hpruned_depth : ∀ ZHat : Matrix (Fin Λ.card) (Fin K) ℝ,
      (dnnDepth (prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) : ℝ) ≤
        4 * Real.log (m : ℝ) := fun ZHat ↦ by
    have hdR := dnnDepth_prunedHandcraftedDNN_le_of_subset_hyperbolicCross Λ e φV n ZHat
      (Finset.range n) hsupp hδ_pos hn1 Finset.Subset.rfl
    have he3 : Real.exp 1 < (m : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (by exact_mod_cast hm)
    have h1_lt_logm : 1 < Real.log (m : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos 1) he3
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2div : 2 / Real.log 2 ≤ 3 := (div_le_iff₀ hlog2).mpr (by linarith [Real.log_two_gt_d9])
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hn_pos' (by exact_mod_cast hnm)
    have hlogb_eq : 2 * Real.logb 2 (n : ℝ) = (2 / Real.log 2) * Real.log (n : ℝ) := by
      rw [Real.logb]; ring
    linarith [mul_le_mul h2div hlogn_le hlogn_nn (by norm_num)]
  by_cases hm_large : polyWRIPConst * polyLearningL m ε ≤ (m : ℝ)
  · let k : ℝ := (m : ℝ) / (polyWRIPConst * polyLearningL m ε)
    have hk1 : 1 ≤ k := (one_le_div (mul_pos polyWRIPConst_pos hL_pos)).mpr hm_large
    have hk_pos : 0 < k := zero_lt_one.trans_le hk1
    have hmax_k : max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε)) = k := max_eq_right hk1
    let τ₀ : ℝ := 1 / Real.sqrt (4 / 5)
    let η : ℝ := τ₀ * δ * Real.sqrt k
    have hη_bounds : 0 < η ∧ η ≤ 1 / 10 := by
      simpa only [η, τ₀, δ, hmax_k] using etaDNN_le_one_tenth hm hε0 hε1
    let ρ' : ℝ := (1 / 2 + η) / (1 - η)
    let τ' : ℝ := tauPert m ε
    have hτ'_eq : τ' = τ₀ / (1 - η) := by
      dsimp only [τ', η, τ₀, δ]; rw [tauPert_def, hmax_k]
    have hτ'_pos : 0 < τ' := (tauPert_bounds hm hε0 hε1).1
    have hτ'_le : τ' ≤ 4 / 3 := (tauPert_bounds hm hε0 hε1).2
    have hρ'_0 : 0 ≤ ρ' := div_nonneg (by linarith [hη_bounds.1]) (by linarith [hη_bounds.2])
    have hρ'_le : ρ' ≤ 2 / 3 := (div_le_iff₀ (by linarith [hη_bounds.2])).mpr (by
      linarith [hη_bounds.2])
    have hρ'_1 : ρ' < 1 := lt_of_le_of_lt hρ'_le (by norm_num)
    have hlam_eq : lamDNN m ε = 1 / (2 * τ' * Real.sqrt k) := by
      rw [lamDNN_def]
      split_ifs with hcond
      · rw [hmax_k]
      · exact absurd ⟨hm, hε0, hε1⟩ hcond
    obtain ⟨S_Λ, hS_Λ, htail_z0⟩ := hCw Λ hk_pos
    let S_e : Finset (Fin Λ.card) := Finset.univ.filter fun j : Fin Λ.card ↦ e j ∈ S_Λ
    have hSe_wt : Matrix.weightedSupportCard w S_e ≤ k := by
      have himg : S_e.image (fun j : Fin Λ.card ↦ e j) ⊆ S_Λ := fun ν hν ↦ by
        rcases Finset.mem_image.mp hν with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
      rw [Matrix.weightedSupportCard_def,
        ← Finset.sum_image (f := fun ν : ↥Λ ↦ (legendreWeight ν.1) ^ 2)
        (g := fun j : Fin Λ.card ↦ e j) (s := S_e) fun _ _ _ _ h ↦ e.injective h]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ sq_nonneg _).trans
        ((Matrix.weightedSupportCard_def _ _).symm.trans_le hS_Λ)
    have hprob1 := exists_highProb_legendre_wRIP_and_heavyCol_matrix hm hε0 hε1
      (ε₀ := ε / 2) (by linarith) (by linarith) hm_large
    obtain ⟨hE2_meas, hprob2⟩ := htail_prob hm hε0 hε1 hf
    refine (prob_inter_ge_one_sub_dnn (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure)
      (measurableSet_legendre_wRIP_and_heavyCol m Λ k (1 / 5)) hE2_meas hprob1 hprob2).trans
      (measureReal_mono (fun y ⟨hy1, hy2⟩ ↦ ?_) (measure_ne_top _ _))
    dsimp only [Set.mem_ofPred_eq] at hy2
    have hRNSP_Λ := hasHilbertWeightedRNSP_of_hasWeightedRIP (V := V)
      (w := fun j : ↥Λ ↦ legendreWeight j.1) hk_pos (fun j ↦ legendreWeight_pos j.1)
      le_rfl hy1.1 hy1.2
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at hRNSP_Λ
    have hRNSP_e := hasHilbertWeightedRNSP_polySamplingMatrix_equiv Λ e y hRNSP_Λ
    have hRNSP' := hasHilbertWeightedRNSP_dnnSamplingMatrix Λ (Finset.range n) hsupp e hδ_pos y
      hRNSP_e hk_pos (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (fun j ↦ one_le_legendreWeight (e j).1) (by linarith [hη_bounds.2])
    rw [← hτ'_eq] at hRNSP'
    have hks : k ≤ (n : ℝ) / 2 := by
      have hk5 : k ≤ ((m : ℝ) / polyLearningL m ε) / 5 :=
        (show k = ((m : ℝ) / polyLearningL m ε) / polyWRIPConst by dsimp only [k]; ring).symm ▸
          div_le_div_of_nonneg_left hmL_pos.le (by norm_num) five_le_polyWRIPConst
      linarith [div_polyLearningL_le_polyTruncSize m ε]
    intro err γ hγ ΦHat hcHat
    have hcHat_mem : ΦHat ∈ 𝒩 :=
      ((isDNNGammaMinimizer_def _ _ _ _ _ _ _ _ _ _ _).mp hcHat).1
    have hinHat : ΦHat.inDim = n :=
      (inDim_of_mem_handcraftedDNNClass hcHat_mem).trans (Finset.card_range n)
    have houtHat : ΦHat.outDim = K := outDim_of_mem_handcraftedDNNClass hcHat_mem
    refine ⟨hinHat, houtHat, ?_⟩
    intro ZHat ΦCheck hinC houtC ζ
    have hcHat_lasso := ((isDNNGammaMinimizer_handcrafted_iff Λ (Finset.range n) hsupp e hδ_pos
      hm1 φ y (fun i ↦ f (y i) + err i) (lamDNN m ε) w γ ΦHat).mp hcHat).2
    rw [hlam_eq] at hcHat_lasso
    let cHat : Fin Λ.card → V := expandInBasis φV ZHat
    let z0 : Fin Λ.card → V := fun j ↦ V_h.starProjection (legendreCoeff f (e j).1)
    let A := polySamplingMatrix m Λ e y
    let A' := handcraftedSamplingMatrix Λ (Finset.range n) hsupp e hδ_pos m y
    let d_vec : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + err i)
    have hz0_mem : ∀ j : Fin Λ.card, z0 j ∈ V_h := fun j ↦ V_h.starProjection_apply_mem _
    have hSe_compl_eq : ∑ j ∈ S_eᶜ, w j * ‖z0 j‖ =
        ∑ ν ∈ S_Λᶜ, legendreWeight ν.1 * ‖V_h.starProjection (legendreCoeff f ν.1)‖ := by
      have eq0 : ∑ j ∈ S_eᶜ, w j * ‖z0 j‖ =
          ∑ j : Fin Λ.card, if j ∈ S_eᶜ then w j * ‖z0 j‖ else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have eq1 : ∑ j ∈ S_eᶜ, w j * ‖z0 j‖ =
          ∑ j : Fin Λ.card, (if e j ∈ S_Λᶜ then w j * ‖z0 j‖ else 0) :=
        eq0.trans (Finset.sum_congr rfl fun j _ ↦ by simp [S_e])
      have hR := Fintype.sum_equiv e
        (fun j : Fin Λ.card ↦ if e j ∈ S_Λᶜ then w j * ‖z0 j‖ else 0)
        (fun ν : ↥Λ ↦ if ν ∈ S_Λᶜ then legendreWeight ν.1 *
          ‖V_h.starProjection (legendreCoeff f ν.1)‖ else 0)
        (fun j ↦ by simp [w, z0])
      rw [eq1, hR, Finset.sum_ite_mem, Finset.univ_inter]
    have htail_k : (∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k ≤
        C_w * C_small * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
      rw [hSe_compl_eq]
      refine (div_le_div_of_nonneg_right (htail_z0 V_h hf) (Real.sqrt_nonneg k)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hk_pos,
        show 1 - 1 / p - 1 / (2 : ℝ) = 1 / (2 : ℝ) - 1 / p by ring,
        show k = ((m : ℝ) / polyLearningL m ε) / polyWRIPConst by dsimp only [k]; ring,
        Real.div_rpow hmL_pos.le polyWRIPConst_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg polyWRIPConst_pos.le,
        show -(1 / (2 : ℝ) - 1 / p) = 1 / p - 1 / 2 by ring]
      dsimp only [C_small]; ring
    have hA_z0_eq : matActHilbert A z0 =
        fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) •
          V_h.starProjection (legendrePartialSum Λ (legendreCoeff f) (y i)) := by
      ext i
      rw [← matActHilbert_normalizedSamplingMatrix_proj_eq V_h Λ f y i]
      simp only [matActHilbert_eq_sum]
      exact Fintype.sum_equiv e (fun j : Fin Λ.card ↦ A i j • z0 j)
        (fun ν : ↥Λ ↦
          Matrix.normalizedSamplingMatrix m (fun μ : ↥Λ ↦ legendreMultiCube μ.1) y i ν •
            V_h.starProjection (legendreCoeff f ν.1))
        fun j ↦ by simp [A, polySamplingMatrix_apply, Matrix.normalizedSamplingMatrix_apply, z0]
    have hAz0_sub : hilbertL2Norm (matActHilbert A z0 - d_vec) ≤
        hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) •
          (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i))) +
          sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) +
          hilbertL2Norm err / Real.sqrt (m : ℝ) := by
      have hres := hilbertL2Norm_matActHilbert_proj_sub_data_le V_h hm1 Λ hf y err
      have hA_eq : matActHilbert (Matrix.normalizedSamplingMatrix m
          (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
          (fun j ↦ V_h.starProjection (legendreCoeff f j.1)) = matActHilbert A z0 :=
        funext fun i ↦ (matActHilbert_normalizedSamplingMatrix_proj_eq V_h Λ f y i).trans
          (congrFun hA_z0_eq i).symm
      dsimp only at hres
      rwa [hA_eq] at hres
    have hAA'z0 : hilbertL2Norm (matActHilbert A z0 - matActHilbert A' z0) ≤
        C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
      have h1 := hilbertL2Norm_matActHilbert_poly_sub_dnn_le hδ_pos.le
        (abs_legendreMultiCube_sub_handcraftedFeatureDNN_le Λ (Finset.range n) hsupp e hδ_pos)
        y z0
      have h2 := hilbertL2Norm_starProjection_legendreCoeff_le_one V_h Λ e hf
      exact h1.trans ((mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le) h2).trans
        hsqrtΛδ_le_rpow)
    let R_d : ℝ := hilbertL2Norm (matActHilbert A' z0 - d_vec)
    have hRd_le : R_d ≤ C_tail * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
        C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
        sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) +
        hilbertL2Norm err / Real.sqrt (m : ℝ) := by
      have htri : R_d ≤ hilbertL2Norm (matActHilbert A z0 - d_vec) +
          hilbertL2Norm (matActHilbert A z0 - matActHilbert A' z0) := by
        dsimp only [R_d]
        rw [show matActHilbert A' z0 - d_vec =
            (matActHilbert A z0 - d_vec) - (matActHilbert A z0 - matActHilbert A' z0) by abel]
        exact hilbertL2Norm_sub_le _ _
      linarith only [htri, hy2, hAz0_sub, hAA'z0]
    have hl1_raw := weightedSqrtLasso_l1_recovery hRNSP' hk_pos hρ'_0 hρ'_1 hτ'_pos
      (fun j ↦ (legendreWeight_pos (e j).1).le) hcHat_lasso hz0_mem hSe_wt
    have hl2_raw := weightedSqrtLasso_l2_recovery hRNSP' hk_pos hρ'_0 hρ'_1 hτ'_pos
      (fun j ↦ legendreWeight_pos (e j).1) hcHat_lasso hz0_mem hSe_wt
    obtain ⟨hc_l1_1, hc_l1_2, hc_l1_3⟩ :=
      dnn_l1_coef_bounds hρ'_0 hρ'_le hτ'_pos.le hτ'_le
    obtain ⟨hc_l2_1, hc_l2_2, hc_l2_3⟩ :=
      dnn_l2_coef_bounds hρ'_le hτ'_pos.le hτ'_le
    have htail_coef_nn : 0 ≤ (∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (legendreWeight_pos (e j).1).le (norm_nonneg _)) (Real.sqrt_nonneg _)
    have hRd_nn : 0 ≤ R_d := hilbertL2Norm_nonneg _
    have hhl1_le : hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k ≤
        12 * ((∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k) + 28 * R_d + 16 * γ := by
      have h1 := mul_le_mul_of_nonneg_right hc_l1_1 htail_coef_nn
      have h2 := mul_le_mul_of_nonneg_right hc_l1_2 hRd_nn
      have h3 := mul_le_mul_of_nonneg_right hc_l1_3 hγ
      linarith only [hl1_raw, h1, h2, h3]
    have hhl2_le : hilbertL2Norm (cHat - z0) ≤
        22 * ((∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k) + 50 * R_d + 30 * γ := by
      have h1 := mul_le_mul_of_nonneg_right hc_l2_1 htail_coef_nn
      have h2 := mul_le_mul_of_nonneg_right hc_l2_2 hRd_nn
      have h3 := mul_le_mul_of_nonneg_right hc_l2_3 hγ
      linarith only [hl2_raw, h1, h2, h3]
    have hboch_tail : l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) ≤
        C₂ * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) :=
      (hL2 hn1 hf).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hmL_pos (div_polyLearningL_le_polyTruncSize m ε) hexp_le)
        hC₂_pos.le)
    have hEh_nn : 0 ≤ sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
    have he_nn := div_nonneg (hilbertL2Norm_nonneg err) (Real.sqrt_nonneg (m : ℝ))
    have hrpow_nn := Real.rpow_nonneg hmL_pos.le (1 / (2 : ℝ) - 1 / p)
    have hsum_leg_norm : ∀ z : Fin Λ.card → V,
        l2BochnerNorm (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j) ≤
          sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) +
            l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
            hilbertL2Norm (z - z0) := fun z ↦ by
      have hre : (fun x : UnitCubeInf ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j) =
          fun x ↦ f x - ∑ ν : ↥Λ, legendreMultiCube ν.1 x • z (e.symm ν) := by
        ext x; congr 1
        exact Fintype.sum_equiv e (fun j ↦ legendreMultiCube (e j).1 x • z j)
          (fun ν ↦ legendreMultiCube ν.1 x • z (e.symm ν)) fun j ↦ by simp
      have hnorm :
          hilbertL2Norm (fun ν : ↥Λ ↦ z (e.symm ν) - V_h.starProjection (legendreCoeff f ν.1)) =
            hilbertL2Norm (z - z0) := by
        rw [hilbertL2Norm_eq_sqrt, hilbertL2Norm_eq_sqrt]
        congr 1; exact (Fintype.sum_equiv e
          (fun j ↦ ‖(z - z0) j‖ ^ 2)
          (fun ν ↦ ‖z (e.symm ν) - V_h.starProjection (legendreCoeff f ν.1)‖ ^ 2)
          fun j ↦ by simp [z0]).symm
      rw [hre, ← hnorm]
      exact l2BochnerNorm_sub_legendreSum_le V_h Λ hf (fun ν ↦ z (e.symm ν))
    have hcHat_l2 : hilbertL2Norm cHat ≤ 1 + hilbertL2Norm (cHat - z0) := by
      have h1 : hilbertL2Norm cHat ≤ hilbertL2Norm z0 + hilbertL2Norm (cHat - z0) := by
        simpa [add_sub_cancel] using hilbertL2Norm_add_le z0 (cHat - z0)
      linarith [hilbertL2Norm_starProjection_legendreCoeff_le_one V_h Λ e hf]
    have hcont_f : Continuous f := continuous_of_inHoloClass hf
    have hcont_sum : ∀ z : Fin Λ.card → V,
        Continuous fun x : UnitCubeInf ↦ ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j :=
      fun z ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_legendreMultiCube (e j).1).smul continuous_const
    have hfull_err :
        l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hinHat houtHat x) ≤
          sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) +
            l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
            hilbertL2Norm (cHat - z0) +
            (C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
              hilbertL2Norm (cHat - z0)) := by
      have heq_fΦ : dnnApproxFuncPrefix φV ΦHat hinHat houtHat =
          dnnApproxFunc φV (Finset.range n) ΦHat (inDim_of_mem_handcraftedDNNClass hcHat_mem)
            houtHat := funext fun x ↦ (dnnApproxFunc_range_eq_prefix φV ΦHat _ houtHat x).symm
      have htri := l2BochnerNorm_add_le_of_continuous (hcont_f.sub (hcont_sum cHat))
        ((hcont_sum cHat).sub (continuous_dnnApproxFunc φV (Finset.range n) ΦHat
          (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat))
      have heq_split : (fun x : UnitCubeInf ↦
            f x - dnnApproxFunc φV (Finset.range n) ΦHat
              (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat x) =
          (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) +
            (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
              dnnApproxFunc φV (Finset.range n) ΦHat
                (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat x) := by
        ext x; simp only [Pi.add_apply]; abel
      rw [heq_fΦ, heq_split]
      have hZ_eq : ΦHat = handcraftedDNN Λ (Finset.range n) hsupp e hδ_pos ZHat :=
        (tanhLinearReadout_extractOutputWeights_of_mem hcHat_mem).symm
      have happrox := l2BochnerNorm_legendreSum_sub_dnnApproxFunc_le Λ (Finset.range n) hsupp e
        hδ_pos φV ZHat (hZ_eq ▸ inDim_of_mem_handcraftedDNNClass hcHat_mem)
        (hZ_eq ▸ houtHat)
      have happrox' : l2BochnerNorm (fun x ↦
          (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
            dnnApproxFunc φV (Finset.range n) ΦHat (inDim_of_mem_handcraftedDNNClass hcHat_mem)
              houtHat x) ≤ Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat := by
        simpa only [← hZ_eq] using happrox
      have hpert : Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat ≤
          C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
            hilbertL2Norm (cHat - z0) := by
        calc Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat
            ≤ Real.sqrt (Λ.card : ℝ) * δ * (1 + hilbertL2Norm (cHat - z0)) :=
              mul_le_mul_of_nonneg_left hcHat_l2 (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le)
          _ = Real.sqrt (Λ.card : ℝ) * δ +
                (Real.sqrt (Λ.card : ℝ) * δ) * hilbertL2Norm (cHat - z0) := by ring
          _ ≤ C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                1 * hilbertL2Norm (cHat - z0) :=
              add_le_add hsqrtΛδ_le_rpow
                (mul_le_mul_of_nonneg_right (hsqrtΛδ_le_one_sixty.trans (by norm_num))
                  (hilbertL2Norm_nonneg _))
          _ = C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                hilbertL2Norm (cHat - z0) := by rw [one_mul]
      exact htri.trans (add_le_add (hsum_leg_norm cHat) (happrox'.trans hpert))
    let cPruned := pruneVec (topSupport n cHat) cHat
    have hpruned_err :
        l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦCheck hinC houtC x) ≤
          sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) +
            l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
            (hilbertL2Norm (cHat - z0) +
              hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k +
              (∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
            (C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
              hilbertL2Norm (cHat - z0)) := by
      have heq_fC : dnnApproxFuncPrefix φV ΦCheck hinC houtC =
          dnnApproxFunc φV (Finset.range n) ΦCheck
            (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC :=
        funext fun x ↦ (dnnApproxFunc_range_eq_prefix φV ΦCheck _ houtC x).symm
      have htri := l2BochnerNorm_add_le_of_continuous (hcont_f.sub (hcont_sum cPruned))
        ((hcont_sum cPruned).sub (continuous_dnnApproxFunc φV (Finset.range n) ΦCheck
          (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC))
      have heq_split : (fun x : UnitCubeInf ↦ f x - dnnApproxFunc φV (Finset.range n) ΦCheck
            (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC x) =
          (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) +
            (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) -
              dnnApproxFunc φV (Finset.range n) ΦCheck
                (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos)
                houtC x) := by
        ext x; simp only [Pi.add_apply]; abel
      rw [heq_fC, heq_split]
      have hprune_l2 := hilbertL2Norm_pruneVec_topSupport_sub_le
        (fun j : Fin Λ.card ↦ one_le_legendreWeight (e j).1) hn1 cHat z0 (hSe_wt.trans hks)
      have hcoef_k : Real.sqrt (2 / (n : ℝ)) ≤ 1 / Real.sqrt k := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        rw [Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt hk_pos.le,
          div_le_div_iff₀ (Nat.cast_pos.mpr hn1) hk_pos]; linarith
      have hnn_sum : 0 ≤ hilbertWeightedL1Norm w (cHat - z0) + ∑ j ∈ S_eᶜ, w j * ‖z0 j‖ :=
        add_nonneg (hilbertWeightedL1Norm_nonneg (fun j ↦ (legendreWeight_pos (e j).1).le) _)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (legendreWeight_pos (e j).1).le (norm_nonneg _))
      have hprune_bd : hilbertL2Norm (cPruned - z0) ≤ hilbertL2Norm (cHat - z0) +
          hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k +
          (∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k := by
        have hmul := (mul_le_mul_of_nonneg_right hcoef_k hnn_sum).trans_eq (by ring :
          (1 / Real.sqrt k) * (hilbertWeightedL1Norm w (cHat - z0) + ∑ j ∈ S_eᶜ, w j * ‖z0 j‖) =
            hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k +
              (∑ j ∈ S_eᶜ, w j * ‖z0 j‖) / Real.sqrt k)
        linarith
      have happrox := l2BochnerNorm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le Λ e φV n ZHat
        (Finset.range n) hsupp hδ_pos
      have hcPr_le : hilbertL2Norm cPruned ≤ 1 + hilbertL2Norm (cHat - z0) :=
        (hilbertL2Norm_pruneVec_le _ cHat).trans hcHat_l2
      have hpert : Real.sqrt (n : ℝ) * δ * hilbertL2Norm cPruned ≤
          C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
            hilbertL2Norm (cHat - z0) := by
        calc Real.sqrt (n : ℝ) * δ * hilbertL2Norm cPruned
            ≤ Real.sqrt (n : ℝ) * δ * (1 + hilbertL2Norm (cHat - z0)) :=
              mul_le_mul_of_nonneg_left hcPr_le (mul_nonneg (Real.sqrt_nonneg _) hδ_pos.le)
          _ = Real.sqrt (n : ℝ) * δ +
                (Real.sqrt (n : ℝ) * δ) * hilbertL2Norm (cHat - z0) := by ring
          _ ≤ C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                1 * hilbertL2Norm (cHat - z0) :=
              add_le_add hsqrtnδ_le_rpow
                (mul_le_mul_of_nonneg_right (hsqrtnδ_le_one_twenty.trans (by norm_num))
                  (hilbertL2Norm_nonneg _))
          _ = C_exp * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                hilbertL2Norm (cHat - z0) := by rw [one_mul]
      exact htri.trans (add_le_add ((hsum_leg_norm cPruned).trans (add_le_add le_rfl hprune_bd))
        (happrox.trans hpert))
    exact ⟨combine_dnn_full hEh_nn he_nn hγ hrpow_nn hboch_tail htail_k
        hRd_le (le_max_right _ _) hC₂_pos.le (mul_nonneg hCw_pos.le hCsmall_pos.le)
        hCtail_pos.le hCexp_pos.le hhl2_le hfull_err,
      dnnWidth_prunedHandcraftedDNN_le_mul_sq Λ e φV n ZHat (Finset.range n) hsupp hδ_pos hn1 hnm
        hnm Finset.Subset.rfl,
      hpruned_depth ZHat,
      combine_dnn_pruned hEh_nn he_nn hγ hrpow_nn hboch_tail htail_k hRd_le (le_max_right _ _)
        hC₂_pos.le (mul_nonneg hCw_pos.le hCsmall_pos.le) hCtail_pos.le hCexp_pos.le hhl1_le
        hhl2_le hpruned_err⟩
  · push Not at hm_large
    refine (by linarith : 1 - ε ≤ 1).trans (probReal_univ.symm.trans_le
      (measureReal_mono (fun y _ ↦ ?_) (measure_ne_top _ _)))
    intro err γ hγ ΦHat hcHat
    have hcHat_mem : ΦHat ∈ 𝒩 :=
      ((isDNNGammaMinimizer_def _ _ _ _ _ _ _ _ _ _ _).mp hcHat).1
    have hinHat : ΦHat.inDim = n :=
      (inDim_of_mem_handcraftedDNNClass hcHat_mem).trans (Finset.card_range n)
    have houtHat : ΦHat.outDim = K := outDim_of_mem_handcraftedDNNClass hcHat_mem
    refine ⟨hinHat, houtHat, ?_⟩
    intro ZHat ΦCheck hinC houtC ζ
    have hcHat_lasso := ((isDNNGammaMinimizer_handcrafted_iff Λ (Finset.range n) hsupp e hδ_pos
      hm1 φ y (fun i ↦ f (y i) + err i) (lamDNN m ε) w γ ΦHat).mp hcHat).2
    let cHat : Fin Λ.card → V := expandInBasis φV ZHat
    let d_vec : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + err i)
    have hopt := hcHat_lasso.2 0 (fun _ ↦ V_h.zero_mem)
    simp only [weightedSqrtLassoObj_eq, hilbertWeightedL1Norm_zero, mul_zero, zero_add,
      matActHilbert_zero, zero_sub, hilbertL2Norm_neg] at hopt
    have hd_le : hilbertL2Norm d_vec ≤ 1 + hilbertL2Norm err / Real.sqrt (m : ℝ) := by
      have hsplit : d_vec = (fun i ↦ (1 / Real.sqrt (m : ℝ)) • f (y i)) +
          (fun i ↦ (1 / Real.sqrt (m : ℝ)) • err i) := by ext i; simp [d_vec, smul_add]
      have h1 : hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • f (y i)) ≤ 1 := by
        rw [hilbertL2Norm_eq_sqrt, Real.sqrt_le_iff]; refine ⟨zero_le_one, ?_⟩
        calc ∑ i : Fin m, ‖(1 / Real.sqrt (m : ℝ)) • f (y i)‖ ^ 2
            ≤ ∑ _i : Fin m, (1 / (m : ℝ)) * 1 ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
                Real.sq_sqrt hm_pos.le]
              exact mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (norm_nonneg _)
                  (norm_apply_le_one_of_inHoloClass hf (y i)) 2).trans_eq (one_pow 2))
                (by positivity)
          _ = 1 ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_pos.ne']
      have h2 : hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • err i) =
          hilbertL2Norm err / Real.sqrt (m : ℝ) :=
        (hilbertL2Norm_smul (1 / Real.sqrt (m : ℝ)) err).trans
          (by rw [abs_of_nonneg (by positivity), one_div_mul_eq_div])
      rw [hsplit]; exact (hilbertL2Norm_add_le _ _).trans (h2 ▸ add_le_add h1 le_rfl)
    have hL1_le : hilbertWeightedL1Norm w cHat ≤
        3 * (1 + hilbertL2Norm err / Real.sqrt (m : ℝ) + γ) := by
      have hlam_mul : lamDNN m ε * hilbertWeightedL1Norm w cHat ≤
          1 + hilbertL2Norm err / Real.sqrt (m : ℝ) + γ :=
        (le_add_of_nonneg_right (hilbertL2Norm_nonneg _)).trans
          (hopt.trans (add_le_add hd_le le_rfl))
      rw [← le_div_iff₀' (lamDNN_pos m ε), div_eq_inv_mul] at hlam_mul
      exact hlam_mul.trans (mul_le_mul_of_nonneg_right
        (inv_lamDNN_le_of_lt hm hε0 hε1 hm_large)
        (add_nonneg (add_nonneg zero_le_one
          (div_nonneg (hilbertL2Norm_nonneg _) (Real.sqrt_nonneg _))) hγ))
    have hcHat_l2 : hilbertL2Norm cHat ≤ 3 * (1 + hilbertL2Norm err / Real.sqrt (m : ℝ) + γ) :=
      (hilbertL2Norm_le_weightedL1_local (fun j ↦ one_le_legendreWeight (e j).1) cHat).trans hL1_le
    have hone : 1 ≤ C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
      have h1 : 1 = C_small * polyWRIPConst ^ (1 / (2 : ℝ) - 1 / p) := by
        dsimp only [C_small]; rw [← Real.rpow_add polyWRIPConst_pos,
          show 1 / p - 1 / (2 : ℝ) + (1 / (2 : ℝ) - 1 / p) = 0 by ring, Real.rpow_zero]
      exact h1.trans_le (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_nonpos hmL_pos ((div_lt_iff₀ hL_pos).mpr hm_large).le hexp_le)
        (Real.rpow_nonneg polyWRIPConst_pos.le _) hC_pos.le)
    have hEh_nn : 0 ≤ sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
    have he_nn := div_nonneg (hilbertL2Norm_nonneg err) (Real.sqrt_nonneg (m : ℝ))
    have hf_l2 : l2BochnerNorm f ≤ 1 :=
      l2BochnerNorm_le_of_norm_le zero_le_one (norm_apply_le_one_of_inHoloClass hf)
    have hcont_f : Continuous f := continuous_of_inHoloClass hf
    have hcont_sum : ∀ z : Fin Λ.card → V,
        Continuous fun x : UnitCubeInf ↦ ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j :=
      fun z ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_legendreMultiCube (e j).1).smul continuous_const
    have hl2_sum : ∀ z : Fin Λ.card → V,
        l2BochnerNorm (fun x ↦ ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j) =
          hilbertL2Norm z := fun z ↦ by
      let cExt : (ℕ →₀ ℕ) → V := fun ν ↦ if hν : ν ∈ Λ then z (e.symm ⟨ν, hν⟩) else 0
      have hre : (fun x : UnitCubeInf ↦ ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • z j) =
          legendrePartialSum Λ cExt := by
        ext x; rw [legendrePartialSum_def,
          ← Finset.sum_coe_sort Λ (fun ν ↦ legendreMultiCube ν x • cExt ν)]
        refine Fintype.sum_equiv e (fun j ↦ legendreMultiCube (e j).1 x • z j)
          (fun ν : ↥Λ ↦ legendreMultiCube ν.1 x • cExt ν.1) fun j ↦ by simp [cExt]
      rw [hre, l2BochnerNorm_def, l2BochnerNorm_legendrePartialSum,
        ← Finset.sum_coe_sort Λ (fun ν ↦ ‖cExt ν‖ ^ 2), hilbertL2Norm_eq_sqrt]
      congr 1; exact Fintype.sum_equiv e (fun j ↦ ‖z j‖ ^ 2)
        (fun ν : ↥Λ ↦ ‖cExt ν.1‖ ^ 2) (fun j ↦ by simp [cExt]) |>.symm
    have hfull_sm :
        l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hinHat houtHat x) ≤ 160 * ζ := by
      have heq_fΦ : dnnApproxFuncPrefix φV ΦHat hinHat houtHat =
          dnnApproxFunc φV (Finset.range n) ΦHat (inDim_of_mem_handcraftedDNNClass hcHat_mem)
            houtHat := funext fun x ↦ (dnnApproxFunc_range_eq_prefix φV ΦHat _ houtHat x).symm
      have hZ_eq : ΦHat = handcraftedDNN Λ (Finset.range n) hsupp e hδ_pos ZHat :=
        (tanhLinearReadout_extractOutputWeights_of_mem hcHat_mem).symm
      have happrox := l2BochnerNorm_legendreSum_sub_dnnApproxFunc_le Λ (Finset.range n) hsupp e
        hδ_pos φV ZHat (hZ_eq ▸ inDim_of_mem_handcraftedDNNClass hcHat_mem) (hZ_eq ▸ houtHat)
      have happrox' : l2BochnerNorm (fun x ↦
          (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
            dnnApproxFunc φV (Finset.range n) ΦHat (inDim_of_mem_handcraftedDNNClass hcHat_mem)
              houtHat x) ≤ Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat := by
        simpa only [← hZ_eq] using happrox
      have htri1 := l2BochnerNorm_sub_le_of_continuous hcont_f (hcont_sum cHat)
      have htri2 := l2BochnerNorm_add_le_of_continuous (hcont_f.sub (hcont_sum cHat))
        ((hcont_sum cHat).sub (continuous_dnnApproxFunc φV (Finset.range n) ΦHat
          (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat))
      have heq_sp : (fun x : UnitCubeInf ↦ f x - dnnApproxFunc φV (Finset.range n) ΦHat
            (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat x) =
          (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) +
            (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
              dnnApproxFunc φV (Finset.range n) ΦHat (inDim_of_mem_handcraftedDNNClass hcHat_mem)
                houtHat x) := by
        ext x; simp only [Pi.add_apply]; abel
      rw [heq_fΦ, heq_sp]
      have hbd1 : l2BochnerNorm (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x •
            cHat j) ≤ 1 + hilbertL2Norm cHat := htri1.trans (add_le_add hf_l2 (hl2_sum cHat).le)
      have hbd2 : Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat ≤ hilbertL2Norm cHat :=
        (mul_le_mul_of_nonneg_right (hsqrtΛδ_le_one_sixty.trans (by norm_num : (1 / 60 : ℝ) ≤ 1))
          (hilbertL2Norm_nonneg cHat)).trans_eq (one_mul _)
      calc l2BochnerNorm ((fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) +
              (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
                dnnApproxFunc φV (Finset.range n) ΦHat
                  (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat x))
          ≤ l2BochnerNorm (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) +
              l2BochnerNorm (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cHat j) -
                dnnApproxFunc φV (Finset.range n) ΦHat
                  (inDim_of_mem_handcraftedDNNClass hcHat_mem) houtHat x) := htri2
        _ ≤ (1 + hilbertL2Norm cHat) + Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm cHat :=
            add_le_add hbd1 happrox'
        _ ≤ 160 * ζ := by dsimp only [ζ]; linarith only [hbd2, hcHat_l2, hone, hEh_nn, he_nn, hγ]
    let cPruned := pruneVec (topSupport n cHat) cHat
    have hpruned_sm :
        l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦCheck hinC houtC x) ≤ 160 * ζ := by
      have heq_fC : dnnApproxFuncPrefix φV ΦCheck hinC houtC =
          dnnApproxFunc φV (Finset.range n) ΦCheck
            (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC :=
        funext fun x ↦ (dnnApproxFunc_range_eq_prefix φV ΦCheck _ houtC x).symm
      have happrox := l2BochnerNorm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le Λ e φV n ZHat
        (Finset.range n) hsupp hδ_pos
      have hcPr_le : hilbertL2Norm cPruned ≤ 3 * (1 + hilbertL2Norm err / Real.sqrt (m : ℝ) + γ) :=
        (hilbertL2Norm_pruneVec_le _ cHat).trans hcHat_l2
      have htri1 := l2BochnerNorm_sub_le_of_continuous hcont_f (hcont_sum cPruned)
      have htri2 := l2BochnerNorm_add_le_of_continuous (hcont_f.sub (hcont_sum cPruned))
        ((hcont_sum cPruned).sub (continuous_dnnApproxFunc φV (Finset.range n) ΦCheck
          (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC))
      have heq_sp : (fun x : UnitCubeInf ↦ f x - dnnApproxFunc φV (Finset.range n) ΦCheck
            (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos) houtC x) =
          (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) +
            (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) -
              dnnApproxFunc φV (Finset.range n) ΦCheck
                (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos)
                houtC x) := by
        ext x; simp only [Pi.add_apply]; abel
      rw [heq_fC, heq_sp]
      have hbd1 : l2BochnerNorm (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x •
            cPruned j) ≤ 1 + hilbertL2Norm cPruned := htri1.trans (add_le_add hf_l2 (hl2_sum _).le)
      have hbd2 : Real.sqrt (n : ℝ) * δ * hilbertL2Norm cPruned ≤ hilbertL2Norm cPruned :=
        (mul_le_mul_of_nonneg_right (hsqrtnδ_le_one_twenty.trans (by norm_num : (1 / 20 : ℝ) ≤ 1))
          (hilbertL2Norm_nonneg cPruned)).trans_eq (one_mul _)
      calc l2BochnerNorm
            ((fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) +
              (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) -
                dnnApproxFunc φV (Finset.range n) ΦCheck
                  (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos)
                  houtC x))
          ≤ l2BochnerNorm
              (fun x ↦ f x - ∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) +
              l2BochnerNorm (fun x ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 x • cPruned j) -
                dnnApproxFunc φV (Finset.range n) ΦCheck
                  (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ_pos)
                  houtC x) := htri2
        _ ≤ (1 + hilbertL2Norm cPruned) + Real.sqrt (n : ℝ) * δ * hilbertL2Norm cPruned :=
            add_le_add hbd1 happrox
        _ ≤ 160 * ζ := by dsimp only [ζ]; linarith only [hbd2, hcPr_le, hone, hEh_nn, he_nn, hγ]
    exact ⟨hfull_sm,
      dnnWidth_prunedHandcraftedDNN_le_mul_sq Λ e φV n ZHat (Finset.range n) hsupp hδ_pos hn1 hnm
        hnm Finset.Subset.rfl,
      hpruned_depth ZHat, hpruned_sm⟩

/-- **Theorem `\label{thm:main-res-dnn}` (`near_optimal_learning_dnn`)**:
Practical existence theorem for `(b, 1)`-holomorphic Hilbert-valued functions: there exist
universal constants `c₁, c₂, c₃ ≥ 1`, a constant `C(p, b) > 0` depending only on `p` and `b`,
and a regularization schedule `lam(m, ε) > 0` depending only on `m` and `ε` such that for every
`m ≥ 3`, `0 < ε < 1`, `n = ⌈m / L(m, ε)⌉`, real Hilbert space `V`, and finite-dimensional
subspace `V_h` with basis `φ : Fin K → V_h`, there exist a nonempty class `𝒩` of tanh DNNs
`ℝ^n → ℝ^K` (`width ≤ c₁ m^{3 + log₂ m}`, `depth ≤ c₂ log m`) and a nonnegative regularizer
`J : ANN → ℝ` equivalent to the Frobenius norm of the trainable parameters such that for every
`0 < p < 1`, `b ∈ ℓ^p_M(ℕ)` (`b ≥ 0`), and `f ∈ InHoloClass b`, with probability at least `1 - ε`,
every `γ`-minimizer `ΦHat ∈ 𝒩` (`γ ≥ 0`) of `\label{trainingprob1}` satisfies
`l2BochnerNorm (f - f_{ΦHat}) ≤ c₃ * ζ`. -/
theorem near_optimal_learning_dnn.{u} :
    ∃ c₁ c₂ c₃ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      ∃ C : ℝ → (ℕ → ℝ) → ℝ,
        (∀ {p : ℝ} {b : ℕ → ℝ}, 0 < p → p < 1 → (∀ j, 0 ≤ b j) → InMonotoneLp p b →
          0 < C p b) ∧
      ∃ lam : ℕ → ℝ → ℝ, (∀ m ε, 0 < lam m ε) ∧
        ∀ {m : ℕ}, 3 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          let n := polyTruncSize m ε
          ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
            (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {K : ℕ}
            (φ : Module.Basis (Fin K) ℝ V_h),
            let φV : Fin K → V := fun k ↦ (φ k : V)
            ∃ (𝒩 : Set ANN) (J : ANN → ℝ), 𝒩.Nonempty ∧
              (∀ Φ₁ ∈ 𝒩, ∀ Φ₂ ∈ 𝒩, Φ₁.dims = Φ₂.dims) ∧
              (∀ Φ ∈ 𝒩, Φ.inDim = n ∧ Φ.outDim = K ∧
                (dnnWidth Φ : ℝ) ≤ c₁ * (m : ℝ) ^ (3 + Real.logb 2 (m : ℝ)) ∧
                (dnnDepth Φ : ℝ) ≤ c₂ * Real.log (m : ℝ)) ∧
              (∀ Φ, 0 ≤ J Φ) ∧
              (∃ (N : ℕ) (param : Matrix (Fin K) (Fin N) ℝ → ANN) (c_lo c_hi : ℝ),
                0 < c_lo ∧ 0 < c_hi ∧ Function.Injective param ∧ Set.range param = 𝒩 ∧
                ∀ W : Matrix (Fin K) (Fin N) ℝ,
                  c_lo * Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W k j) ^ 2) ≤ J (param W) ∧
                  J (param W) ≤ c_hi * Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W k j) ^ 2)) ∧
              (∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InMonotoneLp p b →
                ∀ {f : UnitCubeInf → V}, InHoloClass b f →
                  1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
                    {y : Fin m → UnitCubeInf |
                      ∀ (err : Fin m → V) {γ : ℝ}, 0 ≤ γ → ∀ ΦHat ∈ 𝒩,
                        ∀ (hinHat : ΦHat.inDim = n) (houtHat : ΦHat.outDim = K),
                          (∀ Φ ∈ 𝒩, ∀ (hinΦ : Φ.inDim = n) (houtΦ : Φ.outDim = K),
                            Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m,
                              ‖dnnApproxFuncPrefix φV ΦHat hinHat houtHat (y i) -
                                (f (y i) + err i)‖ ^ 2) + lam m ε * J ΦHat ≤
                            Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m,
                              ‖dnnApproxFuncPrefix φV Φ hinΦ houtΦ (y i) -
                                (f (y i) + err i)‖ ^ 2) + lam m ε * J Φ + γ) →
                          let ζ := C p b * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                            hilbertL2Norm err / Real.sqrt (m : ℝ) +
                            sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ
                          l2BochnerNorm
                            (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hinHat houtHat x) ≤
                            c₃ * ζ}) := by
  classical
  let C : ℝ → (ℕ → ℝ) → ℝ := fun p b ↦
    if h : 0 < p ∧ p < 1 ∧ (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b then
      (near_optimal_learning_dnn_joint.{u} h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 1
  have hC_pos : ∀ {p : ℝ} {b : ℕ → ℝ}, 0 < p → p < 1 → (∀ j, 0 ≤ b j) → InMonotoneLp p b →
      0 < C p b := fun {p b} hp0 hp1 hb hb_mon ↦ by
    have hcond : 0 < p ∧ p < 1 ∧ (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b := ⟨hp0, hp1, hb, hb_mon⟩
    dsimp only [C]; rw [dite_eq_left hcond]
    exact (near_optimal_learning_dnn_joint.{u} hp0 hp1 hb hb_mon).choose_spec.1
  refine ⟨12, 4, 160, by norm_num, by norm_num, by norm_num, C, hC_pos, lamDNN, lamDNN_pos, ?_⟩
  intro m hm ε hε0 hε1 n V _ _ _ V_h _ K φ φV
  let Λ := hyperbolicCross n
  let e : Fin Λ.card ≃ Λ := Λ.equivFin.symm
  let hsupp : ∀ ν ∈ Λ, ν.support ⊆ Finset.range n :=
    fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν
  have hδ : 0 < deltaDNN m ε := deltaDNN_pos hm hε0 hε1
  let w : Fin Λ.card → ℝ := fun j ↦ legendreWeight (e j).1
  let h : Fin Λ.card → ℝ := handcraftedScale Λ e (deltaDNN m ε)
  let 𝒩 := handcraftedDNNClass Λ (Finset.range n) hsupp e hδ K
  let J : ANN → ℝ := dnnRegularizer w φV h
  refine ⟨𝒩, J, ⟨handcraftedDNN Λ (Finset.range n) hsupp e hδ 0,
    mem_handcraftedDNNClass_iff.mpr ⟨0, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ₁ hΦ₁ Φ₂ hΦ₂
    rcases mem_handcraftedDNNClass_iff.mp hΦ₁ with ⟨Z₁, rfl⟩
    rcases mem_handcraftedDNNClass_iff.mp hΦ₂ with ⟨Z₂, rfl⟩
    simp only [tanhLinearReadout_def, ANN.dims_matrixANN_comp]
  · intro Φ hΦ
    obtain ⟨hw, hd⟩ := width_depth_handcrafted_le hm hε0 hε1 e hδ hΦ
    exact ⟨(inDim_of_mem_handcraftedDNNClass hΦ).trans (Finset.card_range n),
      outDim_of_mem_handcraftedDNNClass hΦ, hw, hd⟩
  · intro Φ
    exact dnnRegularizer_nonneg (fun j ↦ (legendreWeight_pos (e j).1).le) φV h Φ
  · have hh_pos : ∀ j : Fin Λ.card, 0 < h j := fun j ↦ handcraftedScale_pos Λ e hδ j
    have hw_pos : ∀ j : Fin Λ.card, 0 < w j := fun j ↦ legendreWeight_pos (e j).1
    obtain ⟨c_lo, c_hi, hc_lo, hc_hi, hnorm⟩ := exists_norm_equiv_dnnRegularizer φ hw_pos hh_pos
      (outDim_handcraftedFeatureDNN Λ (Finset.range n) hsupp e hδ)
      (extractOutputWeights_handcrafted Λ (Finset.range n) hsupp e hδ)
    let param : Matrix (Fin K) (Fin Λ.card) ℝ → ANN :=
      fun W ↦ handcraftedDNN Λ (Finset.range n) hsupp e hδ ((W * Matrix.diagonal h).transpose)
    have hZ_W : ∀ W : Matrix (Fin K) (Fin Λ.card) ℝ,
        ((W * Matrix.diagonal h).transpose).transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹) = W :=
      fun W ↦ by
        rw [Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
          show (fun j : Fin Λ.card ↦ h j * (h j)⁻¹) = fun _ ↦ (1 : ℝ) from
            funext fun j ↦ mul_inv_cancel₀ (hh_pos j).ne',
          Matrix.diagonal_one, Matrix.mul_one]
    have hinj : Function.Injective param := fun W₁ W₂ hW ↦ by
      have hZ : (W₁ * Matrix.diagonal h).transpose = (W₂ * Matrix.diagonal h).transpose := by
        have hW' := congrArg (extractOutputWeights Λ.card K h) hW
        simpa only [param, h, extractOutputWeights_handcrafted] using hW'
      have hW' := congrArg (fun M ↦ M.transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹)) hZ
      simpa only [hZ_W] using hW'
    have hrange : Set.range param = 𝒩 := by
      ext Φ; constructor
      · rintro ⟨W, rfl⟩
        exact mem_handcraftedDNNClass_iff.mpr ⟨(W * Matrix.diagonal h).transpose, rfl⟩
      · intro hΦ
        rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩
        refine ⟨Z.transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹), ?_⟩
        dsimp only [param]
        rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
          show (fun j : Fin Λ.card ↦ (h j)⁻¹ * h j) = fun _ ↦ (1 : ℝ) from
            funext fun j ↦ inv_mul_cancel₀ (hh_pos j).ne',
          Matrix.diagonal_one, Matrix.mul_one, Matrix.transpose_transpose]
    refine ⟨Λ.card, param, c_lo, c_hi, hc_lo, hc_hi, hinj, hrange, fun W ↦ ?_⟩
    simpa only [param, J, hZ_W W] using hnorm ((W * Matrix.diagonal h).transpose)
  · intro p hp0 hp1 b hb hb_mon f hf
    have hcond : 0 < p ∧ p < 1 ∧ (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b := ⟨hp0, hp1, hb, hb_mon⟩
    have hC_eq : C p b =
        (near_optimal_learning_dnn_joint.{u} hp0 hp1 hb hb_mon).choose := by
      dsimp only [C]; rw [dite_eq_left hcond]
    have hjoint := (near_optimal_learning_dnn_joint.{u} hp0 hp1 hb hb_mon).choose_spec.2
      hm hε0 hε1 V_h φ e hf
    refine hjoint.trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _))
    dsimp only [Set.mem_ofPred_eq] at hy ⊢
    intro err γ hγ ΦHat hΦHat hinHat houtHat hmin
    have hcHat : IsDNNGammaMinimizer m (Finset.range n) y (fun i ↦ f (y i) + err i)
        (lamDNN m ε) w φV h 𝒩 γ ΦHat := by
      refine (isDNNGammaMinimizer_def _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hΦHat, hinHat.trans (Finset.card_range n).symm, houtHat, fun Φ hΦ hinΦ houtΦ ↦ ?_⟩
      rw [dnnTrainingObj_range_eq_prefix, dnnTrainingObj_range_eq_prefix]
      exact hmin Φ hΦ (hinΦ.trans (Finset.card_range n)) houtΦ
    obtain ⟨hin', hout', hbd, _⟩ := hy err hγ ΦHat hcHat
    simpa only [hC_eq] using hbd

/-- **Section 9.4 (`pruned_handcrafted_dnn_generalization`)**:
Post-training top-`n` pruning of any `γ`-minimizer `ΦHat` over `handcraftedDNNClass` produces
`ΦCheck = prunedHandcraftedDNN ...` supported on at most `n = polyTruncSize m ε` basis
polynomials, with `ΦCheck.inDim = n`, `ΦCheck.outDim = K`, `dnnWidth ΦCheck ≤ 4 * m ^ 2`,
`dnnDepth ΦCheck ≤ 4 * log m`, and `l2BochnerNorm (f - f_{ΦCheck}) ≤ 160 * ζ` jointly with
probability at least `1 - ε`. -/
theorem pruned_handcrafted_dnn_generalization.{u} :
    ∃ c₁ c₂ c₃ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InMonotoneLp p b →
        ∃ C : ℝ, 0 < C ∧
          ∀ {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
            let n := polyTruncSize m ε
            let Λ := hyperbolicCross n
            let hsupp : ∀ ν ∈ Λ, ν.support ⊆ Finset.range n :=
              fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν
            let δ := deltaDNN m ε
            ∀ (e : Fin Λ.card ≃ Λ)
              {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
              (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {K : ℕ}
              (φ : Module.Basis (Fin K) ℝ V_h)
              {f : UnitCubeInf → V}, InHoloClass b f →
              let w : Fin Λ.card → ℝ := fun j ↦ legendreWeight (e j).1
              let φV : Fin K → V := fun k ↦ (φ k : V)
              let h := handcraftedScale Λ e δ
              let 𝒩 := handcraftedDNNClass Λ (Finset.range n) hsupp e (deltaDNN_pos hm hε0 hε1) K
              1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
                {y : Fin m → UnitCubeInf |
                  ∀ (err : Fin m → V) {γ : ℝ}, 0 ≤ γ →
                    ∀ ΦHat : ANN,
                      IsDNNGammaMinimizer m (Finset.range n) y (fun i ↦ f (y i) + err i)
                        (lamDNN m ε) w φV h 𝒩 γ ΦHat →
                      let ZHat := extractOutputWeights Λ.card K h ΦHat
                      let S := prunedIndexSet Λ e φV n ZHat
                      let ΦCheck := prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                        (deltaDNN_pos hm hε0 hε1)
                      let hinC : ΦCheck.inDim = n :=
                        (inDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                          (deltaDNN_pos hm hε0 hε1)).trans (Finset.card_range n)
                      let houtC : ΦCheck.outDim = K :=
                        outDim_prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp
                          (deltaDNN_pos hm hε0 hε1)
                      let ζ := C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                        hilbertL2Norm err / Real.sqrt (m : ℝ) +
                        sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ
                      S.card ≤ n ∧ ΦCheck.inDim = n ∧ ΦCheck.outDim = K ∧
                        (dnnWidth ΦCheck : ℝ) ≤ c₁ * (m : ℝ) ^ 2 ∧
                        (dnnDepth ΦCheck : ℝ) ≤ c₂ * Real.log (m : ℝ) ∧
                        l2BochnerNorm
                          (fun x ↦ f x - dnnApproxFuncPrefix φV ΦCheck hinC houtC x) ≤
                          c₃ * ζ} := by
  refine ⟨4, 4, 160, by norm_num, by norm_num, by norm_num, fun {p} hp0 hp1 {b} hb hb_mon ↦ ?_⟩
  obtain ⟨C, hC_pos, hjoint⟩ := near_optimal_learning_dnn_joint.{u} hp0 hp1 hb hb_mon
  refine ⟨C, hC_pos, ?_⟩
  intro m hm ε hε0 hε1 n Λ hsupp δ e V _ _ _ V_h _ K φ f hf w φV h 𝒩
  refine (hjoint hm hε0 hε1 V_h φ e hf).trans (measureReal_mono (fun y hy ↦ ?_)
    (measure_ne_top _ _))
  dsimp only [Set.mem_ofPred_eq] at hy ⊢
  intro err γ hγ ΦHat hcHat
  obtain ⟨_, _, _, hw_pr, hd_pr, hbd_pr⟩ := hy err hγ ΦHat hcHat
  exact ⟨card_prunedIndexSet_le Λ e φV n _,
    (inDim_prunedHandcraftedDNN Λ e φV n _ (Finset.range n) hsupp
      (deltaDNN_pos hm hε0 hε1)).trans (Finset.card_range n),
    outDim_prunedHandcraftedDNN Λ e φV n _ (Finset.range n) hsupp (deltaDNN_pos hm hε0 hε1),
    by exact_mod_cast hw_pr, hd_pr, hbd_pr⟩

/-- Joint non-vacuity witness on `V = EuclideanSpace ℝ (Fin 2)` with proper 1D subspace
`V_h ≠ ⊤`, `b ∈ ℓ^{1/2}_M(ℕ)`, and non-constant `f ∈ InHoloClass b` outside `V_h`,
simultaneously instantiating `near_optimal_learning_poly`, `near_optimal_learning_dnn`,
`pruned_handcrafted_dnn_generalization`, and `exists_dnnZeroMinimizer`. -/
theorem practical_existence_nonvacuity_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let e0 : V := EuclideanSpace.single 0 1
    let V_h : Submodule ℝ V := Submodule.span ℝ {e0}
    let y₀ : Fin 3 → UnitCubeInf := fun _ _ ↦ ⟨0, by norm_num⟩
    let y₁ : Fin 3 → UnitCubeInf := fun _ _ ↦ ⟨1, by norm_num⟩
    let v_dir : V := EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (1 / 2 : ℝ)
    let f : UnitCubeInf → V := fun y ↦ ((1 / 10 : ℝ) * (y 0 : ℝ) + (1 / 10 : ℝ)) • v_dir
    let b : ℕ → ℝ := fun j ↦ if j = 0 then 1 / 4 else 0
    let n := polyTruncSize 3 (1 / 2)
    let Λ := hyperbolicCross n
    let e : Fin Λ.card ≃ Λ := Λ.equivFin.symm
    let hsupp : ∀ ν ∈ Λ, ν.support ⊆ Finset.range n :=
      fun _ hν ↦ support_subset_range_of_mem_hyperbolicCross hν
    let w : Fin Λ.card → ℝ := fun j ↦ legendreWeight (e j).1
    let φV : Fin 1 → V := fun _ ↦ e0
    let δ := deltaDNN 3 (1 / 2)
    let hδ : 0 < δ := deltaDNN_pos (by norm_num) (by norm_num) (by norm_num)
    let h := handcraftedScale Λ e δ
    let 𝒩 := handcraftedDNNClass Λ (Finset.range n) hsupp e hδ 1
    V_h ≠ ⊤ ∧ f (y₀ 0) ≠ f (y₁ 0) ∧ f (y₀ 0) ∉ V_h ∧ InMonotoneLp (1 / 2 : ℝ) b ∧
      InHoloClass b f ∧
      (∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧ 1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
        {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ →
          ∀ cHat : ↥Λ → V,
            IsGammaMinimizer V_h (weightedSqrtLassoObj (fun j ↦ legendreWeight j.1)
              (lamPoly 3 (1 / 2))
              (Matrix.normalizedSamplingMatrix 3 (fun j ↦ legendreMultiCube j.1) y)
              (fun i ↦ (1 / Real.sqrt 3) • (f (y i) + err i))) γ cHat →
            l2BochnerNorm (fun x ↦ f x - ∑ j, legendreMultiCube j.1 x • cHat j) ≤
              c * (C * ((3 : ℝ) / polyLearningL 3 (1 / 2)) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) +
                hilbertL2Norm err / Real.sqrt 3 +
                sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ)}) ∧
      (∃ c₁ c₂ c₃ C_dnn lam_dnn : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧ 0 < C_dnn ∧ 0 < lam_dnn ∧
        ∃ (𝒩_dnn : Set ANN) (J_dnn : ANN → ℝ), 𝒩_dnn.Nonempty ∧
          1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
            {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ → ∀ ΦHat ∈ 𝒩_dnn,
              ∀ (hinHat : ΦHat.inDim = n) (houtHat : ΦHat.outDim = 1),
                (∀ Φ ∈ 𝒩_dnn, ∀ (hinΦ : Φ.inDim = n) (houtΦ : Φ.outDim = 1),
                  Real.sqrt ((1 / (3 : ℝ)) * ∑ i : Fin 3,
                    ‖dnnApproxFuncPrefix φV ΦHat hinHat houtHat (y i) - (f (y i) + err i)‖ ^ 2) +
                    lam_dnn * J_dnn ΦHat ≤
                  Real.sqrt ((1 / (3 : ℝ)) * ∑ i : Fin 3,
                    ‖dnnApproxFuncPrefix φV Φ hinΦ houtΦ (y i) - (f (y i) + err i)‖ ^ 2) +
                    lam_dnn * J_dnn Φ + γ) →
                l2BochnerNorm
                  (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hinHat houtHat x) ≤
                  c₃ * (C_dnn *
                    ((3 : ℝ) / polyLearningL 3 (1 / 2)) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) +
                    hilbertL2Norm err / Real.sqrt 3 +
                    sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ)}) ∧
      (∃ c₁' c₂' c₃' C_pr : ℝ, 1 ≤ c₁' ∧ 1 ≤ c₂' ∧ 1 ≤ c₃' ∧ 0 < C_pr ∧
        1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
          {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ → ∀ ΦHat : ANN,
            IsDNNGammaMinimizer 3 (Finset.range n) y (fun i ↦ f (y i) + err i)
              (lamDNN 3 (1 / 2)) w φV h 𝒩 γ ΦHat →
            let ZHat := extractOutputWeights Λ.card 1 h ΦHat
            let ΦCheck := prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ
            (prunedIndexSet Λ e φV n ZHat).card ≤ n ∧
              (dnnWidth ΦCheck : ℝ) ≤ c₁' * (3 : ℝ) ^ 2 ∧
              (dnnDepth ΦCheck : ℝ) ≤ c₂' * Real.log (3 : ℝ)}) ∧
      (∃ ΦHat : ANN, IsDNNGammaMinimizer 3 (Finset.range n) y₀ (fun i ↦ f (y₀ i))
        (lamDNN 3 (1 / 2)) w φV h 𝒩 0 ΦHat) := by
  intro V e0 V_h y₀ y₁ v_dir f b n Λ e hsupp w φV δ hδ h 𝒩
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by dsimp [b]; split_ifs <;> norm_num
  have hb_anti : Antitone b := fun i j hij ↦ by
    dsimp [b]; split_ifs <;> first | (norm_num; done) | omega
  have hb_mon : InMonotoneLp (1 / 2 : ℝ) b := inMonotoneLp_of_antitone hb_nn hb_anti
    (summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj
      simp [b, hj, Real.zero_rpow])
  have hvh1 : ∀ v ∈ V_h, v.ofLp 1 = 0 := fun v hv ↦ by
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    dsimp only [V, e0]
    simp [EuclideanSpace.single, PiLp.smul_apply]
  have hVh_ne : V_h ≠ ⊤ := fun htop ↦ by
    have h1 := hvh1 (EuclideanSpace.single 1 1) (htop ▸ Submodule.mem_top)
    simp [EuclideanSpace.single] at h1
  have hne : f (y₀ 0) ≠ f (y₁ 0) := fun heq ↦ by
    have h0 := congrArg (fun v : V ↦ v.ofLp 0) heq
    dsimp only [V, f, v_dir, y₀, y₁] at h0
    simp [EuclideanSpace.single, PiLp.smul_apply, PiLp.add_apply] at h0
  have hf_not : f (y₀ 0) ∉ V_h := fun hmem ↦ by
    have h1 := hvh1 _ hmem
    dsimp only [V, f, v_dir, y₀] at h1
    simp [EuclideanSpace.single, PiLp.smul_apply, PiLp.add_apply] at h1
  let F : (ℕ → ℂ) → TauCeti.Complexification V :=
    fun z ↦ (((1 / 10 : ℂ) * z 0 + (1 / 10 : ℂ))) • TauCeti.Complexification.ofReal v_dir
  have hf_hol : InHoloClass b f := by
    refine ⟨Set.univ, F, isLInfOpen_univ, Set.subset_univ _, fun z _ j ↦ ?_,
      fun _ _ _ ↦ ((continuous_const.mul (continuous_apply 0)).add
        continuous_const).continuousOn.smul continuousOn_const, fun y ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hj : j = 0
      · subst hj; exact ((differentiableAt_id.const_mul _).add_const _).smul_const _
      · rw [show (fun w : ℂ ↦ F (Function.update z j w)) = fun _ ↦ F z from funext fun w ↦ by
          dsimp [F]; rw [Function.update_of_ne (Ne.symm hj)]]; exact differentiableAt_const _
    · ext <;> simp [F, f, TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im]
    · rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
      have hterm := (hsum.le_tsum 0 fun j _ ↦
        mul_nonneg (bernsteinExcess_nonneg (hρ j)) (hb_nn j)).trans hle
      have ha_le : Complex.bernsteinSemiMajor (ρ 0) ≤ 5 := by
        have h1 : bernsteinExcess (ρ 0) * (1 / 4 : ℝ) ≤ 1 := by simpa [b] using hterm
        rw [bernsteinExcess_def] at h1; linarith
      have hz0 := (norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse (hρ 0)
        (mem_closedBernsteinPolyellipse_iff.mp hzρ 0)).trans ha_le
      have hv_le : ‖v_dir‖ ≤ 1 := by
        dsimp only [V, v_dir]
        refine (norm_add_le _ _).trans ?_
        simp [EuclideanSpace.single, PiLp.norm_single]
        norm_num
      have hF0 : ‖(1 / 10 : ℂ) * z 0 + (1 / 10 : ℂ)‖ ≤ 3 / 5 :=
        (norm_add_le _ _).trans (by rw [norm_mul]; norm_num; linarith)
      calc ‖F z‖ = ‖(1 / 10 : ℂ) * z 0 + (1 / 10 : ℂ)‖ *
            ‖TauCeti.Complexification.ofReal v_dir‖ := norm_smul _ _
        _ ≤ (3 / 5) * 1 := mul_le_mul hF0
            (by rw [TauCeti.Complexification.norm_ofReal]; exact hv_le) (norm_nonneg _)
            (by norm_num)
        _ ≤ 1 := by norm_num
  let φ : Module.Basis (Fin 1) ℝ V_h := Module.Basis.ofEquivFun
    { toFun := fun x _ ↦ x.1.ofLp 0
      invFun := fun c ↦ ⟨c 0 • e0, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      map_add' := fun _ _ ↦ by ext; dsimp only [V]; simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by ext; dsimp only [V]; simp [PiLp.smul_apply]
      left_inv := fun x ↦ Subtype.ext (PiLp.ext fun i ↦ by
        rcases Submodule.mem_span_singleton.mp x.2 with ⟨a, ha⟩
        dsimp only [V, e0] at ha ⊢
        fin_cases i <;>
          simp [← ha, EuclideanSpace.single, PiLp.smul_apply])
      right_inv := fun c ↦ by
        ext i; fin_cases i
        dsimp only [V, e0]
        simp [EuclideanSpace.single, PiLp.smul_apply] }
  have hφ0 : (fun k : Fin 1 ↦ (φ k : V)) = φV := funext fun k ↦ by
    fin_cases k; simp [φ, Module.Basis.coe_ofEquivFun, φV]
  obtain ⟨c, hc1, hpoly⟩ := near_optimal_learning_poly
  obtain ⟨C, hC_pos, hpoly_prob⟩ := hpoly (by norm_num) (by norm_num) hb_nn hb_mon
  have hpoly_inst : 1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
      {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ → ∀ cHat : ↥Λ → V,
        IsGammaMinimizer V_h (weightedSqrtLassoObj (fun j ↦ legendreWeight j.1)
          (lamPoly 3 (1 / 2))
          (Matrix.normalizedSamplingMatrix 3 (fun j ↦ legendreMultiCube j.1) y)
          (fun i ↦ (1 / Real.sqrt 3) • (f (y i) + err i))) γ cHat →
        l2BochnerNorm (fun x ↦ f x - ∑ j, legendreMultiCube j.1 x • cHat j) ≤
          c * (C * ((3 : ℝ) / polyLearningL 3 (1 / 2)) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) +
            hilbertL2Norm err / Real.sqrt 3 +
            sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ)} := by
    have htmp := @hpoly_prob 3 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
      V _ _ _ V_h _ f hf_hol
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at htmp
    exact htmp
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, C_fn, hC_fn, lam_fn, hlam_fn, hdnn⟩ :=
    near_optimal_learning_dnn.{0}
  obtain ⟨𝒩_dnn, J_dnn, h𝒩_ne, _, _, _, _, hprob_dnn⟩ :=
    hdnn (by norm_num : 3 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) V_h φ
  have hdnn_inst := hprob_dnn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hb_nn hb_mon hf_hol
  rw [hφ0, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdnn_inst
  have hdnn_prob : 1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
      {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ → ∀ ΦHat ∈ 𝒩_dnn,
        ∀ (hinHat : ΦHat.inDim = n) (houtHat : ΦHat.outDim = 1),
          (∀ Φ ∈ 𝒩_dnn, ∀ (hinΦ : Φ.inDim = n) (houtΦ : Φ.outDim = 1),
            Real.sqrt ((1 / (3 : ℝ)) * ∑ i : Fin 3,
              ‖dnnApproxFuncPrefix φV ΦHat hinHat houtHat (y i) - (f (y i) + err i)‖ ^ 2) +
              lam_fn 3 (1 / 2) * J_dnn ΦHat ≤
            Real.sqrt ((1 / (3 : ℝ)) * ∑ i : Fin 3,
              ‖dnnApproxFuncPrefix φV Φ hinΦ houtΦ (y i) - (f (y i) + err i)‖ ^ 2) +
              lam_fn 3 (1 / 2) * J_dnn Φ + γ) →
          l2BochnerNorm (fun x ↦ f x - dnnApproxFuncPrefix φV ΦHat hinHat houtHat x) ≤
            c₃ * (C_fn (1 / 2) b *
              ((3 : ℝ) / polyLearningL 3 (1 / 2)) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) +
              hilbertL2Norm err / Real.sqrt 3 +
              sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ)} := hdnn_inst
  obtain ⟨c₁', c₂', c₃', hc₁', hc₂', hc₃', hpr⟩ := pruned_handcrafted_dnn_generalization.{0}
  obtain ⟨C_pr, hC_pr, hpr_prob⟩ := hpr (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hb_nn hb_mon
  have hpr_inst := hpr_prob (by norm_num : 3 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) e V_h φ hf_hol
  rw [hφ0, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpr_inst
  have hpr_bd : 1 / 2 ≤ (Measure.pi fun _ : Fin 3 ↦ uniformCubeMeasure).real
      {y : Fin 3 → UnitCubeInf | ∀ (err : Fin 3 → V) {γ : ℝ}, 0 ≤ γ → ∀ ΦHat : ANN,
        IsDNNGammaMinimizer 3 (Finset.range n) y (fun i ↦ f (y i) + err i)
          (lamDNN 3 (1 / 2)) w φV h 𝒩 γ ΦHat →
        let ZHat := extractOutputWeights Λ.card 1 h ΦHat
        let ΦCheck := prunedHandcraftedDNN Λ e φV n ZHat (Finset.range n) hsupp hδ
        (prunedIndexSet Λ e φV n ZHat).card ≤ n ∧
          (dnnWidth ΦCheck : ℝ) ≤ c₁' * (3 : ℝ) ^ 2 ∧
          (dnnDepth ΦCheck : ℝ) ≤ c₂' * Real.log (3 : ℝ)} := by
    refine hpr_inst.trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _))
    dsimp only [Set.mem_ofPred_eq] at hy ⊢
    intro err γ hγ ΦHat hcHat
    obtain ⟨hcard, _, _, hw, hd, _⟩ := hy err hγ ΦHat hcHat
    exact ⟨hcard, hw, hd⟩
  obtain ⟨ΦHat, hcHat⟩ := exists_dnnZeroMinimizer V_h φ (by norm_num : 1 ≤ 3)
    Λ (Finset.range n) hsupp e hδ y₀ (fun i ↦ f (y₀ i)) (lamDNN_pos 3 (1 / 2))
  exact ⟨hVh_ne, hne, hf_not, hb_mon, hf_hol, ⟨c, C, hc1, hC_pos, hpoly_inst⟩,
    ⟨c₁, c₂, c₃, C_fn (1 / 2) b, lam_fn 3 (1 / 2), hc₁, hc₂, hc₃,
      hC_fn (by norm_num) (by norm_num) hb_nn hb_mon, hlam_fn 3 (1 / 2),
      𝒩_dnn, J_dnn, h𝒩_ne, hdnn_prob⟩,
    ⟨c₁', c₂', c₃', C_pr, hc₁', hc₂', hc₃', hC_pr, hpr_bd⟩, ⟨ΦHat, hφ0 ▸ hcHat⟩⟩

end PracticalExistenceTheorems

end Papers.arxiv_2404_03761
